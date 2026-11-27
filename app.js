// ─── Supabase ───
const SUPABASE_URL = 'https://ftogulibnmnjcgppfkaf.supabase.co';
const SUPABASE_KEY = 'sb_publishable_DvuThv43rv3B3Qj-rxLEsw_PYCwUjtm';
const sb = window.supabase.createClient(SUPABASE_URL, SUPABASE_KEY);

// ─── Map ───
const map = L.map('map', { crs: L.CRS.Simple, center: [0, 0], zoom: 0, minZoom: -5, maxZoom: 6, zoomSnap: 0.25, zoomDelta: 0.5, wheelPxPerZoomLevel: 90, zoomControl: false, attributionControl: false });
map.createPane('framePane').style.zIndex = 250;   // below corridors (overlayPane = 400)

// Mount read-only Legend in top-right BEFORE Zoom so Zoom stacks directly below it
const LegendControl = L.Control.extend({
    onAdd() {
        const el = document.getElementById('legendCard');
        L.DomEvent.disableClickPropagation(el);
        L.DomEvent.disableScrollPropagation(el);
        return el;
    }
});
new LegendControl({ position: 'topright' }).addTo(map);
L.control.zoom({ position: 'topleft' }).addTo(map);

let currentFloor = 1;
let isAdmin = false;
let currentUser = null;
let userRole = null;          // 'admin' | 'lecturer' | null
let lecturerProfile = null;   // logged-in lecturer row
let lecturersByRoomId = {};   // room_id -> lecturer_profiles row
let pointsById = {};          // db_id -> row (current floor)
let allPoints = [];           // all floors
let allPointsById = {};       // db_id -> row (all floors)
const floorCache = {};        // floor -> { points, corridorFeatures, graph }
let corridorGraph = {};
let corridorsLayer = null, pointsLayer = null;
let routeLayer = null, startMarker = null, endMarker = null, stairMarker = null;
let activeRoute = null;       // { isCrossFloor, start, end, startStair, endStair, totalDist, totalPoints, legs }
let editingId = null;

const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));

function showToast(message, type = 'info') {
    const t = document.createElement('div');
    t.className = 'toast toast-' + type;
    t.textContent = message;
    $('toast-container').appendChild(t);
    requestAnimationFrame(() => t.classList.add('show'));
    setTimeout(() => { t.classList.remove('show'); setTimeout(() => t.remove(), 300); }, 3500);
}

// 180-degree rotation: negate both GeoJSON [x, y] -> Leaflet [-y, -x]
const toLatLng = c => [-c[1], -c[0]];
const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
const key = c => c[0].toFixed(5) + ',' + c[1].toFixed(5);
const parseGeom = g => typeof g === 'string' ? JSON.parse(g) : g;
const labelOf = p => p.name || p.room_code || ('Point ' + (p.qgis_id ?? p.db_id));

// ─── Graph / Dijkstra ───
// Tolerance (map units) for treating nearby vertices / T-junctions as connected
const SNAP_TOL = 1.5;

// Project point p onto segment a-b; returns {t, proj, d}
function projectOnSeg(p, a, b) {
    const dx = b[0] - a[0], dy = b[1] - a[1], L2 = dx * dx + dy * dy;
    if (!L2) return { t: 0, proj: a, d: dist(p, a) };
    const t = Math.max(0, Math.min(1, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / L2));
    const proj = [a[0] + t * dx, a[1] + t * dy];
    return { t, proj, d: dist(p, proj) };
}

function buildGraph(features) {
    const graph = {};
    const addEdge = (a, b) => {
        const ka = key(a), kb = key(b);
        if (ka === kb) return;
        const d = dist(a, b);
        graph[ka] ??= { coords: a, edges: {} };
        graph[kb] ??= { coords: b, edges: {} };
        graph[ka].edges[kb] = d;
        graph[kb].edges[ka] = d;
    };

    // 1. Collect raw segments
    const segs = [];
    const addPts = pts => { for (let i = 0; i < pts.length - 1; i++) segs.push([pts[i], pts[i + 1]]); };
    features.forEach(f => {
        const g = f.geometry;
        if (!g) return;
        if (g.type === 'LineString') addPts(g.coordinates.map(toLatLng));
        else if (g.type === 'MultiLineString') g.coordinates.forEach(l => addPts(l.map(toLatLng)));
    });

    // 2. Snap vertices that are within tolerance to one canonical vertex
    const canon = [];
    const snap = p => {
        for (const c of canon) if (dist(c, p) <= SNAP_TOL) return c;
        canon.push(p); return p;
    };
    segs.forEach(s => { s[0] = snap(s[0]); s[1] = snap(s[1]); });

    // 3. Split segments wherever another vertex lies on them (T-junctions)
    segs.forEach(([a, b]) => {
        const cuts = [];
        for (const v of canon) {
            if (v === a || v === b) continue;
            const r = projectOnSeg(v, a, b);
            if (r.d <= SNAP_TOL && r.t > 0 && r.t < 1) cuts.push({ t: r.t, v });
        }
        cuts.sort((x, y) => x.t - y.t);
        let prev = a;
        cuts.forEach(c => { addEdge(prev, c.v); prev = c.v; });
        addEdge(prev, b);
    });
    return graph;
}
function nearestNode(c, graph = corridorGraph) {
    let best = null, bd = Infinity;
    for (const k in graph) { const d = dist(c, graph[k].coords); if (d < bd) { bd = d; best = k; } }
    return best;
}
function shortestPath(s, e, graph = corridorGraph) {
    const D = {}, P = {}, Q = new Set(Object.keys(graph));
    Q.forEach(k => D[k] = Infinity); D[s] = 0;
    while (Q.size) {
        let u = null, m = Infinity;
        Q.forEach(k => { if (D[k] < m) { m = D[k]; u = k; } });
        if (u === null || u === e) break;
        Q.delete(u);
        for (const v in graph[u].edges) {
            if (!Q.has(v)) continue;
            const alt = D[u] + graph[u].edges[v];
            if (alt < D[v]) { D[v] = alt; P[v] = u; }
        }
    }
    if (D[e] === Infinity) return null;
    const path = []; let c = e;
    while (c) { path.unshift(graph[c].coords); c = P[c]; }
    return path;
}
function polylineDist(coords) {
    let total = 0;
    for (let i = 0; i < coords.length - 1; i++) total += dist(coords[i], coords[i + 1]);
    return total;
}
function computeLeg(fromPt, toPt, graph) {
    const sk = nearestNode(fromPt.latlng, graph), ek = nearestNode(toPt.latlng, graph);
    if (!sk || !ek) return null;
    const path = shortestPath(sk, ek, graph);
    if (!path) return null;
    const coords = [fromPt.latlng, ...path, toPt.latlng];
    return { coords, dist: polylineDist(coords) };
}

// ─── Data loading ───
async function ensureFloorData(floor, force = false) {
    if (!force && floorCache[floor]) return floorCache[floor];
    const [pRes, cRes] = await Promise.all([
        sb.from('points_geojson').select('*').eq('floor', floor),
        sb.from('corridors_geojson').select('*').eq('floor', floor)
    ]);
    if (pRes.error) throw pRes.error;
    if (cRes.error) throw cRes.error;

    const corridorFeatures = cRes.data.map(r => ({ type: 'Feature', properties: { db_id: r.db_id }, geometry: parseGeom(r.geometry) }));
    const graph = buildGraph(corridorFeatures);
    floorCache[floor] = { points: pRes.data, corridorFeatures, graph };
    return floorCache[floor];
}

async function loadFloor(floor, { fit = true, force = false } = {}) {
    $('loading').classList.remove('hidden');
    $('statusText').textContent = 'Loading Floor ' + floor + '…';
    try {
        const data = await ensureFloorData(floor, force);
        corridorGraph = data.graph;
        renderCorridors(data.corridorFeatures);
        renderPoints(data.points);

        $('statusText').textContent = 'Floor ' + floor + ' · ' + data.points.length + ' points';
        if (fit !== undefined) updateFrame(fit);
        if (activeRoute) renderActiveRouteLeg(floor, { fitToRoute: fit === false });
    } catch (err) {
        console.error(err);
        $('statusText').textContent = 'Connection error';
        showToast('Failed to load data: ' + (err.message || err), 'error');
    } finally {
        $('loading').classList.add('hidden');
    }
}

// ─── Theme & Dynamic Map Styles ───
const isLight = () => document.body.classList.contains('light-mode');
const corridorStyle = () => ({
    color: '#007bff',
    weight: 4,
    opacity: 0.85
});

function applyTheme(theme, redraw = true) {
    const light = theme === 'light';
    document.body.classList.toggle('light-mode', light);
    $('themeToggleBtn').title = light ? 'Switch to Dark Mode' : 'Switch to Light Mode';
    localStorage.setItem('mapTheme', light ? 'light' : 'dark');
    if (redraw) {
        if (corridorsLayer) corridorsLayer.setStyle(corridorStyle());
        if (routeLayer) routeLayer.setStyle({ color: light ? '#10b981' : '#2ed573' });
        if (paddedBounds) drawFrame();
    }
}
applyTheme(localStorage.getItem('mapTheme') || 'dark', false);
$('themeToggleBtn').addEventListener('click', () => applyTheme(isLight() ? 'dark' : 'light', true));

function renderCorridors(features) {
    if (corridorsLayer) map.removeLayer(corridorsLayer);
    corridorsLayer = L.geoJSON(features, {
        coordsToLatLng: c => toLatLng(c),
        style: corridorStyle()
    }).addTo(map);
}

// ─── Lecturer Profiles & Status Helpers ───
function normStatus(s) {
    const v = String(s || 'available').trim().toLowerCase();
    if (v === 'available') return 'available';
    if (v === 'busy') return 'busy';
    if (v === 'unavailable' || v === 'out of office' || v === 'out_of_office' || v === 'offline') return 'unavailable';
    return 'unavailable';
}
function statusLabel(s) {
    const v = normStatus(s);
    if (v === 'available') return 'Available';
    if (v === 'busy') return 'Busy';
    return 'Unavailable';
}
function statusClass(s) {
    const v = normStatus(s);
    if (v === 'available') return 'status-available';
    if (v === 'busy') return 'status-busy';
    return 'status-unavailable';
}
function timeAgo(iso) {
    if (!iso) return 'Updated recently';
    const diffSec = Math.max(0, Math.floor((Date.now() - new Date(iso).getTime()) / 1000));
    if (diffSec < 60) return 'Updated just now';
    const mins = Math.floor(diffSec / 60);
    if (mins < 60) return `Updated ${mins} min${mins === 1 ? '' : 's'} ago`;
    const hrs = Math.floor(mins / 60);
    if (hrs < 24) return `Updated ${hrs} hr${hrs === 1 ? '' : 's'} ago`;
    const days = Math.floor(hrs / 24);
    return `Updated ${days} day${days === 1 ? '' : 's'} ago`;
}

async function loadLecturerProfiles() {
    try {
        const { data, error } = await sb.from('lecturer_profiles').select('*');
        if (error) { console.warn('lecturer_profiles load:', error.message); return; }
        lecturersByRoomId = {};
        (data || []).forEach(lp => {
            if (lp.room_id != null) lecturersByRoomId[lp.room_id] = lp;
        });
        if (floorCache[currentFloor]) renderPoints(floorCache[currentFloor].points);
    } catch (err) {
        console.warn('lecturer_profiles load error:', err);
    }
}

function popupHtml(p) {
    const row = (k, v) => v ? `<dt>${k}</dt><dd>${esc(v)}</dd>` : '';
    const lp = lecturersByRoomId[p.db_id];
    const lecHtml = lp ? (() => {
        const st = normStatus(lp.status), sc = statusClass(st);
        const showAssignedName = lp.lecturer_name && (!p.name || !p.name.toLowerCase().includes(lp.lecturer_name.toLowerCase()));
        return `<div class="popup-lec">
            <div class="popup-lec-top">
                <span class="lec-badge ${sc}"><span class="lec-dot ${sc}"></span>${esc(statusLabel(st))}</span>
                <span class="lec-updated">${esc(timeAgo(lp.updated_at))}</span>
            </div>
            ${showAssignedName ? `<div class="lec-info"><strong>Lecturer:</strong> ${esc(lp.lecturer_name)}</div>` : ''}
            ${lp.status_note ? `<div class="lec-note">"${esc(lp.status_note)}"</div>` : ''}
            ${lp.consultation_hours ? `<div class="lec-info"><strong>Hours:</strong> ${esc(lp.consultation_hours)}</div>` : ''}
            ${lp.contact_info ? `<div class="lec-info"><strong>Contact:</strong> ${esc(lp.contact_info)}</div>` : ''}
        </div>`;
    })() : '';

    return `<div class="custom-popup">
        <div class="popup-category">Floor ${p.floor}${p.room_code ? ' · ' + esc(p.room_code) : ''}</div>
        <div class="popup-name">${esc(labelOf(p))}</div>
        ${lecHtml}
        <dl class="popup-meta">${row('Room', p.room_code)}${row('Position', p.lect_pos)}${row('Faculty', p.lect_fac)}</dl>
        <div class="popup-actions">
            <button class="popup-btn start" onclick="setAsStart(${p.db_id})">📍 Set as Start</button>
            <button class="popup-btn end" onclick="setAsEnd(${p.db_id})">🏁 Set as Destination</button>
            <button class="popup-btn report" onclick="openReport(${p.db_id})">⚠️ Report Issue</button>
            ${isAdmin ? `<button class="popup-btn edit" onclick="openEdit(${p.db_id})">✏️ Edit Point</button>` : ''}
        </div></div>`;
}

// ─── Marker categories ───
function categoryOf(p) {
    const n = (p.name || '').toLowerCase();
    if (n.includes('entrance')) return 'entrance';
    if (n.includes('stair')) return 'stair';
    return 'room';
}
const ICONS = {
    entrance: L.divIcon({ className: 'pt-icon', html: '<div class="pt pt-entrance"></div>', iconSize: [14, 14], iconAnchor: [7, 7], popupAnchor: [0, -8] }),
    stair:    L.divIcon({ className: 'pt-icon', html: '<div class="pt pt-stair"></div>',    iconSize: [14, 14], iconAnchor: [7, 7], popupAnchor: [0, -8] }),
    room:     L.divIcon({ className: 'pt-icon', html: '<div class="pt pt-room"></div>',     iconSize: [14, 14], iconAnchor: [7, 7], popupAnchor: [0, -8] })
};
function iconForPoint(r) {
    const lp = lecturersByRoomId[r.db_id];
    if (!lp) return ICONS[r.category];
    const sc = statusClass(lp.status);
    return L.divIcon({
        className: 'pt-icon',
        html: `<div class="pt pt-${r.category}"><span class="pt-status-dot ${sc}"></span></div>`,
        iconSize: [14, 14],
        iconAnchor: [7, 7],
        popupAnchor: [0, -8]
    });
}

function renderPoints(rows) {
    if (pointsLayer) map.removeLayer(pointsLayer);
    pointsLayer = L.layerGroup();
    pointsById = {};
    rows.forEach(r => {
        const g = parseGeom(r.geometry);
        if (!g || g.type !== 'Point') return;
        r.latlng = toLatLng(g.coordinates);
        pointsById[r.db_id] = r;
        r.category = categoryOf(r);
        const m = L.marker(r.latlng, { icon: iconForPoint(r), riseOnHover: true, keyboard: false, title: labelOf(r) });
        r.marker = m;
        m.bindPopup(() => popupHtml(r), { autoPanPaddingTopLeft: [24, 60], autoPanPaddingBottomRight: [24, 24] });
        pointsLayer.addLayer(m);
    });
    pointsLayer.addTo(map);
}

function optionText(p) {
    const detail = (p.room_code && p.name) ? `${p.room_code} - ${p.name}` : labelOf(p);
    return `[Floor ${p.floor}] ${detail}`;
}

function populateSelects() {
    const list = allPoints.length ? allPoints : Object.values(pointsById);
    ['startSelect', 'endSelect'].forEach((id, i) => {
        const sel = $(id), prev = sel.value;
        sel.innerHTML = `<option value="" disabled selected>${i ? 'Select destination…' : 'Select origin…'}</option>`;
        [1, 2].forEach(f => {
            const grp = document.createElement('optgroup');
            grp.label = 'Floor ' + f;
            list.filter(p => p.floor === f)
                .sort((a, b) => optionText(a).localeCompare(optionText(b), undefined, { numeric: true }))
                .forEach(p => grp.appendChild(new Option(optionText(p), p.db_id)));
            if (grp.children.length) sel.appendChild(grp);
        });
        if (prev && (allPointsById[prev] || pointsById[prev])) sel.value = prev;
    });
}

// ─── Map frame, zoom & pan limits ───
const FRAME_PAD = 0.18;          // 18% padding around building
let frameLayer = null, buildingBounds = null, paddedBounds = null;

function computeBuildingBounds() {
    const b = L.latLngBounds([]);
    if (corridorsLayer) { const cb = corridorsLayer.getBounds(); if (cb.isValid()) b.extend(cb); }
    Object.values(pointsById).forEach(p => b.extend(p.latlng));
    return b.isValid() ? b : null;
}

function niceStep(span) {
    const raw = span / 18, mag = Math.pow(10, Math.floor(Math.log10(raw)));
    return [1, 2, 5, 10].map(m => m * mag).find(s => s >= raw) || raw;
}

function drawFrame() {
    if (frameLayer) map.removeLayer(frameLayer);
    frameLayer = L.layerGroup();
    const pane = 'framePane', sw = paddedBounds.getSouthWest(), ne = paddedBounds.getNorthEast();
    const light = isLight();

    // Outer frame
    L.rectangle(paddedBounds, {
        pane, interactive: false,
        color: light ? '#cbd5e1' : '#3b82f6',
        opacity: light ? 0.95 : 0.4,
        weight: 1.5,
        fillColor: light ? '#ffffff' : '#0d1522',
        fillOpacity: 1
    }).addTo(frameLayer);

    // Blueprint grid
    const step = niceStep(Math.max(ne.lat - sw.lat, ne.lng - sw.lng));
    const gridStyle = { pane, interactive: false, color: light ? '#cbd5e1' : '#2b3b55', weight: 1, opacity: light ? 0.45 : 0.35 };
    for (let x = Math.ceil(sw.lng / step) * step; x < ne.lng; x += step) L.polyline([[sw.lat, x], [ne.lat, x]], gridStyle).addTo(frameLayer);
    for (let y = Math.ceil(sw.lat / step) * step; y < ne.lat; y += step) L.polyline([[y, sw.lng], [y, ne.lng]], gridStyle).addTo(frameLayer);

    // Dashed inner border
    const inset = Math.min(ne.lat - sw.lat, ne.lng - sw.lng) * 0.025;
    L.rectangle([[sw.lat + inset, sw.lng + inset], [ne.lat - inset, ne.lng - inset]],
        { pane, interactive: false, color: light ? '#94a3b8' : '#5ea0f7', opacity: light ? 0.55 : 0.35, weight: 1, dashArray: '6 6', fill: false }).addTo(frameLayer);

    frameLayer.addTo(map);
}

function updateFrame(fit = true) {
    buildingBounds = computeBuildingBounds();
    if (!buildingBounds) return;
    paddedBounds = buildingBounds.pad(FRAME_PAD);
    drawFrame();
    const zBase = map.getBoundsZoom(paddedBounds, false);
    map.setMinZoom(zBase - 2.5);
    map.setMaxZoom(zBase + 5);
    if (fit) map.fitBounds(buildingBounds, { padding: [40, 40] });
}

function fitAll() {
    if (!buildingBounds) return;
    map.flyToBounds(buildingBounds, { padding: [40, 40], duration: 0.5 });
}

// ─── Routing & Cross-Floor Stair Pairing ───
window.setAsStart = id => {
    const p = allPointsById[id] || pointsById[id];
    $('startSelect').value = id;
    map.closePopup();
    if (p) showToast('Origin: ' + optionText(p), 'info');
};
window.setAsEnd = id => {
    const p = allPointsById[id] || pointsById[id];
    $('endSelect').value = id;
    map.closePopup();
    if (p) showToast('Destination: ' + optionText(p), 'info');
};
window.continueToFloor = floor => switchFloor(floor, { fit: false, keepRoute: true });

const STAIR_PAIRS = {
    'stair lower 1': 'stair upper 1',
    'stair lower 2': 'stair upper 2',
    'stair upper 1': 'stair lower 1',
    'stair upper 2': 'stair lower 2'
};

function getFloorStairs(floor) {
    return allPoints.filter(p => p.floor === floor && p.latlng && (p.name || '').toLowerCase().includes('stair'));
}

function pairStair(stairPt, targetFloor) {
    const norm = (stairPt.name || '').trim().toLowerCase();
    const targetName = STAIR_PAIRS[norm];
    const candidates = getFloorStairs(targetFloor);
    if (targetName) {
        const exact = candidates.find(p => (p.name || '').trim().toLowerCase() === targetName);
        if (exact) return exact;
    }
    const numMatch = norm.match(/(\d+)$/);
    if (numMatch) {
        return candidates.find(p => (p.name || '').trim().toLowerCase().endsWith(numMatch[1])) || null;
    }
    return null;
}

function removeRouteLayers() {
    [routeLayer, startMarker, endMarker, stairMarker].forEach(l => l && map.removeLayer(l));
    routeLayer = startMarker = endMarker = stairMarker = null;
}

function removeRoute() {
    removeRouteLayers();
    activeRoute = null;
    $('routeFloorCta').style.display = 'none';
    $('routeResultCard').style.display = 'none';
}

function renderActiveRouteLeg(floor, { fitToRoute = true, openStairPopup = false } = {}) {
    removeRouteLayers();
    if (!activeRoute) return;

    const { isCrossFloor, start, end, startStair, endStair, totalDist, totalPoints, legs } = activeRoute;
    const leg = legs[floor];

    $('routeResultCard').style.display = 'block';
    $('resultBadge').textContent = isCrossFloor ? `Cross-Floor Route · Floor ${floor}` : 'Optimal Path Computed';
    $('resultDistance').textContent = Math.round(totalDist) + ' units';
    $('resultWaypoints').textContent = totalPoints + ' points';
    $('summaryStart').textContent = optionText(start);
    $('summaryEnd').textContent = optionText(end);

    if (isCrossFloor) {
        $('routeFloorCta').style.display = 'flex';
        if (floor === start.floor) {
            $('routeStairNote').textContent = `🪜 Use ${labelOf(startStair)} → ${labelOf(endStair)}`;
            $('continueFloorBtn').textContent = `Continue to Floor ${end.floor} →`;
            $('continueFloorBtn').onclick = () => continueToFloor(end.floor);
        } else {
            $('routeStairNote').textContent = `🪜 Arrived via ${labelOf(endStair)} (from ${labelOf(startStair)})`;
            $('continueFloorBtn').textContent = `← Back to Floor ${start.floor}`;
            $('continueFloorBtn').onclick = () => continueToFloor(start.floor);
        }
    } else if (!leg) {
        $('routeFloorCta').style.display = 'flex';
        $('routeStairNote').textContent = `Route is on Floor ${start.floor}`;
        $('continueFloorBtn').textContent = `Go to Floor ${start.floor} →`;
        $('continueFloorBtn').onclick = () => continueToFloor(start.floor);
    } else {
        $('routeFloorCta').style.display = 'none';
    }

    if (!leg) return;

    routeLayer = L.polyline(leg.coords, {
        color: isLight() ? '#10b981' : '#2ed573',
        weight: 6,
        opacity: 0.95,
        lineCap: 'round',
        lineJoin: 'round',
        className: 'animated-route'
    }).addTo(map);

    if (!isCrossFloor) {
        startMarker = L.circleMarker(start.latlng, { radius: 9, fillColor: '#2ed573', color: '#fff', weight: 2.5, fillOpacity: 1 }).addTo(map);
        endMarker = L.circleMarker(end.latlng, { radius: 9, fillColor: '#6f61e8', color: '#fff', weight: 2.5, fillOpacity: 1 }).addTo(map);
    } else if (floor === start.floor) {
        startMarker = L.circleMarker(start.latlng, { radius: 9, fillColor: '#2ed573', color: '#fff', weight: 2.5, fillOpacity: 1 }).addTo(map);
        stairMarker = L.circleMarker(startStair.latlng, { radius: 11, fillColor: '#f59e0b', color: '#fff', weight: 2.5, fillOpacity: 1 })
            .addTo(map)
            .bindPopup(
                `<div class="custom-popup">
                    <div class="popup-category">Floor ${start.floor} → Floor ${end.floor}</div>
                    <div class="popup-name">Use ${esc(labelOf(startStair))} → ${esc(labelOf(endStair))}</div>
                    <div class="popup-actions">
                        <button class="popup-btn stair-go" onclick="continueToFloor(${end.floor})">🪜 Continue to Floor ${end.floor} →</button>
                    </div>
                </div>`,
                { autoPanPaddingTopLeft: [24, 60], autoPanPaddingBottomRight: [24, 24] }
            );
        if (openStairPopup) setTimeout(() => stairMarker && stairMarker.openPopup(), 450);
    } else {
        stairMarker = L.circleMarker(endStair.latlng, { radius: 10, fillColor: '#f59e0b', color: '#fff', weight: 2.5, fillOpacity: 1 })
            .addTo(map)
            .bindPopup(
                `<div class="custom-popup">
                    <div class="popup-category">Arrived on Floor ${end.floor}</div>
                    <div class="popup-name">${esc(labelOf(endStair))}</div>
                    <div class="popup-actions">
                        <button class="popup-btn stair-go" onclick="continueToFloor(${start.floor})">← Back to Floor ${start.floor}</button>
                    </div>
                </div>`,
                { autoPanPaddingTopLeft: [24, 60], autoPanPaddingBottomRight: [24, 24] }
            );
        endMarker = L.circleMarker(end.latlng, { radius: 9, fillColor: '#6f61e8', color: '#fff', weight: 2.5, fillOpacity: 1 }).addTo(map);
    }

    if (fitToRoute) map.fitBounds(routeLayer.getBounds(), { padding: [60, 60] });
}

async function calculatePath() {
    if (!allPoints.length) await loadAllPoints();
    const s = allPointsById[$('startSelect').value] || pointsById[$('startSelect').value];
    const e = allPointsById[$('endSelect').value] || pointsById[$('endSelect').value];
    if (!s || !e) return showToast('Please select both origin and destination.', 'warning');
    if (s.db_id === e.db_id) return showToast('Origin and destination must differ.', 'warning');

    $('findPathBtn').disabled = true;
    try {
        if (s.floor === e.floor) {
            const floorData = await ensureFloorData(s.floor);
            const leg = computeLeg(s, e, floorData.graph);
            if (!leg) return showToast('No connected corridor path found.', 'error');

            activeRoute = {
                isCrossFloor: false,
                start: s,
                end: e,
                totalDist: leg.dist,
                totalPoints: leg.coords.length,
                legs: { [s.floor]: leg }
            };

            if (currentFloor !== s.floor) {
                await switchFloor(s.floor, { fit: false, keepRoute: true });
            } else {
                renderActiveRouteLeg(s.floor, { fitToRoute: true });
            }
            logSearchEvent('route', { destinationId: e.db_id });
            showToast('Shortest path found (' + Math.round(leg.dist) + ' units)', 'success');
            return;
        }

        // Cross-floor routing: evaluate every valid staircase pair and pick shortest total combined distance
        const [sData, eData] = await Promise.all([ensureFloorData(s.floor), ensureFloorData(e.floor)]);
        const startStairs = getFloorStairs(s.floor);
        if (!startStairs.length) return showToast(`No staircases found on Floor ${s.floor}.`, 'error');

        let best = null;
        for (const stair of startStairs) {
            const leg1 = computeLeg(s, stair, sData.graph);
            if (!leg1) continue;
            const paired = pairStair(stair, e.floor);
            if (!paired) continue;
            const leg2 = computeLeg(paired, e, eData.graph);
            if (!leg2) continue;
            const totalDist = leg1.dist + leg2.dist;
            if (!best || totalDist < best.totalDist) {
                best = { startStair: stair, endStair: paired, leg1, leg2, totalDist };
            }
        }

        if (!best) {
            return showToast('Could not connect start and destination through any staircase.', 'error');
        }

        activeRoute = {
            isCrossFloor: true,
            start: s,
            end: e,
            startStair: best.startStair,
            endStair: best.endStair,
            totalDist: best.totalDist,
            totalPoints: best.leg1.coords.length + best.leg2.coords.length,
            legs: {
                [s.floor]: best.leg1,
                [e.floor]: best.leg2
            }
        };

        if (currentFloor !== s.floor) {
            await switchFloor(s.floor, { fit: false, keepRoute: true });
        }
        renderActiveRouteLeg(s.floor, { fitToRoute: true, openStairPopup: true });
        logSearchEvent('route', { destinationId: e.db_id });
        showToast(`Cross-floor route via ${labelOf(best.startStair)} → ${labelOf(best.endStair)} (${Math.round(best.totalDist)} units)`, 'success');
    } catch (err) {
        console.error(err);
        showToast('Routing error: ' + (err.message || err), 'error');
    } finally {
        $('findPathBtn').disabled = false;
    }
}

// ─── Floor switching ───
function switchFloor(f, { fit = true, keepRoute = true } = {}) {
    currentFloor = f;
    document.querySelectorAll('.floor-btn').forEach(b => b.classList.toggle('active', Number(b.dataset.floor) === f));
    if (!keepRoute) removeRoute();
    return loadFloor(f, { fit });
}
document.querySelectorAll('.floor-btn').forEach(btn => btn.addEventListener('click', () => {
    const f = Number(btn.dataset.floor);
    if (f !== currentFloor) switchFloor(f, { fit: !activeRoute, keepRoute: true });
}));

// ─── Unified Auth & Role Detection (Admin vs. Lecturer) ───
let justSignedIn = false;

async function setAuthSession(session, event = '') {
    let user = session?.user || null;
    if (!user && event !== 'SIGNED_OUT') {
        const { data } = await sb.auth.getUser();
        user = data?.user || null;
    }

    currentUser = user;
    userRole = null;
    lecturerProfile = null;
    isAdmin = false;
    let roleError = null;

    if (currentUser) {
        try {
            const { data: lp, error } = await sb.from('lecturer_profiles')
                .select('*')
                .eq('id', currentUser.id)
                .maybeSingle();

            if (error) {
                roleError = error;
                console.error('Role detection query failed:', error);
                alert('Unable to verify account role: ' + error.message);
                showToast('Role verification error: ' + error.message, 'error');
            } else if (lp) {
                userRole = 'lecturer';
                lecturerProfile = lp;
            } else {
                userRole = 'admin';
                isAdmin = true;
            }
        } catch (err) {
            roleError = err;
            console.error('Role detection exception:', err);
            alert('Unable to verify account role: ' + (err.message || err));
            showToast('Role verification error', 'error');
        }
    }

    document.body.classList.toggle('is-admin', userRole === 'admin');
    document.body.classList.toggle('is-lecturer', userRole === 'lecturer');
    document.body.classList.toggle('is-auth-error', !!roleError && !!currentUser);

    if (userRole === 'admin') {
        $('staffEmail').textContent = currentUser.email || 'Admin';
        $('roleBadge').textContent = 'Admin';
        $('authBtnText').textContent = 'Logout';
        $('hintText').textContent = 'Edit Mode active: click any point and choose "Edit Point".';
        refreshPendingCount();
    } else if (userRole === 'lecturer') {
        const displayName = lecturerDisplayName();
        $('staffEmail').textContent = displayName;
        $('staffEmail').title = displayName;
        $('roleBadge').textContent = 'Lecturer';
        $('authBtnText').textContent = 'Logout';
        $('hintText').textContent = 'Click "My Room Status" below to update your live availability.';
        await syncLecturerModal();
        closeDrawer();
        closeModal('dashboardModal');
        if (justSignedIn || event === 'SIGNED_IN') {
            justSignedIn = false;
            openModal('lecturerModal');
        }
    } else if (roleError && currentUser) {
        justSignedIn = false;
        $('staffEmail').textContent = currentUser.email || 'Signed in';
        $('roleBadge').textContent = 'Limited';
        $('authBtnText').textContent = 'Logout';
        $('hintText').textContent = 'Role lookup failed — admin and lecturer tools are disabled.';
        closeDrawer();
        closeModal('dashboardModal');
        closeModal('lecturerModal');
    } else {
        justSignedIn = false;
        $('staffEmail').textContent = '';
        $('authBtnText').textContent = 'Staff / Admin Login';
        $('hintText').textContent = 'Click any point on the map to inspect it or set it as origin/destination.';
        closeDrawer();
        closeModal('dashboardModal');
        closeModal('lecturerModal');
    }

    if (floorCache[currentFloor]) renderPoints(floorCache[currentFloor].points);
    map.closePopup();
}

const openModal = id => $(id).classList.add('open');
const closeModal = id => $(id).classList.remove('open');

$('authBtn').addEventListener('click', async () => {
    if (currentUser) {
        await sb.auth.signOut();
        showToast('Logged out', 'info');
    } else {
        openModal('loginModal');
        setTimeout(() => $('loginEmail').focus(), 50);
    }
});
$('loginCancel').addEventListener('click', () => closeModal('loginModal'));
$('loginForm').addEventListener('submit', async e => {
    e.preventDefault();
    $('loginSubmit').disabled = true;
    justSignedIn = true;
    const { error } = await sb.auth.signInWithPassword({ email: $('loginEmail').value.trim(), password: $('loginPassword').value });
    $('loginSubmit').disabled = false;
    if (error) { justSignedIn = false; return showToast('Login failed: ' + error.message, 'error'); }
    $('loginPassword').value = '';
    closeModal('loginModal');
    showToast('Signed in successfully!', 'success');
});
sb.auth.onAuthStateChange((event, session) => setAuthSession(session, event));

// ─── Lecturer Status Panel ───
let selectedLecStatus = 'unavailable';

function setSelectedLecStatus(st) {
    selectedLecStatus = normStatus(st);
    document.querySelectorAll('#lecStatusPicker .status-choice').forEach(btn => {
        btn.classList.toggle('active', normStatus(btn.dataset.status) === selectedLecStatus);
    });
    const dot = $('lecturerFooterDot');
    if (dot) dot.className = 'lec-dot ' + statusClass(selectedLecStatus);
}

function lecturerDisplayName() {
    const pt = lecturerProfile ? (allPointsById[lecturerProfile.room_id] || pointsById[lecturerProfile.room_id]) : null;
    return (lecturerProfile?.lecturer_name || '').trim() || (pt?.name || '').trim() || 'Lecturer';
}

async function syncLecturerModal() {
    if (!lecturerProfile) return;
    let pt = allPointsById[lecturerProfile.room_id] || pointsById[lecturerProfile.room_id];
    if (!pt && lecturerProfile.room_id != null) {
        const { data } = await sb.from('map_points').select('db_id,name,room_code,floor').eq('db_id', lecturerProfile.room_id).maybeSingle();
        if (data) pt = data;
    }
    if (userRole === 'lecturer') {
        const displayName = lecturerDisplayName();
        $('staffEmail').textContent = displayName;
        $('staffEmail').title = displayName;
    }
    $('lecRoomLabel').textContent = pt
        ? `Assigned Room: ${pt.room_code ? pt.room_code + ' — ' : ''}${pt.name || labelOf(pt)} (Floor ${pt.floor})`
        : (lecturerProfile.room_id != null ? `Assigned Room ID: ${lecturerProfile.room_id}` : 'No room assigned yet');
    setSelectedLecStatus(lecturerProfile.status);
    $('lecNote').value = lecturerProfile.status_note ?? '';
    $('lecHours').value = lecturerProfile.consultation_hours ?? '';
    $('lecContact').value = lecturerProfile.contact_info ?? '';
}

document.querySelectorAll('#lecStatusPicker .status-choice').forEach(btn => {
    btn.addEventListener('click', () => setSelectedLecStatus(btn.dataset.status));
});
$('lecturerStatusBtn').addEventListener('click', async () => {
    await syncLecturerModal();
    openModal('lecturerModal');
});
$('lecCancel').addEventListener('click', () => closeModal('lecturerModal'));
$('lecReportBtn').addEventListener('click', () => {
    const rid = lecturerProfile?.room_id ?? null;
    const email = currentUser?.email || '';
    closeModal('lecturerModal');
    openReport(rid, email);
});
$('lecturerForm').addEventListener('submit', async e => {
    e.preventDefault();
    if (!lecturerProfile || !currentUser) return;
    const val = id => $(id).value.trim() || null;
    const normalizedStatus = normStatus(selectedLecStatus);
    const updates = {
        status: normalizedStatus,
        status_note: val('lecNote'),
        consultation_hours: val('lecHours'),
        contact_info: val('lecContact'),
        updated_at: new Date().toISOString()
    };
    $('lecSave').disabled = true;
    const { data, error } = await sb.from('lecturer_profiles')
        .update(updates)
        .eq('id', currentUser.id)
        .select()
        .maybeSingle();
    $('lecSave').disabled = false;
    if (error) return showToast('Could not save status: ' + error.message, 'error');
    if (data) lecturerProfile = data; else Object.assign(lecturerProfile, updates);
    if (lecturerProfile.room_id != null) lecturersByRoomId[lecturerProfile.room_id] = lecturerProfile;
    if (floorCache[currentFloor]) renderPoints(floorCache[currentFloor].points);
    closeModal('lecturerModal');
    showToast('Status updated to ' + statusLabel(normalizedStatus), 'success');
});

// ─── Edit Point (points are fixed and cannot be deleted) ───
window.openEdit = id => {
    if (!isAdmin) return;
    const p = pointsById[id]; if (!p) return;
    editingId = id;
    $('editSub').textContent = 'db_id ' + id + ' · Floor ' + p.floor;
    $('editName').value = p.name ?? '';
    $('editRoomCode').value = p.room_code ?? '';
    $('editLectPos').value = p.lect_pos ?? '';
    $('editLectFac').value = p.lect_fac ?? '';
    map.closePopup();
    openModal('editModal');
};
$('editClear').addEventListener('click', () => {
    ['editName', 'editRoomCode', 'editLectPos', 'editLectFac'].forEach(id => { $(id).value = ''; });
    $('editName').focus();
});
$('editCancel').addEventListener('click', () => closeModal('editModal'));
$('editForm').addEventListener('submit', async e => {
    e.preventDefault();
    const val = id => $(id).value.trim() || null;
    $('editSave').disabled = true;
    const { data, error } = await sb.from('map_points')
        .update({ name: val('editName'), room_code: val('editRoomCode'), lect_pos: val('editLectPos'), lect_fac: val('editLectFac') })
        .eq('db_id', editingId).select();
    $('editSave').disabled = false;
    if (error) return showToast('Save failed: ' + error.message, 'error');
    if (!data || !data.length) return showToast('No rows updated — check RLS policies for map_points.', 'warning');
    closeModal('editModal');
    showToast('Point updated', 'success');
    delete floorCache[currentFloor];
    loadFloor(currentFloor, { fit: false, force: true });
    loadAllPoints();
});
const ALL_MODALS = ['loginModal', 'editModal', 'reportModal', 'lecturerModal', 'dashboardModal'];
ALL_MODALS.forEach(id => $(id).addEventListener('click', e => { if (e.target.id === id) closeModal(id); }));
document.addEventListener('keydown', e => {
    if (e.key === 'Escape') {
        ALL_MODALS.forEach(closeModal);
        closeDrawer();
    }
});

// ─── Misc UI ───
$('findPathBtn').addEventListener('click', calculatePath);
$('clearPathBtn').addEventListener('click', () => { removeRoute(); $('startSelect').value = ''; $('endSelect').value = ''; fitAll(); showToast('Route cleared', 'info'); });
$('swapLocationsBtn').addEventListener('click', () => {
    const a = $('startSelect').value; $('startSelect').value = $('endSelect').value; $('endSelect').value = a;
    if ($('startSelect').value && $('endSelect').value) calculatePath();
});
$('fitBoundsBtn').addEventListener('click', fitAll);
window.addEventListener('resize', () => map.invalidateSize());

// Compact collapsible legend on narrow screens (< 640px)
function syncLegendMobile() {
    const card = $('legendCard'), btn = $('legendToggleBtn');
    const narrow = window.innerWidth <= 640;
    card.classList.toggle('legend-collapsed', narrow);
    btn.setAttribute('aria-expanded', String(!narrow));
}
$('legendToggleBtn').addEventListener('click', () => {
    if (window.innerWidth > 640) return;
    const collapsed = $('legendCard').classList.toggle('legend-collapsed');
    $('legendToggleBtn').setAttribute('aria-expanded', String(!collapsed));
});
syncLegendMobile();

// ─── Student Issue Reports (public) ───
async function loadAllPoints() {
    const { data, error } = await sb.from('points_geojson').select('db_id,name,room_code,lect_pos,lect_fac,qgis_id,floor,geometry');
    if (error) { console.error(error); return; }
    allPoints = [];
    allPointsById = {};
    data.forEach(r => {
        const g = parseGeom(r.geometry);
        if (g && g.type === 'Point') r.latlng = toLatLng(g.coordinates);
        allPoints.push(r);
        allPointsById[r.db_id] = r;
    });
    populateSelects();

    const sel = $('reportPoint');
    sel.innerHTML = '<option value="">— General / not room-specific —</option>';
    [1, 2].forEach(f => {
        const g = document.createElement('optgroup');
        g.label = 'Floor ' + f;
        allPoints.filter(p => p.floor === f)
            .sort((a, b) => labelOf(a).localeCompare(labelOf(b), undefined, { numeric: true }))
            .forEach(p => g.appendChild(new Option(labelOf(p) + (p.room_code && p.name ? ` (${p.room_code})` : ''), p.db_id)));
        if (g.children.length) sel.appendChild(g);
    });
    populateRoomAssignmentSelect($('newLecRoom'), $('newLecRoom')?.value || '');
    if (lecturerProfile) syncLecturerModal();
}

function getAssignableRooms() {
    const list = allPoints.length ? allPoints : Object.values(pointsById);
    return list
        .filter(p => categoryOf(p) === 'room')
        .sort((a, b) => (a.floor - b.floor) || roomLabel(a).localeCompare(roomLabel(b), undefined, { numeric: true }));
}

function roomLabel(p) {
    if (!p) return 'Unassigned';
    const base = p.room_code || labelOf(p);
    return `[Floor ${p.floor}] ${base}`;
}

function parseRoomId(raw) {
    const v = String(raw ?? '').trim();
    if (!v) return null;
    const pt = allPointsById[v] || allPoints.find(p => String(p.db_id) === v);
    if (pt && pt.db_id != null) {
        if (typeof pt.db_id === 'number') return Number.isFinite(pt.db_id) ? pt.db_id : null;
        return String(pt.db_id);
    }
    const n = Number(v);
    if (!Number.isNaN(n) && Number.isFinite(n)) return n;
    return v;
}

function populateRoomAssignmentSelect(sel, selectedId = '') {
    if (!sel) return;
    const prev = selectedId !== '' && selectedId != null ? String(selectedId) : '';
    sel.innerHTML = '<option value="" disabled>Select room…</option>';
    const rooms = getAssignableRooms();
    [1, 2].forEach(f => {
        const grp = document.createElement('optgroup');
        grp.label = 'Floor ' + f;
        rooms.filter(p => p.floor === f).forEach(p => {
            const text = p.room_code && p.name && p.name !== p.room_code
                ? `[Floor ${p.floor}] ${p.room_code} - ${p.name}`
                : roomLabel(p);
            grp.appendChild(new Option(text, p.db_id));
        });
        if (grp.children.length) sel.appendChild(grp);
    });
    sel.value = prev && rooms.some(r => String(r.db_id) === prev) ? prev : '';
}

// ─── Sidebar Toggle ───
const isMobile = () => window.innerWidth <= 768;
function toggleSidebar(forceOpen) {
    if (isMobile()) {
        const open = typeof forceOpen === 'boolean' ? forceOpen : !document.body.classList.contains('sidebar-open-mobile');
        document.body.classList.toggle('sidebar-open-mobile', open);
    } else {
        const collapse = typeof forceOpen === 'boolean' ? !forceOpen : !document.body.classList.contains('sidebar-collapsed');
        document.body.classList.toggle('sidebar-collapsed', collapse);
        setTimeout(() => map.invalidateSize(), 320);
    }
}
$('sidebarToggle').addEventListener('click', () => toggleSidebar());
$('sidebarCollapseBtn').addEventListener('click', () => toggleSidebar(false));
$('sidebarBackdrop').addEventListener('click', () => toggleSidebar(false));

// ─── Telemetry Logging (search_logs) ───
async function logSearchEvent(logType, { queryText = null, destinationId = null } = {}) {
    try {
        await sb.from('search_logs').insert([{
            log_type: logType,
            query_text: queryText,
            destination_id: destinationId
        }]);
    } catch (_) {
        // Silent fail so telemetry never interrupts user actions
    }
}

// ─── Room & Lecturer Search ───
function renderSearch(q) {
    const term = q.trim().toLowerCase();
    const res = $('searchResults');
    $('searchClear').classList.toggle('visible', term.length > 0);
    if (!term) { res.classList.remove('open'); res.innerHTML = ''; return; }

    const matches = allPoints.filter(p =>
        (p.name && p.name.toLowerCase().includes(term)) ||
        (p.room_code && p.room_code.toLowerCase().includes(term)) ||
        (p.lect_pos && p.lect_pos.toLowerCase().includes(term)) ||
        (p.lect_fac && p.lect_fac.toLowerCase().includes(term))
    ).slice(0, 12);

    if (!matches.length) {
        res.innerHTML = '<div class="search-empty">No matching rooms or lecturers found.</div>';
    } else {
        res.innerHTML = matches.map(p => {
            const sub = [p.room_code, p.lect_pos, p.lect_fac].filter(Boolean).join(' · ') || 'Map point';
            return `<button type="button" class="search-item" data-id="${p.db_id}">
                <div class="search-item-main">
                    <span class="search-item-title">${esc(labelOf(p))}</span>
                    <span class="search-item-sub">${esc(sub)}</span>
                </div>
                <span class="search-floor-pill">F${p.floor}</span>
            </button>`;
        }).join('');
    }
    res.classList.add('open');
}

async function selectSearchResult(dbId) {
    const pMeta = allPoints.find(x => x.db_id === dbId);
    if (!pMeta) return;
    const queryText = $('searchInput').value.trim() || null;
    logSearchEvent('search_hit', { queryText, destinationId: dbId });

    $('searchResults').classList.remove('open');
    if (isMobile()) toggleSidebar(false);
    if (pMeta.floor !== currentFloor) {
        await switchFloor(pMeta.floor, { fit: false });
    }
    const p = pointsById[dbId];
    if (!p) return showToast('Point not found on this floor.', 'warning');
    const targetZoom = Math.max(map.getZoom(), map.getMaxZoom() - 1.5);
    map.flyTo(p.latlng, targetZoom, { duration: 0.55 });
    setTimeout(() => { if (p.marker) p.marker.openPopup(); }, 580);
}

$('searchInput').addEventListener('input', e => renderSearch(e.target.value));
$('searchInput').addEventListener('focus', e => { if (e.target.value.trim()) renderSearch(e.target.value); });
$('searchInput').addEventListener('keydown', e => {
    if (e.key === 'Enter') {
        e.preventDefault();
        const first = $('searchResults').querySelector('.search-item');
        if (first) selectSearchResult(Number(first.dataset.id));
    }
});
$('searchClear').addEventListener('click', () => { $('searchInput').value = ''; renderSearch(''); $('searchInput').focus(); });
$('searchResults').addEventListener('click', e => {
    const btn = e.target.closest('.search-item');
    if (btn) selectSearchResult(Number(btn.dataset.id));
});
document.addEventListener('click', e => { if (!$('searchBox').contains(e.target)) $('searchResults').classList.remove('open'); });

window.openReport = async (pointId = null, prefillEmail = null) => {
    map.closePopup();
    $('reportForm').reset();
    $('reportEmail').value = prefillEmail || localStorage.getItem('reporterEmail') || '';
    $('reportCount').textContent = '0 / 1000';
    openModal('reportModal');
    await loadAllPoints();
    if (pointId != null) $('reportPoint').value = pointId;
    setTimeout(() => $(pointId != null ? 'reportType' : 'reportPoint').focus(), 50);
};
$('reportBtn').addEventListener('click', () => openReport());
$('reportCancel').addEventListener('click', () => closeModal('reportModal'));
$('reportDesc').addEventListener('input', e => $('reportCount').textContent = e.target.value.length + ' / 1000');

$('reportForm').addEventListener('submit', async e => {
    e.preventDefault();
    const pid = $('reportPoint').value ? Number($('reportPoint').value) : null;
    const p = pid != null ? allPoints.find(x => x.db_id === pid) : null;
    const description = $('reportDesc').value.trim();
    const email = $('reportEmail').value.trim().toLowerCase();
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]{2,}$/.test(email) || !$('reportEmail').checkValidity()) {
        $('reportEmail').focus();
        return showToast('Please enter a valid email address.', 'warning');
    }
    if (!$('reportType').value) return showToast('Please choose an issue type.', 'warning');
    if (!description) return showToast('Please describe the issue.', 'warning');

    $('reportSubmit').disabled = true;
    const { error } = await sb.from('reports').insert([{
        point_db_id: pid,
        reporter_email: email,
        room_code: p ? (p.room_code || p.name || labelOf(p)) : null,
        floor: p ? p.floor : null,
        issue_type: $('reportType').value,
        description
    }]);
    $('reportSubmit').disabled = false;
    if (error) return showToast('Could not submit report: ' + error.message, 'error');
    closeModal('reportModal');
    localStorage.setItem('reporterEmail', email);
    showToast('Thanks! Your report has been sent to the admins. ✅', 'success');
    if (isAdmin) { refreshPendingCount(); if ($('reportsDrawer').classList.contains('open')) loadReports(); }
});

// ─── Admin Reports Inbox ───
let reportsCache = [], reportFilter = 'Pending';

async function refreshPendingCount() {
    const { count, error } = await sb.from('reports').select('report_id', { count: 'exact', head: true }).eq('status', 'Pending');
    if (error) return console.error(error);
    const b = $('pendingBadge');
    b.textContent = count ?? 0;
    b.classList.toggle('zero', !count);
}

async function loadReports() {
    $('reportsList').innerHTML = '<div class="empty-state"><div class="spinner" style="margin:0 auto"></div></div>';
    const { data, error } = await sb.from('reports').select('*').order('created_at', { ascending: false });
    if (error) { $('reportsList').innerHTML = `<div class="empty-state">Failed to load: ${esc(error.message)}</div>`; return; }
    reportsCache = data;
    renderReports();
    refreshPendingCount();
}

function renderReports() {
    const list = reportsCache.filter(r => reportFilter === 'All' || (r.status || 'Pending') === reportFilter);
    if (!list.length) { $('reportsList').innerHTML = `<div class="empty-state">No ${reportFilter === 'All' ? '' : reportFilter.toLowerCase() + ' '}reports 🎉</div>`; return; }
    $('reportsList').innerHTML = list.map(r => {
        const status = r.status || 'Pending';
        const date = r.created_at ? new Date(r.created_at).toLocaleString() : '—';
        return `<article class="report-card ${status === 'Resolved' ? 'resolved' : ''}">
            <div class="report-top"><span class="issue-chip">${esc(r.issue_type)}</span><span class="status-pill ${esc(status)}">${esc(status)}</span></div>
            <div class="report-meta">
                <span>🕒 <strong>${esc(date)}</strong></span>
                <span>🏢 Floor <strong>${r.floor ?? '—'}</strong></span>
                <span>🚪 <strong>${esc(r.room_code || 'General')}</strong></span>
                <span>✉️ ${r.reporter_email ? `<a class="mail-link" href="mailto:${encodeURIComponent(r.reporter_email)}?subject=${encodeURIComponent('Re: Your map report #' + r.report_id + ' (' + r.issue_type + ')')}">${esc(r.reporter_email)}</a>` : '<strong>—</strong>'}</span>
            </div>
            <div class="report-desc">${esc(r.description)}</div>
            <div class="report-actions">
                <button class="ra-jump" onclick="jumpToReport(${r.report_id})" ${r.point_db_id == null ? 'disabled title="No room linked"' : ''}>📍 Edit Room</button>
                ${status !== 'Resolved' ? `<button class="ra-resolve" onclick="resolveReport(${r.report_id})">✓ Mark Resolved</button>` : ''}
                <button class="ra-del" onclick="deleteReport(${r.report_id})">🗑 Delete</button>
            </div></article>`;
    }).join('');
}

function openDrawer() { $('reportsDrawer').classList.add('open'); loadReports(); }
function closeDrawer() { $('reportsDrawer').classList.remove('open'); }
$('reportsBtn').addEventListener('click', openDrawer);
$('reportsClose').addEventListener('click', closeDrawer);
$('reportsRefresh').addEventListener('click', loadReports);
document.querySelectorAll('.tab-btn').forEach(t => t.addEventListener('click', () => {
    reportFilter = t.dataset.filter;
    document.querySelectorAll('.tab-btn').forEach(x => x.classList.toggle('active', x === t));
    renderReports();
}));

window.jumpToReport = async id => {
    const r = reportsCache.find(x => x.report_id === id);
    if (!r || r.point_db_id == null) return;
    let floor = r.floor;
    if (floor == null) { const p = allPoints.find(x => x.db_id === r.point_db_id); floor = p ? p.floor : currentFloor; }
    closeDrawer();
    if (floor !== currentFloor) await switchFloor(floor, { fit: false });
    const p = pointsById[r.point_db_id];
    if (!p) return showToast('That room no longer exists (it may have been deleted).', 'warning');
    map.flyTo(p.latlng, map.getMaxZoom() - 0.5, { duration: 0.6 });
    const pulse = L.circleMarker(p.latlng, { radius: 18, color: '#f59e0b', weight: 3, fillOpacity: 0.15 }).addTo(map);
    setTimeout(() => map.removeLayer(pulse), 2500);
    setTimeout(() => openEdit(p.db_id), 650);
};

window.resolveReport = async id => {
    const { error } = await sb.from('reports').update({ status: 'Resolved' }).eq('report_id', id);
    if (error) return showToast('Update failed: ' + error.message, 'error');
    showToast('Report marked as resolved', 'success');
    loadReports();
};

window.deleteReport = async id => {
    if (!confirm('Delete this report permanently?')) return;
    const { error } = await sb.from('reports').delete().eq('report_id', id);
    if (error) return showToast('Delete failed: ' + error.message, 'error');
    showToast('Report deleted', 'success');
    loadReports();
};

// ─── Admin Analytics Dashboard ───
let occupancyChartInst = null;
let topRoomsChartInst = null;

async function loadDashboard() {
    $('dashRefresh').disabled = true;
    try {
        if (!allPoints.length) await loadAllPoints();
        populateRoomAssignmentSelect($('newLecRoom'), $('newLecRoom')?.value || '');

        const [lecRes, logRes, repRes] = await Promise.all([
            sb.from('lecturer_profiles').select('id,room_id,lecturer_name,status,updated_at'),
            sb.from('search_logs').select('log_type,destination_id'),
            sb.from('reports').select('status')
        ]);

        const textColor = isLight() ? '#334155' : '#cbd5e1';
        const gridColor = isLight() ? 'rgba(15,23,42,0.08)' : 'rgba(176,209,247,0.12)';

        // 1. Live Lecturer Occupancy Breakdown
        const lecturers = lecRes.data || [];
        const counts = { available: 0, busy: 0, unavailable: 0 };
        lecturers.forEach(r => { counts[normStatus(r.status)]++; });
        $('occupancyPills').innerHTML = [
            ['Available', 'status-available', counts.available],
            ['Busy', 'status-busy', counts.busy],
            ['Unavailable', 'status-unavailable', counts.unavailable]
        ].map(([lbl, cls, n]) => `<span class="dash-pill"><span class="lec-dot ${cls}"></span>${lbl}: <strong>${n}</strong></span>`).join('');

        if (window.Chart) {
            if (occupancyChartInst) occupancyChartInst.destroy();
            occupancyChartInst = new Chart($('occupancyChart'), {
                type: 'doughnut',
                data: {
                    labels: ['Available', 'Busy', 'Unavailable'],
                    datasets: [{
                        data: [counts.available, counts.busy, counts.unavailable],
                        backgroundColor: ['#2ed573', '#f59e0b', '#ef4444'],
                        borderWidth: 0
                    }]
                },
                options: {
                    responsive: true,
                    maintainAspectRatio: false,
                    cutout: '64%',
                    plugins: { legend: { display: false } }
                }
            });
        }

        // 2. Facility Reports Summary
        const reps = repRes.data || [];
        const pending = reps.filter(r => (r.status || 'Pending') === 'Pending').length;
        const resolved = reps.filter(r => r.status === 'Resolved').length;
        const pct = reps.length ? Math.round((resolved / reps.length) * 100) : 0;
        $('reportsKpis').innerHTML = `
            <div class="dash-kpi pending"><div class="lbl">Pending</div><div class="val">${pending}</div></div>
            <div class="dash-kpi resolved"><div class="lbl">Resolved</div><div class="val">${resolved}</div></div>`;
        $('reportsResolvedBar').style.width = pct + '%';
        $('reportsSummaryNote').textContent = reps.length
            ? `${pct}% resolved (${resolved} of ${reps.length} total reports)`
            : 'No facility reports submitted yet.';

        // 3. Top 5 Most Searched / Navigated Rooms
        const logs = logRes.data || [];
        const roomHits = {};
        logs.forEach(l => {
            if ((l.log_type === 'search_hit' || l.log_type === 'route') && l.destination_id != null) {
                roomHits[l.destination_id] = (roomHits[l.destination_id] || 0) + 1;
            }
        });

        const top5 = Object.entries(roomHits)
            .sort((a, b) => b[1] - a[1])
            .slice(0, 5)
            .map(([id, n]) => {
                const pt = allPointsById[Number(id)];
                return { label: pt ? optionText(pt) : `Room #${id}`, count: n };
            });

        if (!top5.length) {
            $('topRoomsChart').style.display = 'none';
            $('topRoomsEmpty').style.display = 'block';
        } else {
            $('topRoomsChart').style.display = 'block';
            $('topRoomsEmpty').style.display = 'none';
            if (window.Chart) {
                if (topRoomsChartInst) topRoomsChartInst.destroy();
                topRoomsChartInst = new Chart($('topRoomsChart'), {
                    type: 'bar',
                    data: {
                        labels: top5.map(x => x.label.length > 40 ? x.label.slice(0, 38) + '…' : x.label),
                        datasets: [{
                            label: 'Searches & Routes',
                            data: top5.map(x => x.count),
                            backgroundColor: '#5ea0f7',
                            borderRadius: 6
                        }]
                    },
                    options: {
                        indexAxis: 'y',
                        responsive: true,
                        maintainAspectRatio: false,
                        plugins: { legend: { display: false } },
                        scales: {
                            x: { beginAtZero: true, ticks: { precision: 0, color: textColor }, grid: { color: gridColor } },
                            y: { ticks: { color: textColor, font: { size: 11 } }, grid: { display: false } }
                        }
                    }
                });
            }
        }

        // 4. Manage Lecturers List
        renderLecturersManageList(lecturers);
    } catch (err) {
        console.error(err);
        showToast('Failed to load analytics: ' + (err.message || err), 'error');
    } finally {
        $('dashRefresh').disabled = false;
    }
}

function renderLecturersManageList(rows) {
    const listEl = $('lecturersManageList');
    const badge = $('lecManageCount');
    if (badge) {
        badge.textContent = rows.length;
        badge.classList.toggle('zero', rows.length === 0);
    }
    if (!rows.length) {
        listEl.innerHTML = '<p class="dash-empty">No lecturer profiles assigned yet.</p>';
        return;
    }

    const sorted = [...rows].sort((a, b) => {
        const ra = allPointsById[a.room_id], rb = allPointsById[b.room_id];
        return (a.lecturer_name || roomLabel(ra)).localeCompare(b.lecturer_name || roomLabel(rb), undefined, { numeric: true });
    });

    listEl.innerHTML = '';
    sorted.forEach(lp => {
        const pt = allPointsById[lp.room_id] || pointsById[lp.room_id];
        const st = normStatus(lp.status), sc = statusClass(st);
        const displayName = lp.lecturer_name || pt?.name || 'Unnamed Lecturer';
        const assignedText = pt ? roomLabel(pt) : (lp.room_id != null ? `Room #${lp.room_id}` : 'Unassigned');

        const rowEl = document.createElement('div');
        rowEl.className = 'lec-manage-row';
        rowEl.innerHTML = `
            <div class="lec-manage-info">
                <div class="lec-manage-top">
                    <span class="lec-manage-name">${esc(displayName)}</span>
                    <span class="lec-badge ${sc}"><span class="lec-dot ${sc}"></span>${esc(statusLabel(st))}</span>
                </div>
                <div class="lec-manage-room">Assigned: <strong>${esc(assignedText)}</strong></div>
            </div>
            <div class="lec-manage-controls">
                <select class="custom-select lec-row-select" aria-label="Assigned room for ${esc(displayName)}"></select>
                <button type="button" class="btn-ghost lec-row-btn">Change Room</button>
                <button type="button" class="btn-ghost btn-report lec-row-btn">Remove</button>
            </div>`;

        const sel = rowEl.querySelector('select');
        const [changeBtn, removeBtn] = rowEl.querySelectorAll('button');
        populateRoomAssignmentSelect(sel, lp.room_id != null ? String(lp.room_id) : '');

        changeBtn.addEventListener('click', async () => {
            const newRoomId = parseRoomId(sel.value);
            if (newRoomId == null) return showToast('Please choose a room first.', 'warning');
            if (newRoomId === lp.room_id) return showToast('Lecturer is already assigned to that room.', 'info');
            changeBtn.disabled = true;
            const { data, error } = await sb.from('lecturer_profiles')
                .update({ room_id: newRoomId, updated_at: new Date().toISOString() })
                .eq('id', lp.id)
                .select();
            changeBtn.disabled = false;
            if (error) {
                console.error('lecturer_profiles update error:', error);
                alert('Failed to update assigned room: ' + error.message);
                return showToast('Room update failed: ' + error.message, 'error');
            }
            if (!data || !data.length) {
                alert('No rows updated. Check Admin UPDATE RLS policy on public.lecturer_profiles.');
                return showToast('No rows updated — check admin update RLS policy on lecturer_profiles.', 'warning');
            }
            showToast('Assigned room updated!', 'success');
            await loadLecturerProfiles();
            await loadDashboard();
        });

        removeBtn.addEventListener('click', async () => {
            if (!confirm(`Remove ${displayName} from lecturer room assignments?`)) return;
            removeBtn.disabled = true;
            const { data, error } = await sb.from('lecturer_profiles')
                .delete()
                .eq('id', lp.id)
                .select();
            removeBtn.disabled = false;
            if (error) {
                console.error('lecturer_profiles delete error:', error);
                alert('Failed to remove lecturer assignment: ' + error.message);
                return showToast('Remove failed: ' + error.message, 'error');
            }
            if (!data || !data.length) {
                alert('No rows removed. Check Admin DELETE RLS policy on public.lecturer_profiles.');
                return showToast('No rows removed — check admin delete RLS policy on lecturer_profiles.', 'warning');
            }
            showToast('Lecturer removed from room assignments.', 'success');
            await loadLecturerProfiles();
            await loadDashboard();
        });

        listEl.appendChild(rowEl);
    });
}

$('addLecturerForm').addEventListener('submit', async e => {
    e.preventDefault();
    if (!isAdmin) return;

    const lecturerName = $('newLecName').value.trim();
    const email = $('newLecEmail').value.trim();
    const password = $('newLecPassword').value;
    const selectedRoomId = parseRoomId($('newLecRoom').value);

    if (!lecturerName || !email) return showToast('Please enter lecturer name and email.', 'warning');
    if (password.length < 6) return showToast('Temporary password must be at least 6 characters.', 'warning');
    if (selectedRoomId == null) return showToast('Please select an assigned room.', 'warning');

    $('newLecSubmit').disabled = true;
    try {
        // Ensure main admin session is active before creating user and inserting profile
        const { data: adminSessionData } = await sb.auth.getSession();
        if (!adminSessionData?.session) {
            alert('Admin session is missing or expired. Please log in again as Admin.');
            return;
        }

        // Secondary non-persistent client ONLY for auth.signUp so the Admin stays logged in
        const tempClient = window.supabase.createClient(SUPABASE_URL, SUPABASE_KEY, {
            auth: {
                persistSession: false,
                autoRefreshToken: false,
                detectSessionInUrl: false,
                storageKey: 'sb-temp-signup-' + Date.now()
            }
        });

        const { data: signUpData, error: signUpError } = await tempClient.auth.signUp({ email, password });
        if (signUpError) {
            console.error('Lecturer signUp error:', signUpError);
            alert('Could not create lecturer account: ' + signUpError.message);
            return showToast('Account creation failed: ' + signUpError.message, 'error');
        }

        const newUser = signUpData?.user;
        const newUserId = newUser?.id;
        if (!newUserId) {
            alert('Account was created without returning a user ID. Check Supabase Auth settings.');
            return showToast('Missing user ID from signUp response.', 'error');
        }
        if (Array.isArray(newUser.identities) && newUser.identities.length === 0) {
            alert('An account with this email already exists in Supabase Auth.');
            return showToast('Email already exists.', 'warning');
        }

        // Insert into public.lecturer_profiles using the main logged-in Admin client (sb)
        const { data: insertedProfile, error: insertError } = await sb
            .from('lecturer_profiles')
            .insert({
                id: newUserId,
                room_id: selectedRoomId,
                lecturer_name: lecturerName,
                status: 'available'
            })
            .select()
            .single();

        if (insertError || !insertedProfile) {
            const msg = insertError?.message || 'Insert returned no row (check RLS INSERT policy on lecturer_profiles).';
            console.error('lecturer_profiles insert error:', insertError);
            alert('Auth account created, but saving to lecturer_profiles failed: ' + msg);
            return showToast('Profile insert failed: ' + msg, 'error');
        }

        $('addLecturerForm').reset();
        populateRoomAssignmentSelect($('newLecRoom'), '');
        await loadLecturerProfiles();
        await loadDashboard();
        showToast('Lecturer account created and assigned to room!', 'success');
    } catch (err) {
        console.error(err);
        alert('Unexpected error creating lecturer: ' + (err.message || err));
        showToast('Unexpected error: ' + (err.message || err), 'error');
    } finally {
        $('newLecSubmit').disabled = false;
    }
});

$('dashboardBtn').addEventListener('click', () => {
    if (!isAdmin) return;
    openModal('dashboardModal');
    loadDashboard();
});
$('dashClose').addEventListener('click', () => closeModal('dashboardModal'));
$('dashRefresh').addEventListener('click', loadDashboard);
$('dashOpenReports').addEventListener('click', () => {
    closeModal('dashboardModal');
    openDrawer();
});

loadFloor(1);
loadAllPoints();
loadLecturerProfiles();
