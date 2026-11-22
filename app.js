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
L.control.zoom({ position: 'topright' }).addTo(map);

let currentFloor = 1;
let isAdmin = false;
let pointsById = {};          // db_id -> row
let corridorGraph = {};
let corridorsLayer = null, pointsLayer = null;
let routeLayer = null, startMarker = null, endMarker = null;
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

function link(a, b) {
    const ka = key(a), kb = key(b);
    if (ka === kb) return;
    const d = dist(a, b);
    corridorGraph[ka] ??= { coords: a, edges: {} };
    corridorGraph[kb] ??= { coords: b, edges: {} };
    corridorGraph[ka].edges[kb] = d;
    corridorGraph[kb].edges[ka] = d;
}

// Project point p onto segment a-b; returns {t, proj, d}
function projectOnSeg(p, a, b) {
    const dx = b[0] - a[0], dy = b[1] - a[1], L2 = dx * dx + dy * dy;
    if (!L2) return { t: 0, proj: a, d: dist(p, a) };
    const t = Math.max(0, Math.min(1, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / L2));
    const proj = [a[0] + t * dx, a[1] + t * dy];
    return { t, proj, d: dist(p, proj) };
}

function buildGraph(features) {
    corridorGraph = {};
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
        cuts.forEach(c => { link(prev, c.v); prev = c.v; });
        link(prev, b);
    });
}
function nearestNode(c) {
    let best = null, bd = Infinity;
    for (const k in corridorGraph) { const d = dist(c, corridorGraph[k].coords); if (d < bd) { bd = d; best = k; } }
    return best;
}
function shortestPath(s, e) {
    const D = {}, P = {}, Q = new Set(Object.keys(corridorGraph));
    Q.forEach(k => D[k] = Infinity); D[s] = 0;
    while (Q.size) {
        let u = null, m = Infinity;
        Q.forEach(k => { if (D[k] < m) { m = D[k]; u = k; } });
        if (u === null || u === e) break;
        Q.delete(u);
        for (const v in corridorGraph[u].edges) {
            if (!Q.has(v)) continue;
            const alt = D[u] + corridorGraph[u].edges[v];
            if (alt < D[v]) { D[v] = alt; P[v] = u; }
        }
    }
    if (D[e] === Infinity) return null;
    const path = []; let c = e;
    while (c) { path.unshift(corridorGraph[c].coords); c = P[c]; }
    return path;
}

// ─── Data loading ───
async function loadFloor(floor, { fit = true } = {}) {
    $('loading').classList.remove('hidden');
    $('statusText').textContent = 'Loading Floor ' + floor + '…';
    try {
        const [pRes, cRes] = await Promise.all([
            sb.from('points_geojson').select('*').eq('floor', floor),
            sb.from('corridors_geojson').select('*').eq('floor', floor)
        ]);
        if (pRes.error) throw pRes.error;
        if (cRes.error) throw cRes.error;

        const corridorFeatures = cRes.data.map(r => ({ type: 'Feature', properties: { db_id: r.db_id }, geometry: parseGeom(r.geometry) }));
        buildGraph(corridorFeatures);
        renderCorridors(corridorFeatures);
        renderPoints(pRes.data);
        populateSelects();

        $('statusText').textContent = 'Floor ' + floor + ' · ' + pRes.data.length + ' points';
        if (fit !== undefined) updateFrame(fit);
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

function popupHtml(p) {
    const row = (k, v) => v ? `<dt>${k}</dt><dd>${esc(v)}</dd>` : '';
    return `<div class="custom-popup">
        <div class="popup-category">Floor ${p.floor}${p.room_code ? ' · ' + esc(p.room_code) : ''}</div>
        <div class="popup-name">${esc(labelOf(p))}</div>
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

function renderPoints(rows) {
    if (pointsLayer) map.removeLayer(pointsLayer);
    pointsLayer = L.layerGroup();
    pointsById = {};
    rows.forEach(r => {
        const g = parseGeom(r.geometry);
        if (!g || g.type !== 'Point') return;
        r.latlng = toLatLng(g.coordinates);
        pointsById[r.db_id] = r;
        const cat = categoryOf(r);
        r.category = cat;
        const m = L.marker(r.latlng, { icon: ICONS[cat], riseOnHover: true, keyboard: false, title: labelOf(r) });
        r.marker = m;
        m.bindPopup(() => popupHtml(r), { autoPanPaddingTopLeft: [24, 60], autoPanPaddingBottomRight: [24, 24] });
        pointsLayer.addLayer(m);
    });
    pointsLayer.addTo(map);
}

function populateSelects() {
    const sorted = Object.values(pointsById).sort((a, b) => labelOf(a).localeCompare(labelOf(b), undefined, { numeric: true }));
    ['startSelect', 'endSelect'].forEach((id, i) => {
        const sel = $(id), prev = sel.value;
        sel.innerHTML = `<option value="" disabled selected>${i ? 'Select destination…' : 'Select origin…'}</option>`;
        sorted.forEach(p => sel.add(new Option(labelOf(p) + (p.room_code && p.name ? ` (${p.room_code})` : ''), p.db_id)));
        if (prev && pointsById[prev]) sel.value = prev;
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

// ─── Routing ───
window.setAsStart = id => { $('startSelect').value = id; map.closePopup(); showToast('Origin: ' + labelOf(pointsById[id]), 'info'); };
window.setAsEnd = id => { $('endSelect').value = id; map.closePopup(); showToast('Destination: ' + labelOf(pointsById[id]), 'info'); };

function removeRoute() {
    [routeLayer, startMarker, endMarker].forEach(l => l && map.removeLayer(l));
    routeLayer = startMarker = endMarker = null;
    $('routeResultCard').style.display = 'none';
}

function calculatePath() {
    const s = pointsById[$('startSelect').value], e = pointsById[$('endSelect').value];
    if (!s || !e) return showToast('Please select both origin and destination.', 'warning');
    if (s === e) return showToast('Origin and destination must differ.', 'warning');
    const sk = nearestNode(s.latlng), ek = nearestNode(e.latlng);
    if (!sk || !ek) return showToast('No corridors on this floor.', 'error');
    const path = shortestPath(sk, ek);
    if (!path) return showToast('No connected corridor path found.', 'error');

    const full = [s.latlng, ...path, e.latlng];
    removeRoute();
    routeLayer = L.polyline(full, { color: isLight() ? '#10b981' : '#2ed573', weight: 6, opacity: 0.95, dashArray: '10, 10', lineCap: 'round', lineJoin: 'round', className: 'animated-route' }).addTo(map);
    startMarker = L.circleMarker(s.latlng, { radius: 9, fillColor: '#2ed573', color: '#fff', weight: 2.5, fillOpacity: 1 }).addTo(map);
    endMarker = L.circleMarker(e.latlng, { radius: 9, fillColor: '#6f61e8', color: '#fff', weight: 2.5, fillOpacity: 1 }).addTo(map);
    map.fitBounds(routeLayer.getBounds(), { padding: [60, 60] });

    let total = 0; for (let i = 0; i < full.length - 1; i++) total += dist(full[i], full[i + 1]);
    $('routeResultCard').style.display = 'block';
    $('resultDistance').textContent = Math.round(total) + ' units';
    $('resultWaypoints').textContent = full.length + ' points';
    $('summaryStart').textContent = labelOf(s);
    $('summaryEnd').textContent = labelOf(e);
    showToast('Shortest path found (' + Math.round(total) + ' units)', 'success');
}

// ─── Floor switching ───
function switchFloor(f, opts) {
    currentFloor = f;
    document.querySelectorAll('.floor-btn').forEach(b => b.classList.toggle('active', Number(b.dataset.floor) === f));
    removeRoute();
    $('startSelect').value = ''; $('endSelect').value = '';
    return loadFloor(f, opts);
}
document.querySelectorAll('.floor-btn').forEach(btn => btn.addEventListener('click', () => {
    const f = Number(btn.dataset.floor);
    if (f !== currentFloor) switchFloor(f);
}));

// ─── Auth ───
function setAdmin(session) {
    isAdmin = !!session;
    document.body.classList.toggle('is-admin', isAdmin);
    if (isAdmin) {
        $('adminEmail').textContent = session.user?.email || 'Admin';
        refreshPendingCount();
    } else {
        $('adminEmail').textContent = '';
        closeDrawer();
    }
    $('authBtnText').textContent = isAdmin ? 'Logout' : 'Admin Login';
    $('hintText').textContent = isAdmin
        ? 'Edit Mode active: click any point and choose "Edit Point".'
        : 'Click any point on the map to inspect it or set it as origin/destination.';
    map.closePopup();
}
const openModal = id => $(id).classList.add('open');
const closeModal = id => $(id).classList.remove('open');

$('authBtn').addEventListener('click', async () => {
    if (isAdmin) {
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
    const { error } = await sb.auth.signInWithPassword({ email: $('loginEmail').value.trim(), password: $('loginPassword').value });
    $('loginSubmit').disabled = false;
    if (error) return showToast('Login failed: ' + error.message, 'error');
    $('loginPassword').value = '';
    closeModal('loginModal');
    showToast('Welcome, admin! Edit Mode unlocked.', 'success');
});
sb.auth.onAuthStateChange((_evt, session) => setAdmin(session));
sb.auth.getSession().then(({ data }) => setAdmin(data.session));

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
    loadFloor(currentFloor, { fit: false });
    loadAllPoints();
});
['loginModal', 'editModal'].forEach(id => $(id).addEventListener('click', e => { if (e.target.id === id) closeModal(id); }));
document.addEventListener('keydown', e => { if (e.key === 'Escape') { closeModal('loginModal'); closeModal('editModal'); } });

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
let allPoints = [];
async function loadAllPoints() {
    const { data, error } = await sb.from('points_geojson').select('db_id,name,room_code,lect_pos,lect_fac,qgis_id,floor');
    if (error) { console.error(error); return; }
    allPoints = data;
    const sel = $('reportPoint');
    sel.innerHTML = '<option value="">— General / not room-specific —</option>';
    [1, 2].forEach(f => {
        const g = document.createElement('optgroup');
        g.label = 'Floor ' + f;
        data.filter(p => p.floor === f)
            .sort((a, b) => labelOf(a).localeCompare(labelOf(b), undefined, { numeric: true }))
            .forEach(p => g.appendChild(new Option(labelOf(p) + (p.room_code && p.name ? ` (${p.room_code})` : ''), p.db_id)));
        if (g.children.length) sel.appendChild(g);
    });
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

window.openReport = async (pointId = null) => {
    map.closePopup();
    $('reportForm').reset();
    $('reportEmail').value = localStorage.getItem('reporterEmail') || '';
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

$('reportModal').addEventListener('click', e => { if (e.target.id === 'reportModal') closeModal('reportModal'); });
document.addEventListener('keydown', e => { if (e.key === 'Escape') { closeModal('reportModal'); closeDrawer(); } });

loadFloor(1);
loadAllPoints();
