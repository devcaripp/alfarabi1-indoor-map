-- ============================================================
--  Student Issue Reporting – run this in Supabase SQL Editor
-- ============================================================

create table if not exists public.reports (
    report_id    integer generated always as identity primary key,
    point_db_id  integer null,
    room_code    text    null,
    floor        integer null check (floor in (1, 2)),
    issue_type   text    not null check (issue_type in (
                    'Wrong Lecturer', 'Empty / Vacant Room', 'Wrong Room Code',
                    'Website / Map Bug', 'Other')),
    description  text    not null check (char_length(description) between 1 and 1000),
    status       text    not null default 'Pending' check (status in ('Pending', 'Resolved')),
    created_at   timestamptz not null default now()
);

-- Optional: link to map_points (keeps report if room is deleted)
-- alter table public.reports
--   add constraint reports_point_fk foreign key (point_db_id)
--   references public.map_points(db_id) on delete set null;

alter table public.reports enable row level security;

-- Students (anonymous) can only INSERT new pending reports
drop policy if exists "Public can submit reports" on public.reports;
create policy "Public can submit reports"
    on public.reports for insert
    to anon, authenticated
    with check (status = 'Pending');

-- Only logged-in admins can read / update / delete
drop policy if exists "Admins can read reports" on public.reports;
create policy "Admins can read reports"
    on public.reports for select to authenticated using (true);

drop policy if exists "Admins can update reports" on public.reports;
create policy "Admins can update reports"
    on public.reports for update to authenticated using (true) with check (true);

drop policy if exists "Admins can delete reports" on public.reports;
create policy "Admins can delete reports"
    on public.reports for delete to authenticated using (true);

grant insert on public.reports to anon;
grant select, insert, update, delete on public.reports to authenticated;
