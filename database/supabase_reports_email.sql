-- ============================================================
--  Add required reporter_email to reports – run in Supabase SQL Editor
-- ============================================================

alter table public.reports add column if not exists reporter_email text;

-- Backfill any existing rows so NOT NULL can be applied
update public.reports set reporter_email = 'unknown@unknown' where reporter_email is null;

alter table public.reports alter column reporter_email set not null;

alter table public.reports drop constraint if exists reports_reporter_email_check;
alter table public.reports add constraint reports_reporter_email_check
    check (reporter_email ~* '^[^\s@]+@[^\s@]+\.[^\s@]{2,}$' and char_length(reporter_email) <= 254);
