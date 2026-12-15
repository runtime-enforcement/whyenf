#!/usr/bin/env python3
"""
Prepare database snapshots for event_platform benchmarks.

The snapshots are plain databases, shared by all three variants:
  - Cedar uses the DB directly.
  - MFOTL (Enfflash) and Dogwood rebuild their enforcement state from the DB
    through init() at startup (the driver deletes Enfflash's state file when
    it restores a snapshot), so no enforcer state is saved.

By default the rows are written directly with the app's models, in-process
and without a server (`seed_direct`): the same rows as the requests below,
but without HTTP, Cedar checks, or one bcrypt hash per user (all users share
the password, so one hash is reused).  `--via-app` seeds over HTTP instead.

Snapshot naming: db_snapshots_ep/ep_u{u}_n{n}_c{consent}.sqlite3

Steps per (u, n, consent) combination
--------------------------------------
1. Start from a clean DB (Cedar app creates schema + roles + purposes on first boot).
2. Register u users via /user/register.
3. Promote user0 to ADMIN via SQL (Cedar reads roles per-request, no restart needed).
4. Create n events via POST /create_event (as user0).
5. user1 (if u > 1) requests to join event 1 via GET /join/1
   (seeds the requester state needed by accept_request scenario).
6. For "analytics" consent level: grant Analytics consent for each user via
   POST /grant_consent.
7. Stop the Cedar server.
8. Copy the DB to the snapshot directory.

Run from anywhere:
    python3 event_platform/benchmark/privacy_testsuite/prepare_databases_ep.py
"""

import os
import re
import shutil
import sqlite3
import time
from pathlib import Path
from subprocess import Popen, PIPE, STDOUT, run as sp_run

import requests
from lorem_text import lorem
from tqdm import tqdm

# ── Paths ─────────────────────────────────────────────────────────────────
_THIS_FILE   = Path(__file__).resolve()
_SUITE_DIR   = _THIS_FILE.parent
_BENCH_DIR   = _SUITE_DIR.parent
_CEDAR_ROOT  = _SUITE_DIR / "baseline" / "event_platform_cedar"
_CEDAR_SRC   = _CEDAR_ROOT / "src"
_SNAPSHOT_DIR = _SUITE_DIR / "db_snapshots_ep"

# ── Parameter space ───────────────────────────────────────────────────────
CONFIGS        = [(1, 10), (10, 100), (100, 1000), (1000, 10000), (10000, 100000)]   # (users, events), as in drivers/event_platform.py
CONSENT_LEVELS = ["none", "analytics"]

# ── URLs ──────────────────────────────────────────────────────────────────
BASE              = "http://127.0.0.1:5000"
LOGIN_URL         = f"{BASE}/user/sign-in"
REGISTER_URL      = f"{BASE}/user/register"
CREATE_EVENT_URL  = f"{BASE}/create_event"
JOIN_URL          = f"{BASE}/join"
GRANT_CONSENT_URL = f"{BASE}/grant_consent"

# ── Flask run command ─────────────────────────────────────────────────────
_FLASK_CMD = [
    "/usr/bin/python3.12", "-m", "flask", "--app", "app",
    "run", "--no-reload", "--host", "127.0.0.1", "--port", "5000",
]


# =========================================================================
#  Helpers
# =========================================================================

def _extract_csrf(html: str) -> str:
    m = re.search(r'name="csrf_token"[^>]*value="([^"]+)"', html)
    if not m:
        m = re.search(r'value="([^"]+)"[^>]*name="csrf_token"', html)
    return m.group(1) if m else ""


def _kill_port():
    sp_run(["fuser", "-k", "5000/tcp"], stdout=PIPE, stderr=PIPE)
    time.sleep(0.5)


def _start_cedar(log_path: Path, db_path: Path):
    """Start the Cedar Flask server with a specific DB path; return (proc, log_fh)."""
    _kill_port()
    db_path.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["SQLALCHEMY_DATABASE_URI"] = f"sqlite:///{db_path.absolute()}"
    log_fh = open(log_path, "w")
    proc = Popen(
        _FLASK_CMD, stdin=PIPE,
        stdout=log_fh, stderr=STDOUT, text=True,
        cwd=str(_CEDAR_SRC), env=env,
    )
    for _ in range(30):
        time.sleep(1)
        try:
            r = requests.get(LOGIN_URL, timeout=2)
            if r.status_code < 500:
                return proc, log_fh
        except requests.ConnectionError:
            pass
    raise RuntimeError("Cedar Flask server did not start within 30s")


def _stop_cedar(proc, log_fh):
    proc.terminate()
    try:
        proc.wait(timeout=10)
    except Exception:
        proc.kill()
        proc.wait()
    log_fh.close()
    _kill_port()


_PASSWORD = "Password1"


def _register(username: str) -> requests.Session:
    s = requests.Session()
    r = s.get(REGISTER_URL)
    csrf = _extract_csrf(r.text)
    r = s.post(REGISTER_URL, data={
        "username":  username,
        "password":  _PASSWORD,
        "csrf_token": csrf,
    }, allow_redirects=False)
    assert r.status_code == 302, f"Register failed for {username}: {r.status_code}"
    return s


def _login(username: str) -> requests.Session:
    s = requests.Session()
    r = s.get(LOGIN_URL)
    csrf = _extract_csrf(r.text)
    r = s.post(LOGIN_URL, data={
        "username":  username,
        "password":  _PASSWORD,
        "csrf_token": csrf,
    }, allow_redirects=True)
    assert r.ok, f"Login failed for {username}: {r.status_code}"
    return s


def _promote_to_admin(db_path: Path, username: str):
    """Update the user's role to ADMIN via SQL (Cedar reads roles per-request)."""
    conn = sqlite3.connect(db_path)
    conn.execute("""
        UPDATE user_roles
        SET role_id = (SELECT id FROM role WHERE name = 'ADMIN')
        WHERE user_id = (SELECT id FROM person WHERE username = ?)
    """, (username,))
    conn.commit()
    conn.close()


def _create_event(session: requests.Session, title: str, desc: str) -> bool:
    r = session.post(CREATE_EVENT_URL, data={
        "title":       title,
        "description": desc,
    }, allow_redirects=False)
    return r.status_code in (200, 302)


def _join_event(session: requests.Session, event_id: int) -> bool:
    r = session.get(f"{JOIN_URL}/{event_id}", allow_redirects=False)
    return r.status_code in (200, 302)


def _grant_analytics_consent(session: requests.Session) -> bool:
    r = session.post(GRANT_CONSENT_URL, json={
        "purpose":       "Analytics",
        "class_name":    "Person",
        "property_name": "gender",
    }, allow_redirects=False)
    return r.status_code in (200, 302)


# =========================================================================
#  Build one snapshot
# =========================================================================

def seed_direct(u: int, n: int, consent: str, db_path: Path):
    """Write the rows of steps 1–6 directly with the Cedar app's models.

    Runs in a fresh process (see `_seed_direct_subprocess`), since the app binds
    its database when imported.
    """
    import sys
    os.environ["SQLALCHEMY_DATABASE_URI"] = f"sqlite:///{db_path.absolute()}"
    os.chdir(_CEDAR_SRC)
    sys.path.insert(0, str(_CEDAR_SRC))
    from app import app, user_manager                      # creates schema, roles, purposes
    from model import db, Person, Role, Event, Consent, Purpose, REGULARUSER, ADMIN, AnalyticsPurpose

    with app.app_context():
        password = user_manager.hash_password(_PASSWORD)
        regular = Role.query.filter_by(name=REGULARUSER).one()
        admin = Role.query.filter_by(name=ADMIN).one()

        # 1–2. Users (registration makes them REGULARUSER; user0 is promoted).
        people = []
        for i in range(u):
            p = Person(username=f"user{i}", password=password)
            p.role = admin if i == 0 else regular
            db.session.add(p)
            db.session.flush()      # one user (and user_roles row) at a time, in order
            people.append(p)
        db.session.commit()

        # 3. Events, n // u (+1) per user, in the same order as the requests:
        #    owner, manager and attendant is the creator.
        per_user, extra = n // u, n % u
        for i, p in enumerate(people):
            for _ in range(per_user + (1 if i < extra else 0)):
                e = Event(title=lorem.words(3), description=lorem.sentence())
                e.owner = p
                e.managedBy.append(p)
                e.attendants.append(p)
                db.session.add(e)
        db.session.commit()

        # 4. user1 requests to join event 1.
        if u > 1:
            first = Event.query.get(1)
            first.requesters.append(people[1])

        # 5. Analytics consent for every user.
        if consent == "analytics":
            analytics = Purpose.query.filter_by(name=AnalyticsPurpose).one()
            for p in people:
                db.session.add(Consent(classname="Person", propertyname="gender", user=p, purpose=analytics))
        db.session.commit()


def _seed_direct_subprocess(u: int, n: int, consent: str, db_path: Path):
    import sys
    sp_run([sys.executable, str(_THIS_FILE), "--seed-direct", str(u), str(n), consent, str(db_path)],
           check=True)


def build_snapshot(u: int, n: int, consent: str, via_app: bool = False):
    tag  = f"u{u}_n{n}_c{consent}"
    dest = _SNAPSHOT_DIR / f"ep_{tag}.sqlite3"

    if dest.exists():
        print(f"  [skip] {tag} already exists")
        return

    print(f"\n  [{tag}] Seeding {u} users, {n} events, consent={consent} …")

    # Use a per-snapshot working DB in the (writable) snapshot dir,
    # avoiding any permission issues with the Cedar app's instance/ directory.
    work_db  = _SNAPSHOT_DIR / f"_work_{tag}.db"
    log_path = _SNAPSHOT_DIR / f"_seed_{tag}.log"
    if work_db.exists():
        work_db.unlink()

    if not via_app:
        _seed_direct_subprocess(u, n, consent, work_db)
        shutil.copy2(work_db, dest)
        work_db.unlink(missing_ok=True)
        print(f"  [{tag}] Snapshot saved → {dest.name}")
        return

    proc, log_fh = _start_cedar(log_path, work_db)

    try:
        # 1. Register all users
        print(f"    Registering {u} users …")
        for i in tqdm(range(u)):
            _register(f"user{i}")

        # 2. Promote user0 to ADMIN via SQL
        _promote_to_admin(work_db, "user0")
        print("    Promoted user0 to ADMIN")

        # 3. Create n events, evenly split so each user owns n/u of them
        #    (each event is owned by whoever created it).  Spreading ownership
        #    keeps every user's profile equally heavy, so view_profile latency
        #    no longer depends on which user _regular_session() happens to pick.
        per_user = n // u
        extra    = n % u
        print(f"    Creating {n} events ({per_user}+ per user) …")
        for i in range(u):
            count = per_user + (1 if i < extra else 0)
            session = _login(f"user{i}")
            for _ in tqdm(range(count), desc=f"user{i}", leave=False):
                ok = _create_event(session, lorem.words(3), lorem.sentence())
                if not ok:
                    print(f"    [!] create_event for user{i} failed")

        # 4. Seed requester: user1 requests to join event 1 (if u > 1)
        if u > 1:
            session1 = _login("user1")
            ok = _join_event(session1, 1)
            print(f"    user1 → join event 1: {'ok' if ok else 'FAILED'}")

        # 5. Grant Analytics consent (for "analytics" consent level)
        if consent == "analytics":
            print(f"    Granting Analytics consent to {u} users …")
            for i in tqdm(range(u)):
                s = _login(f"user{i}")
                _grant_analytics_consent(s)

    finally:
        _stop_cedar(proc, log_fh)

    # Copy working DB to final snapshot path; clean up temp file
    assert work_db.exists(), "Working DB not found after seeding"
    shutil.copy2(work_db, dest)
    work_db.unlink(missing_ok=True)
    print(f"  [{tag}] Snapshot saved → {dest.name}")


# =========================================================================
#  Main
# =========================================================================

def main():
    import argparse
    ap = argparse.ArgumentParser(description="Build the event_platform database snapshots.")
    ap.add_argument("-u", "--users", type=int, action="append",
                    help="only build the configurations with this many users (repeatable); default: all")
    ap.add_argument("--via-app", action="store_true",
                    help="seed over HTTP through the Cedar app (slow) instead of writing the rows directly")
    ap.add_argument("--force", action="store_true", help="rebuild snapshots that already exist")
    ap.add_argument("--seed-direct", nargs=4, metavar=("U", "N", "CONSENT", "DB"), help=argparse.SUPPRESS)
    args = ap.parse_args()

    if args.seed_direct:
        u, n, consent, db = args.seed_direct
        seed_direct(int(u), int(n), consent, Path(db))
        return

    _SNAPSHOT_DIR.mkdir(parents=True, exist_ok=True)

    configs = [(u, n) for (u, n) in CONFIGS if not args.users or u in args.users]
    combos = [(u, n, c) for (u, n) in configs for c in CONSENT_LEVELS]
    print(f"Building {len(combos)} event_platform snapshots …\n")

    for u, n, consent in combos:
        if args.force:
            (_SNAPSHOT_DIR / f"ep_u{u}_n{n}_c{consent}.sqlite3").unlink(missing_ok=True)
        build_snapshot(u, n, consent, via_app=args.via_app)

    print(f"\nAll snapshots ready in {_SNAPSHOT_DIR}/")


if __name__ == "__main__":
    main()
