#!/usr/bin/env python3
"""
Prepare reproducible database + enforcer-state snapshots for benchmarking.

For the **enforced** app every tweet and consent record must be created
through the Django views so that the enforcement monitor (enfflash)
records the corresponding events.  Snapshots therefore include both the
SQLite database *and* the ``enfflash.state`` file.

Steps per (u, n, consent) combination
--------------------------------------
1. Start from a clean migrated DB with *u* users (inserted via SQL).
2. Boot the enforced Django app (``manage.py runserver --noreload``).
3. For each user, log in and POST *n/u* tweets through ``/post/twit/``.
4. Give consent through ``/gdpr/consent/`` as required by the consent
   level.
5. Gracefully stop the server (SIGINT so the monitor flushes state).
6. Copy ``db.sqlite3`` and ``enfflash.state`` into ``db_snapshots/``.

Run from anywhere:
    python3 benchmark/privacy_testsuite/prepare_databases.py
"""

import os
import json
import shutil
import signal
import sqlite3
import sys
import time
from pathlib import Path
from subprocess import Popen, PIPE, STDOUT
import uuid

import requests
from lorem_text import lorem
from tqdm import tqdm

# ── paths ────────────────────────────────────────────────────────────────
PROJECT_ROOT = Path(__file__).resolve().parent.parent.parent  # miniTwitter_gdpr/
SNAPSHOT_DIR = Path(__file__).resolve().parent / "db_snapshots"
TEMPLATE_DB  = SNAPSHOT_DIR / "_template.sqlite3"
MANAGE_PY    = PROJECT_ROOT / "manage.py"
LIVE_DB      = PROJECT_ROOT / "db.sqlite3"
STATE_FILE   = PROJECT_ROOT / "enfflash.state"

# The enforcer; INSTRLIB_EXE overrides the default.
ENFGUARD_EXE = os.environ.get("INSTRLIB_EXE", str(Path.home() / "Git" / "whyenf" / "enfguard"))

# ── parameter space ─────────────────────────────────────────────────────
CONFIGS        = [(1, 100), (10, 1000), (100, 10000), (1000, 100000)]   # (users, tweets)
CONSENT_LEVELS = ["none"]#, "statistics", "statistics_ads"]

# Fields sharded in data-parallel mode (policy "parallel_data_<N>").  Each is
# hashed into <N> buckets; see enfguard's -data-groups flag.
DATA_GROUP_FIELDS = ("Read.id",)# "Read.owner")


def _data_groups_spec(num_buckets):
    """Build the -data-groups spec string, e.g. 'Read.id:4,Read.owner:4'."""
    return ",".join(f"{field}:{num_buckets}" for field in DATA_GROUP_FIELDS)


def _parse_policy(policy):
    """Map a benchmark policy string to (parallel, aggressivity, data_buckets).

    'parallel_<N>'      → event split with aggressivity N
    'parallel_data_<N>' → data split on DATA_GROUP_FIELDS into N buckets each
    anything else       → non-parallel
    """
    if not policy or not policy.startswith("parallel"):
        return False, None, None
    parts = policy.split("_")
    if len(parts) > 2 and parts[1] == "data":
        return True, None, int(parts[2])
    if len(parts) > 1:
        return True, int(parts[1]), None
    return True, None, None


def _parallel_suffix(aggressivity, data_buckets):
    """Snapshot-directory / label suffix for a parallel build."""
    if data_buckets is not None:
        return f"_parallel_data_{data_buckets}"
    if aggressivity is not None:
        return f"_parallel_{aggressivity}"
    return "_parallel"

# ── URLs ─────────────────────────────────────────────────────────────────
BASE           = "http://127.0.0.1:8000"
LOGIN_URL      = f"{BASE}/accounts/login/"
POST_TWEET_URL = f"{BASE}/post/twit/"
CONSENT_URL    = f"{BASE}/gdpr/consent/"

PASSWORD_HASH = (
    "pbkdf2_sha256$12000$iV0sZ7R8KrVJ$"
    "xcIuLw2+ucijlFbCtpRFIy3DxlIANgGjZxJP1pa4kVo="
)

ADS_PER_USER = 2


def _random_text():
    t = lorem.paragraph()
    if len(t) > 140:
        t = t[:137] + "..."
    return t


# ─────────────────────────────────────────────────────────────────────────
#  Template: a migrated DB with empty application tables
# ─────────────────────────────────────────────────────────────────────────

def _app_tables(cur):
    """Application tables to wipe (everything except sqlite internals, Django
    machinery, and auth permissions/groups)."""
    return [r[0] for r in cur.execute(
        "SELECT name FROM sqlite_master WHERE type='table' "
        "AND name NOT LIKE 'sqlite_%' "
        "AND name NOT LIKE 'django_%' "
        "AND name != 'auth_permission' "
        "AND name != 'auth_group'"
    ).fetchall()]


def _template_is_clean():
    """True if the template exists and contains no application data.

    Guards against a polluted template (e.g. one copied from an already-seeded
    live DB, or one whose DELETEs silently failed): without this check every
    snapshot build starts from dirty data and _seed_users crashes with
    'UNIQUE constraint failed: twitt_user.username'.
    """
    if not TEMPLATE_DB.exists():
        return False
    db = sqlite3.connect(TEMPLATE_DB)
    try:
        cur = db.cursor()
        for t in _app_tables(cur):
            try:
                if cur.execute(f"SELECT 1 FROM {t} LIMIT 1").fetchone() is not None:
                    return False
            except sqlite3.Error:
                return False
        return True
    finally:
        db.close()


def _create_template_db():
    """Copy the existing DB and wipe all application data."""
    if TEMPLATE_DB.exists():
        if _template_is_clean():
            print(f"  Template already exists: {TEMPLATE_DB.name}")
            return
        print(f"  Template {TEMPLATE_DB.name} contains application data — "
              f"rebuilding it from {LIVE_DB.name}")
        TEMPLATE_DB.unlink()
    SNAPSHOT_DIR.mkdir(parents=True, exist_ok=True)
    # Drop any WAL/SHM sidecars first: copying only the main DB file while a
    # -wal exists can yield an inconsistent or stale snapshot.
    for sidecar in ("-wal", "-shm", "-journal"):
        p = Path(str(LIVE_DB) + sidecar)
        if p.exists():
            p.unlink()
    shutil.copy2(LIVE_DB, TEMPLATE_DB)
    db = sqlite3.connect(TEMPLATE_DB)
    cur = db.cursor()
    for t in _app_tables(cur):
        try:
            cur.execute(f"DELETE FROM {t}")
        except sqlite3.Error as e:
            # Do not swallow silently — a failed wipe poisons every snapshot.
            print(f"  WARNING: could not wipe {t}: {e}")
    try:
        cur.execute("DELETE FROM sqlite_sequence")
    except sqlite3.Error:
        pass
    db.commit()
    # Shrink the file back down after the deletes.
    try:
        cur.execute("VACUUM")
    except sqlite3.Error:
        pass
    db.close()
    if not _template_is_clean():
        raise RuntimeError(
            f"Template {TEMPLATE_DB.name} still contains application data "
            f"after wiping — refusing to build snapshots from a dirty template. "
            f"Check that {LIVE_DB.name} has the migrations applied and is not "
            f"locked by a running server.")
    print(f"  Template created: {TEMPLATE_DB.name}")


# ─────────────────────────────────────────────────────────────────────────
#  Server lifecycle helpers
# ─────────────────────────────────────────────────────────────────────────

def _kill_port():
    from subprocess import run
    run(["fuser", "-k", "8000/tcp"], stdout=PIPE, stderr=PIPE)
    time.sleep(0.5)


def _start_server(policy="minitwit_gdpr", parallel=False, aggressivity=None,
                  data_groups=None):
    """Start the enforced Django dev server, return (proc, log_fh)."""
    _kill_port()

    # Remove old state so the monitor starts fresh for this snapshot
    if STATE_FILE.exists():
        STATE_FILE.unlink()
    for f in PROJECT_ROOT.glob("enfflash.state_group*"):
        f.unlink()

    env = os.environ.copy()
    env["INSTRLIB_EXE"] = ENFGUARD_EXE
    env["INSTRLIB_FORMULA"] = f"policies/{policy}.mfotl"
    env["INSTRLIB_SIG"] = f"policies/{policy}.sig"
    # The policy has  f S g  with operands of different free variables, which
    # enfflash only accepts with -fix-since.
    env.setdefault("INSTRLIB_EXTRA_ARGS", "-fix-since")
    env["ENFFLASH_PARALLEL"] = "1" if parallel else "0"
    if parallel and aggressivity is not None:
        env["ENFFLASH_AGGRESSIVITY"] = str(aggressivity)
    if parallel and data_groups is not None:
        env["ENFFLASH_DATA_GROUPS"] = data_groups

    log_fh = open(SNAPSHOT_DIR / "_server.log", "w")
    proc = Popen(
        # Use this interpreter (sys.executable), not a bare "python3" from PATH,
        # so the Django subprocess is guaranteed to have Django installed.
        [sys.executable, str(MANAGE_PY), "runserver", "--noreload"],
        stdin=PIPE, stdout=log_fh, stderr=STDOUT, text=True,
        cwd=str(PROJECT_ROOT), env=env,
    )
    # Parallel mode: every request is dispatched to all sub-enforcers before
    # returning, so the first HTTP response can take many seconds.
    req_timeout   = 30 if parallel else 2
    poll_attempts = 120 if parallel else 30
    for _ in range(poll_attempts):
        time.sleep(1)
        try:
            r = requests.get(LOGIN_URL, timeout=req_timeout)
            if r.status_code == 200:
                return proc, log_fh
        except (requests.ConnectionError, requests.exceptions.Timeout):
            pass
    raise RuntimeError(f"Django server did not start within {poll_attempts}s")


def _stop_server(proc, log_fh):
    """Stop the server so that enfflash saves its state file.

    We find the enfflash child process, send it SIGTERM so it saves its
    state file, poll until it exits, and only then terminate Django.
    """
    import psutil
    try:
        parent = psutil.Process(proc.pid)
        children = parent.children(recursive=True)
        enfguard_procs = [c for c in children
                          if any(x in c.name() for x in ("enfguard", "enfflash"))
                          or any(x in " ".join(c.cmdline()) for x in ("enfguard", "enfflash"))]
        for ep in enfguard_procs:
            os.kill(ep.pid, signal.SIGINT)   # SIGINT triggers state save
        # Poll until enfflash exits (can't waitpid on grandchild)
        for _ in range(30):
            time.sleep(0.5)
            if all(not ep.is_running() for ep in enfguard_procs):
                break
    except (psutil.NoSuchProcess, psutil.AccessDenied, ProcessLookupError):
        pass

    # Now kill Django
    proc.terminate()
    try:
        proc.wait(timeout=10)
    except Exception:
        proc.kill()
        proc.wait()
    time.sleep(1)
    log_fh.close()
    _kill_port()


# ─────────────────────────────────────────────────────────────────────────
#  HTTP helpers
# ─────────────────────────────────────────────────────────────────────────

def _login(username):
    s = requests.Session()
    s.get(LOGIN_URL)
    csrf = s.cookies["csrftoken"]
    r = s.post(LOGIN_URL, data={
        "username": username,
        "password": "password",
        "csrfmiddlewaretoken": csrf,
    })
    assert r.ok, f"Login failed for {username}: {r.status_code}"
    return s


def _post_tweet(session, text):
    csrf = session.cookies["csrftoken"]
    r = session.post(POST_TWEET_URL, data={
        "content": text,
        "twit_uid": str(uuid.uuid4()),
        "csrfmiddlewaretoken": csrf,
    }, allow_redirects=False)
    assert r.status_code == 302, f"post_tweet failed: {r.status_code}"


def _give_consent(session, purpose):
    csrf = session.cookies["csrftoken"]
    r = session.post(CONSENT_URL, data={
        "give_consent": purpose,
        "csrfmiddlewaretoken": csrf,
    }, allow_redirects=False)
    assert r.status_code == 302, f"give_consent({purpose}) failed: {r.status_code}"


# ─────────────────────────────────────────────────────────────────────────
#  Seed users via SQL (before starting the server)
# ─────────────────────────────────────────────────────────────────────────

def _seed_users(db_path, u):
    db = sqlite3.connect(db_path)
    cur = db.cursor()
    for i in range(u):
        cur.execute(
            "INSERT INTO twitt_user "
            "(username, email, password, is_superuser, is_staff, "
            " first_name, last_name, is_active, date_joined) "
            "VALUES (?,?,?,?,?,?,?,?,?)",
            (f"user{i}", f"user{i}@example.com", PASSWORD_HASH,
             0, 0, f"First{i}", f"Last{i}", 1,
             "2023-01-01 00:00:00.000000"),
        )
    db.commit()
    db.close()


def _seed_ads(db_path, u, ads_per_user=ADS_PER_USER):
    """Seed simple active ads for recommendation and impression flows."""
    db = sqlite3.connect(db_path)
    cur = db.cursor()

    ad_count = max(1, u * ads_per_user)
    for i in range(ad_count):
        created_by_id = (i % u) + 1
        title = f"Sponsored post #{i + 1}"
        body = lorem.sentence()
        url = f"https://example.com/ad/{i + 1}"
        embedding = json.dumps([])
        cur.execute(
            "INSERT INTO twitt_ad "
            "(title, body, url, embedding, is_active, created_by_id, created_at) "
            "VALUES (?,?,?,?,?,?,?)",
            (
                title,
                body,
                url,
                embedding,
                1,
                created_by_id,
                "2023-01-01 00:00:00.000000",
            ),
        )

    db.commit()
    db.close()


# ─────────────────────────────────────────────────────────────────────────
#  Build one snapshot
# ─────────────────────────────────────────────────────────────────────────

def build_snapshot(u, n, consent, policy="minitwit_gdpr",
                   parallel=False, aggressivity=None, data_buckets=None):
    """Build one (u, n, consent) snapshot.

    Non-parallel: saves db_<tag>.sqlite3 + state_<tag>.bin.
    Parallel:     saves only state_<tag>_parallel_<N>/ (event split) or
                  state_<tag>_parallel_data_<N>/ (data split) — a directory of
                  enfflash.state_group* files; the DB is identical to the
                  non-parallel build and is reused.
    """
    tag     = f"u{u}_n{n}_c{consent}"
    db_dest = SNAPSHOT_DIR / f"db_{tag}.sqlite3"
    data_groups = _data_groups_spec(data_buckets) if data_buckets is not None else None

    if parallel:
        suffix     = _parallel_suffix(aggressivity, data_buckets)
        state_dest = SNAPSHOT_DIR / f"state_{tag}{suffix}"   # directory
        label      = f"{tag}{suffix}"
        done       = state_dest.is_dir() and any(state_dest.iterdir())
    else:
        state_dest = SNAPSHOT_DIR / f"state_{tag}.bin"
        label      = tag
        done       = db_dest.exists() and state_dest.exists()

    if done:
        print(f"  [skip] {label} already exists")
        return

    print(f"  [{label}] Preparing ({u} users, {n} tweets, consent={consent}) …")

    # 1. Fresh DB with users (same starting point for both parallel and non-parallel)
    shutil.copy2(TEMPLATE_DB, LIVE_DB)
    _seed_users(LIVE_DB, u)
    _seed_ads(LIVE_DB, u)

    # 2. Start enforced server
    proc, log_fh = _start_server(policy, parallel=parallel, aggressivity=aggressivity,
                                 data_groups=data_groups)

    try:
        tweets_per_user = n // u
        extra = n % u

        # Give consent
        if consent in ("statistics", "statistics_ads"):
            for i in tqdm(range(u)):
                session = _login(f"user{i}")
                _give_consent(session, "statistics")
            print(f"    Consent 'statistics' given for {u} users")

        if consent == "statistics_ads":
            for i in tqdm(range(u)):
                session = _login(f"user{i}")
                _give_consent(session, "personalized_ad")
            print(f"    Consent 'personalized_ad' given for {u} users")

        # Log in as each user, post tweets
        for i in tqdm(range(u)):
            count = tweets_per_user + (1 if i < extra else 0)
            session = _login(f"user{i}")
            for j in tqdm(range(count)):
                _post_tweet(session, _random_text())
            if (i + 1) % max(1, u // 10) == 0 or i == u - 1:
                print(f"    user{i}: {count} tweets posted")

    finally:
        # Graceful shutdown → monitor flushes state
        _stop_server(proc, log_fh)

    # Save snapshot
    if not parallel:
        assert LIVE_DB.exists(), "DB not found after server stop"
        assert STATE_FILE.exists(), "enfflash.state not found after server stop"
        shutil.copy2(LIVE_DB, db_dest)
        shutil.copy2(STATE_FILE, state_dest)
    else:
        group_files = sorted(PROJECT_ROOT.glob("enfflash.state_group*"))
        assert group_files, (
            f"No enfflash.state_group* files found after parallel server stop "
            f"(policy={policy}, aggressivity={aggressivity}, data_buckets={data_buckets})"
        )
        state_dest.mkdir(parents=True, exist_ok=True)
        for f in group_files:
            shutil.copy2(f, state_dest / f.name)
        print(f"    Saved {len(group_files)} group state file(s)")

    print(f"  [{label}] Done")


# ─────────────────────────────────────────────────────────────────────────
#  Main
# ─────────────────────────────────────────────────────────────────────────

def main():
    import argparse
    parser = argparse.ArgumentParser(
        description="Prepare benchmark database + enforcer-state snapshots."
    )
    parser.add_argument(
        "policy", nargs="?", default=None,
        help=(
            "Benchmark policy name.  'parallel_<N>' (event split, aggressivity N) "
            "or 'parallel_data_<N>' (data split on Read.id/Read.owner into N "
            "buckets each) additionally build parallel state snapshots."
        ),
    )
    args = parser.parse_args()

    # Determine whether to also build parallel snapshots, and in which mode
    parallel, aggressivity, data_buckets = _parse_policy(args.policy)

    SNAPSHOT_DIR.mkdir(parents=True, exist_ok=True)
    print("Creating template database …")
    _create_template_db()

    combos = [(u, n, c) for (u, n) in CONFIGS for c in CONSENT_LEVELS]

    print(f"\nBuilding {len(combos)} snapshots (this will take a while) …\n")
    for u, n, consent in combos:
        build_snapshot(u, n, consent)

    if parallel:
        label = _parallel_suffix(aggressivity, data_buckets).lstrip("_")
        print(f"\nBuilding {len(combos)} {label} state snapshots …\n")
        for u, n, consent in combos:
            build_snapshot(u, n, consent, parallel=True,
                           aggressivity=aggressivity, data_buckets=data_buckets)

    print(f"\nAll snapshots ready in {SNAPSHOT_DIR}/")


if __name__ == "__main__":
    main()
