"""Enforcement-only scalability: latency per check vs. history length.

usage: scal.py {mfotl,dogwood} <snapshot.sqlite3> <n> <checks> <out.csv> [cache]

Primes the enforcer from the snapshot (the app's init()), records the first
RECORD checks of one /events page, then replays them through log_events until
<checks> checks have been sent, timing each one.  [cache] is on (default) or
off: with `off`, the result cache of both enforcers is disabled (ablation).
Refuses to run unless the CPU governor is `performance`.
"""
import csv, os, shutil, sys, time, traceback
from pathlib import Path

engine, snap, n, total, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), os.path.abspath(sys.argv[5])
cache = (sys.argv[6] if len(sys.argv) > 6 else "on").lower() not in ("0", "off", "false", "no")
os.environ["INSTRLIB_CACHE"] = "1" if cache else "0"
RECORD = 5000
WINDOW = 250
SUITE = Path("/home/franz/Git/proactive-enforcement-library/event_platform/benchmark/privacy_testsuite")
sys.path.insert(0, str(SUITE))
from governor import require_performance
require_performance()
EP = SUITE.parent.parent
W = Path(__file__).resolve().parent / "work"
W.mkdir(exist_ok=True)
if engine == "mfotl":
    src = EP / "src"; db = src / "instance/app.db"
    st = EP / "enfflash.state"
    if st.exists(): st.unlink()
    os.environ.update(INSTRLIB_EXE=str(Path.home() / "Git/whyenf/bin/enfflash.exe"),
                      INSTRLIB_SIG="../policies/event_platform.sig",
                      INSTRLIB_FORMULA="../policies/event_platform.mfotl",
                      INSTRLIB_FUNC="../policies/gdpr.py", INSTRLIB_LOG=str(W / f"{engine}_{n}.log"),
                      INSTRLIB_STATE="../enfflash.state")
    sys.path.insert(0, str(EP.parent))
else:
    src = SUITE / "baseline/event_platform_dogwood/src"; db = W / f"dw_{n}.db"
    os.environ["SQLALCHEMY_DATABASE_URI"] = f"sqlite:///{db}"
shutil.copy2(snap, db)
os.chdir(src); sys.path.insert(0, str(src))
import builtins
_print = builtins.print
builtins.print = lambda *a, **k: None if (a and isinstance(a[0], str) and a[0].startswith("\x1b")) else _print(*a, **k)

try:
    import enforcer
    real = enforcer.log_events
    count = {"n": 0}
    def counting(events):
        count["n"] += len(events)
        return real(events)
    enforcer.log_events = counting          # project.py imports it after this

    import project
    from app import app                      # runs init(): primes the history
    init_events = count["n"]

    recorded = []
    class Enough(Exception): pass
    def recording(events):
        recorded.append(list(events))
        if len(recorded) >= RECORD: raise Enough
        return counting(events)
    project.log_events = recording
    app.config["WTF_CSRF_ENABLED"] = False
    c = app.test_client()
    c.post("/user/sign-in", data={"username": "user1" if n > 10 else "user0", "password": "Password1"})
    try:
        c.get("/events")
    except Enough:
        pass
    if not recorded:
        raise RuntimeError("no checks recorded")
    _print(f"{engine} n={n}: init events {init_events}, recorded {len(recorded)} checks", flush=True)

    with open(out, "a", newline="") as f:
        w = csv.writer(f)
        sent, acc, t_start = 0, 0.0, time.time()
        while sent < total:
            for ev in recorded:
                h = count["n"]
                t0 = time.perf_counter(); counting(ev); acc += time.perf_counter() - t0
                sent += 1
                if sent % WINDOW == 0:
                    w.writerow([engine, n, h, 1000 * acc / WINDOW, "on" if cache else "off"]); f.flush(); acc = 0.0
                if sent >= total: break
        _print(f"{engine} n={n}: {sent} checks in {time.time() - t_start:.0f}s", flush=True)
except Exception:
    traceback.print_exc()
sys.stdout.flush(); sys.stderr.flush()
os._exit(0)
