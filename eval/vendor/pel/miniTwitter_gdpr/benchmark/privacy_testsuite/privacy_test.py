import sys
import os

# The minitwitter driver keeps one live requests.Session (and thus one open
# keep-alive socket) per user — up to 1000 at the largest config — plus the
# enforcer pipes, log files and SQLite handles.  That exceeds the default
# 1024-FD soft limit and kills the run with Errno 24 "Too many open files".
# Raise the soft limit to the hard limit (typically 1048576).
try:
    import resource
    _soft, _hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    if _soft < _hard:
        resource.setrlimit(resource.RLIMIT_NOFILE, (_hard, _hard))
except Exception as e:
    print(f"[privacy_test] WARNING: could not raise RLIMIT_NOFILE: {e}")

from tester import Tester
from reporter import Reporter
from governor import require_performance

if __name__ == '__main__':

    assert(len(sys.argv) > 3)
    
    baseline = __import__(f'drivers.{sys.argv[1]}', globals(), locals(), [sys.argv[1]])

    will_test = True
    will_generate = True
    folder = None
    bs = None
    policy = None
    sig = None
    exe = None
    cache = True

    for i in range(2, len(sys.argv), 2):
        if sys.argv[i] == '-o':
            if sys.argv[i+1] == 'test':
                will_generate = False
            elif sys.argv[i+1] == 'generate':
                will_test = False
        if sys.argv[i] == '-f':
            folder = sys.argv[i+1]
        if sys.argv[i] == '-b':
            bs = sys.argv[i+1]
        if sys.argv[i] == '-p':
            policy = sys.argv[i+1]
        if sys.argv[i] == '-bs':
            bs = sys.argv[i+1]
        if sys.argv[i] == '-e':
            exe = sys.argv[i+1]
        if sys.argv[i] == '-cache':
            # `-cache off` disables the enforcer's result cache (ablation).
            cache = sys.argv[i+1].lower() not in ('0', 'off', 'false', 'no')
            
            
    # Read by instrlib's Logger in the servers, which inherit this environment.
    os.environ['INSTRLIB_CACHE'] = '1' if cache else '0'
    title = sys.argv[1] + (f'_{policy}' if policy else '') + ('' if cache else '_nocache')

    if will_test:
        require_performance()

    t = Tester(title, baseline.Application, Reporter, folder, policy, exe)

    if will_test:
        t.test(folder=folder)

    if will_generate:
         if t.reporter is None:
             t.load()
         t.generate(baseline=bs)
