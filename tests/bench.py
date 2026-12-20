#!/usr/bin/env python3
"""bench.py OLD NEW [REPS [FILTER]]: run the benchmarks of the paper on two engines, and compare
the outputs and the time spent in the engine.  An engine can have options, as in
'enfflash --core'.  Runs one process at a time, on one core."""
import subprocess,sys,json,glob,os,hashlib
B=os.path.expanduser('~/Git/whyenf/eval/enforcement/benchmarks/'); T='/tmp/claude-1000/cmpb/'; os.makedirs(T,exist_ok=True)
FE=os.path.expanduser('~/Git/whyenf-verified/_build/default/bin/enfflash.exe'); old,new=sys.argv[1:3]; reps=int(sys.argv[3]) if len(sys.argv)>3 else 2
env=dict(os.environ,PATH='/usr/bin:'+os.environ['PATH']); tot=[0,0]
def run(e,ef,log):
    o=subprocess.run(['taskset','-c','3',*e.split(),'--program',ef,'--log',log,'--json'],capture_output=True,text=True,timeout=400,env=env)
    d=0;h=hashlib.md5();n=0
    ev=lambda xs: sorted(json.dumps(x,sort_keys=True) for x in xs or [])
    for l in o.stdout.splitlines():
        if l[0]!='{': continue
        j=json.loads(l); d+=j.pop('dur_nanos',0); j.pop('latency',0)
        if j.get('cause') or j.get('suppress'): n+=1
        h.update(json.dumps([j['ts'],ev(j.get('cause')),ev(j.get('suppress'))]).encode())
    return d/1e6,h.hexdigest(),n,o.returncode
for b in ('agg','cluster','fun','gdpr','ic','nokia'):
    d=B+b+'/enfflash/'; log=T+b+'.log'
    if not os.path.exists(log):
        lim={'ic':150000,'nokia':150000,'agg':4000}.get(b,10**9)
        with open(glob.glob(d+'logs/*')[0]) as f, open(log,'w') as o:
            for i,l in enumerate(f):
                if i>=lim: break
                o.write(l.split('|',1)[1])
    for m in sorted(glob.glob(d+'formulae/*.mfotl')):
        n=os.path.basename(m)[:-6]
        if len(sys.argv)>4 and sys.argv[4] not in b+'/'+n: continue
        ef=f'{T}{b}-{n}.ef'
        if os.path.exists(ef): os.remove(ef)
        fn=d+'functions.py'
        subprocess.run([FE,'-sig',d+'signature.sig','-formula',m,'-no-run','-output',ef]+(['-func',fn] if os.path.exists(fn) else []),env=env,capture_output=True)
        if not os.path.exists(ef): print(b,n,'not compiled'); continue
        try:
            r=[[run(e,ef,log) for e in(old,new)] for _ in range(reps)]
        except subprocess.TimeoutExpired: print(b,n,'timeout'); continue
        a,c=(min(x[i][0] for x in r) for i in(0,1)); tot[0]+=a; tot[1]+=c
        print(f'{b}/{n}: {a:.0f} -> {c:.0f} ms ({100*(c/a-1) if a else 0:+.0f}%) commands {r[0][1][2]}', '' if r[0][0][1:]==r[0][1][1:] else 'OUTPUT DIFFERS '+str([x[2:] for x in r[0]]),flush=True)
print('total',[round(x) for x in tot])
