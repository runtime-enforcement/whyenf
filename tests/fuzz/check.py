#!/usr/bin/env python3
"""Enforce random policies on random logs, and judge the output trace with an
independent evaluator of MFOTL.

check.py SEED N [FRONTEND ENGINE]...   (the first pair is under test; others are compared;
an engine can have options, as in 'enfflash --core')
Set JOBS to change the number of workers (default 3)."""
import sys,random,subprocess,json,os,re,collections,tempfile
from concurrent.futures import ThreadPoolExecutor
ROOT=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE=(ROOT+'/_build/default/bin/enfflash.exe',ROOT+'/enfflash/target/release/enfflash')
SIG='a(x:int)\nb(x:int)+\nc(x:int)-\nd(x:int)\nf(x:int)+\ng(x:int, y:int)+\nh(x:int)\nk(x:int)+-\n'
DOM=range(0,5)
def show(f):
    t=f[0]; iv=lambda i:f'[{i[0]},{i[1]}]' if i else ''
    if t=='p': return f'{f[1]}({", ".join(map(str,f[2]))})'
    if t in('and','or'): return '('+f' {t.upper()} '.join(map(show,f[1:]))+')'
    if t=='not': return f'(NOT {show(f[1])})'
    if t=='imp': return f'({show(f[1])} IMPLIES {show(f[2])})'
    if t=='ex': return f'(EXISTS {f[1]}. {show(f[2])})'
    if t=='all': return f'(FORALL {f[1]}. {show(f[2])})'
    if t=='since': return f'({show(f[2])} SINCE{iv(f[1])} {show(f[3])})'
    return '('+{'once':'ONCE','prev':'PREV','ev':'EVENTUALLY','next':'NEXT'}[t]+iv(f[1])+' '+show(f[2])+')'
def sat(tr,i,f,v,memo):
    key=(i,id(f),tuple(sorted(v.items())))
    if key in memo: return memo[key]
    t=f[0]; T=lambda j:tr[j][0]; inn=lambda iv,d: iv is None or iv[0]<=d<=iv[1]
    if t=='p': r=(f[1],tuple(v[a] if isinstance(a,str) else a for a in f[2])) in tr[i][1]
    elif t=='and': r=all(sat(tr,i,g,v,memo) for g in f[1:])
    elif t=='or': r=any(sat(tr,i,g,v,memo) for g in f[1:])
    elif t=='not': r=not sat(tr,i,f[1],v,memo)
    elif t=='imp': r=not sat(tr,i,f[1],v,memo) or sat(tr,i,f[2],v,memo)
    elif t=='ex': r=any(sat(tr,i,f[2],{**v,f[1]:d},memo) for d in DOM)
    elif t=='all': r=all(sat(tr,i,f[2],{**v,f[1]:d},memo) for d in DOM)
    elif t=='once': r=any(inn(f[1],T(i)-T(j)) and sat(tr,j,f[2],v,memo) for j in range(i,-1,-1))
    elif t=='prev': r=i>0 and inn(f[1],T(i)-T(i-1)) and sat(tr,i-1,f[2],v,memo)
    elif t=='next': r=i+1<len(tr) and inn(f[1],T(i+1)-T(i)) and sat(tr,i+1,f[2],v,memo)
    elif t=='ev': r=any(inn(f[1],T(j)-T(i)) and sat(tr,j,f[2],v,memo) for j in range(i,len(tr)))
    elif t=='since':
        r=False
        for j in range(i,-1,-1):
            if inn(f[1],T(i)-T(j)) and sat(tr,j,f[3],v,memo): r=True; break
            if not sat(tr,j,f[2],v,memo): break
    memo[key]=r; return r
def first_bad(tr,rules):
    """The first violation; the last 10 time units are not judged."""
    memo={}; end=max(x[0] for x in tr)
    for i in range(len(tr)-1):
        if tr[i][0]>end-10: break
        for f in rules:
            if not sat(tr,i,f,{},memo): return i,f
P=lambda n,*a:('p',n,a)
def gen(seed):
    r=random.Random(seed); rules=[]
    def ivb(): a=r.choice([0,0,0,0,1,2,3]); return (a,a+r.choice([0,1,2,3,5]))
    def past(d=1):
        k=r.random(); q=P(r.choice('abcdfhk'),'x')
        if d==0 or k<.35: return q
        iv=r.choice([None,(0,2),(0,4),(1,3),(2,6)])
        if k<.6: return('once',iv,past(d-1))
        if k<.75: return('prev',iv,past(d-1))
        if k<.88: # closed, hence with an unguarded left-hand side
            c=r.randint(0,3); return('since',iv,P(r.choice('cdh'),c),P(r.choice('abfk'),c))
        return('since',iv,('not',P(r.choice('cdh'),'x')),past(0))
    for _ in range(r.choice([1,1,2])):
        trig=P(r.choice('aadhbc'),'x'); cond=[trig]
        if r.random()<.4: g=past(); cond.append(g if r.random()<.5 else ('not',g))
        B=P('b','x');F=P('f','x')
        body=r.choice([B,B,F,P('k','x'),('and',B,F),('ex','y',P('g','x','y')),('ex','y',P('b','y')),P('b',r.randint(0,3)),('and',B,('once',None,F))])
        rules.append(('all','x',('imp',('and',*cond) if len(cond)>1 else trig,('ev',ivb(),body))))
    for _ in range(r.choice([0,1,1,2])):
        k=r.random()
        if k<.6: e=P(r.choice('ck'),'x'); rules.append(('all','x',('imp',('and',e,r.choice([past(2),('not',past(2))])),('not',e))))
        elif k<.85: rules.append(('all','x',('imp',r.choice([P('b','x'),('and',P('h','x'),past())]),P('f','x'))))
        else: rules.append(('all','x',('imp',P('h','x'),('next',None,P('b','x')))))
    log=[];t=0
    for _ in range(r.randint(5,25)):
        t+=r.choice([0,0,1,1,2,3,7]); ev=[]
        for _ in range(r.choice([0,1,1,2,3])):
            e=r.choice('aaabbbcccddffghkk'); ev.append((e,tuple(r.randint(0,3) for _ in range(2 if e=='g' else 1))))
        log.append((t,list(dict.fromkeys(ev)) or [('d',(4,))]))
    log.append((t+30,[('d',(4,))]))
    return rules,log
def wr(p,log): open(p,'w').write(''.join(f'@{t} '+' '.join(f'{n}({", ".join(map(str,a))})' for n,a in ev)+';\n' for t,ev in log))
def run(eng,ef,log,st=None):
    p=subprocess.run(eng.split()+['--program',ef,'--log',log,'--json']+(['--state',st] if st else []),capture_output=True,text=True,timeout=60)
    return None if p.returncode else [json.loads(l) for l in p.stdout.splitlines() if l.startswith('{')]
ev=lambda xs:{(c['name'],tuple(c['args'])) for c in xs or []}
def trace(out,log):
    tr=[];k=0
    for o in out:
        if o.get('proactive'):
            if o.get('cause'): tr.append((o['ts'],frozenset(ev(o['cause'])),'P'))
        else: tr.append((o['ts'],frozenset(set(log[k][1])-ev(o.get('suppress'))|ev(o.get('cause'))),'R')); k+=1
    return tr if k==len(log) else None
def one(seed,pairs):
    rules,log=gen(seed); R=collections.Counter(); notes=[]; env=dict(os.environ,PATH='/usr/bin:'+os.environ['PATH'])
    with tempfile.TemporaryDirectory() as D:
        b=D+'/x'; open(b+'.sig','w').write(SIG); open(b+'.m','w').write('ALWAYS ('+' AND '.join(map(show,rules))+')\n'); wr(b+'.log',log)
        traces=[]
        for tag,(fe,en) in enumerate(pairs):
            ef=f'{b}{tag}.ef'; subprocess.run([fe,'-sig',b+'.sig','-formula',b+'.m','-no-run','-output',ef],env=env,capture_output=True)
            if not os.path.exists(ef): R[tag,'rejected']+=1; continue
            out=run(en,ef,b+'.log'); tr=out and trace(out,log); traces.append(tr)
            if not tr: R[tag,'CRASH']+=1; notes.append((tag,'crash',seed)); continue
            R[tag,'enforced']+=1
            if first_bad(tr,rules): R[tag,'VIOLATED']+=1; notes.append((tag,'violated',seed))
            if '[window' in open(ef).read() : R[tag,'with windows']+=1
            # the same in two runs that share a state
            if '--core' in en: pass # it cannot save its state yet
            else:
             h=len(log)//2; wr(b+'.1',log[:h]); wr(b+'.2',log[h:]); st=f'{b}{tag}.st'
             o1,o2=run(en,ef,b+'.1',st),run(en,ef,b+'.2',st)
             if o1 is None or o2 is None: R[tag,'RESTART CRASH']+=1; notes.append((tag,'restart',seed))
            # what is causable only if needed: an event that the policy never asks for is suppressed or caused
            for i,x in enumerate(tr):
                if x[2]=='P' and x[0]<=tr[-1][0]-10 and not first_bad(tr[:i]+tr[i+1:],rules): R[tag,'needless insertions']+=1
            R[tag,'suppressions']+=sum(len(o.get('suppress') or []) for o in out)
        if len(traces)>1 and all(traces) and traces[0]!=traces[1]: R['traces differ']+=1; notes.append((0,'differs',seed))
    return R,notes
if __name__=='__main__':
    a,n=int(sys.argv[1]),int(sys.argv[2]); x=sys.argv[3:]; pairs=[tuple(x[i:i+2]) for i in range(0,len(x),2)] or [HERE]
    tot=collections.Counter(); N=[]
    with ThreadPoolExecutor(int(os.environ.get('JOBS','3'))) as ex:
        for R,nn in ex.map(lambda s:one(s,pairs),range(a,a+n)): tot.update(R); N+=nn
    for k,v in sorted(tot.items(),key=str): print(k,v)
    for w in('violated','crash','restart','differs'):
        for t in range(len(pairs)):
            l=[s for u,y,s in N if u==t and y==w]
            if l: print(t,w,l[:12])
