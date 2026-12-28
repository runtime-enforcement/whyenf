#!/usr/bin/env python3
# gen.py CALLS OUT: writes the equations (../Example/Computed.lean) from the calls that Dump.lean found; see make.sh.
# The names for the larger terms, and the equations about small functions, are written here by hand.
import re, sys, textwrap
T=open(sys.argv[1]).read()
def norm(s):
    s=re.sub(r'\s+',' ',s).strip()
    s=s.replace('PUnit.unit','()').replace('(Int.ofNat 0)','0')
    s=re.sub(r'UInt8\.ofNat (\d+)',r'\1',s)
    s=s.replace('( ','(').replace('[ ','[')
    return s
calls=[]
for b in T.split('### ')[1:]:
    op,rest=b.split('\n',1)
    if op=='result': res=norm(rest); continue
    a,r=rest.split('\n=\n') if '\n=\n' in rest else rest.split('=\n',1)
    calls.append((op,[norm(x) for x in a.split('\n--') if x.strip()],norm(r)))
sub=[]
def name(n,ty,txt,doc=None):
    t=txt
    for k,_,v,_ in sub:
        t=t.replace('('+v+')',k).replace(v,k)
    sub.append((n,ty,t,doc)); return t
def ap(t):
    for k,_,v,_ in sub: t=t.replace('('+v+')',k).replace(v,k)
    return t
X='[Term.var ("x", Ty.int)]'
sigL=calls[1]
name('fA','TF',f'F.mk (Form.pred "A" {X}) ()','`A(x)`, with the type of `x`')
name('fB','TF',f'F.mk (Form.pred "B" {X}) ()')
name('fT','TF','F.mk Form.TT ()')
name('fE','TF','F.mk (Form.pred "Exists0" []) ()','The let `Exists0` stands for `∃ x. A(x) ∧ ¬ B(x)`.')
name('fS','TF','F.mk (Form.pred "Sup_Exists0" []) ()')
name('fAll','TF','F.mk (Form.always (Interval.U (Span.second 0)) (F.mk (Form.forall ("x", Ty.int) (F.mk (Form.imp Side.N fA fB) ())) ())) ()','The policy, with types.')
name('fEx','TF','F.mk (Form.exists ("x", Ty.int) (F.mk (Form.neg (F.mk (Form.imp Side.N fA fB) ())) ())) ()','`∃ x. ¬ (A(x) → B(x))`')
name('fS0','Efc.Formula','F.mk (Form.always (Interval.U (Span.second 0)) (F.mk (Form.forall "x" (F.mk (Form.imp Side.N (F.mk (Form.pred "A" [Term.var "x"]) ()) (F.mk (Form.pred "B" [Term.var "x"]) ())) ())) ())) ()')
sub[-1]=('tree','',sub[-1][2],None)
name('replays','List NowReplay','[("Exists0", (Span.second 0, false, []), [], some [("x", Ty.int)], fEx)]')
name('cons','List Constr','[Constr.leq "B" (Sup.Obs, Cau.Cau), Constr.geq "B" (Sup.NonObs, Cau.Cau), Constr.geq "Exists0" (Sup.Sup, Cau.NonCau), Constr.leq "Exists0" (Sup.Sup, Cau.NonCau)]')
name('supRecipe','LetRecipe','LetRecipe.mk "Exists0" [] [LetPart.mk (Span.second 0) false [] [] (Sup.Sup, Cau.NonCau) fEx] none')
name('cauRecipe','LetRecipe','LetRecipe.mk "Exists0" [] [LetPart.mk (Span.second 0) false [] [] (Sup.Obs, Cau.Cau) fEx] none')
name('noCau','Err','Err.disj [Err.cast "A" (Sup.Obs, Cau.Cau) (Sup.Obs, Cau.NonCau), Err.cast "B" (Sup.Obs, Cau.Cau) (Sup.Sup, Cau.NonCau)]')
name('causeB','Enf.Clause',f'Clause.mk (Trigger.mk [[fS, fA]] fT) [Effect.cau "B" {X}] []','`Sup_Exists0() ∧ A(x)` causes `B(x)`.')
name('supE','Enf.Clause','Clause.mk (Trigger.mk [] fE) [Effect.cau "Sup_Exists0" []] []','`Exists0()` causes `Sup_Exists0()`.')
name('deriv','Deriv','Deriv.one (Deriv.one (Deriv.pick 1 Deriv.leaf))')
name('sw','Switch','Switch.now (Trigger.mk [[fA]] (F.mk (Form.neg fB) ()))')
name('letD','LetD','LetD.mk "Exists0" none [] fEx fEx (Verdict.impossible noCau) (Verdict.possible [([causeB], Constr.conj cons, deriv)]) (some sw) none none')
D={n:(ty,t,doc) for n,ty,t,doc in sub}
o='''import Proof.New.Example.Eq
import Proof.New.Example.Policy
/-! # What the `partial` functions of the compiler give in the example

The kernel knows nothing about a `partial` function, so what they give is an assumption here (`Computed`): one equation for
each call that the run of the compiler on `policy` makes, with the result written out. `../../../CheckExample.lean`
runs the real functions and compares them with all these equations. That is a test, not a proof. -/
namespace EnfflashVerified.New.Example
open Efc Efc.Enf
set_option linter.unusedVariables false

/-! ## The data -/

def tokens : Array SigParse.Tok := #[.STR "A", .LPA, .STR "x", .COL, .STR "int", .RPA, .STR "B", .LPA, .STR "x", .COL, .STR "int",
  .RPA, .ADD, .EOF]

/-- The signature: the built-ins, `A` and `B`. -/
def sg : Efc.Sig := Sig.initial ++
  [("A", .pred ⟨1, [("x", .const .int)], (.Obs, .NonCau), 0, .Trace⟩), ("B", .pred ⟨1, [("x", .const .int)], (.Obs, .Cau), 0, .Trace⟩)]

/-- What the compiler takes of it. -/
def rsg : Efc.Sig := Pol.readable sg

'''
def wrap(s,ind='  '):
    s=re.sub(r'"[^"]*"',lambda m:m[0].replace(' ','\x01'),s)
    return ('\n'+ind).join(textwrap.wrap(s,118,break_long_words=False,break_on_hyphens=False)).replace('\x01',' ')
for n,ty,t,doc in sub:
    if n=='tree': continue
    if doc: o+=f'/-- {doc} -/\n'
    o+=wrap(f'def {n} : {ty} := {t}')+'\n'
c={}
for op,a,r in calls: c.setdefault(op,[]).append(([ap(x) for x in a],ap(r)))
lm=c['cdgEdges'][0][0][1]
i=lm.index('[("Exists0", TLet.mk'); j=lm.index('] [supE, causeB]')+1
o+='/-- The let of the extraction. -/\n'+wrap('def letMap : AMap TLet := '+lm[i:j])+'\n'
o+=wrap('def tnf : TNFormula := '+(lm[:i]+'letMap'+lm[j:]))+'\n'
o+='''/-- The events that `Exists0` stands for. -/
def smap : SMap := (({} : SMap).insert "Exists0" ["A", "B"]).insert "Exists0_pos" ["A", "B"]

/-- `A` and `B` as the compiler declares them, and the function that `EF.syntheticDecls` gives to `EF.scanSynth`. -/
def decls : List EF.EventDecl := [⟨"A", [.int]⟩, ⟨"B", [.int]⟩]
def register (seen : List (String × List Ty)) (name : String) (args : List TT) : List (String × List Ty) :=
  let s := san name
  if !(decls.any (·.name == s)) && !seen.any (·.1 == s) then seen ++ [(s, args.map EF.termTy)] else seen
def seen : List (String × List Ty) := [("Sup_Exists0", [])]

'''
sx=[]
def P(t): return t if (' ' not in t or t[0] in '[({') and not t.startswith('(some') else f'({t})'
F=[]  # field, statement
F.append(('tokens','SigParse.tokens sigText.toUTF8 0 #[] = .ok tokens'))
F.append(('predSigs','SigParse.predSigs Sig.initial 0 (tokens, 0) = .ok (sg, tokens, 13)'))
words=['"6:always1:U1:s1:0"','"3:all"','"3:imp1:N"','"4:pred"']
for k,(a,r) in enumerate(c['unwords']): F.append((f'unwords{k+1}',f'Pol.unwords.go {words[k]}.toList [] = {r.replace("Except.ok",".ok")}'))
one=lambda op: c[op][0]
F.append(('convertVars',f'Convert.aux tree {P(one("convS")[0][1])} = {one("convS")[1]}'))
F.append(('ofFormula',f'Typing.ofFormula rsg [] (Ctxt.mk [] default 0 0 false) tree = {one("ofFormula")[1]}'))
F.append(('convertVars2',f'Convert.aux fAll {P(one("conv")[0][1])} = {one("conv")[1]}'))
F.append(('convertLets','convertLets [] fAll [] = (fAll, [])'))
F.append(('dropDead','dropDeadRen [] fAll = fAll'))
F.append(('unrollLet','unrollLet true [] fAll false = .ok fAll'))
F.append(('height','height fAll = 4'))
F.append(('notMonitorable','notMonitorable fAll = false'))
doc={'aux1':'No way to cause `Exists0`.','aux2':'`Exists0` is suppressed by causing `B(x)`.','aux3':'The policy is `¬ Exists0()`: suppress it.'}
for k,(a,r) in enumerate(c['aux']):
    F.append((f'aux{k+1}','aux ⟨rsg, Span.second 0, false, []⟩ '+' '.join(P(x) for x in a[1:])+' = '+r))
F.append(('acSimplify','Constr.acSimplify '+P(one('acConstr')[0][0])+' = Constr.conj cons'))
nm=['sA','sT','sE']
S={}
for n_,(a,r) in zip(nm,c['fSexp']): S[n_]=(a[0],r)
S['sX']=(c['tSexp'][0][0][0],c['tSexp'][0][1])
order=['sX','sA','sT','sE']
done=[]
def sap(t):
    for k,v in done: t=t.replace(v,k)
    return t
for n_ in order:
    v=S[n_][1]; o+=wrap(f'def {n_} : Sexp := {sap(v)}')+'\n'; done.append((n_,v))
rs=[(sap(a[0]),r) for a,r in c['render']]
o+='\n'
for n_ in order: F.append(('toSexp'+n_[1:],f'{"Term" if n_=="sX" else "F"}.toSexp {P(S[n_][0])} = {n_}'))
for k,(a,r) in enumerate(rs): F.append((f'render{k+1}',f'Sexp.render ({a}) = {r}'))
F.append(('predMap','predMap letMap = .ok smap'))
for n_,f,v in [('E','fE','["A", "B"]'),('T','fT','[]'),('S','fS','["Sup_Exists0"]'),('A','fA','["A"]')]: F.append(('predicates'+n_,f'predicates smap {f} = {v}'))
for n_ in ['fE','fS','fA','fT']: F.append(('scan'+n_[1:],f'EF.scanSynth register seen {n_} = seen'))
F=[(n+'_eq',x) for n,x in F]; doc={k+'_eq':v for k,v in doc.items()}
o+='/-! ## The equations -/\n\n/-- What the `partial` functions give, for the arguments of the run. -/\nstructure Computed : Prop where\n'
for n_,s in F:
    if n_ in doc: o+=f'  /-- {doc[n_]} -/\n'
    o+='  '+wrap(f'{n_} : {s}','    ')+'\n'
res2=res.replace('Except.ok (','',1)[:-1]
k=res2.index('], [')+1
o+='\n/-- The compiled policy: the program and its tables. -/\n'+wrap(f'def program : List UInt8 × List UInt8 := ({res2[:k]}, {res2[k+2:]})')+'\n'
o+='\nend EnfflashVerified.New.Example\n'
o=re.sub(r'(?<![\w.])(Term|Interval|Sig)\.(?=[a-zA-Z])',r'Efc.\1.',o).replace(':= san name',':= EF.san name')
open(sys.argv[2],'w').write(o)
