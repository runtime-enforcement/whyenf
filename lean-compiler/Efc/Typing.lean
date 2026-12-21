import Efc.Sig

/-! Typing (`MFOTL/ctxt.ml`, the checks of `src/sig.ml` and `src/formula.ml`, and
`src/tyformula.ml`). The context, its union-find included, is threaded as in OCaml. -/

namespace Efc

/-! ### Union-find over type variables (`Ctxt.UnionFind`) -/

inductive Root where
  | nil | named (s : String) | const (t : Ty)
  deriving Inhabited

inductive UEntry where
  | child (k : String) | root (r : Root)
  deriving Inhabited

abbrev UF := AMap UEntry

namespace UF

def ttOfRoot (rkey : String) : Root → TTT
  | .nil => .tvar rkey | .named s => .named s | .const t => .const t

def rootOfTtt : TTT → Root
  | .named s => .named s | .const t => .const t | .tvar _ => .nil

def add (uf : UF) (key : String) (t : TTT) : UF :=
  if (AMap.find uf key).isSome then uf else AMap.set uf key (.root (rootOfTtt t))

partial def repr (uf : UF) (key : String) : UF × String :=
  match AMap.find uf key with
  | some (.child k') =>
    let (uf, root) := repr uf k'
    (AMap.set uf key (.child root), root)
  | _ => (uf, key)

def findT (uf : UF) (key : String) : UF × TTT :=
  let (uf, rkey) := repr uf key
  match AMap.find uf rkey with
  | some (.root r) => (uf, ttOfRoot rkey r)
  | _ => (uf, .tvar key)

def setT (uf : UF) (key : String) (t : TTT) : UF :=
  let (uf, rkey) := repr uf key
  AMap.set uf rkey (.root (rootOfTtt t))

end UF

/-! ### Contexts (`Ctxt.t`) -/

structure Ctxt where
  types : AMap TTT := []
  tvs : UF := []
  nextVar : Nat := 0
  nextTv : Nat := 0
  deriving Inhabited

abbrev TM := Except String

namespace Ctxt

def tttStr : TTT → String
  | .const .int => "int" | .const .str => "string" | .const .float => "float"
  | .named n => n | .tvar v => "'" ++ v

mutual
/-- `unify_tvs`, with the empty `meet`. -/
partial def unifyTvs (t t' : TTT) (tvs : UF) : TM (UF × TTT) :=
  match t, t' with
  | .const a, .const b => if a == b then .ok (tvs, t') else .error s!"type clash: found {tttStr t'}, expected {tttStr t}"
  | .named a, .named b => if a == b then .ok (tvs, t') else .error s!"type clash: found {tttStr t'}, expected {tttStr t}"
  | .tvar tv, _ => do return (← mergeOneTvs tv t' tvs, t')
  | _, .tvar tv' => do return (← mergeOneTvs tv' t tvs, t)
  | _, _ => .error s!"type clash: found {tttStr t'}, expected {tttStr t}"

partial def mergeOneTvs (tv : String) (t' : TTT) (tvs : UF) : TM UF := do
  let (tvs, t) := UF.findT tvs tv
  match t, t' with
  | _, .tvar tv' => union tvs tv tv'
  | .tvar _, _ => return UF.setT tvs tv t'
  | _, _ => return (← unifyTvs t t' tvs).1

partial def union (uf : UF) (k1 k2 : String) : TM UF := do
  let (uf, r1) := UF.repr uf k1
  let (uf, r2) := UF.repr uf k2
  if r1 != r2 then
    match (UF.findT uf r1).2, (UF.findT uf r2).2 with
    | .tvar _, _ => return AMap.set uf r1 (UEntry.child r2)
    | _, .tvar _ => return AMap.set uf r2 (UEntry.child r1)
    | t, t' =>
      let uf := AMap.set uf r2 (UEntry.child r1)
      let (uf, t) ← unifyTvs t t' uf
      return AMap.set uf r1 (UEntry.root (UF.rootOfTtt t))
  else return uf
end

def unify (t t' : TTT) (c : Ctxt) : TM (Ctxt × TTT) := do
  let (tvs, t) ← unifyTvs t t' c.tvs
  return ({ c with tvs }, t)

def mem (c : Ctxt) (v : String) : Bool := (c.types.find v).isSome

def freshVar (c : Ctxt) : Ctxt × String := ({ c with nextVar := c.nextVar + 1 }, s!"~v{c.nextVar}")

def addTv (tv : String) (c : Ctxt) : Ctxt := { c with tvs := UF.add c.tvs tv (.tvar tv) }

def freshTtt (c : Ctxt) : Ctxt × TTT :=
  let tv := s!"t{c.nextTv}"
  (addTv tv { c with nextTv := c.nextTv + 1 }, .tvar tv)

def getTtt (v : String) (c : Ctxt) (default : TTT) : TTT := (c.types.find v).getD default

def getTttExn (v : String) (c : Ctxt) : TM TTT :=
  match c.types.find v with | some t => .ok t | none => .error s!"Not_found: {v}"

def getTt (v : String) (c : Ctxt) (default : Ty) : Ty :=
  match c.types.find v with
  | some (.const t) => t
  | some (.tvar tv) => match (UF.findT c.tvs tv).2 with | .const t => t | _ => default
  | _ => default

def getTtExn (v : String) (c : Ctxt) : TM Ty :=
  match c.types.find v with
  | some (.const t) => .ok t
  | some (.tvar tv) => match (UF.findT c.tvs tv).2 with
    | .const t => .ok t
    | _ => .error s!"cannot find concrete type for variable {v}"
  | _ => .error s!"cannot find concrete type for variable {v}"

def Dom.ty : Dom → Ty | .int _ => .int | .str _ => .str | .float _ => .float

def typeConst (d : Dom) (t : TTT) (c : Ctxt) : TM (Ctxt × TTT) := unify t (.const (Dom.ty d)) c

def typeVar (v : String) (t : TTT) (c : Ctxt) : TM (Ctxt × TTT) :=
  match c.types.find v with
  | none =>
    let tvs := match t with | .tvar tv => UF.add c.tvs tv (.tvar tv) | _ => c.tvs
    .ok ({ c with types := c.types.set v t, tvs }, t)
  | some t' => unify t t' c

def tvsOf : TTT → List String | .tvar tv => [tv] | _ => []

def dedup (xs : List String) : List String :=
  (xs.foldl (fun seen x => if seen.contains x then seen else x :: seen) []).reverse

def convertWithFreshTtts (c : Ctxt) (ts : List TTT) : Ctxt × List TTT :=
  let old := dedup (ts.flatMap tvsOf)
  let (c, news) := old.foldl (fun (c, acc) _ => let (c, t) := freshTtt c; (c, acc ++ [t])) (c, [])
  let ts := (old.zip news).foldl (fun ts (o, n) => ts.map fun t => if t == .tvar o then n else t) ts
  (c, ts)

end Ctxt

/-! ### Checking terms (`Sig.check_*`) -/

namespace Check
open Ctxt

def fold2 {α β γ} (xs : List α) (ys : List β) (init : γ) (f : γ → α → β → TM γ) : TM γ := do
  if xs.length != ys.length then throw "List.fold2_exn: lengths differ"
  (xs.zip ys).foldlM (fun acc (x, y) => f acc x y) init

mutual
partial def checkApp (s : Sig) (c : Ctxt) (f : String) (trms : List (Term String)) (t : TTT) :
    TM (Ctxt × TTT) := do
  let fn ← Sig.unfunc (← s.findExn f)
  let (c, ts) := convertWithFreshTtts c (fn.retTtts ++ fn.argTtts.map (·.2))
  let (ret, args) := (ts.head!, ts.tail)
  let (c, retVar) := freshVar c
  let (c, _) ← typeVar retVar ret c
  let c ← fold2 trms args c fun c trm tt => do return (← checkTerm s c tt trm).1
  typeVar retVar t c

partial def checkTerm (s : Sig) (c : Ctxt) (t : TTT) : Term String → TM (Ctxt × TTT)
  | .var x => typeVar x t c
  | .const d => typeConst d t c
  | .app f ts => checkApp s c f ts t
end

def checkTerms (s : Sig) (c : Ctxt) (p : String) (trms : List (Term String)) : TM (Ctxt × List TTT) := do
  let e ← s.findExn p
  if trms.length == Sig.arity e then
    let ttts := (← Sig.unpred e).argTtts.map (·.2)
    fold2 trms ttts (c, []) fun (c, acc) trm tt => do
      let (c, t) ← checkTerm s c tt trm
      return (c, acc ++ [t])
  else throw s!"arity of {p} is {Sig.arity e}"

def checkTermsTtts (s : Sig) (c : Ctxt) (p : String) (ttts : List TTT) (trms : List (Term String)) :
    TM (Ctxt × List TTT) := do
  if trms.length == ttts.length then
    fold2 trms ttts (c, []) fun (c, acc) trm tt => do
      let (c, t) ← checkTerm s c tt trm
      return (c, acc ++ [t])
  else throw s!"arity of let-bound predicate {p} is {ttts.length}"

def ttOfTermExn (s : Sig) (c : Ctxt) (trm : Term String) : TM Ty := do
  let (c, t) := freshTtt c
  let (_, t) ← checkTerm s c t trm
  match t with
  | .const tt => return tt
  | _ => throw "cannot determine concrete type"

def AggOp.retTt : AggOp → Ty → Option Ty
  | .sum, .int => some .int | .sum, .float => some .float
  | .avg, .int => some .int | .avg, .float => some .float
  | .med, .int => some .int | .med, .float => some .float
  | .cnt, _ => some .int
  | .min, .int => some .int | .min, .float => some .float
  | .max, .int => some .int | .max, .float => some .float
  | .std, .float => some .float
  | .assign, x => some x
  | _, _ => none

/-- `Formula.check_agg`. -/
def checkAgg (sg : Sig) (c : Ctxt) (s : String) (op : AggOp) (x : Term String) (y : List String)
    (f : Formula) : TM (Ctxt × Ty) := do
  let xt ← ttOfTermExn sg c x
  match AggOp.retTt op xt with
  | none => throw "type clash for aggregation operator"
  | some st =>
    let (c, _) ← typeVar s (.const st) c
    let fvf := fv f
    for v in Term.fvList [x] ++ y do
      if !fvf.contains v then throw s!"variable {v} is used in aggregation, but not free"
    return (c, st)

def unconst : TTT → TM Ty
  | .const t => .ok t
  | _ => .error "unconst is undefined"

/-- `Formula.check_top`. -/
def checkTop (sg : Sig) (c : Ctxt) (s : List String) (op : String) (x : List (Term String))
    (y : List String) (f : Formula) : TM (Ctxt × List Ty) := do
  for t in x do let _ ← ttOfTermExn sg c t
  let fn ← Sig.unfunc (← sg.findExn op)
  let c ← fold2 (fn.argTtts.map (·.2)) x c fun c ttt trm => do return (← checkTerm sg c ttt trm).1
  let c ← fold2 fn.retTtts s c fun c ttt v => do return (← typeVar v ttt c).1
  let fvf := fv f
  for v in Term.fvList x ++ y do
    if !fvf.contains v then throw s!"variable {v} is used in aggregation, but not free"
  return (c, ← fn.retTtts.mapM unconst)

end Check

/-! ### Typed formulas (`Tyformula`) -/

/-- `Tterm.TypedVar`. -/
abbrev TVar := String × Ty

def Ty.idx : Ty → Nat | .int => 0 | .str => 1 | .float => 2

instance : VarLike TVar where
  ident := Prod.fst
  lt a b := a.1 < b.1 || (a.1 == b.1 && a.2.idx < b.2.idx)
  toSexp := fun (x, t) => .list [.atom x, ToSexp.toSexp t]
  beq a b := a.1 == b.1 && a.2 == b.2
  ofIdent x := (x, .int)
  replace z x := (z.1, x.2)

abbrev TyFormula := F TVar Unit

namespace Typing
open Ctxt Check

def convertVar (c : Ctxt) (x : String) : TM TVar := do return (x, ← getTtExn x c)

partial def convert (c : Ctxt) : Term String → TM (Term TVar)
  | .var v => .var <$> convertVar c v
  | .const d => .ok (.const d)
  | .app f ts => .app f <$> ts.mapM (convert c)

abbrev LetTypes := AMap (List TTT)

partial def ofFormula (sg : Sig) (f : Formula) (lt : LetTypes) (c : Ctxt) : TM (Ctxt × TyFormula) := do
  let rec go (c : Ctxt) (f : Formula) : TM (Ctxt × TyFormula) := ofFormula sg f lt c
  let (c, form) : Ctxt × Form TVar Unit ← match f.form with
    | .TT => pure (c, .TT)
    | .FF => pure (c, .FF)
    | .eqConst trm d =>
      let (c, _) ← checkTerm sg c (.const (Dom.ty d)) trm
      pure (c, .eqConst (← convert c trm) d)
    | .pred e trms =>
      match lt.find e with
      | some ttts =>
        let (c, _) ← checkTermsTtts sg c e ttts trms
        pure (c, .pred e (← trms.mapM (convert c)))
      | none =>
        let kind := (← Sig.unpred (← sg.findExn e)).kind
        if kind != .Predicate then
          let (c, _) ← checkTerms sg c e trms
          pure (c, .pred e (← trms.mapM (convert c)))
        else
          let (c, _) ← checkTerms sg c e trms
          pure (c, .eqConst (.app e (← trms.mapM (convert c))) (.int 1))
    | .pred' e trms g =>
      let (c, mg) ← go c g
      pure (c, .pred' e (← trms.mapM (convert c)) mg)
    | .flet r e vars g h =>
      let (c, mg) ← go c g
      for (v, tt) in vars do
        match tt with
        | some tt =>
          if c.mem v then
            let tt' ← getTtExn v c
            if tt != tt' then throw s!"Variable {v} in let-bound predicate has a wrong type"
        | none =>
          if !c.mem v then throw s!"Variable {v} in let-bound predicate {r} is unused"
      let varTypes ← vars.mapM fun (v, tt) => match tt with
        | none => getTttExn v c
        | some tt => pure (getTtt v c (.const tt))
      if (lt.find r).isSome then throw s!"duplicate let {r}"
      let (c, mh) ← ofFormula sg h (lt.set r varTypes) c
      let vars' ← vars.mapM fun (v, tt) => match tt with
        | none => do return ((← convertVar c v), none)
        | some tt => pure ((v, getTt v c tt), some tt)
      pure (c, .flet r e vars' mg mh)
    | .flet' r e vars g h =>
      let (c, mg) ← go c g
      let (c, mh) ← go c h
      let vars' ← vars.mapM fun (x, tt) => do return ((← convertVar c x), tt)
      pure (c, .flet' r e vars' mg mh)
    | .agg s op x y g =>
      let (c, mg) ← go c g
      let (c, st) ← checkAgg sg c s op x y g
      pure (c, .agg (s, st) op (← convert c x) (← y.mapM (convertVar c)) mg)
    | .top s op x y g =>
      let (c, mg) ← go c g
      let (c, sts) ← checkTop sg c s op x y g
      if s.length != sts.length then throw "List.zip_exn"
      pure (c, .top (s.zip sts) op (← x.mapM (convert c)) (← y.mapM (convertVar c)) mg)
    | .neg g => let (c, mg) ← go c g; pure (c, .neg mg)
    | .and s fs =>
      let (c, mfs) ← fs.foldlM (fun (c, acc) g => do let (c, mg) ← go c g; return (c, acc ++ [mg])) (c, [])
      pure (c, .and s mfs)
    | .or s fs =>
      let (c, mfs) ← fs.foldlM (fun (c, acc) g => do let (c, mg) ← go c g; return (c, acc ++ [mg])) (c, [])
      pure (c, .or s mfs)
    | .imp s g h => let (c, mg) ← go c g; let (c, mh) ← go c h; pure (c, .imp s mg mh)
    | .exists x g => let (c, mg) ← go c g; pure (c, .exists (x, ← getTtExn x c) mg)
    | .forall x g => let (c, mg) ← go c g; pure (c, .forall (x, ← getTtExn x c) mg)
    | .prev i g => let (c, mg) ← go c g; pure (c, .prev i mg)
    | .next i g => let (c, mg) ← go c g; pure (c, .next i mg)
    | .once i g => let (c, mg) ← go c g; pure (c, .once i mg)
    | .eventually i g => let (c, mg) ← go c g; pure (c, .eventually i mg)
    | .historically i g => let (c, mg) ← go c g; pure (c, .historically i mg)
    | .always i g => let (c, mg) ← go c g; pure (c, .always i mg)
    | .since s i g h => let (c, mg) ← go c g; let (c, mh) ← go c h; pure (c, .since s i mg mh)
    | .until s i g h => let (c, mg) ← go c g; let (c, mh) ← go c h; pure (c, .until s i mg mh)
    | .type g ty => let (c, mg) ← go c g; pure (c, .type mg ty)
    | .label s g => let (c, mg) ← go c g; pure (c, .label s mg)
  return (c, mk form)

end Typing

/-- `Tyformula.of_formula'`. -/
def typeFormula (sg : Sig) (f : Formula) : Except String TyFormula :=
  (·.2) <$> Typing.ofFormula sg f [] {}

end Efc
