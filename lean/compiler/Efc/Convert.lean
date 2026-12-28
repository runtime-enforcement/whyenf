import Efc.Formula
import Efc.Names

/-! Alpha-conversion of variables (`convert_vars` in `MFOTL/MFOTL.ml`). The state (the
last index of each name, and the renaming) is threaded exactly as in the OCaml code:
conjuncts and disjuncts are converted from the last to the first. But a renaming ends with the scope of its quantifier; the
OCaml code did not undo it, so `h(x) AND EXISTS x. h(x)` got the inner name at both places. And a `LET` converts its definition once; the OCaml code did it twice (the second time, the
result of the first), which only gave its bound variables other names, and doubled the work with each `LET` in a definition. -/

namespace Efc


variable {ν : Type} [VarLike ν]

namespace Term
def subst (v : VMap ν (Term ν)) : Term ν → Term ν
  | var x => (v.find x).getD (var x)
  | const d => const d
  | app f ts => app f (ts.map (subst v))
end Term

def substVar (v : VMap ν (Term ν)) (s : ν) : Except String ν :=
  match v.find s with
  | some (.var z) => .ok (VarLike.replace z s)
  | some _ => .error s!"cannot substitute non-variable term for aggregation variable {VarLike.ident s}"
  | none => .ok s

namespace Convert

structure St (ν : Type) where
  /-- The names of the formula's variables. -/
  used : List String := []
  i : VMap ν Nat
  v : VMap ν (Term ν)
  /-- An aggregation's own variables get new names (`locals`). -/
  own : Bool := false

/-- The name for the variable `x`, bound here: `x`, or `x.1`, `x.2`, … if it was bound before. A variable with a name that the
    compiler uses itself (`EF.ownVar`) is `_x.1_`, `_x.2_`, …, which no other variable becomes. -/
def fresh (st : St ν) (x : ν) : St ν × ν :=
  let own := EF.ownVar (VarLike.ident x)
  let name (n : Nat) := if own then s!"{"_" ++ VarLike.ident x}.{n}_" else s!"{VarLike.ident x}.{n}"
  let (xk, k) := match st.i.find x, own with
    | none, false => (VarLike.ident x, 0)
    | k, _ =>
      let k := k.getD 0
      -- another number if the formula has this name
      let taken (n : Nat) := st.used.contains (EF.san (name n))
      let k := if taken (k + 1) then (((List.range (st.used.length + 2)).map (k + 1 + ·)).find? (!taken ·)).getD (k + 1) else k + 1
      (name k, k)
  let xk := VarLike.replace (VarLike.ofIdent xk) x
  ({ st with i := st.i.set x k, v := st.v.set x (.var xk) }, xk)

abbrev M (ν : Type) := StateT (St ν) (Except String)

def liftM {α} (x : Except String α) : M ν α := StateT.lift x

/-- The state for the body `g` of an aggregation over the terms `ts` with the groups `gs`: its other variables are its own, and get new
names if `own`. (The OCaml code left them as they are, so `(n <- SUM(y; ; h(y))) AND (EXISTS y. w(y))` had one `y`.) -/
def locals (ts : List (Term ν)) (gs : List ν) (g : F ν Unit) (st : St ν) : St ν :=
  let vs := fv g
  if !st.own then { st with i := ((vs.filter (!(Term.fvList ts ++ gs).contains ·)).foldl (fun a z => (fresh a z).1) st).i } else
  ((vs ++ (Term.fvList ts).filter (!vs.contains ·)).filter (!gs.contains ·)).foldl (fun a z => (fresh a z).1) st

mutual
/-- `convert_vars`. -/
def aux : F ν Unit → M ν (F ν Unit)
  | .mk form info => do return .mk (← auxF form) info

def auxF : Form ν Unit → M ν (Form ν Unit)
  | .TT => pure .TT
  | .FF => pure .FF
  | .eqConst x c => do let st ← get; pure (.eqConst (x.subst st.v) c)
  | .pred r ts => do let st ← get; pure (.pred r (ts.map (·.subst st.v)))
  | .pred' r ts g => do
    let st ← get
    let g' ← aux g
    pure (.pred' r (ts.map (·.subst st.v)) g')
  | .flet r e vars g h => do
    let st ← get
    let (a, vars') := vars.foldl (fun (a, acc) (x, ty) =>
      let (a, xk) := fresh a x
      (a, acc ++ [(xk, ty)])) (st, [])
    let (g', st1) ← (aux g).run a
    set ({ st with i := st1.i } : St ν)
    let h' ← aux h
    pure (.flet r e vars' g' h')
  | .flet' r e vars g h => do
    let st ← get
    let (a, vars') := vars.foldl (fun (a, acc) (x, ty) =>
      let (a, xk) := fresh a x
      (a, acc ++ [(xk, ty)])) (st, [])
    let (g', st1) ← (aux g).run a
    set ({ st with i := st1.i } : St ν)
    let h' ← aux h
    pure (.flet' r e vars' g' h')
  | .agg s op x y g => do
    let old ← get
    set (locals [x] y g old)
    let a ← get
    let g' ← aux g
    modify fun st => { st with v := old.v }
    let s' ← liftM (substVar old.v s)
    let y' ← liftM (y.mapM (substVar old.v))
    pure (.agg s' op (x.subst a.v) y' g')
  | .top s op x y g => do
    let old ← get
    set (locals x y g old)
    let a ← get
    let g' ← aux g
    modify fun st => { st with v := old.v }
    let s' ← liftM (s.mapM (substVar old.v))
    let y' ← liftM (y.mapM (substVar old.v))
    pure (.top s' op (x.map (·.subst a.v)) y' g')
  | .neg g => .neg <$> aux g
  | .and s fs => .and s <$> auxL fs
  | .or s fs => .or s <$> auxL fs
  | .imp s g h => do let g' ← aux g; let h' ← aux h; pure (.imp s g' h')
  | .exists x g => do
    let old ← get
    let (st, xk) := fresh old x
    set st
    let g' ← aux g
    modify fun st => { st with v := old.v }
    pure (.exists (VarLike.replace xk x) g')
  | .forall x g => do
    let old ← get
    let (st, xk) := fresh old x
    set st
    let g' ← aux g
    modify fun st => { st with v := old.v }
    pure (.forall (VarLike.replace xk x) g')
  | .prev i g => .prev i <$> aux g
  | .next i g => .next i <$> aux g
  | .once i g => .once i <$> aux g
  | .eventually i g => .eventually i <$> aux g
  | .historically i g => .historically i <$> aux g
  | .always i g => .always i <$> aux g
  | .since s i g h => do let g' ← aux g; let h' ← aux h; pure (.since s i g' h')
  | .until s i g h => do let g' ← aux g; let h' ← aux h; pure (.until s i g' h')
  | .type g ty => (.type · ty) <$> aux g
  | .label s g => .label s <$> aux g

/-- The formulas from the last to the first. -/
def auxL : List (F ν Unit) → M ν (List (F ν Unit))
  | [] => pure []
  | f :: fs => do
    let fs' ← auxL fs
    let f' ← aux f
    return f' :: fs'
end

end Convert

/-- An aggregation's own variables get new names if `own`, or if one of the variables has a name of the compiler. -/
def Convert.start (own : Bool) (f : F ν Unit) : Convert.St ν :=
  let used := (F.allVars f).map fun x => EF.san (VarLike.ident x)
  { used, i := [], v := [], own := own || used.any EF.ownVar }

/-- `convert_vars`. -/
def convertVars (f : F ν Unit) : Except String (F ν Unit) := (Convert.aux f).run' (Convert.start false f)

/-- The same, with new names for the aggregations' own variables. -/
def convertVarsOwn (f : F ν Unit) : Except String (F ν Unit) := (Convert.aux f).run' (Convert.start true f)

end Efc
