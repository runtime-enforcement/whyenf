import Efc.Formula
import Efc.Names

/-! Alpha-conversion of variables (`convert_vars` in `MFOTL/MFOTL.ml`). The state (the
last index of each name, and the renaming) is threaded exactly as in the OCaml code:
conjuncts and disjuncts are converted from the last to the first, renamings are not
undone at the end of their scope. But a `LET` converts its definition once; the OCaml code did it twice (the second time, the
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
  /-- The names of the formula's variables, sanitized. -/
  used : List String := []
  i : VMap ν Nat
  v : VMap ν (Term ν)

def fresh (st : St ν) (x : ν) : St ν × ν :=
  let (xk, k) := match st.i.find x with
    | some k =>
      -- `x.1` is `x_1` in the program: another number if the formula has this name
      let taken (n : Nat) := st.used.contains (EF.san s!"{VarLike.ident x}.{n}")
      let k := if taken (k + 1) then (((List.range (st.used.length + 2)).map (k + 1 + ·)).find? (!taken ·)).getD (k + 1) else k + 1
      (s!"{VarLike.ident x}.{k}", k)
    | none => (VarLike.ident x, 0)
  let xk := VarLike.replace (VarLike.ofIdent xk) x
  ({ st with i := st.i.set x k, v := st.v.set x (.var xk) }, xk)

abbrev M (ν : Type) := StateT (St ν) (Except String)

def liftM {α} (x : Except String α) : M ν α := StateT.lift x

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
    let st ← get
    let fvs := (fv g).filter (fun z => !(Term.fvList [x] ++ y).contains z)
    let (a, _) := fvs.foldl (fun (a, acc) z => let (a, zk) := fresh a z; (a, acc ++ [zk])) (st, [])
    set ({ i := a.i, v := st.v } : St ν)
    let g' ← aux g
    let s' ← liftM (substVar st.v s)
    let y' ← liftM (y.mapM (substVar a.v))
    pure (.agg s' op (x.subst a.v) y' g')
  | .top s op x y g => do
    let st ← get
    let fvs := (fv g).filter (fun z => !(Term.fvList x ++ y).contains z)
    let (a, _) := fvs.foldl (fun (a, acc) z => let (a, zk) := fresh a z; (a, acc ++ [zk])) (st, [])
    set ({ i := a.i, v := st.v } : St ν)
    let g' ← aux g
    let s' ← liftM (s.mapM (substVar st.v))
    let y' ← liftM (y.mapM (substVar a.v))
    pure (.top s' op (x.map (·.subst a.v)) y' g')
  | .neg g => .neg <$> aux g
  | .and s fs => .and s <$> auxL fs
  | .or s fs => .or s <$> auxL fs
  | .imp s g h => do let g' ← aux g; let h' ← aux h; pure (.imp s g' h')
  | .exists x g => do
    let (st, xk) := fresh (← get) x
    set st
    pure (.exists (VarLike.replace xk x) (← aux g))
  | .forall x g => do
    let (st, xk) := fresh (← get) x
    set st
    pure (.forall (VarLike.replace xk x) (← aux g))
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

/-- `convert_vars`. -/
def convertVars (f : F ν Unit) : Except String (F ν Unit) :=
  (Convert.aux f).run' { used := (F.allVars f).map fun x => EF.san (VarLike.ident x), i := [], v := [] }

end Efc
