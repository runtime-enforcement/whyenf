import Efc.Formula

/-! Alpha-conversion of variables (`convert_vars` in `MFOTL/MFOTL.ml`). The state (the
last index of each name, and the renaming) is threaded exactly as in the OCaml code:
conjuncts and disjuncts are converted from the last to the first, renamings are not
undone at the end of their scope, and a `LET` converts its definition twice (the second time, the result of the first). -/

namespace Efc

/-- Finite maps, as association lists (only lookups and updates are needed). -/
abbrev AMap (α : Type) := List (String × α)

def AMap.find {α} (m : AMap α) (k : String) : Option α := (m.find? (·.1 == k)).map (·.2)
def AMap.set {α} (m : AMap α) (k : String) (a : α) : AMap α := (k, a) :: m.filter (·.1 != k)

namespace Term
partial def subst (v : AMap Term) : Term → Term
  | var x => (v.find x).getD (var x)
  | const d => const d
  | app f ts => app f (ts.map (subst v))
end Term

def substVar (v : AMap Term) (s : String) : Except String String :=
  match v.find s with
  | some (.var z) => .ok z
  | some _ => .error s!"cannot substitute non-variable term for aggregation variable {s}"
  | none => .ok s

namespace Convert

structure St where
  i : AMap Nat
  v : AMap Term

def fresh (st : St) (x : String) : St × String :=
  let (xk, k) := match st.i.find x with
    | some k => (s!"{x}.{k + 1}", k + 1)
    | none => (x, 0)
  ({ i := st.i.set x k, v := st.v.set x (.var xk) }, xk)

abbrev M := StateT St (Except String)

def liftM {α} (x : Except String α) : M α := StateT.lift x

partial def aux (f : Formula) : M Formula := do
  let form : Form Unit ← match f.form with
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
      let (g1, st1) ← (aux g).run a
      set ({ i := st1.i, v := st.v } : St)
      let g' ← aux g1
      let h' ← aux h
      pure (.flet r e vars' g' h')
    | .flet' r e vars g h => do
      let st ← get
      let (a, vars') := vars.foldl (fun (a, acc) (x, ty) =>
        let (a, xk) := fresh a x
        (a, acc ++ [(xk, ty)])) (st, [])
      let (g', st1) ← (aux g).run a
      set ({ i := st1.i, v := st.v } : St)
      let h' ← aux h
      pure (.flet' r e vars' g' h')
    | .agg s op x y g => do
      let st ← get
      let fvs := (fv g).filter (fun z => !(Term.fvList [x] ++ y).contains z)
      let (a, _) := fvs.foldl (fun (a, acc) z => let (a, zk) := fresh a z; (a, acc ++ [zk])) (st, [])
      set ({ i := a.i, v := st.v } : St)
      let g' ← aux g
      let s' ← liftM (substVar st.v s)
      let y' ← liftM (y.mapM (substVar a.v))
      pure (.agg s' op (x.subst a.v) y' g')
    | .top s op x y g => do
      let st ← get
      let fvs := (fv g).filter (fun z => !(Term.fvList x ++ y).contains z)
      let (a, _) := fvs.foldl (fun (a, acc) z => let (a, zk) := fresh a z; (a, acc ++ [zk])) (st, [])
      set ({ i := a.i, v := st.v } : St)
      let g' ← aux g
      let s' ← liftM (s.mapM (substVar st.v))
      let y' ← liftM (y.mapM (substVar a.v))
      pure (.top s' op (x.map (·.subst a.v)) y' g')
    | .neg g => .neg <$> aux g
    | .and s fs => do
      let mut out := []
      for g in fs.reverse do out := (← aux g) :: out
      pure (.and s out)
    | .or s fs => do
      let mut out := []
      for g in fs.reverse do out := (← aux g) :: out
      pure (.or s out)
    | .imp s g h => do let g' ← aux g; let h' ← aux h; pure (.imp s g' h')
    | .exists x g => do
      let (st, xk) := fresh (← get) x
      set st
      pure (.exists xk (← aux g))
    | .forall x g => do
      let (st, xk) := fresh (← get) x
      set st
      pure (.forall xk (← aux g))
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
  return .mk form f.info

end Convert

/-- `convert_vars`. -/
def convertVars (f : Formula) : Except String Formula :=
  (Convert.aux f).run' { i := [], v := [] }

end Efc
