import Efc.Formula

/-! Alpha-conversion of variables (`convert_vars` in `MFOTL/MFOTL.ml`). The state (the
last index of each name, and the renaming) is threaded exactly as in the OCaml code:
conjuncts and disjuncts are converted from the last to the first, renamings are not
undone at the end of their scope, and a `LET` converts its definition twice (the second time, the result of the first). -/

namespace Efc


variable {ν : Type} [VarLike ν]

namespace Term
partial def subst (v : VMap ν (Term ν)) : Term ν → Term ν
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
  i : VMap ν Nat
  v : VMap ν (Term ν)

def fresh (st : St ν) (x : ν) : St ν × ν :=
  let (xk, k) := match st.i.find x with
    | some k => (s!"{VarLike.ident x}.{k + 1}", k + 1)
    | none => (VarLike.ident x, 0)
  let xk := VarLike.replace (VarLike.ofIdent xk) x
  ({ i := st.i.set x k, v := st.v.set x (.var xk) }, xk)

abbrev M (ν : Type) := StateT (St ν) (Except String)

def liftM {α} (x : Except String α) : M ν α := StateT.lift x

partial def aux (f : F ν Unit) : M ν (F ν Unit) := do
  let form : Form ν Unit ← match f.form with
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
      set ({ i := st1.i, v := st.v } : St ν)
      let g' ← aux g1
      let h' ← aux h
      pure (.flet r e vars' g' h')
    | .flet' r e vars g h => do
      let st ← get
      let (a, vars') := vars.foldl (fun (a, acc) (x, ty) =>
        let (a, xk) := fresh a x
        (a, acc ++ [(xk, ty)])) (st, [])
      let (g', st1) ← (aux g).run a
      set ({ i := st1.i, v := st.v } : St ν)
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
  return .mk form f.info

end Convert

/-- `convert_vars`. -/
def convertVars (f : F ν Unit) : Except String (F ν Unit) :=
  (Convert.aux f).run' { i := [], v := [] }

end Efc
