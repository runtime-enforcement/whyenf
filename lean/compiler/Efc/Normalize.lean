import Efc.Typing
import Efc.Convert
import Efc.Rename

/-! Normalisation (`Lformula.make`, `src/lformula.ml`, and the passes of `MFOTL/MFOTL.ml`
it calls): `push_negs`, `convert_vars`, `convert_lets`, `drop_dead_params`,
`unroll_let`, `push_quants`, `simplify`, `ac_simplify`, then `pull_lets`. -/

namespace Efc

section
variable {ν : Type} [VarLike ν]

abbrev G (ν : Type) := F ν Unit

def dummy (f : Form ν Unit) : G ν := .mk f ()

def Term.isConst : Term ν → Bool | .const _ => true | _ => false
def Term.unconstOpt : Term ν → Option Dom | .const d => some d | _ => none

def Enftype.neg (e : Enftype) : Enftype :=
  let (a, b) := e
  let negCau : Sup := match b, a with
    | .Cau, _ => .Sup
    | .NonCau, .NonObs => .NonObs
    | _, _ => .Obs
  let negSup : Cau := match a with | .Sup => .Cau | _ => .NonCau
  (negCau, negSup)

def isSub (a b : List ν) : Bool := a.all b.contains
def setEq (a b : List ν) : Bool := isSub a b && isSub b a

mutual
/-- `height`. -/
def height : G ν → Nat
  | .mk f _ => heightF f
def heightF : Form ν Unit → Nat
  | .TT | .FF | .eqConst .. | .pred .. => 1
  | .pred' _ _ f | .flet' _ _ _ _ f => height f
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f
  | .historically _ f | .always _ f | .type f _ | .label _ f | .agg _ _ _ _ f | .top _ _ _ _ f => 1 + height f
  | .imp _ f g | .since _ _ f g | .until _ _ f g | .flet _ _ _ f g => max (height f) (height g) + 1
  | .and _ fs | .or _ fs => 1 + heightL 0 fs
/-- `(fs.map height).foldl max m`. -/
def heightL (m : Nat) : List (G ν) → Nat
  | [] => m
  | f :: fs => heightL (max m (height f)) fs
end

mutual
/-- `subst`. -/
def subst (v : VMap ν (Term ν)) : G ν → Except String (G ν)
  | .mk form0 info => do
  let form : Form ν Unit ← match form0 with
    | .TT => pure .TT | .FF => pure .FF
    | .eqConst t c => pure (.eqConst (t.subst v) c)
    | .agg s op t y f => pure (.agg (← substVar v s) op (t.subst v) (← y.mapM (substVar v)) (← subst v f))
    | .top s op t y f => pure (.top (← s.mapM (substVar v)) op (t.map (·.subst v)) (← y.mapM (substVar v)) (← subst v f))
    | .pred r ts => pure (.pred r (ts.map (·.subst v)))
    | .pred' r ts f => pure (.pred' r (ts.map (·.subst v)) (← subst v f))
    | .exists x f => pure (.exists x (← subst (v.remove x) f))
    | .forall x f => pure (.forall x (← subst (v.remove x) f))
    | .flet r e vars f g =>
      let keep (x : ν) := !(vars.map (·.1)).any (VarLike.ident · == VarLike.ident x)
      pure (.flet r e vars f (← subst (v.filter (keep ·.1)) g))
    | .flet' r e vars f g => pure (.flet' r e vars f (← subst v g))
    | .neg f => .neg <$> subst v f
    | .prev i f => .prev i <$> subst v f
    | .once i f => .once i <$> subst v f
    | .historically i f => .historically i <$> subst v f
    | .eventually i f => .eventually i <$> subst v f
    | .always i f => .always i <$> subst v f
    | .next i f => .next i <$> subst v f
    | .and s fs => .and s <$> substList v fs
    | .or s fs => .or s <$> substList v fs
    | .imp s f g => pure (.imp s (← subst v f) (← subst v g))
    | .since s i f g => pure (.since s i (← subst v f) (← subst v g))
    | .until s i f g => pure (.until s i (← subst v f) (← subst v g))
    | .type f ty => (.type · ty) <$> subst v f
    | .label s f => .label s <$> subst v f
  return .mk form info

/-- `fs.mapM (subst v)`. -/
def substList (v : VMap ν (Term ν)) : List (G ν) → Except String (List (G ν))
  | [] => pure []
  | f :: fs => do return (← subst v f) :: (← substList v fs)
end

def zipExn {α β} (xs : List α) (ys : List β) : Except String (List (α × β)) :=
  if xs.length == ys.length then .ok (xs.zip ys) else .error "List.zip_exn: lengths differ"

def substOf (vars : List ν) (trms : List (Term ν)) : Except String (VMap ν (Term ν)) := do
  VMap.ofListExn (← zipExn vars trms)

mutual
/-- `push_negs`. -/
def pushNegs (p : Bool) : G ν → G ν
  | f@(.mk form0 info) =>
  let form : Form ν Unit := match form0 with
    | .TT => if p then .TT else .FF
    | .FF => if p then .FF else .TT
    | .eqConst .. | .pred .. | .pred' .. => if p then f.form else .neg f
    | .flet r e vs g h => .flet r e vs (pushNegs true g) (pushNegs p h)
    | .flet' r e vs g h => .flet' r e vs (pushNegs true g) (pushNegs p h)
    | .agg s op x y g => let form := Form.agg s op x y (pushNegs true g); if p then form else .neg (.mk form g.info)
    | .top s op x y g => let form := Form.top s op x y (pushNegs true g); if p then form else .neg (.mk form g.info)
    | .neg g => (pushNegs (!p) g).form
    | .and s fs => if p then .and s (pushNegsList true fs) else .or s (pushNegsList false fs)
    | .or s fs => if p then .or s (pushNegsList true fs) else .and s (pushNegsList false fs)
    | .imp s g h => if p then .imp s (pushNegs true g) (pushNegs true h) else .and s [pushNegs true g, pushNegs false h]
    | .exists x g => if p then .exists x (pushNegs true g) else .neg (.mk (.exists x (pushNegs true g)) g.info)
    | .forall x g => if p then .forall x (pushNegs true g) else .neg (.mk (.forall x (pushNegs true g)) g.info)
    | .prev i g => let g' := pushNegs true g; if p then .prev i g' else .neg (.mk (.prev i g') g.info)
    | .next i g => let g' := pushNegs true g; if p then .next i g' else .neg (.mk (.next i g') g.info)
    | .once i g => let g' := pushNegs true g; if p then .once i g' else .neg (.mk (.once i g') g.info)
    | .eventually i g => if p then .eventually i (pushNegs true g) else .always i (pushNegs false g)
    -- `historically i g` is `¬once i ¬g` (a `once` table: there is no `historically` switch)
    | .historically i g => if p then .neg (.mk (.once i (pushNegs false g)) g.info) else .once i (pushNegs false g)
    | .always i g => if p then .always i (pushNegs true g) else .eventually i (pushNegs false g)
    | .since s i g h =>
      if p then .since s i (pushNegs true g) (pushNegs true h)
      else .neg (.mk (.since s i (pushNegs true g) (pushNegs true h)) g.info)
    | .until s i g h =>
      if p then .until s i (pushNegs true g) (pushNegs true h)
      else .neg (.mk (.until s i (pushNegs true g) (pushNegs true h)) g.info)
    | .type g ty => if p then .type (pushNegs true g) ty else .type (pushNegs false g) (Enftype.neg ty)
    | .label s g => .label s (pushNegs p g)
  .mk form info

/-- `fs.map (pushNegs p)`. -/
def pushNegsList (p : Bool) : List (G ν) → List (G ν)
  | [] => []
  | f :: fs => pushNegs p f :: pushNegsList p fs
end

mutual
/-- `convert_lets`: the counter map is threaded, the renaming passed down. -/
def convertLets (v : AMap String) : G ν → StateM (AMap Nat) (G ν)
  | .mk form0 info => do
  let fresh (r : String) : StateM (AMap Nat) (String × AMap String) := do
    let i ← get
    let (rk, k) := match i.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)
    set (i.set r k)
    return (rk, v.set r rk)
  let form : Form ν Unit ← match form0 with
    | .TT => pure .TT | .FF => pure .FF
    | .eqConst x c => pure (.eqConst x c)
    | .pred r ts => pure (.pred ((v.find r).getD r) ts)
    | .pred' r ts g => do let g ← convertLets v g; pure (.pred' ((v.find r).getD r) ts g)
    | .flet r e vars g h => do
      let (rk, v) ← fresh r
      let g ← convertLets v g
      let h ← convertLets v h
      pure (.flet rk e vars g h)
    | .flet' r e vars g h => do
      let (rk, v) ← fresh r
      let g ← convertLets v g
      let h ← convertLets v h
      pure (.flet' rk e vars g h)
    | .agg s op x y g => .agg s op x y <$> convertLets v g
    | .top s op x y g => .top s op x y <$> convertLets v g
    | .neg g => .neg <$> convertLets v g
    | .and s fs => .and s <$> convertLetsL v fs
    | .or s fs => .or s <$> convertLetsL v fs
    | .imp s g h => do let g ← convertLets v g; let h ← convertLets v h; pure (.imp s g h)
    | .exists x g => .exists x <$> convertLets v g
    | .forall x g => .forall x <$> convertLets v g
    | .prev i g => .prev i <$> convertLets v g
    | .next i g => .next i <$> convertLets v g
    | .once i g => .once i <$> convertLets v g
    | .eventually i g => .eventually i <$> convertLets v g
    | .historically i g => .historically i <$> convertLets v g
    | .always i g => .always i <$> convertLets v g
    | .since s i g h => do let g ← convertLets v g; let h ← convertLets v h; pure (.since s i g h)
    | .until s i g h => do let g ← convertLets v g; let h ← convertLets v h; pure (.until s i g h)
    | .type g ty => (.type · ty) <$> convertLets v g
    | .label s g => .label s <$> convertLets v g
  return .mk form info
/-- The formulas from the last to the first, the counter map threaded. -/
def convertLetsL (v : AMap String) : List (G ν) → StateM (AMap Nat) (List (G ν))
  | [] => pure []
  | f :: fs => do
    let fs ← convertLetsL v fs
    let f ← convertLets v f
    return f :: fs
end

mutual
/-- `drop_dead_params`. -/
def dropDeadParams (alive : AMap (List Bool)) : G ν → G ν
  | .mk form0 info =>
  let keepOnly {α} (keep : List Bool) (xs : List α) : List α :=
    ((xs.zip (List.range xs.length)).filter fun (_, k) => keep.getD k false).map (·.1)
  let form : Form ν Unit := match form0 with
    | .TT | .FF | .eqConst .. | .pred' .. | .flet' .. => form0
    | .pred r ts => match alive.find r with
      | some keep => .pred r (keepOnly keep ts)
      | none => form0
    | .flet r e vars body g =>
      let body := dropDeadParams alive body
      let keep := if Enftype.isSuppressable e || Enftype.isCausable e then vars.map fun _ => true
        else
          let used := fv body
          vars.map fun (x, _) => used.any (VarLike.ident · == VarLike.ident x)
      .flet r e (keepOnly keep vars) body (dropDeadParams (alive.set r keep) g)
    | .agg s op x y g => .agg s op x y (dropDeadParams alive g)
    | .top s op x y g => .top s op x y (dropDeadParams alive g)
    | .neg g => .neg (dropDeadParams alive g)
    | .and s gs => .and s (dropDeadParamsL alive gs)
    | .or s gs => .or s (dropDeadParamsL alive gs)
    | .imp s g h => .imp s (dropDeadParams alive g) (dropDeadParams alive h)
    | .exists x g => .exists x (dropDeadParams alive g)
    | .forall x g => .forall x (dropDeadParams alive g)
    | .prev i g => .prev i (dropDeadParams alive g)
    | .next i g => .next i (dropDeadParams alive g)
    | .once i g => .once i (dropDeadParams alive g)
    | .eventually i g => .eventually i (dropDeadParams alive g)
    | .historically i g => .historically i (dropDeadParams alive g)
    | .always i g => .always i (dropDeadParams alive g)
    | .since s i g h => .since s i (dropDeadParams alive g) (dropDeadParams alive h)
    | .until s i g h => .until s i (dropDeadParams alive g) (dropDeadParams alive h)
    | .type g ty => .type (dropDeadParams alive g) ty
    | .label s g => .label s (dropDeadParams alive g)
  .mk form info
/-- `fs.map (dropDeadParams alive)`. -/
def dropDeadParamsL (alive : AMap (List Bool)) : List (G ν) → List (G ν)
  | [] => []
  | f :: fs => dropDeadParams alive f :: dropDeadParamsL alive fs
end

mutual
/-- `unroll_let` (`ac`: `acSimplify` the lets' bodies, as the OCaml compiler does; the verified
    mode does not, as `acSimplify` reads a `pred'` as its instance). -/
def unrollLet (moderate : Bool) (v : AMap (Bool × List ν × G ν)) (f : G ν) (ac : Bool := true) :
    Except String (G ν) :=
  match f with
  | .mk form0 info => do
  let isLinear (trms : List (Term ν)) : Bool :=
    !trms.any Term.isConst &&
      (trms.foldl (fun (seen : List (Term ν)) t => if seen.contains t then seen else seen ++ [t]) []).length == trms.length
  let form : Form ν Unit ← match form0 with
    | .TT => pure .TT | .FF => pure .FF
    | .eqConst x c => pure (.eqConst x c)
    | .pred r trms =>
      match v.find r with
      | none => pure (.pred r trms)
      | some (false, vars, e) => pure (.pred' r trms (← subst (← substOf vars trms) e))
      | some (true, vars, e) =>
        if isLinear trms then pure (.pred r trms)
        else pure (.pred' r trms (← subst (← substOf vars trms) e))
    | .flet r e vars g h =>
      let g ← unrollLet moderate v g ac
      let g := if ac then acSimplify g else g
      let v' (b : Bool) := v.set r (b, vars.map (·.1), g)
      if moderate && height g > 1 && isSub (fv g) (vars.map (·.1)) then
        pure (.flet r e vars g (← unrollLet moderate (v' true) h ac))
      else
        pure (.flet' r e vars g (← unrollLet moderate (v' false) h ac))
    | .agg s op x y g => .agg s op x y <$> unrollLet moderate v g ac
    | .top s op x y g => .top s op x y <$> unrollLet moderate v g ac
    | .neg g => .neg <$> unrollLet moderate v g ac
    | .and s fs => .and s <$> unrollLetL moderate v fs ac
    | .or s fs => .or s <$> unrollLetL moderate v fs ac
    | .imp s g h => pure (.imp s (← unrollLet moderate v g ac) (← unrollLet moderate v h ac))
    | .exists x g => .exists x <$> unrollLet moderate v g ac
    | .forall x g => .forall x <$> unrollLet moderate v g ac
    | .prev i g => .prev i <$> unrollLet moderate v g ac
    | .next i g => .next i <$> unrollLet moderate v g ac
    | .once i g => .once i <$> unrollLet moderate v g ac
    | .eventually i g => .eventually i <$> unrollLet moderate v g ac
    | .historically i g => .historically i <$> unrollLet moderate v g ac
    | .always i g => .always i <$> unrollLet moderate v g ac
    | .since s i g h => pure (.since s i (← unrollLet moderate v g ac) (← unrollLet moderate v h ac))
    | .until s i g h => pure (.until s i (← unrollLet moderate v g ac) (← unrollLet moderate v h ac))
    | .type g ty => (.type · ty) <$> unrollLet moderate v g ac
    | .label s g => .label s <$> unrollLet moderate v g ac
    | .pred' .. | .flet' .. => throw "Cannot unroll Predicate' or Let'"
  return .mk form info
/-- `fs.mapM (unrollLet moderate v · ac)`. -/
def unrollLetL (moderate : Bool) (v : AMap (Bool × List ν × G ν)) (fs : List (G ν)) (ac : Bool) :
    Except String (List (G ν)) :=
  match fs with
  | [] => pure []
  | f :: fs => do return (← unrollLet moderate v f ac) :: (← unrollLetL moderate v fs ac)
end

/-! `push_quants` -/

def addQuants (f : Form ν Unit) : List (Bool × ν) → Form ν Unit
  | [] => f
  | (true, x) :: qs => .forall x (dummy (addQuants f qs))
  | (false, x) :: qs => .exists x (dummy (addQuants f qs))

def sortQuants (only : Option Bool) (quants : List (Bool × ν)) (fs : List (G ν)) :
    List (Bool × ν) × List (Bool × ν) :=
  let (g, o, _, _) := quants.foldr (fun (b, x) (glob, one, cont, bOpt) =>
      let bOpt := some (bOpt.getD b)
      if cont && bOpt == some b then
        match (fs.filter fun f => (fv f).contains x).length with
        | 0 => (glob, one, true, bOpt)
        | 1 => (glob, (b, x) :: one, true, bOpt)
        | _ => ((b, x) :: glob, one, true, bOpt)
      else ((b, x) :: glob, one, false, bOpt)) ([], [], true, only)
  (g, o)

mutual
def addRelevantQuants (quants : List (Bool × ν)) (f : G ν) : G ν :=
  let vars := fv f
  pushQuants (quants.filter fun (_, x) => vars.contains x) f
termination_by (sizeOf f, 1)

def pushQuants (quants : List (Bool × ν)) (f : G ν) : G ν :=
  let negq (qs : List (Bool × ν)) := qs.map fun (b, x) => (!b, x)
  match f with
  | .mk form0 info =>
  let form : Form ν Unit := match form0 with
    | .TT | .FF | .eqConst .. | .pred .. | .pred' .. => addQuants form0 quants
    | .flet r e vs g h => .flet r e vs (pushQuants [] g) (pushQuants quants h)
    | .flet' r e vs g h => .flet' r e vs (pushQuants [] g) (pushQuants quants h)
    | .agg s op x y g => addQuants (.agg s op x y (pushQuants [] g)) quants
    | .top s op x y g => addQuants (.top s op x y (pushQuants [] g)) quants
    | .neg g => .neg (pushQuants (negq quants) g)
    | .and s fs =>
      let (glob, one) := sortQuants none quants fs
      addQuants (.and s (fs.attach.map fun ⟨g, _⟩ => addRelevantQuants one g)) glob
    | .or s fs =>
      let (glob, one) := sortQuants none quants fs
      addQuants (.or s (fs.attach.map fun ⟨g, _⟩ => addRelevantQuants one g)) glob
    | .imp s g h =>
      let (glob, one) := sortQuants none quants [g, h]
      addQuants (.imp s (addRelevantQuants (negq one) g) (addRelevantQuants one h)) glob
    | .exists x g => (pushQuants (quants ++ [(false, x)]) g).form
    | .forall x g => (pushQuants (quants ++ [(true, x)]) g).form
    | .prev i g =>
      let (_, one) := sortQuants (some false) quants [g]
      addQuants (.prev i (addRelevantQuants one g)) quants
    | .next i g => addQuants (.next i (pushQuants [] g)) quants
    | .once i g =>
      let (_, one) := sortQuants (some false) quants [g]
      addQuants (.once i (addRelevantQuants one g)) quants
    | .eventually i g => addQuants (.eventually i (pushQuants [] g)) quants
    | .historically i g =>
      let (_, one) := sortQuants (some true) quants [g]
      addQuants (.historically i (addRelevantQuants one g)) quants
    | .always i g => addQuants (.always i (pushQuants [] g)) quants
    | .since s i g h => addQuants (.since s i (pushQuants [] g) (pushQuants [] h)) quants
    | .until s i g h => addQuants (.until s i (pushQuants [] g) (pushQuants [] h)) quants
    | .type g ty => .type (pushQuants quants g) ty
    | .label s g => .label s (pushQuants quants g)
  .mk form info
termination_by (sizeOf f, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; simp_wf; omega)
    | (apply Prod.Lex.left; simp_wf
       have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; omega)
end

mutual
/-- `simplify`. -/
def simplify : G ν → G ν
  | .mk form0 info =>
  let form : Form ν Unit := match form0 with
    | .TT => .TT | .FF => .FF
    | .eqConst x v => match x.unconstOpt with
      | some d => if Dom.beq v d then .TT else .FF
      | none => .eqConst x v
    | .pred e t => .pred e t
    | .pred' e t g => .pred' e t (simplify g)
    | .flet r e vs g h => .flet r e vs (simplify g) (simplify h)
    | .flet' r e vs g h => .flet' r e vs (simplify g) (simplify h)
    | .agg s op x y g => .agg s op x y (simplify g)
    | .top s op x y g => .top s op x y (simplify g)
    | .neg g => .neg (simplify g)
    | .and s fs => .and s (simplifyL fs)
    | .or s fs => .or s (simplifyL fs)
    | .imp s g h => .imp s (simplify g) (simplify h)
    | .exists x g => .exists x (simplify g)
    | .forall x g => .forall x (simplify g)
    | .prev i g => .prev i (simplify g)
    | .next i g => .next i (simplify g)
    | .once i g => .once i (simplify g)
    | .eventually i g => .eventually i (simplify g)
    | .historically i g => .historically i (simplify g)
    | .always i g => .always i (simplify g)
    | .since s i g h => .since s i (simplify g) (simplify h)
    | .until s i g h => .until s i (simplify g) (simplify h)
    | .type g ty => .type (simplify g) ty
    | .label s g => .label s (simplify g)
  .mk form info
/-- `fs.map simplify`. -/
def simplifyL : List (G ν) → List (G ν)
  | [] => []
  | f :: fs => simplify f :: simplifyL fs
end

/-! `pull_lets` (`src/lformula.ml`) -/

structure LetDef (ν : Type) where
  name : String
  enftype : Option Enftype
  args : List (ν × Option Ty)
  body : G ν
  origin : G ν

instance : ToSexp (LetDef ν) where
  toSexp le := .list [.atom le.name, toSexp le.enftype, .list (le.args.map fun (x, t) => .list [toSexp x, toSexp t]),
    toSexp le.body, toSexp le.origin]

def allExists : G ν → List ν × List (G ν)
  | .mk (.exists x g) _ => let (xs, fs) := allExists g; (x :: xs, g :: fs)
  | _ => ([], [])

def allForall (h : G ν) : List ν × G ν := match h with
  | .mk (.forall y g) _ => let (ys, b) := allForall g; (y :: ys, b)
  | _ => ([], h)

def addBackExists (f : G ν) (xs : List ν) (fs : List (G ν)) : G ν :=
  (xs.zip fs).foldr (fun (x, f') f => .mk (.exists x f) f'.info) f

abbrev PM (ν : Type) := StateT Nat (Except String)

mutual
/-- The names of the events that occur free (not bound by a let). -/
def F.freeEv : F ν Unit → List String
  | .mk f _ => Form.freeEv f
def Form.freeEv : Form ν Unit → List String
  | .TT | .FF | .eqConst .. => []
  | .pred e _ => [e]
  | .pred' e _ f => e :: F.freeEv f
  | .flet e _ _ f g | .flet' e _ _ f g => F.freeEv f ++ (F.freeEv g).filter (· != e)
  | .imp _ f g | .since _ _ f g | .until _ _ f g => F.freeEv f ++ F.freeEv g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.freeEv f
  | .and _ fs | .or _ fs => F.freeEvL fs
def F.freeEvL : List (F ν Unit) → List String
  | [] => []
  | f :: fs => F.freeEv f ++ F.freeEvL fs
end

mutual
/-- The names and arities of the lets (`flet`, `flet'`) of the formula. -/
def F.letArs {ι : Type} : F ν ι → List (String × Nat)
  | .mk f _ => Form.letArs f
def Form.letArs {ι : Type} : Form ν ι → List (String × Nat)
  | .TT | .FF | .eqConst .. | .pred .. => []
  | .pred' _ _ f => F.letArs f
  | .flet e _ vs f g | .flet' e _ vs f g => (e, vs.length) :: (F.letArs f ++ F.letArs g)
  | .imp _ f g | .since _ _ f g | .until _ _ f g => F.letArs f ++ F.letArs g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.letArs f
  | .and _ fs | .or _ fs => F.letArsL fs
def F.letArsL {ι : Type} : List (F ν ι) → List (String × Nat)
  | [] => []
  | f :: fs => F.letArs f ++ F.letArsL fs
end

mutual
/-- The names of the lets (`flet`, `flet'`) of the formula. -/
def F.letNames {ι : Type} : F ν ι → List String
  | .mk f _ => Form.letNames f
def Form.letNames {ι : Type} : Form ν ι → List String
  | .TT | .FF | .eqConst .. | .pred .. => []
  | .pred' _ _ f => F.letNames f
  | .flet e _ _ f g | .flet' e _ _ f g => e :: (F.letNames f ++ F.letNames g)
  | .imp _ f g | .since _ _ f g | .until _ _ f g => F.letNames f ++ F.letNames g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.letNames f
  | .and _ fs | .or _ fs => F.letNamesL fs
def F.letNamesL {ι : Type} : List (F ν ι) → List String
  | [] => []
  | f :: fs => F.letNames f ++ F.letNamesL fs
end

/-- A variable or a constant: a term that a valuation defined on its variables evaluates. -/
def Term.isAtom : Term ν → Bool
  | .var _ | .const _ => true
  | .app .. => false

mutual
/-- Every application in the term has an arity of `FA` (its function's, as the semantics must
    give it). -/
def Term.arOk (FA : List (String × Nat)) : Term ν → Bool
  | .var _ | .const _ => true
  | .app f ts => FA.contains (f, ts.length) && Term.arOkL FA ts
def Term.arOkL (FA : List (String × Nat)) : List (Term ν) → Bool
  | [] => true
  | t :: ts => Term.arOk FA t && Term.arOkL FA ts
end

mutual
/-- The applications of a term, with their numbers of arguments. -/
def Term.funArs : Term ν → List (String × Nat)
  | .var _ | .const _ => []
  | .app f ts => (f, ts.length) :: Term.funArsL ts
def Term.funArsL : List (Term ν) → List (String × Nat)
  | [] => []
  | t :: ts => Term.funArs t ++ Term.funArsL ts
end

/-- An event whose arguments are variables or constants. -/
def F.isAtomPred : G ν → Bool
  | .mk (.pred _ ts) _ => ts.all Term.isAtom
  | _ => false

/-- `a` with the terms `ts` (variables or constants) for `vars`. -/
def subAtom (vars : List ν) (a : G ν) (ts : List (Term ν)) : Except String (Form ν Unit) :=
  if ts.all Term.isAtom then do return (← subst (← substOf vars ts) a).form
  else throw "an inlined let is used with a term that is not a variable or a constant"

mutual
/-- The let `e(vars)` with body `a` inlined in `f`: each `e(ts)` is `a` with `ts` for `vars`
    (as `pullLets` does through its map, but before pulling `f`). -/
def subE (e : String) (vars : List ν) (a : G ν) : G ν → Except String (G ν)
  | .mk form i => do
    let form : Form ν Unit ← match form with
      | .pred r ts => if r == e then subAtom vars a ts else pure (.pred r ts)
      | .TT => pure .TT
      | .FF => pure .FF
      | .eqConst t c => pure (.eqConst t c)
      | .pred' r ts f => pure (.pred' r ts (← subE e vars a f))
      | .flet r ty vs f g => pure (.flet r ty vs (← subE e vars a f) (← if r == e then pure g else subE e vars a g))
      | .flet' r ty vs f g => pure (.flet' r ty vs (← subE e vars a f) (← if r == e then pure g else subE e vars a g))
      | .agg s op t y f => pure (.agg s op t y (← subE e vars a f))
      | .top s op t y f => pure (.top s op t y (← subE e vars a f))
      | .neg f => pure (.neg (← subE e vars a f))
      | .and s fs => pure (.and s (← subEL e vars a fs))
      | .or s fs => pure (.or s (← subEL e vars a fs))
      | .imp s f g => pure (.imp s (← subE e vars a f) (← subE e vars a g))
      | .exists x f => pure (.exists x (← subE e vars a f))
      | .forall x f => pure (.forall x (← subE e vars a f))
      | .prev itv f => pure (.prev itv (← subE e vars a f))
      | .next itv f => pure (.next itv (← subE e vars a f))
      | .once itv f => pure (.once itv (← subE e vars a f))
      | .eventually itv f => pure (.eventually itv (← subE e vars a f))
      | .historically itv f => pure (.historically itv (← subE e vars a f))
      | .always itv f => pure (.always itv (← subE e vars a f))
      | .since s itv f g => pure (.since s itv (← subE e vars a f) (← subE e vars a g))
      | .until s itv f g => pure (.until s itv (← subE e vars a f) (← subE e vars a g))
      | .type f ty => pure (.type (← subE e vars a f) ty)
      | .label l f => pure (.label l (← subE e vars a f))
    return .mk form i

def subEL (e : String) (vars : List ν) (a : G ν) : List (G ν) → Except String (List (G ν))
  | [] => pure []
  | f :: fs => do return (← subE e vars a f) :: (← subEL e vars a fs)
end

/-- `pull_lets`, with at most `fuel` nested calls (it fails when they run out). With `sub`, a
    let that it inlines is substituted in the rest of the formula (`subE`) instead of being kept
    in its map: the proof's version, checked to give the same output (`pullChecks`). -/
def pullLetsF : Nat → Bool → AMap (List ν × G ν) → G ν → PM ν (List (LetDef ν) × G ν)
  | 0, _, _, _ => throw "pullLets: out of fuel"
  | fuel + 1, sub, m, form => do
  let go := pullLetsF fuel sub m
  let lift (n : String) (le : List (LetDef ν)) (fvs : List ν) (body : Form ν Unit) (origin : G ν) :
      PM ν (List (LetDef ν) × G ν) := do
    let i ← get
    set (i + 1)
    let e := n ++ toString i
    return (le ++ [{ name := e, enftype := none, args := fvs.map (·, none), body := dummy body, origin }],
      dummy (.pred e (fvs.map .var)))
  match form.form with
  | .pred r trms =>
    match m.find r with
    | none => return ([], form)
    | some (vars, e) => return ([], ← StateT.lift (subst (← StateT.lift (substOf vars trms)) e))
  | .TT | .FF | .eqConst .. => return ([], form)
  | .pred' _ _ f | .flet' _ _ _ _ f | .type f _ => go f
  | .flet e enftype vars f0 g =>
    let (letsf, f) ← go f0
    if Enftype.isSuppressable enftype || Enftype.isCausable enftype || height f > 1 then
      let (letsg, g) ← go g
      return (letsf ++ { name := e, enftype := some enftype, args := vars, body := f, origin := f } :: letsg, g)
    else if sub then
      if !F.isAtomPred f then throw "an inlined let's pulled body is not an event of variables and constants"
      if !setEq (fv f) (vars.map (·.1)) then throw "an inlined let's body does not use exactly its parameters"
      if (F.freeEv f).contains e || (F.letNames g).contains e then throw "an inlined let's name occurs in its body or is bound again"
      if !(F.freeEv f).all fun r => (F.freeEv f0).contains r || letsf.any (·.name == r) then
        throw "an inlined let's pulled body reads a name that is not of its body or its lets"
      if (F.letNames g).any fun r => (F.freeEv f).contains r || letsf.any (·.name == r) then
        throw "a let after an inlined one has the name of an event or a let of its body"
      let g ← StateT.lift (subE e (vars.map (·.1)) f g)
      let (letsg, g) ← pullLetsF fuel sub m g
      return (letsf ++ letsg, g)
    else
      let (letsg, g) ← pullLetsF fuel sub (m.set e (vars.map (·.1), f)) g
      return (letsf ++ letsg, g)
  | .neg f => let (l, f) ← go f; return (l, dummy (.neg f))
  | .exists x f | .forall x f =>
    if !(fv f).contains x then go f
    else match form.form with
    | .exists .. =>
      let (xs, fs) := allExists form
      let (lets, f) ← go fs.getLast!
      let i ← get
      set (i + 1)
      let e := "Exists" ++ toString i
      let fvs := fv form
      let g := addBackExists f xs fs
      return (lets ++ [{ name := e, enftype := none, args := fvs.map (·, none), body := .mk g.form f.info, origin := form }],
        dummy (.pred e (fvs.map .var)))
    | _ =>
      let (xs, body) := allForall (dummy (.forall x f))
      let ex := xs.foldr (fun y g => dummy (.exists y g)) (dummy (.neg body))
      go (dummy (.neg ex))
  | .prev itv f =>
    let (lets, f) ← go f
    lift "Prev" lets (fv f) (.prev itv f) form
  | .once itv f =>
    let (lets, f) ← go f
    lift "Once" lets (fv f) (.once itv f) form
  | .agg s op x y f =>
    let fvs := fv form
    let (lets, f) ← go f
    lift "Agg" lets fvs (.agg s op x y f) form
  | .top s op x y f =>
    let fvs := fv form
    let (lets, f) ← go f
    lift "Top" lets fvs (.top s op x y f) form
  | .next itv f => let (l, f) ← go f; return (l, dummy (.next itv f))
  | .eventually itv f => let (l, f) ← go f; return (l, dummy (.eventually itv f))
  | .historically itv f =>
    let (lets, f) ← go f
    lift "Historically" lets (fv f) (.historically itv f) form
  | .always itv f => let (l, f) ← go f; return (l, dummy (.always itv f))
  | .since s itv f g =>
      let (letsf, f) ← go f
      let (letsg, g) ← go g
      if !setEq (fv f) (fv g) then throw "operands of S with different free variables"
      let fvs := (fv f).filter (fv g).contains
      let i ← get
      set (i + 1)
      let e := "Since" ++ toString i
      return (letsf ++ letsg ++ [{ name := e, enftype := none, args := fvs.map (·, none), body := dummy (.since s itv f g), origin := form }], dummy (.pred e (fvs.map .var)))
  | .until s itv f g =>
    let (letsf, f) ← go f
    let (letsg, g) ← go g
    return (letsf ++ letsg, dummy (.until s itv f g))
  | .and s fs =>
    let (lets, fs) ← fs.foldrM (fun f (lets, fs) => do let (l, f) ← go f; return (l ++ lets, f :: fs)) ([], [])
    return (lets, dummy (.and s fs))
  | .or s fs =>
    let (lets, fs) ← fs.foldrM (fun f (lets, fs) => do let (l, f) ← go f; return (l ++ lets, f :: fs)) ([], [])
    return (lets, dummy (.or s fs))
  | .imp s f g =>
    let (letsf, f) ← go f
    let (letsg, g) ← go g
    return (letsf ++ letsg, dummy (.imp s f g))
  | .label s f => let (l, f) ← go f; return (l, dummy (.label s f))

/-- `Lformula.pull_lets`: the lets of the formula, and the formula they leave. -/
def pullLets (sub : Bool) (m : AMap (List ν × G ν)) (form : G ν) : PM ν (List (LetDef ν) × G ν) :=
  pullLetsF (1000 + 16 * height form) sub m form

/-- `pullLets` as the compiler runs it: substituting the lets it inlines (the run the proof
    covers) when that run succeeds, and otherwise keeping them in its map. The names it makes are new:
    neither in the formula nor in `evs`. -/
def pullLetsRun (evs : List String) (form : G ν) : Except String (List (LetDef ν) × G ν) :=
  let n := EF.startAt (evs ++ fNames form)
  match (pullLets true [] form).run' n with
  | .ok r => .ok r
  | .error _ => (pullLets false [] form).run' n

/-- `pullLets`' rewriting of `S` with `fixSince`, as a pass before it: `f S g` with `fv f ⊄ fv g`
    and a full interval is `◆g ∧ ¬((¬g ∨ ¬◆x) S x)` with `x = ¬f ∧ ¬g ∧ ●◆g`, and `f S_I g`
    with `fv g ⊄ fv f` is `(f ∨ ¬◆g) S_I g`. -/
def fixSA (f g : G ν) : G ν :=
  let onceG := dummy (.once Interval.full g)
  let neg (h : G ν) := dummy (.neg h)
  let x := dummy (.and .N [neg f, neg g, dummy (.prev Interval.full onceG)])
  dummy (.and .N [onceG, neg (dummy (.since .N Interval.full
    (dummy (.or .N [neg g, dummy (.neg (dummy (.once Interval.full x)))])) x))])

mutual
/-- `fixSince` as a pass. -/
def fixS : G ν → G ν
  | .mk form i =>
    match form with
    | .since s itv f g =>
      let f := fixS f
      let g := fixS g
      if itv.isFull && !isSub (fv f) (fv g) then fixSA f g
      else if !isSub (fv g) (fv f) then
        dummy (.since s itv (dummy (.or .N [f, dummy (.neg (dummy (.once Interval.full g)))])) g)
      else .mk (.since s itv f g) i
    | .TT => .mk .TT i
    | .FF => .mk .FF i
    | .eqConst t c => .mk (.eqConst t c) i
    | .pred r ts => .mk (.pred r ts) i
    | .pred' r ts f => .mk (.pred' r ts (fixS f)) i
    | .flet r e vs f g => .mk (.flet r e vs (fixS f) (fixS g)) i
    | .flet' r e vs f g => .mk (.flet' r e vs (fixS f) (fixS g)) i
    | .agg s op t y f => .mk (.agg s op t y (fixS f)) i
    | .top s op t y f => .mk (.top s op t y (fixS f)) i
    | .neg f => .mk (.neg (fixS f)) i
    | .and s fs => .mk (.and s (fixSL fs)) i
    | .or s fs => .mk (.or s (fixSL fs)) i
    | .imp s f g => .mk (.imp s (fixS f) (fixS g)) i
    | .exists x f => .mk (.exists x (fixS f)) i
    | .forall x f => .mk (.forall x (fixS f)) i
    | .prev itv f => .mk (.prev itv (fixS f)) i
    | .next itv f => .mk (.next itv (fixS f)) i
    | .once itv f => .mk (.once itv (fixS f)) i
    | .eventually itv f => .mk (.eventually itv (fixS f)) i
    | .historically itv f => .mk (.historically itv (fixS f)) i
    | .always itv f => .mk (.always itv (fixS f)) i
    | .until s itv f g => .mk (.until s itv (fixS f) (fixS g)) i
    | .type f ty => .mk (.type (fixS f) ty) i
    | .label l f => .mk (.label l (fixS f)) i

def fixSL : List (G ν) → List (G ν)
  | [] => []
  | f :: fs => fixS f :: fixSL fs
end

/-- `fixS` if `fixSince`. -/
def fixIf (fixSince : Bool) (f : G ν) : G ν := if fixSince then fixS f else f

/-- The result of `Lformula.make`. -/
structure LFormula (ν : Type) where
  lets : List (LetDef ν)
  formula : G ν
  origin : G ν

instance : ToSexp (LFormula ν) where
  toSexp lf := .list [toSexp lf.lets, toSexp lf.formula]

/-- A full `□` dropped. -/
def stripOne (f : G ν) : G ν :=
  match f.form with
  | .always itv g => if itv.isFull then g else f
  | _ => f

mutual
/-- The last step of `lformula`: a full `□` dropped, at the top or in a conjunction, however nested. -/
def stripAlways : G ν → G ν
  | .mk (.and s fs) u => .mk (.and s (stripAlwaysL fs)) u
  | f => stripOne f
def stripAlwaysL : List (G ν) → List (G ν)
  | [] => []
  | f :: fs => stripAlways f :: stripAlwaysL fs
end

mutual
/-- **The formula `pullLets` reads**: `pred'` is its body (the instance `unrollLet` made of its
    let), `flet'` its continuation. -/
def Form.inl : Form ν Unit → Form ν Unit
  | .pred' _ _ b => (F.inl b).form
  | .flet' _ _ _ _ h => (F.inl h).form
  | .flet n ty vs f g => .flet n ty vs (F.inl f) (F.inl g)
  | .agg s op x y f => .agg s op x y (F.inl f)
  | .top s op x y f => .top s op x y (F.inl f)
  | .neg f => .neg (F.inl f)
  | .and s fs => .and s (F.inlList fs)
  | .or s fs => .or s (F.inlList fs)
  | .imp s f g => .imp s (F.inl f) (F.inl g)
  | .exists x f => .exists x (F.inl f)
  | .forall x f => .forall x (F.inl f)
  | .prev i f => .prev i (F.inl f)
  | .next i f => .next i (F.inl f)
  | .once i f => .once i (F.inl f)
  | .eventually i f => .eventually i (F.inl f)
  | .historically i f => .historically i (F.inl f)
  | .always i f => .always i (F.inl f)
  | .since s i f g => .since s i (F.inl f) (F.inl g)
  | .until s i f g => .until s i (F.inl f) (F.inl g)
  | .type f ty => .type (F.inl f) ty
  | .label s f => .label s (F.inl f)
  | f => f
def F.inl : F ν Unit → F ν Unit
  | .mk f i => .mk (Form.inl f) i
def F.inlList : List (F ν Unit) → List (F ν Unit)
  | [] => []
  | f :: fs => F.inl f :: F.inlList fs
end

/-- The elements of `xs` whose position `keep` marks. -/
def keepOnly {α : Type} : List Bool → List α → List α
  | b :: k, x :: xs => if b then x :: keepOnly k xs else keepOnly k xs
  | _, _ => []

/-- The name a let gets when `dropDeadRen` drops some of its parameters. -/
def ddName (r : String) : String := r ++ "_dd"

mutual
/-- **`dropDeadParams` with renaming** (the verified fragment): a let that loses parameters is
    renamed (`ddName`), so that the input's let keeps its arity and the program's let, of fewer
    parameters, has a name of its own. `alive` maps a let in scope to its new name and the
    parameters it keeps. -/
def dropDeadRen (alive : AMap (String × List Bool)) : G ν → G ν
  | .mk form0 info =>
  let form : Form ν Unit := match form0 with
    | .TT | .FF | .eqConst .. | .pred' .. | .flet' .. => form0
    | .pred r ts => match alive.find r with
      | some (r', keep) => .pred r' (keepOnly keep ts)
      | none => form0
    | .flet r e vars body g =>
      let body := dropDeadRen alive body
      let keep := if Enftype.isSuppressable e || Enftype.isCausable e then vars.map fun _ => true
        else
          let used := fv body
          vars.map fun (x, _) => used.any (VarLike.ident · == VarLike.ident x)
      if keep.all id then .flet r e vars body (dropDeadRen (alive.set r (r, keep)) g)
      else .flet (ddName r) e (keepOnly keep vars) body (dropDeadRen (alive.set r (ddName r, keep)) g)
    | .agg s op x y g => .agg s op x y (dropDeadRen alive g)
    | .top s op x y g => .top s op x y (dropDeadRen alive g)
    | .neg g => .neg (dropDeadRen alive g)
    | .and s gs => .and s (dropDeadRenL alive gs)
    | .or s gs => .or s (dropDeadRenL alive gs)
    | .imp s g h => .imp s (dropDeadRen alive g) (dropDeadRen alive h)
    | .exists x g => .exists x (dropDeadRen alive g)
    | .forall x g => .forall x (dropDeadRen alive g)
    | .prev i g => .prev i (dropDeadRen alive g)
    | .next i g => .next i (dropDeadRen alive g)
    | .once i g => .once i (dropDeadRen alive g)
    | .eventually i g => .eventually i (dropDeadRen alive g)
    | .historically i g => .historically i (dropDeadRen alive g)
    | .always i g => .always i (dropDeadRen alive g)
    | .since s i g h => .since s i (dropDeadRen alive g) (dropDeadRen alive h)
    | .until s i g h => .until s i (dropDeadRen alive g) (dropDeadRen alive h)
    | .type g ty => .type (dropDeadRen alive g) ty
    | .label s g => .label s (dropDeadRen alive g)
  .mk form info
/-- `fs.map (dropDeadRen alive)`. -/
def dropDeadRenL (alive : AMap (String × List Bool)) : List (G ν) → List (G ν)
  | [] => []
  | f :: fs => dropDeadRen alive f :: dropDeadRenL alive fs
end

/-- The parameters a let keeps (`dropDeadRen`): all if it is causable or suppressable, else those
    free in its body `f'` (as `dropDeadRen` gives it). -/
def ddKeep (e : Enftype) (vars : List (ν × Option Ty)) (f' : G ν) : List Bool :=
  vars.map fun p => Enftype.isSuppressable e || Enftype.isCausable e || (fv f').any (VarLike.ident · == VarLike.ident p.1)

mutual
/-- **`b` is `a` with dead let parameters dropped** (the check of `dropDeadRen`, on formulas
    without types, `pred'` and `flet'`): equal but for the lets of `env` (a let in scope: its name
    in `b` and the parameters it keeps), whose uses keep those arguments; a let keeps the
    parameters `ddKeep` gives and is renamed (`ddName`) if it loses some; a let body has its free
    variables among its parameters, and an aggregation's body keeps its free variables. -/
def ddRel (env : AMap (String × List Bool)) : G ν → G ν → Bool
  | .mk f _, .mk f' _ => ddForm env f f'

def ddForm (env : AMap (String × List Bool)) : Form ν Unit → Form ν Unit → Bool
  | .TT, .TT | .FF, .FF => true
  | .eqConst t c, .eqConst t' c' => t == t' && c == c'
  | .pred r ts, .pred r' ts' => match env.find r with
    | some (n, k) => r' == n && ts.length == k.length && ts' == keepOnly k ts &&
      (keepOnly (k.map (!·)) ts).all Term.isAtom
    | none => r' == r && ts' == ts
  | .flet r e vs f g, .flet r' e' vs' f' g' =>
    let k := ddKeep e vs f'
    e == e' && ddRel env f f' && isSub (fv f) (vs.map (·.1)) && nodupB (vs.map (·.1)) &&
      if k.all id then r' == r && vs' == vs && ddRel (env.set r (r, k)) g g'
      else r' == ddName r && vs' == keepOnly k vs && ddRel (env.set r (ddName r, k)) g g'
  | .agg s op x y f, .agg s' op' x' y' f' =>
    s == s' && op == op' && x == x' && y == y' && ddRel env f f' && isSub (fv f) (fv f') && isSub (fv f') (fv f)
  | .top s op x y f, .top s' op' x' y' f' =>
    s == s' && op == op' && x == x' && y == y' && ddRel env f f' && isSub (fv f) (fv f') && isSub (fv f') (fv f)
  | .neg f, .neg f' => ddRel env f f'
  | .and s fs, .and s' fs' | .or s fs, .or s' fs' => s == s' && ddRelL env fs fs'
  | .imp s f g, .imp s' f' g' => s == s' && ddRel env f f' && ddRel env g g'
  | .exists x f, .exists x' f' | .forall x f, .forall x' f' => x == x' && ddRel env f f'
  | .prev i f, .prev i' f' | .next i f, .next i' f' | .once i f, .once i' f'
  | .eventually i f, .eventually i' f' | .historically i f, .historically i' f'
  | .always i f, .always i' f' => i == i' && ddRel env f f'
  | .since s i f g, .since s' i' f' g' | .until s i f g, .until s' i' f' g' =>
    s == s' && i == i' && ddRel env f f' && ddRel env g g'
  | .type f ty, .type f' ty' => ty == ty' && ddRel env f f'
  | .label l f, .label l' f' => l == l' && ddRel env f f'
  | _, _ => false

def ddRelL (env : AMap (String × List Bool)) : List (G ν) → List (G ν) → Bool
  | [], [] => true
  | f :: fs, f' :: fs' => ddRel env f f' && ddRelL env fs fs'
  | _, _ => false
end

/-- `dropDeadParams` if `drop` (as the OCaml compiler always does), else `dropDeadRen` (the
    verified fragment, `Fragment.build`), which renames the lets that lose parameters. -/
def dropDead (drop : Bool) (f : G ν) : G ν := if drop then dropDeadParams [] f else dropDeadRen [] f

/-- A constant formula (`⊤` or `⊥`). -/
def constOf : Form ν Unit → Option Bool
  | .TT => some true
  | .FF => some false
  | _ => none

def ofConst (b : Bool) : Form ν Unit := if b then .TT else .FF

/-- The environment of a let's scope: the let `r` with the folded body `g'` and the parameters
    `vs` gives its value to its uses if it is `⊥`, or `⊤` without parameters. -/
def cfoldEnv {α : Type} (env : AMap Bool) (r : String) (g' : Form ν Unit) (vs : List α) : AMap Bool :=
  match constOf g' with
  | some false => env.set r false
  | some true => if vs.isEmpty then env.set r true else env.filter (·.1 != r)
  | none => env.filter (·.1 != r)

mutual
/-- **Constant folding** (the verified mode's simplification): a let whose body is `⊤` or `⊥`
    (after folding) gives its value to its uses, and `⊤`/`⊥` propagate through the connectives,
    quantifiers and the temporal operators where the value follows (not into aggregations, whose
    bodies keep their free variables). -/
def cfold (env : AMap Bool) : G ν → G ν
  | .mk f u => .mk (cfoldForm env f) u
def cfoldForm (env : AMap Bool) : Form ν Unit → Form ν Unit
  | .pred r ts => match env.find r with
    | some false => .FF
    | some true => if ts.isEmpty then .TT else .pred r ts
    | none => .pred r ts
  | .flet r e vs g h =>
    let g' := cfold env g
    .flet r e vs g' (cfold (cfoldEnv env r g'.form vs) h)
  | .neg g =>
    let g' := cfold env g
    match constOf g'.form with
    | some b => ofConst (!b)
    | none => .neg g'
  | .and s fs =>
    let fs' := cfoldList env fs
    if fs'.any (fun g => constOf g.form == some false) then .FF
    else match fs'.filter (fun g => constOf g.form != some true) with
      | [] => .TT
      | [g] => g.form
      | gs => .and s gs
  | .or s fs =>
    let fs' := cfoldList env fs
    if fs'.any (fun g => constOf g.form == some true) then .TT
    else match fs'.filter (fun g => constOf g.form != some false) with
      | [] => .FF
      | [g] => g.form
      | gs => .or s gs
  | .exists x g =>
    let g' := cfold env g
    if constOf g'.form == some false then .FF else .exists x g'
  | .forall x g =>
    let g' := cfold env g
    if constOf g'.form == some true then .TT else .forall x g'
  | .imp s g h => .imp s (cfold env g) (cfold env h)
  | .prev i g => .prev i (cfold env g)
  | .next i g => .next i (cfold env g)
  | .once i g =>
    let g' := cfold env g
    if constOf g'.form == some false then .FF else .once i g'
  | .eventually i g =>
    let g' := cfold env g
    if constOf g'.form == some false then .FF else .eventually i g'
  | .historically i g => .historically i (cfold env g)
  | .always i g => .always i (cfold env g)
  | .since s i g h =>
    let h' := cfold env h
    if constOf h'.form == some false then .FF else .since s i (cfold env g) h'
  | .until s i g h =>
    let h' := cfold env h
    if constOf h'.form == some false then .FF else .until s i (cfold env g) h'
  | .type g ty => .type (cfold env g) ty
  | .label l g => .label l (cfold env g)
  | f => f
def cfoldList (env : AMap Bool) : List (G ν) → List (G ν)
  | [] => []
  | g :: gs => cfold env g :: cfoldList env gs
end

/-- The formula before `pull_lets`. -/
def prepull (moderate : Bool) (f : G ν) (n : Nat := 8) (drop : Bool := true) : Except String (G ν) := do
  let passes : List (G ν → Except String (G ν)) :=
    [fun f => pure (pushNegs true f), convertVars, fun f => pure ((convertLets [] f).run' []),
     fun f => pure (dropDead drop f), unrollLet moderate [], fun f => pure (pushQuants [] f),
     fun f => pure (simplify f), fun f => pure (acSimplify f)]
  (passes.take n).foldlM (fun f p => p f) f


mutual
/-- `pushQuants` inside the instances of `pred'` too (the verified mode), so that an instance
    stays the instance of its let's body, which `pushQuants` pushes. -/
def pushInst : G ν → G ν
  | .mk f u => .mk (pushInstForm f) u
def pushInstForm : Form ν Unit → Form ν Unit
  | .pred' r ts b => .pred' r ts (pushQuants [] (pushInst b))
  | .flet r e vs g h => .flet r e vs (pushInst g) (pushInst h)
  | .flet' r e vs g h => .flet' r e vs (pushInst g) (pushInst h)
  | .agg s op x y g => .agg s op x y (pushInst g)
  | .top s op x y g => .top s op x y (pushInst g)
  | .neg g => .neg (pushInst g)
  | .and s fs => .and s (pushInstList fs)
  | .or s fs => .or s (pushInstList fs)
  | .imp s g h => .imp s (pushInst g) (pushInst h)
  | .exists x g => .exists x (pushInst g)
  | .forall x g => .forall x (pushInst g)
  | .prev i g => .prev i (pushInst g)
  | .next i g => .next i (pushInst g)
  | .once i g => .once i (pushInst g)
  | .eventually i g => .eventually i (pushInst g)
  | .historically i g => .historically i (pushInst g)
  | .always i g => .always i (pushInst g)
  | .since s i g h => .since s i (pushInst g) (pushInst h)
  | .until s i g h => .until s i (pushInst g) (pushInst h)
  | .type g ty => .type (pushInst g) ty
  | .label l g => .label l (pushInst g)
  | f => f
def pushInstList : List (G ν) → List (G ν)
  | [] => []
  | g :: gs => pushInst g :: pushInstList gs
end

/-- `pushQuants`, and in the verified mode (`drop = false`) also inside the instances. -/
def pushQ (drop : Bool) (f : G ν) : G ν := if drop then pushQuants [] f else pushInst (pushQuants [] f)

mutual
/-- `acSimplify` on the maximal plain parts (no let, aggregation or instance in them): the
    verified mode's `acSimplify`, which keeps the lets and aggregations where they are and does
    not enter aggregations (whose meaning depends on the body's exact free variables). -/
def acPlain : G ν → G ν
  | .mk form u => if Form.plain form then acSimplify (.mk form u) else .mk (acPlainForm form) u
def acPlainForm : Form ν Unit → Form ν Unit
  | .flet r e vs g h => .flet r e vs (acPlain g) (acPlain h)
  | .neg g => .neg (acPlain g)
  | .and s gs => .and s (acPlainList gs)
  | .or s gs => .or s (acPlainList gs)
  | .imp s g h => .imp s (acPlain g) (acPlain h)
  | .exists x g => .exists x (acPlain g)
  | .forall x g => .forall x (acPlain g)
  | .prev i g => .prev i (acPlain g)
  | .next i g => .next i (acPlain g)
  | .once i g => .once i (acPlain g)
  | .eventually i g => .eventually i (acPlain g)
  | .historically i g => .historically i (acPlain g)
  | .always i g => .always i (acPlain g)
  | .since s i g h => .since s i (acPlain g) (acPlain h)
  | .until s i g h => .until s i (acPlain g) (acPlain h)
  | .type g ty => .type (acPlain g) ty
  | .label l g => .label l (acPlain g)
  | f => f
def acPlainList : List (G ν) → List (G ν)
  | [] => []
  | g :: gs => acPlain g :: acPlainList gs
end

/-- The verified mode's simplification (`drop = false`), before `unrollLet` (no `pred'` yet):
    constant folding, then `acSimplify` on the plain parts (`acPlain`). The OCaml mode
    simplifies later. -/
def vsimp (drop : Bool) (f : G ν) : G ν := if drop then f else acPlain (cfold [] f)

/-- `acSimplify` (`b`), or nothing: the verified mode does not simplify, as `acSimplify` reads
    a `pred'` as its instance (it looks through `pred'`), which the checks do not. -/
def acIf (b : Bool) (f : G ν) : G ν := if b then acSimplify f else f
/-- `acSimplify ∘ simplify` (`b`), or nothing. -/
def simpIf (b : Bool) (f : G ν) : G ν := if b then acSimplify (simplify f) else f

/-- `Lformula.make` (`drop`: run `dropDeadParams`; `unrollLet` is always moderate, as in the OCaml
    compiler). -/
def lformula (fixSince drop : Bool) (f : G ν) (evs : List String := []) : Except String (LFormula ν) := do
  let origin := f
  let f := pushNegs true f
  let f ← convertVars f
  let f := (convertLets [] f).run' []
  let f := dropDead drop f
  let f := vsimp drop f
  let f ← unrollLet true [] f drop
  let f := simpIf drop (pushQ drop f)
  let (lets, f) ← pullLetsRun evs (F.inl (fixIf fixSince f))
  let f := acIf drop f
  let lets := lets.map fun le => { le with body := acIf drop le.body }
  let f := stripAlways f
  return { lets, formula := f, origin }

end

end Efc

namespace Efc

section
variable {ν μ : Type}

mutual
/-- The formula the spec reads (`Spec/Formula.lean`): `pred'` is `pred`, `flet'` is `flet`. -/
def Form.spec : Form ν Unit → Form ν Unit
  | .pred' p ts _ => .pred p ts
  | .flet' n ty vs f g => .flet n ty vs (F.spec f) (F.spec g)
  | .flet n ty vs f g => .flet n ty vs (F.spec f) (F.spec g)
  | .agg s op x y f => .agg s op x y (F.spec f)
  | .top s op x y f => .top s op x y (F.spec f)
  | .neg f => .neg (F.spec f)
  | .and s fs => .and s (F.specList fs)
  | .or s fs => .or s (F.specList fs)
  | .imp s f g => .imp s (F.spec f) (F.spec g)
  | .exists x f => .exists x (F.spec f)
  | .forall x f => .forall x (F.spec f)
  | .prev i f => .prev i (F.spec f)
  | .next i f => .next i (F.spec f)
  | .once i f => .once i (F.spec f)
  | .eventually i f => .eventually i (F.spec f)
  | .historically i f => .historically i (F.spec f)
  | .always i f => .always i (F.spec f)
  | .since s i f g => .since s i (F.spec f) (F.spec g)
  | .until s i f g => .until s i (F.spec f) (F.spec g)
  | .type f ty => .type (F.spec f) ty
  | .label s f => .label s (F.spec f)
  | f => f
def F.spec : F ν Unit → F ν Unit
  | .mk f i => .mk (Form.spec f) i
def F.specList : List (F ν Unit) → List (F ν Unit)
  | [] => []
  | f :: fs => F.spec f :: F.specList fs
end
end

/-- A pass kept the meaning, as the fragment checks it: its result is α-equivalent to its input,
    without types, `pred'` and `flet'`. -/
def passOk (a b : TyFormula) : Bool := F.alpha [] (F.spec (erase a)) (F.spec (erase b))

/-- One pass over `xs`, with `acc` the variables seen, one per name: `none` if a name has two
    types. -/
def typesOf (acc : List TVar) : List TVar → Option (List TVar)
  | [] => some acc
  | x :: xs => match acc.find? (·.1 == x.1) with
    | some y => if y.2 == x.2 then typesOf acc xs else none
    | none => typesOf (x :: acc) xs

/-- The names of the variables have one type each. -/
def oneTypeEach (f : TyFormula) : Bool := (typesOf [] (F.allVars f)).isSome

mutual
/-- `pred'` or `flet'` occurs. -/
def F.hasPrime : F ν Unit → Bool
  | .mk f _ => Form.hasPrime f
def Form.hasPrime : Form ν Unit → Bool
  | .pred' .. | .flet' .. => true
  | .TT | .FF | .eqConst .. | .pred .. => false
  | .flet _ _ _ f g | .imp _ f g | .since _ _ f g | .until _ _ f g => F.hasPrime f || F.hasPrime g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.hasPrime f
  | .and _ fs | .or _ fs => F.hasPrimeL fs
def F.hasPrimeL : List (F ν Unit) → Bool
  | [] => false
  | f :: fs => F.hasPrime f || F.hasPrimeL fs
end

/-- **`dropDeadRen` kept the meaning**, as the fragment checks it: `ddRel` on the formulas without
    types, `pred'` and `flet'`; the free variables of `a` free in `b`; in `a`, lets of distinct names, no `pred'` or `flet'` (nor in `b`),
    and no event named as a let's new name (`ddName`); the lets of `b` named as one of `a` or as
    its new name. -/
def dropOk (a b : TyFormula) : Bool :=
  let a' := F.spec (erase a)
  let b' := F.spec (erase b)
  ddRel [] a' b' && isSub (fv a') (fv b') && nodupB (F.letNames a') && !F.hasPrime a' && !F.hasPrime b' &&
    (F.letNames a').all (fun r => (fNames a').contains r && !(fNames a').contains (ddName r)) &&
    (F.letNames b').all fun n => (F.letNames a').contains n || (F.letNames a').any (fun r => ddName r == n)

mutual
/-- An aggregation occurs. -/
def F.hasAgg : F ν Unit → Bool
  | .mk f _ => Form.hasAgg f
def Form.hasAgg : Form ν Unit → Bool
  | .agg .. | .top .. => true
  | .TT | .FF | .eqConst .. | .pred .. => false
  | .pred' _ _ f => F.hasAgg f
  | .flet _ _ _ f g | .flet' _ _ _ f g | .imp _ f g | .since _ _ f g | .until _ _ f g => F.hasAgg f || F.hasAgg g
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.hasAgg f
  | .and _ fs | .or _ fs => F.hasAggL fs
def F.hasAggL : List (F ν Unit) → Bool
  | [] => false
  | f :: fs => F.hasAgg f || F.hasAggL fs
end

mutual
/-- The number of `flet`s. -/
def F.fletCount : F ν Unit → Nat
  | .mk f _ => Form.fletCount f
def Form.fletCount : Form ν Unit → Nat
  | .TT | .FF | .eqConst .. | .pred .. => 0
  | .pred' _ _ f => F.fletCount f
  | .flet _ _ _ f g => F.fletCount f + F.fletCount g + 1
  | .flet' _ _ _ f g | .imp _ f g | .since _ _ f g | .until _ _ f g => F.fletCount f + F.fletCount g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.fletCount f
  | .and _ fs | .or _ fs => F.fletCountL fs
def F.fletCountL : List (F ν Unit) → Nat
  | [] => 0
  | f :: fs => F.fletCount f + F.fletCountL fs
end


section
variable {ν ι : Type} [VarLike ν]

mutual
/-- The variables bound by `∃`/`∀` in `f`, outside aggregations and lets. -/
def bvF : F ν ι → List ν
  | .mk form _ => bvForm form

def bvForm : Form ν ι → List ν
  | .exists x f | .forall x f => x :: bvF f
  | .neg f | .prev _ f | .once _ f | .historically _ f | .eventually _ f | .always _ f | .next _ f
  | .type f _ | .label _ f => bvF f
  | .and _ fs | .or _ fs => bvFs fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => bvF f ++ bvF g
  | _ => []

def bvFs : List (F ν ι) → List ν
  | [] => []
  | f :: fs => bvF f ++ bvFs fs
end

/-- No variable of `a` has the name of one of `b`. -/
def apartV (a b : List ν) : Bool := a.all fun x => !b.any fun y => VarLike.ident y == VarLike.ident x

/-- Neither formula binds a variable that the other has. -/
def sepF (f g : F ν ι) : Bool := apartV (bvF f) (fv g ++ bvF g) && apartV (bvF g) (fv f ++ bvF f)

mutual
/-- Every bound variable is bound once and occurs only where it is bound (outside aggregations
    and lets). -/
def uniqF : F ν ι → Bool
  | .mk form _ => uniqForm form

def uniqForm : Form ν ι → Bool
  | .exists x f | .forall x f => apartV [x] (bvF f) && uniqF f
  | .neg f | .prev _ f | .once _ f | .historically _ f | .eventually _ f | .always _ f | .next _ f
  | .type f _ | .label _ f => uniqF f
  | .and _ fs | .or _ fs => uniqFs fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => uniqF f && uniqF g && sepF f g
  | _ => true

def uniqFs : List (F ν ι) → Bool
  | [] => true
  | f :: fs => uniqF f && uniqFs fs && fs.all (sepF f)
end
end

/-- An instance `pred' r ts b`, for the let `r(vars) = g` it is in, read without types: the
    arguments are variables and constants, the let body (read as `pullLets` reads it, `F.inl`) has
    no aggregation or let, its free variables are parameters and it binds none of the arguments'
    variables, and the body `b`, with the arguments' variables free, as `pullLets` reads it, is α-equivalent with `g` at `ts`. -/
def instOk (FA : List (String × Nat)) (vars : List TVar) (g : TyFormula) (ts : List (Term TVar)) (b : TyFormula) :
    Bool :=
  let g := erase (F.inl g)
  let ts := Term.mapVList Prod.fst ts
  let xs := vars.map (·.1)
  ts.all (Term.arOk FA) && g.plain && (fv g).all xs.contains &&
    (bvF g).all (fun z => !(Term.fvList ts).contains z) &&
    isSub (fv (erase (F.inl b))) (Term.fvList ts) &&
    match substOf xs ts >>= fun m => subst m g with
    | .ok b' => F.alpha [] (F.spec b') (F.spec (erase (F.inl b)))
    | .error _ => false

/-- The variables `instOk` reads: those that must be numbered apart. -/
def instVars (vars : List TVar) (g : TyFormula) (ts : List (Term TVar)) (b : TyFormula) : List String :=
  let g := erase (F.inl g)
  let ts := Term.mapVList Prod.fst ts
  vars.map (·.1) ++ F.allVars g ++ Term.fvList ts ++ Term.allVarsL ts ++ F.allVars (erase (F.inl b)) ++
    F.allVars (F.spec (erase (F.inl b))) ++
    match substOf (vars.map (·.1)) ts >>= fun m => subst m g with
    | .ok b' => F.allVars (F.spec b')
    | .error _ => []

mutual
/-- **Every `pred'` is an instance of its let** (`instOk`), with the lets in scope `env` (name,
    whether `unrollLet` dropped it (`flet'`), parameters, body): no `pred` reads a dropped let, a
    let's name is not read by its body or by the bodies of the lets in scope, and no let is bound
    again in its own scope (`scope`; without it only for the message). (An instance has copies of the lets in its let's body: the names of all
    lets need not be distinct.) -/
def F.primeOk (FA : List (String × Nat)) (env : List (String × Bool × List TVar × TyFormula)) (f : TyFormula) (scope : Bool := true) : Bool :=
  match f with
  | .mk form _ => match form with
    | .pred' r ts b =>
      match env.find? (·.1 == r) with
      | some (_, _, vars, g) => instOk FA vars g ts b
      | none => false
    | .pred r _ => !((env.find? (·.1 == r)).any (·.2.1))
    | .flet' r _ vs g h => F.primeOk FA env g scope && isSub (fv g) (fv (F.inl g)) && ((r, true, vs.map (·.1), g) :: env).all
        (fun p => !(fNames (F.inl p.2.2.2)).contains r) && !(scope && (F.letNames h).contains r) && F.primeOk FA ((r, true, vs.map (·.1), g) :: env) h scope
    | .flet r _ vs g h => F.primeOk FA env g scope && isSub (fv g) (fv (F.inl g)) && ((r, false, vs.map (·.1), g) :: env).all
        (fun p => !(fNames (F.inl p.2.2.2)).contains r) && !(scope && (F.letNames h).contains r) && F.primeOk FA ((r, false, vs.map (·.1), g) :: env) h scope
    | .TT | .FF | .eqConst .. => true
    | .agg _ _ _ _ f | .top _ _ _ _ f => F.primeOk FA env f scope && isSub (fv f) (fv (F.inl f))
    | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
    | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.primeOk FA env f scope
    | .imp _ f g | .since _ _ f g | .until _ _ f g => F.primeOk FA env f scope && F.primeOk FA env g scope
    | .and _ fs | .or _ fs => F.primeOkL FA env fs scope
def F.primeOkL (FA : List (String × Nat)) (env : List (String × Bool × List TVar × TyFormula)) (fs : List TyFormula) (scope : Bool := true) : Bool :=
  match fs with
  | [] => true
  | f :: fs => F.primeOk FA env f scope && F.primeOkL FA env fs scope
end

mutual
/-- The applications in the arguments of the `pred'` (`instOk` reads them), with their numbers
    of arguments. -/
def F.primeFuns : TyFormula → List (String × Nat)
  | .mk form _ => match form with
    | .pred' _ ts b => Term.funArsL (Term.mapVList Prod.fst ts) ++ F.primeFuns b
    | .TT | .FF | .eqConst .. | .pred .. => []
    | .flet' _ _ _ g h | .flet _ _ _ g h | .imp _ g h | .since _ _ g h | .until _ _ g h =>
      F.primeFuns g ++ F.primeFuns h
    | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
    | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.primeFuns f
    | .and _ fs | .or _ fs => F.primeFunsL fs
def F.primeFunsL : List TyFormula → List (String × Nat)
  | [] => []
  | f :: fs => F.primeFuns f ++ F.primeFunsL fs
end

mutual
/-- The variables of the instances (`instVars`), with the lets in scope `env` as for `F.primeOk`. -/
def F.primeVars (env : List (String × Bool × List TVar × TyFormula)) : TyFormula → List String
  | .mk form _ => match form with
    | .pred' r ts b =>
      match env.find? (·.1 == r) with
      | some (_, _, vars, g) => instVars vars g ts b
      | none => []
    | .flet' r _ vs g h => F.primeVars env g ++ (F.allVars (F.inl g)).map (·.1) ++
        F.primeVars ((r, true, vs.map (·.1), g) :: env) h
    | .flet r _ vs g h => F.primeVars env g ++ (F.allVars (F.inl g)).map (·.1) ++
        F.primeVars ((r, false, vs.map (·.1), g) :: env) h
    | .TT | .FF | .eqConst .. | .pred .. => []
    -- the bodies of lets and aggregations, inlined: their free variables are read (`isSub`)
    | .agg _ _ _ _ f | .top _ _ _ _ f => F.primeVars env f ++ (F.allVars (F.inl f)).map (·.1)
    | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
    | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => F.primeVars env f
    | .imp _ f g | .since _ _ f g | .until _ _ f g => F.primeVars env f ++ F.primeVars env g
    | .and _ fs | .or _ fs => F.primeVarsL env fs
def F.primeVarsL (env : List (String × Bool × List TVar × TyFormula)) : List TyFormula → List String
  | [] => []
  | f :: fs => F.primeVars env f ++ F.primeVarsL env fs
end

/-- Debugging: why `instOk` fails. -/
def instWhy (vars : List TVar) (g : TyFormula) (ts : List (Term TVar)) (b : TyFormula) : String :=
  let g := erase (F.inl g)
  let ts := Term.mapVList Prod.fst ts
  let xs := vars.map (·.1)
  if !g.plain then "body not plain"
  else if !(fv g).all xs.contains then "body fv not params"
  else if !(bvF g).all (fun z => !(Term.fvList ts).contains z) then "body binds an argument variable"
  else if !isSub (fv (erase (F.inl b))) (Term.fvList ts) then
    s!"instance fv {fv (erase (F.inl b))} vs args {Term.fvList ts}"
  else match substOf xs ts >>= fun m => subst m g with
    | .ok b' => if F.alpha [] (F.spec b') (F.spec (erase (F.inl b))) then "ok" else
        s!"not alpha\nSUBST {Sexp.render (F.spec b').toSexp}\nINST {Sexp.render (F.spec (erase (F.inl b))).toSexp}"
    | .error e => s!"subst error {e}"

mutual
/-- Debugging: the first `pred'` that `F.primeOk` refuses. -/
def F.primeWhy (env : List (String × Bool × List TVar × TyFormula)) : TyFormula → Option String
  | .mk f _ => Form.primeWhy env f
def Form.primeWhy (env : List (String × Bool × List TVar × TyFormula)) (f : Form TVar Unit) : Option String :=
  match f with
  | .pred' r ts b =>
    match env.find? (·.1 == r) with
    | some (_, _, vars, g) => if instOk (Term.funArsL (Term.mapVList Prod.fst ts)) vars g ts b then F.primeWhy env b
      else some s!"{r}: {instWhy vars g ts b}"
    | none => some s!"{r}: not in scope"
  | .pred r _ => if (env.find? (·.1 == r)).any (·.2.1) then some s!"{r}: pred of a dropped let" else none
  | .flet' r _ vs g h | .flet r _ vs g h =>
    let d := match f with | .flet' .. => true | _ => false
    let env' := (r, d, vs.map (·.1), g) :: env
    match F.primeWhy env g with
    | some w => some w
    | none => if !(env'.all fun p => !(fNames (F.inl p.2.2.2)).contains r) then some s!"{r}: name read by a body"
      else F.primeWhy env' h
  | .TT | .FF | .eqConst .. => none
  | .agg _ _ _ _ g | .top _ _ _ _ g | .neg g | .exists _ g | .forall _ g | .prev _ g | .next _ g
  | .once _ g | .eventually _ g | .historically _ g | .always _ g | .type g _ | .label _ g => F.primeWhy env g
  | .imp _ g h | .since _ _ g h | .until _ _ g h => (F.primeWhy env g).or (F.primeWhy env h)
  | .and _ fs | .or _ fs => F.primeWhyL env fs
/-- `fs.findSome? (F.primeWhy env)`. -/
def F.primeWhyL (env : List (String × Bool × List TVar × TyFormula)) : List TyFormula → Option String
  | [] => none
  | f :: fs => (F.primeWhy env f).or (F.primeWhyL env fs)
end

/-- The checks of the verified fragment on `pullLets` (after `fixSince`, no `pred'`/`flet'`
    (aggregations are lifted to lets), a closed formula, lets of distinct names, its run that
    substitutes the lets it inlines (`subE`, the run `lformula` takes when it succeeds) succeeds and
    keeps lets of distinct names that are not those of events) and on the `acSimplify` after it. -/
def pullChecks (fixSince drop : Bool) (f7 : TyFormula) (evs : List String) : Except String Unit := do
  let f7 := fixIf fixSince f7
  let FA := (F.primeFuns f7).eraseDups
  if !nodupB (FA.map (·.1)) then throw "a function is applied to two numbers of arguments"
  if !F.primeOk FA [] f7 then
    -- no policy text should reach the first: `convertLets` gives distinct names (its new names have a dot, no name in a policy has one)
    throw (if F.primeOk FA [] f7 (scope := false) then "a let is bound again in its own scope" else "a pred' is not an instance of its let")
  if !(fv f7).isEmpty then throw "the formula has free variables before pullLets"
  if (F.letNames f7).any (F.freeEv f7).contains then throw "a let has the name of a free event"
  let f7 := F.inl f7
  if F.hasPrime f7 then throw "pred' or flet' before pullLets"
  if !oneTypeEach f7 then throw "a variable name has two types before pullLets"
  if !(fv f7).isEmpty then throw "the formula has free variables"
  if !nodupB (F.letNames f7) then throw "two lets have the same name"
  let (lets, g) ← (pullLets true [] f7).run' (EF.startAt (evs ++ fNames f7))
  if !nodupB (lets.map (·.name)) then throw "two lets have the same name"
  if lets.any (fun d => (F.freeEv f7).contains d.name) then throw "a let has the name of an event"
  if !passOk g (acIf drop g) then throw "acSimplify changed the formula"
  if !(lets.all fun d => passOk d.body (acIf drop d.body)) then throw "acSimplify changed a let"

mutual
/-- What the proof of `vsimp` needs: each let's body has only its parameters free (a smaller
    body then has the same events). `vsimp` does not enter aggregations. -/
def F.vsimpOk : TyFormula → Bool
  | .mk form _ => match form with
    | .flet _ _ vs g h | .flet' _ _ vs g h => isSub (fv g) (vs.map (·.1)) && F.vsimpOk g && F.vsimpOk h
    | .agg .. | .top .. => true
    | .TT | .FF | .eqConst .. | .pred .. => true
    | .pred' _ _ g | .neg g | .exists _ g | .forall _ g | .prev _ g | .next _ g | .once _ g | .eventually _ g
    | .historically _ g | .always _ g | .type g _ | .label _ g => F.vsimpOk g
    | .imp _ g h | .since _ _ g h | .until _ _ g h => F.vsimpOk g && F.vsimpOk h
    | .and _ gs | .or _ gs => F.vsimpOkL gs
def F.vsimpOkL : List TyFormula → Bool
  | [] => true
  | g :: gs => F.vsimpOk g && F.vsimpOkL gs
end

/-- What the proof of `vsimp` needs: a closed formula, and in the verified mode `F.vsimpOk` before
    and after constant folding, and distinct let names. -/
def vsimpChecks (drop : Bool) (f4 : TyFormula) : Except String Unit :=
  if !(fv f4).isEmpty then throw "the formula has free variables"
  else if !drop && !(F.vsimpOk f4 && F.vsimpOk (cfold [] f4) && nodupB (F.letNames f4)) then
    throw "a let body has a free variable that is not a parameter, or two lets have the same name"
  else pure ()

/-! ### Renamed lets

`convertLets` gives a let whose name was already used a new one (`Known`, then `Known.1`), which
`passOk` does not accept, as it compares the names of lets literally. -/

section
variable {ν ι : Type}

mutual
/-- `f` with the names of its events and lets mapped by `g`. -/
def F.mapE (g : String → String) : F ν ι → F ν ι
  | .mk f i => .mk (Form.mapE g f) i
def Form.mapE (g : String → String) : Form ν ι → Form ν ι
  | .TT => .TT
  | .FF => .FF
  | .eqConst t d => .eqConst t d
  | .pred e ts => .pred (g e) ts
  | .pred' e ts f => .pred' (g e) ts (F.mapE g f)
  | .flet e ty ps a b => .flet (g e) ty ps (F.mapE g a) (F.mapE g b)
  | .flet' e ty ps a b => .flet' (g e) ty ps (F.mapE g a) (F.mapE g b)
  | .agg y op t gs a => .agg y op t gs (F.mapE g a)
  | .top ys op ts gs a => .top ys op ts gs (F.mapE g a)
  | .neg a => .neg (F.mapE g a)
  | .and s fs => .and s (F.mapEL g fs)
  | .or s fs => .or s (F.mapEL g fs)
  | .imp s a b => .imp s (F.mapE g a) (F.mapE g b)
  | .exists x a => .exists x (F.mapE g a)
  | .forall x a => .forall x (F.mapE g a)
  | .prev i a => .prev i (F.mapE g a)
  | .next i a => .next i (F.mapE g a)
  | .once i a => .once i (F.mapE g a)
  | .eventually i a => .eventually i (F.mapE g a)
  | .historically i a => .historically i (F.mapE g a)
  | .always i a => .always i (F.mapE g a)
  | .since s i a b => .since s i (F.mapE g a) (F.mapE g b)
  | .until s i a b => .until s i (F.mapE g a) (F.mapE g b)
  | .type a t => .type (F.mapE g a) t
  | .label s a => .label s (F.mapE g a)
def F.mapEL (g : String → String) : List (F ν ι) → List (F ν ι)
  | [] => []
  | f :: fs => F.mapE g f :: F.mapEL g fs
end

mutual
/-- With the lets `K` in scope: each name is one of theirs, or `g` keeps it and maps none of them to
    it; and each let is new, before and after `g`. -/
def F.scOk (g : String → String) (K : List String) : F ν ι → Bool
  | .mk f _ => Form.scOk g K f
def Form.scOk (g : String → String) (K : List String) : Form ν ι → Bool
  | .TT | .FF | .eqConst .. => true
  | .pred e _ | .pred' e _ _ => K.contains e || (g e == e && K.all fun k => g k != e)
  | .flet e _ _ a b | .flet' e _ _ a b =>
    !K.contains e && (K.all fun k => g k != g e) && F.scOk g K a && F.scOk g (e :: K) b
  | .agg _ _ _ _ a | .top _ _ _ _ a | .neg a | .exists _ a | .forall _ a | .prev _ a | .next _ a | .once _ a
  | .eventually _ a | .historically _ a | .always _ a | .type a _ | .label _ a => F.scOk g K a
  | .and _ fs | .or _ fs => F.scOkL g K fs
  | .imp _ a b | .since _ _ a b | .until _ _ a b => F.scOk g K a && F.scOk g K b
def F.scOkL (g : String → String) (K : List String) : List (F ν ι) → Bool
  | [] => true
  | f :: fs => F.scOk g K f && F.scOkL g K fs
end

/-- The names of `b`'s lets back to those of `a`'s, in order. -/
def renBack (a b : F ν ι) (n : String) : String := (((F.letNames b).zip (F.letNames a)).lookup n).getD n

/-- **`b` is `a` with lets renamed.** -/
def renOk (a b : TyFormula) : Bool :=
  let a' := F.spec (erase a)
  let b' := F.spec (erase b)
  let g := renBack a' b'
  F.alpha [] a' (F.mapE g b') && F.scOk g [] b' &&
    (F.letArs b').all fun p => (F.letArs b').contains (g p.1, p.2)

/-- **The check of `convertLets`**: a pass, or lets renamed. -/
def letsOk (a b : TyFormula) : Bool := passOk a b || renOk a b

end

/-- The check of the drop of dead parameters: a pass (`dropDeadParams`), or the renaming drop. -/
def dropCheck (drop : Bool) (a b : TyFormula) : Bool := if drop then passOk a b else dropOk a b

/-- Why the lets could not be renamed apart, given their names and numbers of parameters. -/
def letsError (ls : List (String × Nat)) : String :=
  match ls.find? fun p => ls.any fun q => p.1 == q.1 && p.2 != q.2 with
  | some p => s!"the name {p.1} is used for two LETs with different numbers of parameters; rename one"
  | none => "convertLets changed the formula"

/-- **The checks of the verified fragment on `lformula`'s passes**: each pass but `pushNegs` and
    `pushQuants` (proved) keeps the meaning as `passOk` checks it (`letsOk` for the renaming of lets,
    `dropOk` for the renaming drop). -/
def frontChecks (fixSince drop : Bool) (f : TyFormula) (evs : List String) : Except String Unit := do
  if !oneTypeEach f then throw "a variable name has two types"
  let f1 := pushNegs true f
  let f2 ← convertVars f1
  if !passOk f1 f2 then throw "convertVars changed the meaning"
  let f3 := (convertLets [] f2).run' []
  if !letsOk f2 f3 then throw (letsError (F.letArs f2))
  let f4 := dropDead drop f3
  if !dropCheck drop f3 f4 then throw "dropDeadParams changed the formula"
  vsimpChecks drop f4
  let f4 := vsimp drop f4
  let f5 ← unrollLet true [] f4 drop
  if !passOk f4 f5 then throw "unrollLet changed the formula"
  if !oneTypeEach f5 then throw "a variable name has two types after unrollLet"
  let f6 := pushQ drop f5
  if !passOk f6 (simpIf drop f6) then throw "simplify changed the formula"
  pullChecks fixSince drop (simpIf drop f6) evs


/-- The formula and the lets' bodies bind each variable once, apart from where it is free, and a
    body binds none of its parameters. -/
def cleanOk (lf : LFormula TVar) : Bool :=
  uniqF lf.formula && lf.lets.all fun d => uniqF d.body && apartV (bvF d.body) (d.args.map (·.1))

/-- Each let's body names neither itself nor a later let. -/
def letsScoped : List (LetDef TVar) → Bool
  | [] => true
  | d :: ds => ((d :: ds).all fun e => !(fNames d.body).contains e.name) && letsScoped ds

/-- A let body that is one aggregation (not a top-k one) of a `plain` formula (a let `pullLets`
    lifted). -/
def F.aggPlain {ι : Type} : F ν ι → Bool
  | .mk (.agg _ _ _ _ g) _ => g.plain
  | .mk (.top _ _ _ _ g) _ => g.plain
  | _ => false

/-- What the proof of the front end's output needs: `cleanOk`, no aggregation or let left in the
    formula and the bodies (`plain`), but for the lifted aggregations (`aggPlain`), and bodies that
    use only earlier lets. -/
def frontOutOk (lf : LFormula TVar) : Bool :=
  cleanOk lf && lf.formula.plain && lf.lets.all (fun d => d.body.plain || d.body.aggPlain) && letsScoped lf.lets &&
    lf.lets.all fun d => (fv d.body).all fun x => (d.args.map (·.1)).contains x

/-- `lformula`, if its passes pass the fragment's checks. -/
def lformulaChecked (fixSince drop : Bool) (f : TyFormula) (evs : List String) : Except String (LFormula TVar) := do
  frontChecks fixSince drop f evs
  let lf ← lformula fixSince drop f evs
  if !cleanOk lf then throw "a bound variable is not unique"
  if !frontOutOk lf then throw "a let is left in the formula, or a body uses a later let"
  pure lf

/-- The formulas of the front-end passes and the names they use: every variable name (of the
    formulas, as typed and as the checks read them, and of the lets' parameters) and every event
    name (free in the formula `pullLets` reads, of the lets, and of the lets it reads, inlined or
    kept), and the lets it reads with their arities.  The proofs ask the numbering of names to be
    injective on these lists only. -/
def frontStages (fixSince drop : Bool) (f : TyFormula) (evs : List String) :
    Except String (List String × List String × List (String × Nat) × List (String × Nat)) := do
  let f1 := pushNegs true f
  let f2 ← convertVars f1
  let f3 := (convertLets [] f2).run' []
  let f4 := dropDead drop f3
  let f4c := vsimp drop f4
  let f5 ← unrollLet true [] f4c drop
  let f6 := pushQ drop f5
  let f7 := simpIf drop f6
  let f8 := fixIf fixSince f7
  let (lets, g) ← pullLetsRun evs (F.inl f8)
  let fs := [f, f1, f2, f3, f4, cfold [] f4, f4c, f5, f6, f7, f8, F.inl f8, g, acIf drop g, stripAlways (acIf drop g)] ++
    lets.map (·.body) ++ lets.map (acIf drop ·.body)
  let vars := fs.flatMap (fun h => (F.allVars h).map (·.1) ++ (F.allVars (F.spec (Efc.erase h)) : List String)) ++
    lets.flatMap (·.args.map (·.1.1)) ++ F.primeVars [] f8
  -- the lets before and after the drop of dead parameters
  let ls := F.letArs (F.spec (erase f3)) ++ F.letArs (F.spec (erase f4)) ++ F.letArs f4
  pure (vars, F.freeEv f7 ++ F.freeEv f8 ++ lets.map (·.name) ++ (F.letArs f8).map (·.1) ++
    F.freeEv (F.inl f8) ++ fNames f8 ++ ls.map (·.1) ++ fNames (F.spec (erase f3)) ++
    (F.letNames (F.spec (erase f3))).map ddName ++ fNames f4, F.letArs f8 ++ ls, (F.primeFuns f8).eraseDups)

/-- Adjacent duplicates removed. -/
def dedupAdj : List String → List String
  | a :: b :: t => if a == b then dedupAdj (b :: t) else a :: dedupAdj (b :: t)
  | l => l

/-- Each string once (sorted): the lists of the front end repeat their names many times. -/
def nubSort (l : List String) : List String := dedupAdj (l.mergeSort fun a b => decide (a ≤ b))

/-- The variable names and the event names of the front end (`frontStages`). -/
def frontNamesAt (fixSince drop : Bool) (f : TyFormula) (evs : List String) : List String × List String :=
  match frontStages fixSince drop f evs with
  | .ok r => (nubSort r.1, nubSort r.2.1)
  | .error _ => ([], [])

/-- **The lets of the formula `pullLets` reads**, with the number of their parameters: those it
    inlines and those it keeps. -/
def frontLetsAt (fixSince drop : Bool) (f : TyFormula) (evs : List String) : List (String × Nat) :=
  match frontStages fixSince drop f evs with
  | .ok r => r.2.2.1
  | .error _ => []

/-- **The applications in the instances' arguments**, with their numbers of arguments: the
    semantics must give their functions these arities. -/
def frontFunsAt (fixSince drop : Bool) (f : TyFormula) (evs : List String) : List (String × Nat) :=
  match frontStages fixSince drop f evs with
  | .ok r => r.2.2.2
  | .error _ => []

/-- The names of the front end, with and without `fixSince`. -/
def frontNames (drop : Bool) (f : TyFormula) (evs : List String) : List String × List String :=
  let a := frontNamesAt false drop f evs
  let b := frontNamesAt true drop f evs
  (nubSort (a.1 ++ b.1 ++ (F.allVars f).map (·.1)), nubSort (a.2 ++ b.2 ++ fNames f))

/-- The lets of the front end, with and without `fixSince`. (`frontNames` also lists the names of
    `f` itself.) -/
def frontLets (drop : Bool) (f : TyFormula) (evs : List String) : List (String × Nat) :=
  frontLetsAt false drop f evs ++ frontLetsAt true drop f evs

/-- The applications in the instances' arguments, with and without `fixSince`. -/
def frontFuns (drop : Bool) (f : TyFormula) (evs : List String) : List (String × Nat) :=
  frontFunsAt false drop f evs ++ frontFunsAt true drop f evs

end Efc
