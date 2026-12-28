import Proof.New.Checks.OneType
import Proof.New.Checks.OwnPasses

/-! **`vsimp`, the compiler's simplification before `unrollLet`**: it keeps a closed formula closed and its LETs well-formed, makes no variable, and passes
`vsimpChecks` (`vsimp_ok`). -/

namespace EnfflashVerified.Simp
open Efc Front Alike
open Passes (WL WLF WLL)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {ν ι : Type} [VarLike ν]

mutual
/-- **The formula is well scoped**: its free variables are in `B`; of each LET's definition they are parameters, which have different names; no `pred'`
    and no `flet'`. A use of a LET has as many arguments as the LET has parameters (`K`: the LETs in scope). All variables are in `S`. The body of an aggregation may have others free. -/
def Cl (S : ν → Prop) (K : List (String × Nat)) (B : ν → Prop) : F ν ι → Prop
  | .mk f _ => ClF S K B f
def ClF (S : ν → Prop) (K : List (String × Nat)) (B : ν → Prop) : Form ν ι → Prop
  | .TT | .FF => True
  | .eqConst t _ => ∀ x ∈ Term.allVars t, S x ∧ B x
  | .pred e ts => (∀ x ∈ Term.allVarsL ts, S x ∧ B x) ∧ ∀ n, K.lookup e = some n → ts.length = n
  | .pred' .. | .flet' .. => False
  | .flet e _ ps f g => ((∀ x ∈ ps.map (·.1), S x) ∧ ((ps.map (·.1)).map VarLike.ident).Nodup) ∧ Cl S K (· ∈ ps.map (·.1)) f ∧ Cl S ((e, ps.length) :: K) B g
  | .agg s _ t ys f => (((S s ∧ B s) ∧ ∀ x ∈ ys, S x ∧ B x) ∧ ∀ x ∈ Term.allVars t, S x) ∧ Cl S K (fun _ => True) f
  | .top ss _ ts ys f => (((∀ x ∈ ss, S x ∧ B x) ∧ ∀ x ∈ ys, S x ∧ B x) ∧ ∀ x ∈ Term.allVarsL ts, S x) ∧ Cl S K (fun _ => True) f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => Cl S K B f
  | .exists x f | .forall x f => S x ∧ Cl S K (fun y => y = x ∨ B y) f
  | .and _ fs | .or _ fs => ClL S K B fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => Cl S K B f ∧ Cl S K B g
def ClL (S : ν → Prop) (K : List (String × Nat)) (B : ν → Prop) : List (F ν ι) → Prop
  | [] => True
  | f :: fs => Cl S K B f ∧ ClL S K B fs
end

variable {S B : ν → Prop} {K : List (String × Nat)}

def AV (S : ν → Prop) (K : List (String × Nat)) (B : ν → Prop) (fs : List (F ν ι)) : Prop := ∀ f ∈ fs, Cl S K B f

theorem av_nil : AV S K B ([] : List (F ν ι)) := fun _ h => nomatch h
theorem av_cons {f : F ν ι} {fs : List (F ν ι)} : AV S K B (f :: fs) ↔ Cl S K B f ∧ AV S K B fs := by simp [AV]
theorem av_append {fs gs : List (F ν ι)} : AV S K B (fs ++ gs) ↔ AV S K B fs ∧ AV S K B gs := by
  simp only [AV, List.mem_append, or_imp, forall_and]
theorem AV.sub {fs gs : List (F ν ι)} (h : AV S K B fs) (hs : ∀ g ∈ gs, g ∈ fs) : AV S K B gs := fun g hg => h g (hs g hg)
theorem av_iff : ∀ {fs : List (F ν ι)}, ClL S K B fs ↔ AV S K B fs
  | [] => by simp [AV, ClL]
  | f :: fs => by rw [av_cons, ClL, av_iff]

/-- What `Cl` says of the parts, by the kind of the formula. -/
def PV (S : ν → Prop) (K : List (String × Nat)) (B : ν → Prop) : Form ν ι → Prop
  | .TT | .FF => True
  | .eqConst t _ => ∀ x ∈ Term.allVars t, S x ∧ B x
  | .pred e ts => (∀ x ∈ Term.allVarsL ts, S x ∧ B x) ∧ ∀ n, K.lookup e = some n → ts.length = n
  | .pred' .. | .flet' .. => False
  | .flet e _ ps f g => ((∀ x ∈ ps.map (·.1), S x) ∧ ((ps.map (·.1)).map VarLike.ident).Nodup) ∧ Cl S K (· ∈ ps.map (·.1)) f ∧ Cl S ((e, ps.length) :: K) B g
  | .agg s _ t ys f => (((S s ∧ B s) ∧ ∀ x ∈ ys, S x ∧ B x) ∧ ∀ x ∈ Term.allVars t, S x) ∧ Cl S K (fun _ => True) f
  | .top ss _ ts ys f => (((∀ x ∈ ss, S x ∧ B x) ∧ ∀ x ∈ ys, S x ∧ B x) ∧ ∀ x ∈ Term.allVarsL ts, S x) ∧ Cl S K (fun _ => True) f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => Cl S K B f
  | .exists x f | .forall x f => S x ∧ Cl S K (fun y => y = x ∨ B y) f
  | .and _ fs | .or _ fs => AV S K B fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => Cl S K B f ∧ Cl S K B g

theorem hv_mk {f : Form ν ι} {i : ι} : Cl S K B (.mk f i) ↔ ClF S K B f := by rw [Cl]
theorem hv_form {f : F ν ι} : ClF S K B f.form ↔ Cl S K B f := by cases f; exact hv_mk.symm
theorem pv {f : Form ν ι} : ClF S K B f ↔ PV S K B f := by cases f <;> simp only [ClF, PV, av_iff]
theorem mk' {f : Form ν ι} {u : ι} (h : PV S K B f) : Cl S K B (F.mk f u) := hv_mk.2 (pv.2 h)
theorem un {f : Form ν ι} {u : ι} (h : Cl S K B (F.mk f u)) : PV S K B f := pv.1 (hv_mk.1 h)
theorem ofForm {f : F ν ι} (h : Cl S K B f) : PV S K B f.form := pv.1 (hv_form.2 h)

/-! ### `acSimplify` -/

variable [BEq ι]

theorem unpr {f : F ν ι} (h : Cl S K B f) : ClF S K B (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := hv_form.2 h; rw [hg, pv] at this; exact this.elim
  · exact hv_form.2 h

theorem dedup {fs : List (F ν ι)} (h : AV S K B fs) : AV S K B (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (F ν ι)), AV S K B fs → AV S K B acc → AV S K B (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
    intro fs
    induction fs with
    | nil => intro _ _ h; exact h
    | cons f fs ih =>
      intro acc h ha
      rw [av_cons] at h
      rw [List.foldl_cons]
      refine ih _ h.2 ?_
      split
      · exact ha
      · exact av_cons.2 ⟨h.1, ha⟩
  exact (this fs [] h av_nil).sub fun g hg => List.mem_reverse.1 hg

theorem subsumed {p : F ν ι → List (F ν ι)} {fs : List (F ν ι)} (h : AV S K B fs) : AV S K B (removeSubsumed p fs) := by
  intro g hg
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : AV S K B fs) (hf : Cl S K B f) : AV S K B (andStep s fs f) := by
  have hu := unpr hf
  have h1 : AV S K B (fs ++ [f]) := av_append.2 ⟨h, av_cons.2 ⟨hf, av_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e, pv] at hu
    split
    · exact av_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : AV S K B fs) (hf : Cl S K B f) : AV S K B (orStep s fs f) := by
  have hu := unpr hf
  have h1 : AV S K B (fs ++ [f]) := av_append.2 ⟨h, av_cons.2 ⟨hf, av_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e, pv] at hu
    split
    · exact av_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem steps {st : List (F ν ι) → F ν ι → List (F ν ι)} (hst : ∀ fs f, AV S K B fs → Cl S K B f → AV S K B (st fs f)) :
    ∀ (l acc : List (F ν ι)), AV S K B l → AV S K B acc → AV S K B (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => steps hst l _ (av_cons.1 hl).2 (hst _ _ h (av_cons.1 hl).1)

theorem finish_and {s : Side} {fs : List (F ν ι)} (h : AV S K B fs) : PV S K B (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact pv.1 (hv_form.2 (av_cons.1 h).1)
    · exact h

theorem finish_or {s : Side} {fs : List (F ν ι)} (h : AV S K B fs) : PV S K B (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact pv.1 (hv_form.2 (av_cons.1 h).1)
    · exact h

theorem keep_vars {f g : F ν ι} (hf : Cl S K B f) (hg : Cl S K B g) : Cl S K B (keepVars f g) := by
  unfold keepVars; split <;> assumption

theorem keep_pars {xs : List String} {f g : F ν ι} (hf : Cl S K B f) (hg : Cl S K B g) : Cl S K B (keepPars xs f g) := by
  unfold keepPars; split <;> assumption

mutual
theorem gac : ∀ (f : F ν ι) {K : List (String × Nat)} {B : ν → Prop}, Cl S K B f → Cl S K B (acSimplify f)
  | .mk f i, _, _, h => by rw [acSimplify]; exact mk' (acForm f (un h))
termination_by f => sizeOf f

theorem acForm : ∀ (f : Form ν ι) {K : List (String × Nat)} {B : ν → Prop}, PV S K B f → PV S K B (acSimplifyCore f)
  | .TT, _, _, h | .FF, _, _, h | .eqConst .., _, _, h | .pred .., _, _, h => by simpa only [acSimplifyCore] using h
  | .pred' e t f, _, _, h | .flet' _ _ _ _ _, _, _, h => h.elim
  | .flet r e vs f g, _, _, h => by simp only [acSimplifyCore]; exact ⟨h.1, keep_pars h.2.1 (gac f h.2.1), gac g h.2.2⟩
  | .agg s op x y f, _, _, h | .top s op x y f, _, _, h => by simp only [acSimplifyCore]; exact ⟨h.1, keep_vars h.2 (gac f h.2)⟩
  | .prev i f, _, _, h | .next i f, _, _, h => by simp only [acSimplifyCore]; exact gac f h
  | .neg (.mk (.neg g) u), K, B, h => by
    have h : Cl S K B (F.mk (.neg g) u) := h
    simp only [acSimplifyCore]; exact ofForm (gac g (un h))
  | .neg f, _, _, h => by
    have h1 := gac f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g w
      have h2 : Cl S _ _ (F.mk (.neg g) w) := h
      exact ofForm (gac g (un h2))
    · change PV S _ _ (match unpr' (acSimplify f) with | .TT => .FF | .FF => .TT | _ => .neg (acSimplify f))
      split <;> trivial
  | .exists _ f, _, _, h | .forall _ f, _, _, h => by
    have h1 := gac f h.2
    simp only [acSimplifyCore]
    split
    · trivial
    · trivial
    · exact ⟨h.1, h1⟩
  | .type f _, _, _, h | .label _ f, _, _, h => by
    have h1 := gac f h
    simp only [acSimplifyCore]
    split <;> trivial
  | .once _ f, _, _, h | .eventually _ f, _, _, h | .historically _ f, _, _, h | .always _ f, _, _, h => by
    have h1 := gac f h
    simp only [acSimplifyCore]
    repeat' split
    all_goals trivial
  | .imp _ f g, _, _, h | .since _ _ f g, _, _, h | .until _ _ f g, _, _, h => by
    have h1 := gac f h.1; have h2 := gac g h.2
    have u2 := pv.1 (unpr h2)
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | trivial | exact u2 | exact h1 | exact h2 | exact ⟨h1, h2⟩ | exact ofForm h2
  | .and s fs, _, _, h => by
    simp only [acSimplifyCore]
    exact finish_and (subsumed (dedup (steps (fun _ _ => and_step) _ _ (acL fs h) av_nil)))
  | .or s fs, _, _, h => by
    simp only [acSimplifyCore]
    exact finish_or (subsumed (dedup (steps (fun _ _ => or_step) _ _ (acL fs h) av_nil)))
termination_by f => sizeOf f

theorem acL : ∀ (fs : List (F ν ι)) {K : List (String × Nat)} {B : ν → Prop}, AV S K B fs → AV S K B (acSimplifyList fs)
  | [], _, _, _ => by simp only [acSimplifyList]; exact av_nil
  | f :: fs, _, _, h => by
    simp only [acSimplifyList]; rw [av_cons] at h ⊢; exact ⟨gac f h.1, acL fs h.2⟩
termination_by fs => sizeOf fs
end
end

section
variable {ν : Type} [VarLike ν] {S B : ν → Prop} {K : List (String × Nat)}

/-! ### `cfold`, `acPlain` -/

theorem ofConst_v {b : Bool} : PV S K B (ofConst b : Form ν Unit) := by cases b <;> trivial

mutual
theorem cf (env : AMap Bool) : ∀ (f : G ν) {K : List (String × Nat)} {B : ν → Prop}, Cl S K B f → Cl S K B (cfold env f)
  | .mk f u, _, _, h => by unfold cfold; exact mk' (cfF env f (un h))
theorem cfF (env : AMap Bool) : ∀ (f : Form ν Unit) {K : List (String × Nat)} {B : ν → Prop}, PV S K B f → PV S K B (cfoldForm env f)
  | .TT, _, _, _ | .FF, _, _, _ => by simp only [cfoldForm]; trivial
  | .pred' .., _, _, h | .flet' .., _, _, h => h.elim
  | .eqConst .., _, _, h | .agg .., _, _, h | .top .., _, _, h => by simpa only [cfoldForm] using h
  | .pred r ts, _, _, h => by
    simp only [cfoldForm]
    repeat' split
    all_goals first | exact h | trivial
  | .flet r e vs g k, _, _, h => by simp only [cfoldForm]; exact ⟨h.1, cf env g h.2.1, cf _ k h.2.2⟩
  | .neg g, _, _, h => by
    have h1 := cf env g h
    simp only [cfoldForm]
    split
    · exact ofConst_v
    · exact h1
  | .and _ fs, _, _, h | .or _ fs, _, _, h => by
    have h1 := cfL env fs h
    simp only [cfoldForm]
    split
    · trivial
    · split
      · trivial
      · rename_i g e
        exact ofForm ((h1.sub fun g hg => List.mem_of_mem_filter hg) g (by rw [e]; exact .head _))
      · exact h1.sub fun g hg => List.mem_of_mem_filter hg
  | .exists _ g, _, _, h | .forall _ g, _, _, h => by
    have h1 := cf env g h.2
    simp only [cfoldForm]
    split
    · trivial
    · exact ⟨h.1, h1⟩
  | .once _ g, _, _, h | .eventually _ g, _, _, h => by
    have h1 := cf env g h
    simp only [cfoldForm]
    split
    · trivial
    · exact h1
  | .imp _ g k, _, _, h => by simp only [cfoldForm]; exact ⟨cf env g h.1, cf env k h.2⟩
  | .since _ _ g k, _, _, h | .until _ _ g k, _, _, h => by
    have h1 := cf env g h.1; have h2 := cf env k h.2
    simp only [cfoldForm]
    split
    · trivial
    · exact ⟨h1, h2⟩
  | .prev _ g, _, _, h | .next _ g, _, _, h | .historically _ g, _, _, h | .always _ g, _, _, h | .type g _, _, _, h | .label _ g, _, _, h => by
    simp only [cfoldForm]; exact cf env g h
theorem cfL (env : AMap Bool) : ∀ (fs : List (G ν)) {K : List (String × Nat)} {B : ν → Prop}, AV S K B fs → AV S K B (cfoldList env fs)
  | [], _, _, _ => by simp only [cfoldList]; exact av_nil
  | f :: fs, _, _, h => by simp only [cfoldList]; rw [av_cons] at h ⊢; exact ⟨cf env f h.1, cfL env fs h.2⟩
end

mutual
theorem ap : ∀ (f : G ν) {K : List (String × Nat)} {B : ν → Prop}, Cl S K B f → Cl S K B (acPlain f)
  | .mk f u, _, _, h => by
    unfold acPlain
    split
    · exact gac _ h
    · exact mk' (apF f (un h))
theorem apF : ∀ (f : Form ν Unit) {K : List (String × Nat)} {B : ν → Prop}, PV S K B f → PV S K B (acPlainForm f)
  | .pred' .., _, _, h | .flet' .., _, _, h => h.elim
  | .TT, _, _, h | .FF, _, _, h | .eqConst .., _, _, h | .pred .., _, _, h | .agg .., _, _, h | .top .., _, _, h => by
    simpa only [acPlainForm] using h
  | .flet _ _ _ g k, _, _, h => by simp only [acPlainForm]; exact ⟨h.1, ap g h.2.1, ap k h.2.2⟩
  | .and _ fs, _, _, h | .or _ fs, _, _, h => by simp only [acPlainForm]; exact apL fs h
  | .imp _ g k, _, _, h | .since _ _ g k, _, _, h | .until _ _ g k, _, _, h => by simp only [acPlainForm]; exact ⟨ap g h.1, ap k h.2⟩
  | .exists _ g, _, _, h | .forall _ g, _, _, h => by simp only [acPlainForm]; exact ⟨h.1, ap g h.2⟩
  | .neg g, _, _, h | .prev _ g, _, _, h | .next _ g, _, _, h | .once _ g, _, _, h | .eventually _ g, _, _, h
  | .historically _ g, _, _, h | .always _ g, _, _, h | .type g _, _, _, h | .label _ g, _, _, h => by simp only [acPlainForm]; exact ap g h
theorem apL : ∀ (fs : List (G ν)) {K : List (String × Nat)} {B : ν → Prop}, AV S K B fs → AV S K B (acPlainList fs)
  | [], _, _, _ => by simp only [acPlainList]; exact av_nil
  | f :: fs, _, _, h => by simp only [acPlainList]; rw [av_cons] at h ⊢; exact ⟨ap f h.1, apL fs h.2⟩
end

/-! ### What `Cl` gives -/

mutual
theorem prime : ∀ {f : F ν Unit} {K : List (String × Nat)} {B : ν → Prop}, Cl S K B f → F.hasPrime f = false
  | .mk f _, _, _, h => by rw [Cl] at h; rw [F.hasPrime]; exact primeF h
theorem primeF : ∀ {f : Form ν Unit} {K : List (String × Nat)} {B : ν → Prop}, ClF S K B f → Form.hasPrime f = false
  | .TT, _, _, _ | .FF, _, _, _ | .eqConst .., _, _, _ | .pred .., _, _, _ => by simp [Form.hasPrime]
  | .pred' .., _, _, h | .flet' .., _, _, h => by simp [ClF] at h
  | .flet e _ ps f g, _, _, h => by rw [ClF] at h; simp [Form.hasPrime, prime h.2.1, prime h.2.2]
  | .agg _ _ _ _ f, _, _, h | .top _ _ _ _ f, _, _, h | .exists _ f, _, _, h | .forall _ f, _, _, h => by rw [ClF] at h; rw [Form.hasPrime]; exact prime h.2
  | .neg f, _, _, h | .prev _ f, _, _, h | .next _ f, _, _, h | .once _ f, _, _, h | .eventually _ f, _, _, h | .historically _ f, _, _, h | .always _ f, _, _, h
  | .type f _, _, _, h | .label _ f, _, _, h => by rw [ClF] at h; rw [Form.hasPrime]; exact prime h
  | .and _ fs, _, _, h | .or _ fs, _, _, h => by rw [ClF] at h; rw [Form.hasPrime]; exact primeL h
  | .imp _ f g, _, _, h | .since _ _ f g, _, _, h | .until _ _ f g, _, _, h => by rw [ClF] at h; simp [Form.hasPrime, prime h.1, prime h.2]
theorem primeL : ∀ {fs : List (F ν Unit)} {K : List (String × Nat)} {B : ν → Prop}, ClL S K B fs → F.hasPrimeL fs = false
  | [], _, _, _ => by simp [F.hasPrimeL]
  | f :: fs, _, _, h => by rw [ClL] at h; simp [F.hasPrimeL, prime h.1, primeL h.2]
end

mutual
theorem vars : ∀ {f : F ν Unit} {K : List (String × Nat)} {B : ν → Prop}, Cl S K B f → ∀ x ∈ F.allVars f, S x
  | .mk f _, _, _, h => by rw [Cl] at h; rw [F.allVars]; exact varsF h
theorem varsF : ∀ {f : Form ν Unit} {K : List (String × Nat)} {B : ν → Prop}, ClF S K B f → ∀ x ∈ Form.allVars f, S x
  | .TT, _, _, _ | .FF, _, _, _ => by simp [Form.allVars]
  | .eqConst .., _, _, h => by rw [ClF] at h; rw [Form.allVars]; exact fun x hx => (h x hx).1
  | .pred .., _, _, h => by rw [ClF] at h; rw [Form.allVars]; exact fun x hx => (h.1 x hx).1
  | .pred' .., _, _, h | .flet' .., _, _, h => by simp [ClF] at h
  | .flet e _ ps f g, _, _, h => by
    rw [ClF] at h; simp only [Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨⟨h.1.1, vars h.2.1⟩, vars h.2.2⟩
  | .agg _ _ _ _ f, _, _, h => by
    rw [ClF] at h; simp only [Form.allVars, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq]
    exact ⟨⟨⟨h.1.1.1.1, h.1.2⟩, fun x hx => (h.1.1.2 x hx).1⟩, vars h.2⟩
  | .top _ _ _ _ f, _, _, h => by
    rw [ClF] at h; simp only [Form.allVars, List.mem_append, or_imp, forall_and]
    exact ⟨⟨⟨fun x hx => (h.1.1.1 x hx).1, h.1.2⟩, fun x hx => (h.1.1.2 x hx).1⟩, vars h.2⟩
  | .exists _ f, _, _, h | .forall _ f, _, _, h => by
    rw [ClF] at h; simp only [Form.allVars, List.mem_cons, or_imp, forall_and, forall_eq]; exact ⟨h.1, vars h.2⟩
  | .neg f, _, _, h | .prev _ f, _, _, h | .next _ f, _, _, h | .once _ f, _, _, h | .eventually _ f, _, _, h | .historically _ f, _, _, h | .always _ f, _, _, h
  | .type f _, _, _, h | .label _ f, _, _, h => by rw [ClF] at h; rw [Form.allVars]; exact vars h
  | .and _ fs, _, _, h | .or _ fs, _, _, h => by rw [ClF] at h; rw [Form.allVars]; exact varsL h
  | .imp _ f g, _, _, h | .since _ _ f g, _, _, h | .until _ _ f g, _, _, h => by
    rw [ClF] at h; simp only [Form.allVars, List.mem_append, or_imp, forall_and]; exact ⟨vars h.1, vars h.2⟩
theorem varsL : ∀ {fs : List (F ν Unit)} {K : List (String × Nat)} {B : ν → Prop}, ClL S K B fs → ∀ x ∈ F.allVarsL fs, S x
  | [], _, _, _ => by simp [F.allVarsL]
  | f :: fs, _, _, h => by rw [ClL] at h; simp only [F.allVarsL, List.mem_append, or_imp, forall_and]; exact ⟨vars h.1, varsL h.2⟩
end

variable [LawfulBEq ν]

mutual
theorem free : ∀ {f : F ν Unit} {K : List (String × Nat)} {B : ν → Prop}, Cl S K B f → ∀ x ∈ fv f, B x
  | .mk f _, _, _, h => by rw [Cl] at h; rw [fv]; exact freeF h
theorem freeF : ∀ {f : Form ν Unit} {K : List (String × Nat)} {B : ν → Prop}, ClF S K B f → ∀ x ∈ fvForm f, B x
  | .TT, _, _, _ | .FF, _, _, _ => by simp [fvForm]
  | .eqConst t _, _, _, h => by
    rw [ClF] at h; simp only [fvForm, Front.mem_setOfList]
    exact fun x hx => (h x (by simpa [Term.allVarsL] using Front.fvList_allVars [t] x hx)).2
  | .pred _ ts, _, _, h => by
    rw [ClF] at h; simp only [fvForm, Front.mem_setOfList]; exact fun x hx => (h.1 x (Front.fvList_allVars ts x hx)).2
  | .pred' .., _, _, h | .flet' .., _, _, h => by simp [ClF] at h
  | .flet e _ ps f g, _, _, h => by rw [ClF] at h; rw [fvForm]; exact free h.2.2
  | .agg _ _ _ _ f, _, _, h => by
    rw [ClF] at h; simp only [fvForm, Front.mem_setOfList, List.mem_cons, or_imp, forall_and, forall_eq]
    exact ⟨h.1.1.1.2, fun x hx => (h.1.1.2 x hx).2⟩
  | .top _ _ _ _ f, _, _, h => by
    rw [ClF] at h; simp only [fvForm, Front.mem_setOfList, List.mem_append, or_imp, forall_and]
    exact ⟨fun x hx => (h.1.1.1 x hx).2, fun x hx => (h.1.1.2 x hx).2⟩
  | .exists y f, _, _, h | .forall y f, _, _, h => by
    rw [ClF] at h; simp only [fvForm, List.mem_filter, bne_iff_ne, ne_eq]
    exact fun x hx => (free h.2 x hx.1).resolve_left fun e => hx.2 (by rw [e])
  | .neg f, _, _, h | .prev _ f, _, _, h | .next _ f, _, _, h | .once _ f, _, _, h | .eventually _ f, _, _, h | .historically _ f, _, _, h | .always _ f, _, _, h
  | .type f _, _, _, h | .label _ f, _, _, h => by rw [ClF] at h; rw [fvForm]; exact free h
  | .and _ fs, _, _, h | .or _ fs, _, _, h => by rw [ClF] at h; simp only [fvForm, Front.mem_setOfList]; exact freeL h
  | .imp _ f g, _, _, h | .since _ _ f g, _, _, h | .until _ _ f g, _, _, h => by
    rw [ClF] at h; simp only [fvForm, Front.mem_setUnion, or_imp, forall_and]; exact ⟨free h.1, free h.2⟩
theorem freeL : ∀ {fs : List (F ν Unit)} {K : List (String × Nat)} {B : ν → Prop}, ClL S K B fs → ∀ x ∈ fvs fs, B x
  | [], _, _, _ => by simp [fvs]
  | f :: fs, _, _, h => by rw [ClL] at h; simp only [fvs, List.mem_append, or_imp, forall_and]; exact ⟨free h.1, freeL h.2⟩
end

mutual
theorem lp : ∀ {f : F ν Unit} {K : List (String × Nat)} {B : ν → Prop}, Cl S K B f → LP (F.mapV VarLike.ident f)
  | .mk f _, _, _, h => by rw [Cl] at h; rw [F.mapV, LP]; exact lpF h
theorem lpF : ∀ {f : Form ν Unit} {K : List (String × Nat)} {B : ν → Prop}, ClF S K B f → LPF (Form.mapV VarLike.ident f)
  | .TT, _, _, _ | .FF, _, _, _ | .eqConst .., _, _, _ | .pred .., _, _, _ => by simp [Form.mapV, LPF]
  | .pred' .., _, _, h | .flet' .., _, _, h => by simp [ClF] at h
  | .flet e _ ps f g, _, _, h => by
    rw [ClF] at h; rw [Form.mapV, LPF, Passes.params_nf]
    refine ⟨fun x hx => ?_, h.1.2, lp h.2.1, lp h.2.2⟩
    obtain ⟨y, hy, rfl⟩ := (Passes.fv_nf f x).1 hx
    exact List.mem_map_of_mem (free h.2.1 y hy)
  | .agg _ _ _ _ f, _, _, h | .top _ _ _ _ f, _, _, h | .exists _ f, _, _, h | .forall _ f, _, _, h => by rw [ClF] at h; rw [Form.mapV, LPF]; exact lp h.2
  | .neg f, _, _, h | .prev _ f, _, _, h | .next _ f, _, _, h | .once _ f, _, _, h | .eventually _ f, _, _, h | .historically _ f, _, _, h | .always _ f, _, _, h
  | .type f _, _, _, h | .label _ f, _, _, h => by rw [ClF] at h; rw [Form.mapV, LPF]; exact lp h
  | .and _ fs, _, _, h | .or _ fs, _, _, h => by rw [ClF] at h; rw [Form.mapV, LPF]; exact lpL h
  | .imp _ f g, _, _, h | .since _ _ f g, _, _, h | .until _ _ f g, _, _, h => by rw [ClF] at h; rw [Form.mapV, LPF]; exact ⟨lp h.1, lp h.2⟩
theorem lpL : ∀ {fs : List (F ν Unit)} {K : List (String × Nat)} {B : ν → Prop}, ClL S K B fs → LPL (F.mapVList VarLike.ident fs)
  | [], _, _, _ => by simp [F.mapVList, LPL]
  | f :: fs, _, _, h => by rw [ClL] at h; rw [F.mapVList, LPL]; exact ⟨lp h.1, lpL h.2⟩
end

/-! ### When `Cl` holds -/

section
variable [OwnVars.LawVar ν] (one : ∀ x y, S x → S y → VarLike.ident x = VarLike.ident y → x = y)
include one
mutual
theorem intro : ∀ {f : F ν Unit} {K : List (String × Nat)} {B : ν → Prop}, (∀ x ∈ F.allVars f, S x) → F.hasPrime f = false → WL K (F.mapV VarLike.ident f) → (∀ x ∈ fv f, B x) → Cl S K B f
  | .mk f _, _, _, hs, hp, h, hb => by rw [F.allVars] at hs; rw [F.hasPrime] at hp; rw [F.mapV, WL] at h; rw [fv] at hb; rw [Cl]; exact introF hs hp h hb
theorem introF : ∀ {f : Form ν Unit} {K : List (String × Nat)} {B : ν → Prop}, (∀ x ∈ Form.allVars f, S x) → Form.hasPrime f = false → WLF K (Form.mapV VarLike.ident f) →
    (∀ x ∈ fvForm f, B x) → ClF S K B f
  | .TT, _, _, _, _, _, _ | .FF, _, _, _, _, _, _ => by simp [ClF]
  | .eqConst t _, _, _, hs, _, _, hb => by
    rw [Form.allVars] at hs; simp only [fvForm, Front.mem_setOfList] at hb; rw [ClF]
    exact fun x hx => ⟨hs x hx, hb x (OwnVars.allVars_fvList t x hx)⟩
  | .pred _ ts, _, _, hs, _, h, hb => by
    rw [Form.allVars] at hs; simp only [fvForm, Front.mem_setOfList] at hb; rw [ClF]
    rw [Form.mapV, WLF, Passes.mapVList_len] at h
    exact ⟨fun x hx => ⟨hs x hx, hb x (OwnVars.allVarsL_fvList ts x hx)⟩, h⟩
  | .pred' .., _, _, _, hp, _, _ | .flet' .., _, _, _, hp, _, _ => by simp [Form.hasPrime] at hp
  | .flet e _ ps f g, _, _, hs, hp, h, hb => by
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at hs
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp
    rw [Form.mapV, WLF, List.length_map] at h
    have hq := h.1; rw [Passes.Params, Passes.params_nf] at hq
    rw [fvForm] at hb; rw [ClF]
    refine ⟨⟨hs.1.1, hq.2⟩, intro hs.1.2 hp.1 h.2.1 fun x hx => ?_, intro hs.2 hp.2 h.2.2 hb⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 ((hq.1 _).1 ((Passes.fv_nf f _).2 ⟨x, hx, rfl⟩))
    exact one _ _ (hs.1.1 y hy) (hs.1.2 x (Front.fv_allVars f x hx)) e ▸ hy
  | .agg _ _ _ _ f, _, _, hs, hp, h, hb => by
    simp only [Form.allVars, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at hs
    simp only [fvForm, Front.mem_setOfList, List.mem_cons, or_imp, forall_and, forall_eq] at hb
    rw [Form.hasPrime] at hp; rw [Form.mapV, WLF] at h; rw [ClF]
    exact ⟨⟨⟨⟨hs.1.1.1, hb.1⟩, fun x hx => ⟨hs.1.2 x hx, hb.2 x hx⟩⟩, hs.1.1.2⟩, intro hs.2 hp h fun _ _ => trivial⟩
  | .top _ _ _ _ f, _, _, hs, hp, h, hb => by
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at hs
    simp only [fvForm, Front.mem_setOfList, List.mem_append, or_imp, forall_and] at hb
    rw [Form.hasPrime] at hp; rw [Form.mapV, WLF] at h; rw [ClF]
    exact ⟨⟨⟨fun x hx => ⟨hs.1.1.1 x hx, hb.1 x hx⟩, fun x hx => ⟨hs.1.2 x hx, hb.2 x hx⟩⟩, hs.1.1.2⟩, intro hs.2 hp h fun _ _ => trivial⟩
  | .exists y f, _, _, hs, hp, h, hb | .forall y f, _, _, hs, hp, h, hb => by
    simp only [Form.allVars, List.mem_cons, or_imp, forall_and, forall_eq] at hs
    simp only [fvForm, List.mem_filter, bne_iff_ne, ne_eq] at hb
    rw [Form.hasPrime] at hp; rw [Form.mapV, WLF] at h; rw [ClF]
    refine ⟨hs.1, intro hs.2 hp h fun x hx => ?_⟩
    by_cases e : VarLike.ident x = VarLike.ident y
    · exact .inl (one _ _ (hs.2 x (Front.fv_allVars f x hx)) hs.1 e)
    · exact .inr (hb x ⟨hx, e⟩)
  | .neg f, _, _, hs, hp, h, hb | .prev _ f, _, _, hs, hp, h, hb | .next _ f, _, _, hs, hp, h, hb | .once _ f, _, _, hs, hp, h, hb | .eventually _ f, _, _, hs, hp, h, hb
  | .historically _ f, _, _, hs, hp, h, hb | .always _ f, _, _, hs, hp, h, hb | .type f _, _, _, hs, hp, h, hb | .label _ f, _, _, hs, hp, h, hb => by
    rw [Form.allVars] at hs; rw [Form.hasPrime] at hp; rw [Form.mapV, WLF] at h; rw [fvForm] at hb; rw [ClF]; exact intro hs hp h hb
  | .and _ fs, _, _, hs, hp, h, hb | .or _ fs, _, _, hs, hp, h, hb => by
    rw [Form.allVars] at hs; rw [Form.hasPrime] at hp; rw [Form.mapV, WLF] at h; simp only [fvForm, Front.mem_setOfList] at hb; rw [ClF]; exact introL hs hp h hb
  | .imp _ f g, _, _, hs, hp, h, hb | .since _ _ f g, _, _, hs, hp, h, hb | .until _ _ f g, _, _, hs, hp, h, hb => by
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at hs
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp
    rw [Form.mapV, WLF] at h; simp only [fvForm, Front.mem_setUnion, or_imp, forall_and] at hb; rw [ClF]
    exact ⟨intro hs.1 hp.1 h.1 hb.1, intro hs.2 hp.2 h.2 hb.2⟩
theorem introL : ∀ {fs : List (F ν Unit)} {K : List (String × Nat)} {B : ν → Prop}, (∀ x ∈ F.allVarsL fs, S x) → F.hasPrimeL fs = false → WLL K (F.mapVList VarLike.ident fs) →
    (∀ x ∈ fvs fs, B x) → ClL S K B fs
  | [], _, _, _, _, _, _ => by simp [ClL]
  | f :: fs, _, _, hs, hp, h, hb => by
    simp only [F.allVarsL, List.mem_append, or_imp, forall_and] at hs
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    rw [F.mapVList, WLL] at h; simp only [fvs, List.mem_append, or_imp, forall_and] at hb; rw [ClL]
    exact ⟨intro hs.1 hp.1 h.1 hb.1, introL hs.2 hp.2 h.2 hb.2⟩
end
end
end

/-! ### `vsimpChecks` -/

section
variable {S : TVar → Prop}
theorem sub_ok {l m : List TVar} (h : ∀ x ∈ l, x ∈ m) : isSub l m = true := by
  simp only [isSub, List.all_eq_true]; exact fun x hx => List.contains_iff_mem.2 (h x hx)
mutual
theorem vok : ∀ {f : TyFormula} {K : List (String × Nat)} {B : TVar → Prop}, Cl S K B f → F.vsimpOk f = true
  | .mk f u, _, _, h => by
    rw [Cl] at h
    cases f with
    | TT | FF | eqConst | pred | agg | top => simp [F.vsimpOk]
    | pred' | flet' => simp [ClF] at h
    | flet _ _ ps f g => rw [ClF] at h; simp only [F.vsimpOk, sub_ok (free h.2.1), vok h.2.1, vok h.2.2, Bool.and_self]
    | «exists» _ f | «forall» _ f => rw [ClF] at h; simp only [F.vsimpOk]; exact vok h.2
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      rw [ClF] at h; simp only [F.vsimpOk]; exact vok h
    | and _ fs | or _ fs => rw [ClF] at h; simp only [F.vsimpOk]; exact vokL h
    | imp _ f g | since _ _ f g | «until» _ _ f g => rw [ClF] at h; simp only [F.vsimpOk, vok h.1, vok h.2, Bool.and_self]
theorem vokL : ∀ {fs : List TyFormula} {K : List (String × Nat)} {B : TVar → Prop}, ClL S K B fs → F.vsimpOkL fs = true
  | [], _, _, _ => by simp [F.vsimpOkL]
  | f :: fs, _, _, h => by rw [ClL] at h; simp only [F.vsimpOkL, vok h.1, vokL h.2, Bool.and_self]
end
end

/-- **`vsimpChecks` passes**, and the simplified formula is closed and has well-formed LETs and only variables of `g`. -/
theorem vsimp_ok {g : TyFormula} (one : OneType.One g) (hf : fv g = []) (hp : F.hasPrime g = false) (hl : WL [] (erase g)) (hn : (F.letNames g).Nodup) :
    vsimpChecks false g = .ok () ∧ Cl (· ∈ F.allVars g) [] (fun _ => False) (vsimp false g) := by
  have c : Cl (· ∈ F.allVars g) [] (fun _ => False) g := intro (fun x y hx hy e => one x hx y hy e) (fun _ h => h) hp hl (by simp [hf])
  refine ⟨?_, ap _ (cf [] _ c)⟩
  simp [vsimpChecks, hf, vok c, vok (cf [] _ c), nodupB_of hn]
  rfl

/-! ### `unrollLet` keeps the formula that the checks read -/

section
variable {ν : Type} [VarLike ν]
open Efc.Enf (except_bind_ok except_map_ok)
mutual
theorem ul (mo : Bool) : ∀ (f : G ν) (v : AMap (Bool × List ν × G ν)), F.hasPrime f = false → ∀ g, unrollLet mo v f false = .ok g → F.spec g = f
  | .mk f u, v, h, g, e => by
    rw [F.hasPrime] at h
    unfold unrollLet at e
    cases f with
    | TT | FF | eqConst => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; simp [F.spec, Form.spec]
    | pred r ts =>
      have I : ∀ (xs : List ν) (x : G ν), ∀ g, (do
          let t ← substOf xs ts
          let b ← subst t x
          let y ← pure (Form.pred' r ts b)
          pure (F.mk y u) : Except String (G ν)) = .ok g → F.spec g = F.mk (.pred r ts) u := by
        intro xs x g e
        obtain ⟨_, -, e⟩ := except_bind_ok e; obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
        cases e'; cases e; simp [F.spec, Form.spec]
      dsimp only at e
      split at e
      · cases e; simp [F.spec, Form.spec]
      · exact I _ _ _ e
      · split at e
        · cases e; simp [F.spec, Form.spec]
        · exact I _ _ _ e
    | pred' | flet' => simp [Form.hasPrime] at h
    | flet r en vs g k =>
      simp only [Form.hasPrime, Bool.or_eq_false_iff] at h
      obtain ⟨g1, e1, e'⟩ := except_bind_ok e
      have h1 := ul mo g v h.1 _ e1
      simp only [Bool.false_eq_true, if_false] at e'
      split at e' <;>
      · obtain ⟨_, e2, e'⟩ := except_bind_ok e'; obtain ⟨_, e3, e'⟩ := except_bind_ok e'; cases e3; cases e'
        rw [F.spec, Form.spec, h1, ul mo k _ h.2 _ e2]
    | agg _ _ _ _ f | top _ _ _ _ f | neg f | «exists» _ f | «forall» _ f | prev _ f | next _ f | once _ f | eventually _ f
    | historically _ f | always _ f | type f _ | label _ f =>
      rw [Form.hasPrime] at h
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      rw [F.spec, Form.spec, ul mo f v h _ e1]
    | and _ fs | or _ fs =>
      rw [Form.hasPrime] at h
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      rw [F.spec, Form.spec, ulL mo fs v h _ e1]
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      simp only [Form.hasPrime, Bool.or_eq_false_iff] at h
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      rw [F.spec, Form.spec, ul mo f v h.1 _ e1, ul mo k v h.2 _ e2]
theorem ulL (mo : Bool) : ∀ (fs : List (G ν)) (v : AMap (Bool × List ν × G ν)), F.hasPrimeL fs = false →
    ∀ gs, unrollLetL mo v fs false = .ok gs → F.specList gs = fs
  | [], _, _, gs, e => by unfold unrollLetL at e; cases e; rfl
  | f :: fs, v, h, gs, e => by
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at h
    unfold unrollLetL at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [F.specList, ul mo f v h.1 _ e1, ulL mo fs v h.2 _ e2]
end

variable {μ : Type} [VarLike μ] (r : ν → μ)
mutual
theorem spec_map : ∀ f : F ν Unit, F.spec (F.mapV r f) = F.mapV r (F.spec f)
  | .mk f _ => by rw [F.mapV, F.spec, F.spec, F.mapV, specF_map f]
theorem specF_map : ∀ f : Form ν Unit, Form.spec (Form.mapV r f) = Form.mapV r (Form.spec f)
  | .TT | .FF | .eqConst .. | .pred .. | .pred' .. => by simp [Form.mapV, Form.spec]
  | .flet _ _ _ f g | .flet' _ _ _ f g | .imp _ f g | .since _ _ f g | .until _ _ f g => by simp only [Form.mapV, Form.spec, spec_map f, spec_map g]
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f | .exists _ f | .forall _ f | .agg _ _ _ _ f | .top _ _ _ _ f => by simp only [Form.mapV, Form.spec, spec_map f]
  | .and _ fs | .or _ fs => by simp only [Form.mapV, Form.spec, specL_map fs]
theorem specL_map : ∀ fs : List (F ν Unit), F.specList (F.mapVList r fs) = F.mapVList r (F.specList fs)
  | [] => rfl
  | f :: fs => by simp only [F.mapVList, F.specList, spec_map f, specL_map fs]
end
end

/-- **If `unrollLet` succeeds, its result passes `passOk`.** -/
theorem unroll_pass {S B : TVar → Prop} {K : List (String × Nat)} {f g : TyFormula} (h : Cl S K B f) (e : unrollLet true [] f false = .ok g) : passOk f g = true := by
  have p := prime h
  rw [passOk, erase, erase, spec_map, spec_map, Passes.spec_id p, ul true f [] p g e]
  exact Passes.refl _ (fun _ h => by cases h) (lp h)

#print axioms vsimp_ok
#print axioms unroll_pass

end EnfflashVerified.Simp
