import Proof.New.FrontNames
import Proof.New.LetOrder

/-! **The free events stay in the front end's passes**: `Fr P B f`: each atom of `f` that no let around it binds has a name in `B`.
For a let that is inlined (`flet'`), an atom of its name may only be in its instance (`pred'`), not free. If `P` is false, `f` has no
instances (`pred'`) and no inlined lets. The proofs follow `EnfNames` and `FrontNames`, where all names are looked at. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EnfflashVerified.FreeNames
open Efc
open EnfflashVerified.FrontNames (Res res_bind res_pure res_map res_true)
open EnfflashVerified.Front (amap_find_set)
open Efc.Enf (except_map_ok except_bind_ok)

mutual
/-- The names of the atoms that no let binds; those of the instances (`pred'`) are not counted, and an inlined let binds nothing. -/
def fr {ν : Type} : F ν Unit → List String
  | .mk f _ => frF f
def frF {ν : Type} : Form ν Unit → List String
  | .TT | .FF | .eqConst .. => []
  | .pred e _ => [e]
  | .pred' _ _ f => fr f
  | .flet e _ _ f g => fr f ++ (fr g).filter (· != e)
  | .flet' _ _ _ f g => fr f ++ fr g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => fr f
  | .and _ fs | .or _ fs => frL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => fr f ++ fr g
def frL {ν : Type} : List (F ν Unit) → List String
  | [] => []
  | f :: fs => fr f ++ frL fs
end

section
variable {ν : Type}
def Fr (P : Prop) (B : String → Prop) (f : F ν Unit) : Prop := (F.hasPrime f = true → P) ∧ ∀ n ∈ fr f, B n
def FormF (P : Prop) (B : String → Prop) (f : Form ν Unit) : Prop := (Form.hasPrime f = true → P) ∧ ∀ n ∈ frF f, B n
def AllF (P : Prop) (B : String → Prop) (fs : List (F ν Unit)) : Prop := ∀ f ∈ fs, Fr P B f
/-- The name of the let `e` and those of `B`. -/
def Ext (e : String) (B : String → Prop) : String → Prop := fun x => x = e ∨ B x

/-- What `Fr` says of the parts. -/
def PartF (P : Prop) (B : String → Prop) : Form ν Unit → Prop
  | .TT | .FF | .eqConst .. => True
  | .pred e _ => B e
  | .pred' _ _ f => P ∧ Fr P B f
  | .flet e _ _ f g => True ∧ Fr P B f ∧ Fr P (Ext e B) g
  | .flet' _ _ _ f g => P ∧ Fr P B f ∧ Fr P B g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => Fr P B f
  | .and _ fs | .or _ fs => AllF P B fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => Fr P B f ∧ Fr P B g

variable {P : Prop} {B B' : String → Prop}
theorem gf_mk {f : Form ν Unit} {i : Unit} : Fr P B (.mk f i) ↔ FormF P B f := by simp only [Fr, FormF, fr, F.hasPrime]
theorem gf_form {f : F ν Unit} : FormF P B f.form ↔ Fr P B f := by cases f; exact gf_mk.symm
theorem gl_nil : AllF P B ([] : List (F ν Unit)) := fun _ h => nomatch h
theorem gl_cons {f : F ν Unit} {fs : List (F ν Unit)} : AllF P B (f :: fs) ↔ Fr P B f ∧ AllF P B fs := by simp [AllF]
theorem gl_append {fs gs : List (F ν Unit)} : AllF P B (fs ++ gs) ↔ AllF P B fs ∧ AllF P B gs := by
  simp only [AllF, List.mem_append, or_imp, forall_and]
theorem AllF.sub {fs gs : List (F ν Unit)} (h : AllF P B fs) (hs : ∀ g ∈ gs, g ∈ fs) : AllF P B gs := fun g hg => h g (hs g hg)
theorem gl_iff : ∀ {fs : List (F ν Unit)}, AllF P B fs ↔ (F.hasPrimeL fs = true → P) ∧ ∀ n ∈ frL fs, B n
  | [] => by simp [AllF, frL, F.hasPrimeL]
  | f :: fs => by
    rw [gl_cons, gl_iff]; simp only [Fr, frL, F.hasPrimeL, Bool.or_eq_true, List.mem_append, or_imp, forall_and]; tauto
theorem Fr.mono {f : F ν Unit} (h : Fr P B f) (hB : ∀ x, B x → B' x) : Fr P B' f := ⟨h.1, fun x hx => hB x (h.2 x hx)⟩
theorem Fr.any {f : F ν Unit} (h : Fr P B f) : Fr True B f := ⟨fun _ => trivial, h.2⟩
theorem ext_mono {e : String} (hB : ∀ x, B x → B' x) : ∀ x, Ext e B x → Ext e B' x := fun x h => h.imp_right (hB x)

theorem gparts {f : Form ν Unit} : FormF P B f ↔ PartF P B f := by
  have k : ∀ (e : String) (l : List String), (∀ n ∈ l.filter (· != e), B n) ↔ ∀ n ∈ l, Ext e B n := fun e l => by
    simp only [List.mem_filter, bne_iff_ne, Ext]
    exact ⟨fun h n hn => (em (n = e)).imp_right fun hne => h n ⟨hn, hne⟩, fun h n hn => (h n hn.1).resolve_left hn.2⟩
  cases f <;> simp only [FormF, frF, PartF, gl_iff, Fr, Form.hasPrime, Bool.or_eq_true, List.mem_append, List.mem_singleton, List.not_mem_nil,
    or_imp, forall_and, forall_eq, false_implies, implies_true, true_and, and_true, forall_const, reduceCtorEq, k] <;> tauto

theorem unpr {P : Prop} {B : String → Prop} {f : F ν Unit} (h : Fr P B f) : FormF P B (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := gf_form.2 h; rw [hg, gparts] at this; exact gf_form.2 this.2
  · exact gf_form.2 h
end

section
variable {ν : Type} [VarLike ν] 

theorem dedup {P : Prop} {B : String → Prop} {fs : List (F ν Unit)} (h : AllF P B fs) : AllF P B (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (F ν Unit)), AllF P B fs → AllF P B acc → AllF P B (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
    intro fs
    induction fs with
    | nil => intro _ _ h; exact h
    | cons f fs ih =>
      intro acc h ha
      rw [gl_cons] at h
      rw [List.foldl_cons]
      refine ih _ h.2 ?_
      split
      · exact ha
      · exact gl_cons.2 ⟨h.1, ha⟩
  exact (this fs [] h gl_nil).sub fun g hg => List.mem_reverse.1 hg

theorem subsumed {P : Prop} {B : String → Prop} {p : F ν Unit → List (F ν Unit)} {fs : List (F ν Unit)} (h : AllF P B fs) : AllF P B (removeSubsumed p fs) := by
  intro g hg
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_step {P : Prop} {B : String → Prop} {s : Side} {fs : List (F ν Unit)} {f : F ν Unit} (h : AllF P B fs) (hf : Fr P B f) : AllF P B (andStep s fs f) := by
  have hu := unpr hf
  have h1 : AllF P B (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e, gparts] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_step {P : Prop} {B : String → Prop} {s : Side} {fs : List (F ν Unit)} {f : F ν Unit} (h : AllF P B fs) (hf : Fr P B f) : AllF P B (orStep s fs f) := by
  have hu := unpr hf
  have h1 : AllF P B (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e, gparts] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem steps {P : Prop} {B : String → Prop} {st : List (F ν Unit) → F ν Unit → List (F ν Unit)} (hst : ∀ fs f, AllF P B fs → Fr P B f → AllF P B (st fs f)) :
    ∀ (l acc : List (F ν Unit)), AllF P B l → AllF P B acc → AllF P B (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => steps hst l _ (gl_cons.1 hl).2 (hst _ _ h (gl_cons.1 hl).1)

theorem finish_and {P : Prop} {B : String → Prop} {s : Side} {fs : List (F ν Unit)} (h : AllF P B fs) : PartF P B (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact gparts.1 (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem finish_or {P : Prop} {B : String → Prop} {s : Side} {fs : List (F ν Unit)} (h : AllF P B fs) : PartF P B (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact gparts.1 (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem keep_vars {P : Prop} {B : String → Prop} {f g : F ν Unit} (hf : Fr P B f) (hg : Fr P B g) : Fr P B (keepVars f g) := by
  unfold keepVars; split <;> assumption

theorem keep_pars {xs : List String} {P : Prop} {B : String → Prop} {f g : F ν Unit} (hf : Fr P B f) (hg : Fr P B g) : Fr P B (keepPars xs f g) := by
  unfold keepPars; split <;> assumption

mutual
/-- **`acSimplify` adds no names.** -/
theorem gac {P : Prop} {B : String → Prop} : ∀ (f : F ν Unit), Fr P B f → Fr P B (acSimplify f)
  | .mk f i, h => by rw [acSimplify, gf_mk, gparts]; exact acForm f (gparts.1 (gf_mk.1 h))
termination_by f => sizeOf f

theorem acForm {P : Prop} {B : String → Prop} : ∀ (f : Form ν Unit), PartF P B f → PartF P B (acSimplifyCore f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [acSimplifyCore] using h
  | .pred' e t f, h => by simp only [acSimplifyCore]; exact ⟨h.1, gac f h.2⟩
  | .flet r e vs f g, h | .flet' r e vs f g, h => by simp only [acSimplifyCore]; exact ⟨h.1, keep_pars h.2.1 (gac f h.2.1), gac g h.2.2⟩
  | .agg s op x y f, h | .top s op x y f, h => by simp only [acSimplifyCore]; exact keep_vars h (gac f h)
  | .prev i f, h | .next i f, h => by simp only [acSimplifyCore]; exact gac f h
  | .neg (.mk (.neg g) _), h => by
    simp only [acSimplifyCore]; exact gparts.1 (gf_form.2 (gac g (gparts.1 (gf_mk.1 h))))
  | .neg f, h => by
    have h1 := gac f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      exact gparts.1 (gf_form.2 (gac g (gparts.1 (gf_mk.1 h))))
    · dsimp only
      split <;> trivial
  | .exists _ f, h | .forall _ f, h | .type f _, h | .label _ f, h => by
    have h1 := gac f h
    simp only [acSimplifyCore]
    split <;> trivial
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h => by
    have h1 := gac f h
    simp only [acSimplifyCore]
    repeat' split
    all_goals trivial
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by
    have h1 := gac f h.1; have h2 := gac g h.2
    have u2 := gparts.1 (unpr h2)
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | trivial | exact u2 | exact h1 | exact h2 | exact ⟨h1, h2⟩ | exact gparts.1 (gf_form.2 h2)
  | .and s fs, h => by
    simp only [acSimplifyCore]
    exact finish_and (subsumed (dedup (steps (fun _ _ => and_step) _ _ (acL fs h) gl_nil)))
  | .or s fs, h => by
    simp only [acSimplifyCore]
    exact finish_or (subsumed (dedup (steps (fun _ _ => or_step) _ _ (acL fs h) gl_nil)))
termination_by f => sizeOf f

theorem acL {P : Prop} {B : String → Prop} : ∀ (fs : List (F ν Unit)), AllF P B fs → AllF P B (acSimplifyList fs)
  | [], _ => by simp only [acSimplifyList]; exact gl_nil
  | f :: fs, h => by
    simp only [acSimplifyList]; rw [gl_cons] at h ⊢; exact ⟨gac f h.1, acL fs h.2⟩
termination_by fs => sizeOf fs
end

mutual
/-- `pushNegs` adds no names. -/
theorem gpn {P : Prop} {B : String → Prop} (p : Bool) : ∀ (f : G ν), Fr P B f → Fr P B (pushNegs p f)
  | .mk f i, h => by
    rw [gf_mk, gparts] at h
    unfold pushNegs
    rw [gf_mk, gparts]
    cases f with
    | TT | FF => cases p <;> trivial
    | eqConst | pred | pred' => cases p <;> first | exact h | exact gf_mk.2 (gparts.2 h)
    | flet _ _ _ g k | flet' _ _ _ g k => exact ⟨h.1, gpn true g h.2.1, gpn p k h.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g =>
      cases p <;> exact gpn true g h
    | neg g => exact gparts.1 (gf_form.2 (gpn (!p) g h))
    | eventually _ g | always _ g | type g _ => cases p <;> exact gpn _ g h
    | historically _ g => cases p <;> exact gpn false g h
    | label _ g => exact gpn p g h
    | and _ gs | or _ gs => cases p <;> exact gpnL _ gs h
    | imp _ g k => cases p <;> first | exact ⟨gpn true g h.1, gpn true k h.2⟩ | exact gl_cons.2 ⟨gpn true g h.1, gl_cons.2 ⟨gpn false k h.2, gl_nil⟩⟩
    | since _ _ g k | «until» _ _ g k =>
      cases p <;> first | exact ⟨gpn true g h.1, gpn true k h.2⟩ | exact gf_mk.2 (gparts.2 ⟨gpn true g h.1, gpn true k h.2⟩)
theorem gpnL {P : Prop} {B : String → Prop} (p : Bool) : ∀ (fs : List (G ν)), AllF P B fs → AllF P B (pushNegsList p fs)
  | [], _ => by simp only [pushNegsList]; exact gl_nil
  | f :: fs, h => by simp only [pushNegsList]; rw [gl_cons] at h ⊢; exact ⟨gpn p f h.1, gpnL p fs h.2⟩
end
end

section
variable {ν : Type} [VarLike ν] 

theorem mk' {P : Prop} {B : String → Prop} {f : Form ν Unit} {u : Unit} (h : PartF P B f) : Fr P B (F.mk f u) := gf_mk.2 (gparts.2 h)
theorem un {P : Prop} {B : String → Prop} {f : Form ν Unit} {u : Unit} (h : Fr P B (F.mk f u)) : PartF P B f := gparts.1 (gf_mk.1 h)
theorem ofForm {P : Prop} {B : String → Prop} {f : G ν} (h : Fr P B f) : PartF P B f.form := gparts.1 (gf_form.2 h)

mutual
/-- `subst` adds no names. -/
theorem sb {P : Prop} {B : String → Prop} (v : VMap ν (Term ν)) : ∀ (f : G ν), Fr P B f → ∀ g, subst v f = .ok g → Fr P B g
  | .mk f u, h, g, e => by
    have h := un h
    unfold subst at e
    cases f with
    | TT | FF | eqConst | pred =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mk' h
    | pred' _ _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨h.1, sb _ f h.2 _ e1⟩
    | «exists» _ f | «forall» _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' (sb _ f h _ e1)
    | flet _ _ _ f k | flet' _ _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨h.1, h.2.1, sb _ k h.2.2 _ e1⟩
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' (sb _ f h _ e1)
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' (sbL _ fs h _ e1)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      exact mk' ⟨sb _ f h.1 _ e1, sb _ k h.2 _ e2⟩
    | agg _ _ _ _ f | top _ _ _ _ f =>
      obtain ⟨_, -, e⟩ := except_bind_ok e; obtain ⟨_, -, e⟩ := except_bind_ok e
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' (sb _ f h _ e1)
theorem sbL {P : Prop} {B : String → Prop} (v : VMap ν (Term ν)) : ∀ (fs : List (G ν)), AllF P B fs → ∀ gs, substList v fs = .ok gs → AllF P B gs
  | [], _, gs, e => by simp only [substList] at e; cases e; exact gl_nil
  | f :: fs, h, gs, e => by
    simp only [substList] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [gl_cons] at h ⊢; exact ⟨sb v f h.1 _ e1, sbL v fs h.2 _ e2⟩
end
end


section
variable {ν : Type} [VarLike ν]
mutual
/-- `convertVars` keeps the names. -/
theorem cv {P : Prop} {B : String → Prop} : ∀ (f : G ν), Fr P B f → Res (Fr P B) (Convert.aux f)
  | .mk f u, h => by rw [Convert.aux]; exact res_bind (cvF f (un h)) fun _ h => res_pure (mk' h)
theorem cvF {P : Prop} {B : String → Prop} : ∀ (f : Form ν Unit), PartF P B f → Res (PartF P B) (Convert.auxF f)
  | .TT, h | .FF, h => by rw [Convert.auxF]; exact res_pure h
  | .eqConst .., h | .pred .., h => by rw [Convert.auxF]; exact res_bind res_true fun _ _ => res_pure h
  | .pred' _ _ g, h => by rw [Convert.auxF]; exact res_bind res_true fun _ _ => res_bind (cv g h.2) fun _ h' => res_pure ⟨h.1, h'⟩
  | .flet _ _ _ g k, h | .flet' _ _ _ g k, h => by
    rw [Convert.auxF]
    refine res_bind res_true fun st _ => ?_
    refine res_bind (Q := fun p => Fr P B p.1) ?_ fun p hp => ?_
    · intro s a s' e
      obtain ⟨⟨g', s1⟩, h1, h2⟩ := except_bind_ok e
      cases h2; exact cv g h.2.1 _ _ _ h1
    · exact res_bind res_true fun _ _ => res_bind (cv k h.2.2) fun _ h' => res_pure ⟨h.1, hp, h'⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind (cv g h) fun _ h' =>
      res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_pure h'
  | .neg g, h | .prev _ g, h | .next _ g, h | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h
  | .type g _, h | .label _ g, h => by rw [Convert.auxF]; exact res_map (cv g h) fun _ h => h
  | .and _ fs, h | .or _ fs, h => by rw [Convert.auxF]; exact res_map (cvL fs h) fun _ h => h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by
    rw [Convert.auxF]; exact res_bind (cv g h.1) fun _ h1 => res_bind (cv k h.2) fun _ h2 => res_pure ⟨h1, h2⟩
  | .exists _ g, h | .forall _ g, h => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind (cv g h) fun _ h' => res_bind res_true fun _ _ => res_pure h'
theorem cvL {P : Prop} {B : String → Prop} : ∀ (fs : List (G ν)), AllF P B fs → Res (AllF P B) (Convert.auxL fs)
  | [], _ => by rw [Convert.auxL]; exact res_pure gl_nil
  | f :: fs, h => by
    rw [Convert.auxL]; rw [gl_cons] at h
    exact res_bind (cvL fs h.2) fun _ h1 => res_bind (cv f h.1) fun _ h2 => res_pure (gl_cons.2 ⟨h2, h1⟩)
end

theorem convertVars_names {P : Prop} {B : String → Prop} {f g : G ν} (h : Fr P B f) (e : convertVars f = .ok g) : Fr P B g := by
  unfold convertVars at e
  obtain ⟨⟨a, s⟩, h1, h2⟩ := except_map_ok (show Except.map Prod.fst _ = _ from e)
  cases h2; exact cv f h _ _ _ h1

theorem convertVarsOwn_names {P : Prop} {B : String → Prop} {f g : G ν} (h : Fr P B f) (e : convertVarsOwn f = .ok g) : Fr P B g := by
  unfold convertVarsOwn at e
  obtain ⟨⟨a, s⟩, h1, h2⟩ := except_map_ok (show Except.map Prod.fst _ = _ from e)
  cases h2; exact cv f h _ _ _ h1


/-! ### `convertLets`: that no instance is made, and, from the check of its result, that the free names stay -/

mutual
theorem cl {P : Prop} : ∀ (f : G ν) (v : AMap String) (s : AMap Nat), Fr P (fun _ => True) f → Fr P (fun _ => True) ((convertLets v f) s).1
  | .mk f u, v, s, h => by
    have h := un h
    have an : ∀ {e : String} {g : G ν}, Fr P (Ext e fun _ => True) g → Fr P (fun _ => True) g := fun h => h.mono fun _ _ => trivial
    have na : ∀ {e : String} {g : G ν}, Fr P (fun _ => True) g → Fr P (Ext e fun _ => True) g := fun h => h.mono fun _ _ => .inr trivial
    unfold convertLets
    cases f with
    | TT | FF | eqConst | pred => exact mk' trivial
    | pred' r ts g => exact mk' ⟨h.1, cl g v s h.2⟩
    | flet' r e vs g k => exact mk' ⟨h.1, cl g _ _ h.2.1, cl k _ _ h.2.2⟩
    | flet r e vs g k => exact mk' ⟨h.1, cl g _ _ h.2.1, na (cl k _ _ (an h.2.2))⟩
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact mk' (cl g v s h)
    | and _ fs | or _ fs => exact mk' (clL fs v s h)
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact mk' ⟨cl g v s h.1, cl k v _ h.2⟩
theorem clL {P : Prop} : ∀ (fs : List (G ν)) (v : AMap String) (s : AMap Nat), AllF P (fun _ => True) fs → AllF P (fun _ => True) ((convertLetsL v fs) s).1
  | [], v, s, _ => by unfold convertLetsL; exact gl_nil
  | f :: fs, v, s, h => by unfold convertLetsL; rw [gl_cons] at h; exact gl_cons.2 ⟨cl f v _ h.1, clL fs v s h.2⟩
end

set_option maxHeartbeats 2000000 in
mutual
/-- Formulas equal but for bound variables have the same free names. -/
theorem al : ∀ (f g : G ν) (env : List (ν × ν)), F.hasPrime f = false → F.alpha env f g = true → fr f = fr g
  | .mk f _, .mk g _, env, hp, h => by simp only [F.alpha] at h; simp only [F.hasPrime] at hp; simp only [fr]; exact alF f g env hp h
theorem alF : ∀ (f g : Form ν Unit) (env : List (ν × ν)), Form.hasPrime f = false → Form.alpha env f g = true → frF f = frF g := by
  intro f g env hp h
  unfold Form.alpha at h
  split at h <;> (try simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h) <;>
    simp only [Form.hasPrime, Bool.or_eq_false_iff, reduceCtorEq] at hp <;> simp only [frF] <;>
    first
      | (with_reducible rfl)
      | (rw [h.1]; done)
      | (with_reducible exact al _ _ _ hp h)
      | (with_reducible exact al _ _ _ hp h.2)
      | (with_reducible exact alL _ _ _ hp h)
      | (with_reducible exact alL _ _ _ hp h.2)
      | (rw [al _ _ _ hp.1 h.1, al _ _ _ hp.2 h.2]; done)
      | (rw [al _ _ _ hp.1 h.1.2, al _ _ _ hp.2 h.2]; done)
      | (rw [al _ _ _ hp.1 h.1.2, al _ _ _ hp.2 h.2, h.1.1.1.1.1.1.1])
theorem alL : ∀ (fs gs : List (G ν)) (env : List (ν × ν)), F.hasPrimeL fs = false → F.alphaList env fs gs = true → frL fs = frL gs := by
  intro fs gs env hp h
  unfold F.alphaList at h
  split at h
  · rfl
  · simp only [Bool.and_eq_true] at h; simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    simp only [frL]; rw [al _ _ _ hp.1 h.1, alL _ _ _ hp.2 h.2]
  · cases h
end

/-! ### `dropDeadRen` -/

/-- What an atom `r` becomes under `al` is in `B'`. -/
def Dd (B B' : String → Prop) (al : AMap (String × List Bool)) : Prop := ∀ r, B r → B' (match al.find r with | some x => x.1 | none => r)

theorem dd_set {B B' : String → Prop} {al : AMap (String × List Bool)} (h : Dd B B' al) (r x : String) (k : List Bool) :
    Dd (Ext r B) (Ext x B') (al.set r (x, k)) := by
  intro r' hr
  rw [amap_find_set]
  by_cases e : r' = r
  · subst e; simp only [if_true]; exact .inl rfl
  · have e' : ¬ r = r' := fun h => e h.symm
    simp only [e, e', if_false]; exact .inr (h _ (hr.resolve_left e))

mutual
theorem dd {B B' : String → Prop} : ∀ (f : G ν) (al : AMap (String × List Bool)), Fr False B f → Dd B B' al → Fr False B' (dropDeadRen al f)
  | .mk f u, al, h, hv => by
    have h := un h
    unfold dropDeadRen
    cases f with
    | TT | FF | eqConst => exact mk' trivial
    | pred r ts =>
      have := hv r h
      refine mk' ?_
      dsimp only
      split <;> rename_i e <;> rw [e] at this <;> exact this
    | pred' | flet' => exact h.1.elim
    | flet r e vs g k =>
      have K : ∀ keep : List Bool, PartF False B' (if keep.all id = true
          then Form.flet r e vs (dropDeadRen al g) (dropDeadRen (al.set r (r, keep)) k)
          else Form.flet (ddName r) e (keepOnly keep vs) (dropDeadRen al g) (dropDeadRen (al.set r (ddName r, keep)) k)) := by
        intro keep
        split
        · exact ⟨trivial, dd g al h.2.1 hv, dd k _ h.2.2 (dd_set hv _ _ _)⟩
        · exact ⟨trivial, dd g al h.2.1 hv, dd k _ h.2.2 (dd_set hv _ _ _)⟩
      exact mk' (K _)
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact mk' (dd g al h hv)
    | and _ fs | or _ fs => exact mk' (ddL fs al h hv)
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact mk' ⟨dd g al h.1 hv, dd k al h.2 hv⟩
theorem ddL {B B' : String → Prop} : ∀ (fs : List (G ν)) (al : AMap (String × List Bool)), AllF False B fs → Dd B B' al → AllF False B' (dropDeadRenL al fs)
  | [], _, _, _ => by unfold dropDeadRenL; exact gl_nil
  | f :: fs, al, h, hv => by
    unfold dropDeadRenL; rw [gl_cons] at h ⊢
    exact ⟨dd f al h.1 hv, ddL fs al h.2 hv⟩
end

theorem ofConst_names {P : Prop} {B : String → Prop} {b : Bool} : PartF P B (ofConst b : Form ν Unit) := by cases b <;> trivial

mutual
/-- `cfold` adds no names. -/
theorem cf {P : Prop} {B : String → Prop} (env : AMap Bool) : ∀ (f : G ν), Fr P B f → Fr P B (cfold env f)
  | .mk f u, h => by unfold cfold; exact mk' (cfF env f (un h))
theorem cfF {P : Prop} {B : String → Prop} (env : AMap Bool) : ∀ (f : Form ν Unit), PartF P B f → PartF P B (cfoldForm env f)
  | .TT, _ | .FF, _ | .eqConst .., _ => by simp only [cfoldForm]; trivial
  | .pred' .., h | .flet' .., h | .agg .., h | .top .., h => by simpa only [cfoldForm] using h
  | .pred r ts, h => by
    simp only [cfoldForm]
    repeat' split
    all_goals first | exact h | trivial
  | .flet r e vs g k, h => by simp only [cfoldForm]; exact ⟨h.1, cf env g h.2.1, cf _ k h.2.2⟩
  | .neg g, h => by
    have h1 := cf env g h
    simp only [cfoldForm]
    split
    · exact ofConst_names
    · exact h1
  | .and _ fs, h | .or _ fs, h => by
    have h1 := cfL env fs h
    simp only [cfoldForm]
    split
    · trivial
    · split
      · trivial
      · rename_i g e
        exact ofForm ((h1.sub fun g hg => List.mem_of_mem_filter hg) g (by rw [e]; exact .head _))
      · exact h1.sub fun g hg => List.mem_of_mem_filter hg
  | .exists _ g, h | .forall _ g, h | .once _ g, h | .eventually _ g, h => by
    have h1 := cf env g h
    simp only [cfoldForm]
    split
    · trivial
    · exact h1
  | .imp _ g k, h => by simp only [cfoldForm]; exact ⟨cf env g h.1, cf env k h.2⟩
  | .since _ _ g k, h | .until _ _ g k, h => by
    have h1 := cf env g h.1; have h2 := cf env k h.2
    simp only [cfoldForm]
    split
    · trivial
    · exact ⟨h1, h2⟩
  | .prev _ g, h | .next _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [cfoldForm]; exact cf env g h
theorem cfL {P : Prop} {B : String → Prop} (env : AMap Bool) : ∀ (fs : List (G ν)), AllF P B fs → AllF P B (cfoldList env fs)
  | [], _ => by simp only [cfoldList]; exact gl_nil
  | f :: fs, h => by simp only [cfoldList]; rw [gl_cons] at h ⊢; exact ⟨cf env f h.1, cfL env fs h.2⟩
end

mutual
/-- `acPlain` adds no names. -/
theorem ap {P : Prop} {B : String → Prop} : ∀ (f : G ν), Fr P B f → Fr P B (acPlain f)
  | .mk f u, h => by
    unfold acPlain
    split
    · exact gac _ h
    · exact mk' (apF f (un h))
theorem apF {P : Prop} {B : String → Prop} : ∀ (f : Form ν Unit), PartF P B f → PartF P B (acPlainForm f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h | .pred' .., h | .flet' .., h | .agg .., h | .top .., h => by
    simpa only [acPlainForm] using h
  | .flet _ _ _ g k, h => by simp only [acPlainForm]; exact ⟨h.1, ap g h.2.1, ap k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [acPlainForm]; exact apL fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [acPlainForm]; exact ⟨ap g h.1, ap k h.2⟩
  | .neg g, h | .exists _ g, h | .forall _ g, h | .prev _ g, h | .next _ g, h | .once _ g, h | .eventually _ g, h
  | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by simp only [acPlainForm]; exact ap g h
theorem apL {P : Prop} {B : String → Prop} : ∀ (fs : List (G ν)), AllF P B fs → AllF P B (acPlainList fs)
  | [], _ => by simp only [acPlainList]; exact gl_nil
  | f :: fs, h => by simp only [acPlainList]; rw [gl_cons] at h ⊢; exact ⟨ap f h.1, apL fs h.2⟩
end


/-- What the lets in scope (`v`) make of an atom: one that stays has a name in `Bo`, and an instance has the names of the body. -/
def V (Bi Bo : String → Prop) (v : AMap (Bool × List ν × G ν)) : Prop :=
  ∀ r, Bi r → match v.find r with
    | none => Bo r
    | some x => (x.1 = true → Bo r) ∧ Fr True Bo x.2.2

theorem v_keep {Bi Bo : String → Prop} {v : AMap (Bool × List ν × G ν)} (h : V Bi Bo v) {r : String} {vs : List ν} {g : G ν} (hg : Fr True Bo g) :
    V (Ext r Bi) (Ext r Bo) (v.set r (true, vs, g)) := by
  intro r' hr
  rw [amap_find_set]
  by_cases e : r' = r
  · subst e; simp only [if_true]; exact ⟨fun _ => .inl rfl, hg.mono fun _ h => .inr h⟩
  · have := h r' (hr.resolve_left e)
    have e' : ¬ r = r' := fun h => e h.symm
    simp only [e, e', if_false]
    split
    · rename_i e0; rw [e0] at this; exact .inr this
    · rename_i e0; rw [e0] at this; exact ⟨fun h => .inr (this.1 h), this.2.mono fun _ h => .inr h⟩

theorem v_inline {Bi Bo : String → Prop} {v : AMap (Bool × List ν × G ν)} (h : V Bi Bo v) {r : String} {vs : List ν} {g : G ν} (hg : Fr True Bo g) :
    V (Ext r Bi) Bo (v.set r (false, vs, g)) := by
  intro r' hr
  rw [amap_find_set]
  by_cases e : r' = r
  · subst e; simp only [if_true]; exact ⟨fun h => (by cases h), hg⟩
  · have := h r' (hr.resolve_left e)
    have e' : ¬ r = r' := fun h => e h.symm
    simp only [e, e', if_false]; exact this

mutual
/-- `unrollLet` adds no names. -/
theorem ul {Bi Bo : String → Prop} (mo ac : Bool) : ∀ (f : G ν) (v : AMap (Bool × List ν × G ν)), Fr True Bi f → V Bi Bo v →
    ∀ g, unrollLet mo v f ac = .ok g → Fr True Bo g
  | .mk f u, v, h, hv, g, e => by
    have h := un h
    unfold unrollLet at e
    cases f with
    | TT | FF | eqConst => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mk' trivial
    | pred r ts =>
      have hr := hv r h
      have I : ∀ x : Bool × List ν × G ν, Fr True Bo x.2.2 → ∀ g, (do
          let t ← substOf x.2.1 ts
          let b ← subst t x.2.2
          let y ← pure (Form.pred' r ts b)
          pure (F.mk y u) : Except String (G ν)) = .ok g → Fr True Bo g := by
        intro x hx g e
        obtain ⟨_, -, e⟩ := except_bind_ok e; obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
        cases e'; cases e; exact mk' ⟨trivial, sb _ _ hx _ e1⟩
      dsimp only at e
      split at e
      · rename_i e0; rw [e0] at hr; cases e; exact mk' hr
      · rename_i e0; rw [e0] at hr; exact I _ hr.2 _ e
      · rename_i e0; rw [e0] at hr
        split at e
        · cases e; exact mk' (hr.1 rfl)
        · exact I _ hr.2 _ e
    | pred' | flet' => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'
    | flet r en vs g k =>
      obtain ⟨g1, e1, e'⟩ := except_bind_ok e
      have h1 := ul mo ac g v h.2.1 hv _ e1
      have h2 : Fr True Bo (if ac = true then acSimplify g1 else g1) := by split; exacts [gac _ h1, h1]
      dsimp only at e'
      generalize (if ac = true then acSimplify g1 else g1) = g2 at e' h2
      split at e' <;>
      · obtain ⟨_, e2, e'⟩ := except_bind_ok e'; obtain ⟨_, e3, e'⟩ := except_bind_ok e'; cases e3; cases e'
        first
          | exact mk' ⟨trivial, h2, ul mo ac k _ h.2.2 (v_keep hv h2) _ e2⟩
          | exact mk' ⟨trivial, h2, ul mo ac k _ h.2.2 (v_inline hv h2) _ e2⟩
    | agg _ _ _ _ f | top _ _ _ _ f | neg f | «exists» _ f | «forall» _ f | prev _ f | next _ f | once _ f | eventually _ f
    | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' (ul mo ac f v h hv _ e1)
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' (ulL mo ac fs v h hv _ e1)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      exact mk' ⟨ul mo ac f v h.1 hv _ e1, ul mo ac k v h.2 hv _ e2⟩
theorem ulL {Bi Bo : String → Prop} (mo ac : Bool) : ∀ (fs : List (G ν)) (v : AMap (Bool × List ν × G ν)), AllF True Bi fs →
    V Bi Bo v → ∀ gs, unrollLetL mo v fs ac = .ok gs → AllF True Bo gs
  | [], _, _, _, gs, e => by unfold unrollLetL at e; cases e; exact gl_nil
  | f :: fs, v, h, hv, gs, e => by
    unfold unrollLetL at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [gl_cons] at h ⊢; exact ⟨ul mo ac f v h.1 hv _ e1, ulL mo ac fs v h.2 hv _ e2⟩
end

theorem addQ {P : Prop} {B : String → Prop} {f : Form ν Unit} (h : PartF P B f) : ∀ qs : List (Bool × ν), PartF P B (addQuants f qs)
  | [] => h
  | (true, _) :: qs | (false, _) :: qs => by unfold addQuants; exact mk' (addQ h qs)

/-- `pushQuants` adds no names. -/
theorem pq {P : Prop} {B : String → Prop} : ∀ (k : ℕ) (f : G ν) (qs : List (Bool × ν)), sizeOf f ≤ k → Fr P B f → Fr P B (pushQuants qs f)
  | 0, .mk f u, qs, hk, _ => by simp at hk
  | k + 1, .mk f u, qs, hk, h => by
    have h := un h
    have rl : ∀ (g : G ν) qs, sizeOf g ≤ k → Fr P B g → Fr P B (addRelevantQuants qs g) := fun g qs hs hg => by
      unfold addRelevantQuants; exact pq k g _ hs hg
    have rs : ∀ (fs : List (G ν)) qs, sizeOf fs ≤ k → AllF P B fs → AllF P B (fs.attach.map fun ⟨g, _⟩ => addRelevantQuants qs g) := by
      intro fs qs hs hf g hg
      obtain ⟨⟨g0, h0⟩, -, rfl⟩ := List.mem_map.1 hg
      exact rl g0 qs (by have := List.sizeOf_lt_of_mem h0; omega) (hf g0 h0)
    unfold pushQuants
    cases f with
    | TT | FF | eqConst | pred | pred' => exact mk' (addQ h _)
    | flet _ _ _ g l | flet' _ _ _ g l =>
      simp only [F.mk.sizeOf_spec, Form.flet.sizeOf_spec, Form.flet'.sizeOf_spec] at hk
      exact mk' ⟨h.1, pq k g _ (by omega) h.2.1, pq k l _ (by omega) h.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | next _ g | eventually _ g | always _ g =>
      simp only [F.mk.sizeOf_spec, Form.agg.sizeOf_spec, Form.top.sizeOf_spec, Form.next.sizeOf_spec, Form.eventually.sizeOf_spec,
        Form.always.sizeOf_spec] at hk
      refine mk' (addQ ?_ _); exact pq k g _ (by omega) h
    | neg g | type g _ | label _ g =>
      simp only [F.mk.sizeOf_spec, Form.neg.sizeOf_spec, Form.type.sizeOf_spec, Form.label.sizeOf_spec] at hk
      exact mk' (pq k g _ (by omega) h)
    | «exists» _ g | «forall» _ g =>
      simp only [F.mk.sizeOf_spec, Form.exists.sizeOf_spec, Form.forall.sizeOf_spec] at hk
      exact mk' (ofForm (pq k g _ (by omega) h))
    | prev _ g | once _ g | historically _ g =>
      simp only [F.mk.sizeOf_spec, Form.prev.sizeOf_spec, Form.once.sizeOf_spec, Form.historically.sizeOf_spec] at hk
      refine mk' (addQ ?_ _); exact rl g _ (by omega) h
    | and _ fs | or _ fs =>
      simp only [F.mk.sizeOf_spec, Form.and.sizeOf_spec, Form.or.sizeOf_spec] at hk
      refine mk' (addQ ?_ _); exact rs fs _ (by omega) h
    | imp _ g l =>
      simp only [F.mk.sizeOf_spec, Form.imp.sizeOf_spec] at hk
      refine mk' (addQ ?_ _); exact ⟨rl g _ (by omega) h.1, rl l _ (by omega) h.2⟩
    | since _ _ g l | «until» _ _ g l =>
      simp only [F.mk.sizeOf_spec, Form.since.sizeOf_spec, Form.until.sizeOf_spec] at hk
      refine mk' (addQ ?_ _); exact ⟨pq k g _ (by omega) h.1, pq k l _ (by omega) h.2⟩

mutual
/-- `pushInst` adds no names. -/
theorem pi {P : Prop} {B : String → Prop} : ∀ (f : G ν), Fr P B f → Fr P B (pushInst f)
  | .mk f u, h => by unfold pushInst; exact mk' (piF f (un h))
theorem piF {P : Prop} {B : String → Prop} : ∀ (f : Form ν Unit), PartF P B f → PartF P B (pushInstForm f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [pushInstForm] using h
  | .pred' _ _ g, h => by simp only [pushInstForm]; exact ⟨h.1, pq _ _ _ le_rfl (pi g h.2)⟩
  | .flet _ _ _ g k, h | .flet' _ _ _ g k, h => by simp only [pushInstForm]; exact ⟨h.1, pi g h.2.1, pi k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [pushInstForm]; exact piL fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [pushInstForm]; exact ⟨pi g h.1, pi k h.2⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h | .neg g, h | .exists _ g, h | .forall _ g, h | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [pushInstForm]; exact pi g h
theorem piL {P : Prop} {B : String → Prop} : ∀ (fs : List (G ν)), AllF P B fs → AllF P B (pushInstList fs)
  | [], _ => by simp only [pushInstList]; exact gl_nil
  | f :: fs, h => by simp only [pushInstList]; rw [gl_cons] at h ⊢; exact ⟨pi f h.1, piL fs h.2⟩
end

theorem fsA {P : Prop} {B : String → Prop} {f g : G ν} (hf : Fr P B f) (hg : Fr P B g) : Fr P B (fixSA f g) := by
  have O : Fr P B (dummy (.once Interval.full g)) := mk' hg
  have X : Fr P B (dummy (.and .N [dummy (.neg f), dummy (.neg g), dummy (.prev Interval.full (dummy (.once Interval.full g)))])) :=
    mk' (gl_cons.2 ⟨mk' hf, gl_cons.2 ⟨mk' hg, gl_cons.2 ⟨mk' O, gl_nil⟩⟩⟩)
  unfold fixSA
  exact mk' (gl_cons.2 ⟨O, gl_cons.2 ⟨mk' (show Fr P B (dummy (.since ..)) from mk' ⟨mk' (gl_cons.2 ⟨mk' hg, gl_cons.2 ⟨mk' (show Fr P B _ from mk' X), gl_nil⟩⟩), X⟩), gl_nil⟩⟩)

mutual
/-- `fixS` adds no names. -/
theorem fs {P : Prop} {B : String → Prop} : ∀ (f : G ν), Fr P B f → Fr P B (fixS f)
  | .mk f u, h => by
    have h := un h
    unfold fixS
    cases f with
    | TT | FF | eqConst | pred => exact mk' h
    | pred' _ _ g => exact mk' ⟨h.1, fs g h.2⟩
    | flet _ _ _ g k | flet' _ _ _ g k => exact mk' ⟨h.1, fs g h.2.1, fs k h.2.2⟩
    | since _ _ g k =>
      have h1 := fs g h.1; have h2 := fs k h.2
      dsimp only
      split
      · exact fsA h1 h2
      · split
        · exact mk' ⟨mk' (gl_cons.2 ⟨h1, gl_cons.2 ⟨mk' (show Fr P B _ from mk' h2), gl_nil⟩⟩), h2⟩
        · exact mk' ⟨h1, h2⟩
    | and _ gs | or _ gs => exact mk' (fsL gs h)
    | imp _ g k | «until» _ _ g k => exact mk' ⟨fs g h.1, fs k h.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact mk' (fs g h)
theorem fsL {P : Prop} {B : String → Prop} : ∀ (gs : List (G ν)), AllF P B gs → AllF P B (fixSL gs)
  | [], _ => by unfold fixSL; exact gl_nil
  | f :: gs, h => by unfold fixSL; rw [gl_cons] at h ⊢; exact ⟨fs f h.1, fsL gs h.2⟩
end

mutual
/-- `inl` adds no names. -/
theorem il {P : Prop} {B : String → Prop} : ∀ (f : G ν), Fr P B f → Fr P B (F.inl f)
  | .mk f u, h => by unfold F.inl; exact mk' (ilF f (un h))
theorem ilF {P : Prop} {B : String → Prop} : ∀ (f : Form ν Unit), PartF P B f → PartF P B (Form.inl f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [Form.inl] using h
  | .pred' _ _ g, h => by simp only [Form.inl]; exact ofForm (il g h.2)
  | .flet' _ _ _ _ k, h => by simp only [Form.inl]; exact ofForm (il k h.2.2)
  | .flet _ _ _ g k, h => by simp only [Form.inl]; exact ⟨h.1, il g h.2.1, il k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [Form.inl]; exact ilL fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [Form.inl]; exact ⟨il g h.1, il k h.2⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h | .neg g, h | .exists _ g, h | .forall _ g, h | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [Form.inl]; exact il g h
theorem ilL {P : Prop} {B : String → Prop} : ∀ (fs : List (G ν)), AllF P B fs → AllF P B (F.inlList fs)
  | [], _ => by unfold F.inlList; exact gl_nil
  | f :: fs, h => by unfold F.inlList; rw [gl_cons] at h ⊢; exact ⟨il f h.1, ilL fs h.2⟩
end


end
end EnfflashVerified.FreeNames
