/-
  **The atoms of a trigger** (D4, for the termination check): `HA P f`: `P` holds of each event or LET atom of `f`. The compiler's steps on
  formulas and triggers keep it (text from `Proof/New/EnfNames.lean`, which has it for the names alone).
-/
import Proof.New.EnfNames
import Proof.New.Typing.Clause
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Efc Efc.Enf
open EnfflashVerified.EnfNames (mem_dedupBy)
open GuardKeep (pullGuardC quantStepC)
namespace AtomsOf

section
variable {P : String → List TT → Prop}

mutual
def HA (P : String → List TT → Prop) : TF → Prop
  | .mk f _ => HAo P f
def HAo (P : String → List TT → Prop) : Form TVar Unit → Prop
  | .TT | .FF | .eqConst .. => True
  | .pred e ts => P e ts
  | .pred' e ts f => P e ts ∧ HA P f
  | .flet _ _ _ f g | .flet' _ _ _ f g => True ∧ HA P f ∧ HA P g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => HA P f
  | .and _ fs | .or _ fs => HAs P fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => HA P f ∧ HA P g
def HAs (P : String → List TT → Prop) : List TF → Prop
  | [] => True
  | f :: fs => HA P f ∧ HAs P fs
end

def AllA (P : String → List TT → Prop) (fs : List TF) : Prop := ∀ f ∈ fs, HA P f

/-- `HAo`, one step. -/
def Pt (P : String → List TT → Prop) : Form TVar Unit → Prop
  | .TT | .FF | .eqConst .. => True
  | .pred e ts => P e ts
  | .pred' e ts f => P e ts ∧ HA P f
  | .flet _ _ _ f g | .flet' _ _ _ f g => True ∧ HA P f ∧ HA P g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => HA P f
  | .and _ fs | .or _ fs => AllA P fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => HA P f ∧ HA P g

theorem gl_nil : AllA P ([] : List TF) := fun _ h => nomatch h
theorem gl_cons {f : TF} {fs : List TF} : AllA P (f :: fs) ↔ HA P f ∧ AllA P fs := by simp [AllA]
theorem gl_append {fs gs : List TF} : AllA P (fs ++ gs) ↔ AllA P fs ∧ AllA P gs := by
  simp only [AllA, List.mem_append, or_imp, forall_and]
theorem AllA.sub {fs gs : List TF} (h : AllA P fs) (hs : ∀ g ∈ gs, g ∈ fs) : AllA P gs := fun g hg => h g (hs g hg)
theorem has : ∀ {fs : List TF}, HAs P fs ↔ AllA P fs
  | [] => by simp [HAs, AllA]
  | f :: fs => by rw [gl_cons, HAs, has]
theorem gf_mk {f : Form TVar Unit} {i : Unit} : HA P (.mk f i) ↔ HAo P f := by rw [HA]
theorem gf_form {f : TF} : HAo P f.form ↔ HA P f := by cases f; exact gf_mk.symm
theorem gparts {f : Form TVar Unit} : HAo P f ↔ Pt P f := by cases f <;> simp only [HAo, Pt, has]
theorem unpr {f : TF} (h : HA P f) : HAo P (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := gf_form.2 h; rw [hg, gparts] at this; exact gf_form.2 this.2
  · exact gf_form.2 h

theorem dedup {fs : List (TF)} (h : AllA P fs) : AllA P (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (TF)), AllA P fs → AllA P acc → AllA P (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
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

theorem subsumed {p : TF → List (TF)} {fs : List (TF)} (h : AllA P fs) : AllA P (removeSubsumed p fs) := by
  intro g hg
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_step {s : Side} {fs : List (TF)} {f : TF} (h : AllA P fs) (hf : HA P f) : AllA P (andStep s fs f) := by
  have hu := unpr hf
  have h1 : AllA P (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e, gparts] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_step {s : Side} {fs : List (TF)} {f : TF} (h : AllA P fs) (hf : HA P f) : AllA P (orStep s fs f) := by
  have hu := unpr hf
  have h1 : AllA P (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e, gparts] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem steps {st : List (TF) → TF → List (TF)} (hst : ∀ fs f, AllA P fs → HA P f → AllA P (st fs f)) :
    ∀ (l acc : List (TF)), AllA P l → AllA P acc → AllA P (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => steps hst l _ (gl_cons.1 hl).2 (hst _ _ h (gl_cons.1 hl).1)

theorem finish_and {s : Side} {fs : List (TF)} (h : AllA P fs) : Pt P (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact gparts.1 (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem finish_or {s : Side} {fs : List (TF)} (h : AllA P fs) : Pt P (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact gparts.1 (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem keep_vars {f g : TF} (hf : HA P f) (hg : HA P g) : HA P (keepVars f g) := by
  unfold keepVars; split <;> assumption
theorem keep_pars {xs : List String} {f g : TF} (hf : HA P f) (hg : HA P g) : HA P (keepPars xs f g) := by
  unfold keepPars; split <;> assumption

mutual
/-- **`acSimplify` adds no names.** -/
theorem gac : ∀ (f : TF), HA P f → HA P (acSimplify f)
  | .mk f i, h => by rw [acSimplify, gf_mk, gparts]; exact acForm f (gparts.1 (gf_mk (i := ()).1 h))
termination_by f => sizeOf f

theorem acForm : ∀ (f : Form TVar Unit), Pt P f → Pt P (acSimplifyCore f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [acSimplifyCore] using h
  | .pred' e t f, h => by simp only [acSimplifyCore]; exact ⟨h.1, gac f h.2⟩
  | .flet r e vs f g, h | .flet' r e vs f g, h => by simp only [acSimplifyCore]; exact ⟨h.1, keep_pars h.2.1 (gac f h.2.1), gac g h.2.2⟩
  | .agg s op x y f, h | .top s op x y f, h => by simp only [acSimplifyCore]; exact keep_vars h (gac f h)
  | .prev i f, h | .next i f, h => by simp only [acSimplifyCore]; exact gac f h
  | .neg (.mk (.neg g) _), h => by
    simp only [acSimplifyCore]; exact gparts.1 (gf_form.2 (gac g (gparts.1 (gf_mk (i := ()).1 h))))
  | .neg f, h => by
    have h1 := gac f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      exact gparts.1 (gf_form.2 (gac g (gparts.1 (gf_mk (i := ()).1 h))))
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

theorem acL : ∀ (fs : List (TF)), AllA P fs → AllA P (acSimplifyList fs)
  | [], _ => by simp only [acSimplifyList]; exact gl_nil
  | f :: fs, h => by
    simp only [acSimplifyList]; rw [gl_cons] at h ⊢; exact ⟨gac f h.1, acL fs h.2⟩
termination_by fs => sizeOf fs
end

mutual
/-- `pushNegs` adds no names. -/
theorem gpn (p : Bool) : ∀ (f : TF), HA P f → HA P (pushNegs p f)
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
theorem gpnL (p : Bool) : ∀ (fs : List (TF)), AllA P fs → AllA P (pushNegsList p fs)
  | [], _ => by simp only [pushNegsList]; exact gl_nil
  | f :: fs, h => by simp only [pushNegsList]; rw [gl_cons] at h ⊢; exact ⟨gpn p f h.1, gpnL p fs h.2⟩
end

theorem mk_iff {f : Form TVar Unit} : HA P (mkF f) ↔ Pt P f := gf_mk.trans gparts

/-- `P` holds of all the names of the trigger. -/
def TA (P : String → List TT → Prop) (t : Trigger) : Prop := HA P t.filter ∧ ∀ g ∈ t.guards, AllA P g

theorem nt_make {f : TF} (h : HA P f) : TA P (Trigger.make f) := ⟨h, fun _ h => nomatch h⟩

theorem to_formula {p : Bool} {t : Trigger} (h : TA P t) : HA P (t.toFormula p) := by
  have h1 : HA P (acSimplify (pushNegs true t.filter)) := gac _ (gpn _ _ h.1)
  unfold Trigger.toFormula
  dsimp only
  split
  · exact h1
  · have h2 : HA P (mkF (.or .N (t.guards.map fun fs => mkF (.and .N fs)))) := mk_iff.2 fun f hf => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact mk_iff.2 (h.2 g hg)
    split
    · exact mk_iff.2 (gl_cons.2 ⟨h2, gl_cons.2 ⟨h1, gl_nil⟩⟩)
    · exact mk_iff.2 ⟨h2, h1⟩

theorem mem_dedupBy {α : Type} {eq : α → α → Bool} {l : List α} {x : α} (h : x ∈ stableDedupBy eq l) : x ∈ l := by
  have : ∀ (l acc : List α), ∀ x ∈ l.foldl (fun acc x => if acc.any (eq · x) then acc else x :: acc) acc, x ∈ l ∨ x ∈ acc := by
    intro l
    induction l with
    | nil => intro acc x h; exact .inr h
    | cons y l ih =>
      intro acc x h
      rcases ih _ x h with h | h
      · exact .inl (.tail _ h)
      · dsimp only at h
        split at h
        · exact .inr h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl (.head _)
          · exact .inr h
  exact (this l [] x (List.mem_reverse.1 h)).elim id fun h => nomatch h

theorem nt_dedup {t : Trigger} (h : TA P t) : TA P t.dedup := by
  refine ⟨h.1, fun g hg f hf => ?_⟩
  simp only [Trigger.dedup, List.mem_map, List.mem_filter] at hg
  obtain ⟨⟨g', i⟩, ⟨hm, -⟩, rfl⟩ := hg
  have h1 := mem_dedupBy (List.of_mem_zip hm).1
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 h1
  exact h.2 g0 hg0 f (mem_dedupBy hf)

mutual
theorem pullAux (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, AllA P g) :
    ∀ (p : Bool) (f : TF), HA P f → ∀ t, pullGuardAux m x al tr base p f = some t → TA P t
  | p, .mk form i, h, t, ht => by
    have hg : TA P { guards := base.map (F.mk form i :: ·), filter := mkF .TT } := ⟨mk_iff.2 trivial, fun g hg => by
      obtain ⟨g0, h0, rfl⟩ := List.mem_map.1 hg; exact gl_cons.2 ⟨h, hb g0 h0⟩⟩
    have h' := gparts.1 (gf_mk (i := ()).1 h)
    cases form with
    | TT | FF => cases p <;> simp [pullGuardAux] at ht
    | pred r ts | eqConst r ts =>
      cases p <;> simp only [pullGuardAux] at ht
      · cases ht
      · repeat' split at ht
        all_goals first | cases ht; done | (cases ht; exact hg)
    | neg f =>
      simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      obtain ⟨t0, e, rfl⟩ := ht
      have h0 := pullAux m x al tr base hb _ f h' t0 e
      exact ⟨gac _ (mk_iff.2 h0.1), h0.2⟩
    | and s fs =>
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨ts, e, rfl⟩ := ht
        have h0 := pullAll m x al tr base hb _ fs h' ts e
        exact ⟨gac _ (mk_iff.2 fun f hf => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf; exact to_formula (h0 u hu)),
          fun g hg => by obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg; exact (h0 u hu).2 g hg⟩
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        have h0 := pullFind m x al tr base hb _ fs h' _ _ e
        exact ⟨gac _ (gf_mk.2 (gparts.2 (gl_append.2 ⟨h'.sub fun g hg => List.mem_of_mem_take hg, gl_cons.2 ⟨h0.1,
          h'.sub fun g hg => List.mem_of_mem_drop (List.mem_of_mem_drop hg)⟩⟩))), h0.2⟩
    | or s fs =>
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        have h0 := pullFind m x al tr base hb _ fs h' _ _ e
        exact ⟨gac _ (gf_mk.2 (gparts.2 (gl_append.2 ⟨h'.sub fun g hg => List.mem_of_mem_take hg, gl_cons.2 ⟨h0.1,
          h'.sub fun g hg => List.mem_of_mem_drop (List.mem_of_mem_drop hg)⟩⟩))), h0.2⟩
      · obtain ⟨ts, e, rfl⟩ := ht
        have h0 := pullAll m x al tr base hb _ fs h' ts e
        exact ⟨gac _ (mk_iff.2 fun f hf => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf; exact to_formula (h0 u hu)),
          fun g hg => by obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg; exact (h0 u hu).2 g hg⟩
    | imp s f g =>
      cases p <;> simp only [pullGuardAux] at ht
      · split at ht
        · cases ht
          have h0 := pullAux m x al tr base hb _ f h'.1 _ ‹pullGuardAux m x al tr base true f = some _›
          exact ⟨gac _ (mk_iff.2 ⟨h0.1, h'.2⟩), h0.2⟩
        · cases ht
          have h0 := pullAux m x al tr base hb _ g h'.2 _ ‹pullGuardAux m x al tr base false g = some _›
          exact ⟨gac _ (mk_iff.2 ⟨h'.1, h0.1⟩), h0.2⟩
        · cases ht
      · split at ht
        · rename_i t1 t2 e1 e2
          cases ht
          have h1 := pullAux m x al tr base hb _ f h'.1 t1 e1
          have h2 := pullAux m x al tr base hb _ g h'.2 t2 e2
          exact ⟨h, fun g hg => (List.mem_append.1 hg).elim (h1.2 g) (h2.2 g)⟩
        · cases ht
    | «exists» y f | «forall» y f =>
      simp only [pullGuardAux] at ht
      split at ht
      · simp only [Option.map_eq_some_iff] at ht
        obtain ⟨t0, e, rfl⟩ := ht
        exact ⟨h', (pullAux m x al tr base hb _ f h' t0 e).2⟩
      · cases ht
    | label s f =>
      simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      obtain ⟨t0, e, rfl⟩ := ht
      have h0 := pullAux m x al tr base hb _ f h' t0 e
      exact ⟨gf_mk.2 (gparts.2 h0.1), h0.2⟩
    | agg _ _ _ _ f | top _ _ _ _ f =>
      simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      obtain ⟨t0, e, rfl⟩ := ht
      exact ⟨h, (pullAux m x al tr base hb _ f h' t0 e).2⟩
    | _ => simp [pullGuardAux] at ht
theorem pullFind (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, AllA P g) :
    ∀ (p : Bool) (fs : List TF), AllA P fs → ∀ i r, pullGuardFind m x al tr base p fs i = some r → TA P r.2
  | p, [], _, i, r, h => by simp [pullGuardFind] at h
  | p, f :: fs, hf, i, r, h => by
    rw [gl_cons] at hf
    simp only [pullGuardFind] at h
    split at h
    · rename_i t e; cases h; exact pullAux m x al tr base hb p f hf.1 t e
    · exact pullFind m x al tr base hb p fs hf.2 _ r h
theorem pullAll (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, AllA P g) :
    ∀ (p : Bool) (fs : List TF), AllA P fs → ∀ r, pullGuardAll m x al tr base p fs = some r → ∀ t ∈ r, TA P t
  | p, [], _, r, h => by simp only [pullGuardAll, Option.some.injEq] at h; subst h; exact fun _ h => nomatch h
  | p, f :: fs, hf, r, h => by
    rw [gl_cons] at hf
    simp only [pullGuardAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, e, ts, es, rfl⟩ := h
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact pullAux m x al tr base hb p f hf.1 _ e
    · exact pullAll m x al tr base hb p fs hf.2 ts es u hu
end

theorem ta_try {m : LetMap} {x : TVar} {p : Bool} {t t1 : Trigger} {al : Bool} (h : TA P t) (e : tryPullingGuard m x p t al = some t1) : TA P t1 := by
  unfold tryPullingGuard at e
  dsimp only at e
  split at e
  · cases e; exact h
  · refine pullAux m x al t _ ?_ p _ h.1 _ e
    split
    · intro g hg; rw [List.mem_singleton.1 hg]; exact gl_nil
    · exact h.2

/-! ### Other names -/

mutual
theorem ren {rn : Bool → String → String} (hr : ∀ pol e ts, P e ts → P (rn pol e) ts) : ∀ (f : TF) (pol : Bool), HA P f → HA P (mapPredicate rn pol f)
  | .mk f i, pol, h => by
    have h := gparts.1 (gf_mk (i := ()).1 h)
    unfold mapPredicate
    rw [gf_mk, gparts]
    cases f with
    | TT | FF | eqConst => trivial
    | pred => exact hr _ _ _ h
    | pred' _ _ g => first | exact ⟨hr _ _ _ h.1, ren hr g _ h.2⟩ | exact ⟨h.1, ren hr g _ h.2⟩
    | flet _ _ _ g k | flet' _ _ _ g k => exact ⟨trivial, ren hr g _ h.2.1, ren hr k _ h.2.2⟩
    | and _ fs | or _ fs => exact renL hr fs _ h
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact ⟨ren hr g _ h.1, ren hr k _ h.2⟩
    | _ => exact ren hr _ _ h
theorem renL {rn : Bool → String → String} (hr : ∀ pol e ts, P e ts → P (rn pol e) ts) : ∀ (fs : List TF) (pol : Bool), AllA P fs → AllA P (mapPredicateList rn pol fs)
  | [], _, _ => by simp only [mapPredicateList]; exact gl_nil
  | f :: fs, pol, h => by simp only [mapPredicateList]; rw [gl_cons] at h ⊢; exact ⟨ren hr f _ h.1, renL hr fs _ h.2⟩
end

mutual
theorem ha_mono {P' : String → List TT → Prop} (hp : ∀ e ts, P e ts → P' e ts) : ∀ f : TF, HA P f → HA P' f
  | .mk f i, h => by
    have h := gparts.1 (gf_mk (i := ()).1 h)
    rw [gf_mk, gparts]
    cases f with
    | TT | FF | eqConst => trivial
    | pred => exact hp _ _ h
    | pred' _ _ g => exact ⟨hp _ _ h.1, ha_mono hp g h.2⟩
    | flet _ _ _ g k | flet' _ _ _ g k => exact ⟨trivial, ha_mono hp g h.2.1, ha_mono hp k h.2.2⟩
    | and _ fs | or _ fs => exact ha_monoL hp fs h
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact ⟨ha_mono hp g h.1, ha_mono hp k h.2⟩
    | _ => exact ha_mono hp _ h
theorem ha_monoL {P' : String → List TT → Prop} (hp : ∀ e ts, P e ts → P' e ts) : ∀ fs : List TF, AllA P fs → AllA P' fs
  | [], _ => gl_nil
  | f :: fs, h => by rw [gl_cons] at h ⊢; exact ⟨ha_mono hp f h.1, ha_monoL hp fs h.2⟩
end

/-! ### The guards of an EXISTS -/

theorem ta_pullC {ctx : Ctx} {m : LetMap} {x : TVar} {p : Bool} {t t' : Trigger} (h : TA P t) (e : pullGuardC ctx m x p t = some t') : TA P t' := by
  unfold pullGuardC at e
  dsimp only at e
  cases h0 : tryPullingGuard m x p t false with
  | some t2 => rw [h0] at e; cases e; exact nt_dedup (ta_try h h0)
  | none =>
    rw [h0] at e; dsimp only at e
    cases h1 : (if ctx.allowTable = true then tryPullingGuard m x p t true else none) with
    | some t2 =>
      rw [h1] at e; cases e
      split at h1
      · exact nt_dedup (ta_try h h1)
      · cases h1
    | none =>
      rw [h1] at e; dsimp only at e
      split at e
      · cases e; exact nt_dedup h
      · cases e

theorem ta_step {ctx : Ctx} {m : LetMap} {x : TVar} {p : Bool} {t t' : Trigger} (h : TA P t) (e : quantStepC ctx m p x (some t) = some t') : TA P t' := by
  unfold quantStepC at e
  simp only [Option.bind_some] at e
  split at e
  · cases e
  · exact ta_pullC h e

theorem ta_fold {ctx : Ctx} {m : LetMap} {p : Bool} {t t' : Trigger} (h : TA P t) : ∀ {vs : List TVar}, vs.foldr (quantStepC ctx m p) (some t) = some t' → TA P t'
  | [], e => by cases e; exact h
  | x :: vs, e => by
    rw [List.foldr_cons] at e
    cases e1 : vs.foldr (quantStepC ctx m p) (some t) with
    | none => rw [e1] at e; simp [quantStepC] at e
    | some t1 => rw [e1] at e; exact ta_step (ta_fold h e1) e

end
end AtomsOf
