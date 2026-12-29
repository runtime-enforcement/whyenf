/- Copied from Proof/New/EnfNames (names only) for another property: `Core`, i.e. no LET, no aggregation, no type annotation inside.
   The compiler's steps on triggers keep it, so `pastUnder` never fails on them. -/
import Proof.New.EnfNames
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace CoreKeep
open Efc
open EnfflashVerified.EnfNames (mem_dedupBy)

mutual
def Core {ν ι : Type} : F ν ι → Prop
  | .mk f _ => CoreF f
def CoreF {ν ι : Type} : Form ν ι → Prop
  | .TT | .FF | .eqConst .. | .pred .. => True
  | .pred' .. | .flet .. | .flet' .. | .agg .. | .top .. | .type .. => False
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .label _ f => Core f
  | .and _ fs | .or _ fs => CoreL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => Core f ∧ Core g
def CoreL {ν ι : Type} : List (F ν ι) → Prop
  | [] => True
  | f :: fs => Core f ∧ CoreL fs
end

section
variable {ν ι : Type}
theorem gf_mk {f : Form ν ι} {i : ι} : Core (.mk f i) ↔ CoreF f := by simp only [Core]
theorem gf_form {f : F ν ι} : CoreF f.form ↔ Core f := by cases f; exact gf_mk.symm
theorem gl_iff : ∀ {fs : List (F ν ι)}, CoreL fs ↔ ∀ f ∈ fs, Core f
  | [] => by simp [CoreL]
  | f :: fs => by simp [CoreL, gl_iff (fs := fs)]
theorem gl_nil : CoreL ([] : List (F ν ι)) := by simp [CoreL]
theorem gl_cons {f : F ν ι} {fs : List (F ν ι)} : CoreL (f :: fs) ↔ Core f ∧ CoreL fs := by simp [CoreL]
theorem gl_append {fs gs : List (F ν ι)} : CoreL (fs ++ gs) ↔ CoreL fs ∧ CoreL gs := by
  simp only [gl_iff, List.mem_append, or_imp, forall_and]
theorem CoreLsub {fs gs : List (F ν ι)} (h : CoreL fs) (hs : ∀ g ∈ gs, g ∈ fs) : CoreL gs :=
  gl_iff.2 fun g hg => gl_iff.1 h g (hs g hg)
theorem triv {f : Form ν ι} (h : True) (e : CoreF f = True) : CoreF f := by rw [e]; trivial

theorem unpr {f : F ν ι} (h : Core f) : CoreF (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := gf_form.2 h; rw [hg] at this; simp [CoreF] at this
  · exact gf_form.2 h
end
section
variable {ν ι : Type} [VarLike ν] [BEq ι]

theorem dedup {fs : List (F ν ι)} (h : CoreL fs) : CoreL (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (F ν ι)), CoreL fs → CoreL acc → CoreL (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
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
  exact CoreLsub (this fs [] h gl_nil) fun g hg => List.mem_reverse.1 hg

theorem subsumed {p : F ν ι → List (F ν ι)} {fs : List (F ν ι)} (h : CoreL fs) : CoreL (removeSubsumed p fs) := by
  refine gl_iff.2 fun g hg => ?_
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact gl_iff.1 h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : CoreL fs) (hf : Core f) : CoreL (andStep s fs f) := by
  have hu := unpr hf
  have h1 : CoreL (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : CoreL fs) (hf : Core f) : CoreL (orStep s fs f) := by
  have hu := unpr hf
  have h1 : CoreL (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem steps {st : List (F ν ι) → F ν ι → List (F ν ι)} (hst : ∀ fs f, CoreL fs → Core f → CoreL (st fs f)) :
    ∀ (l acc : List (F ν ι)), CoreL l → CoreL acc → CoreL (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => steps hst l _ (gl_cons.1 hl).2 (hst _ _ h (gl_cons.1 hl).1)

theorem finish_and {s : Side} {fs : List (F ν ι)} (h : CoreL fs) : CoreF (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem finish_or {s : Side} {fs : List (F ν ι)} (h : CoreL fs) : CoreF (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem keep_vars {f g : F ν ι} (hf : Core f) (hg : Core g) : Core (keepVars f g) := by
  unfold keepVars; split <;> assumption

mutual
/-- **`acSimplify` adds no names.** -/
theorem gac : ∀ (f : F ν ι), Core f → Core (acSimplify f)
  | .mk f i, h => by rw [acSimplify, gf_mk]; exact acForm f ((gf_mk.1 h))
termination_by f => sizeOf f

theorem acForm : ∀ (f : Form ν ι), CoreF f → CoreF (acSimplifyCore f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [acSimplifyCore] using h
  | .pred' .., h | .flet .., h | .flet' .., h | .agg .., h | .top .., h | .type .., h => by simp [CoreF] at h
  | .prev i f, h | .next i f, h => by simp only [acSimplifyCore]; exact gac f h
  | .neg (.mk (.neg g) _), h => by
    simp only [acSimplifyCore]; exact (gf_form.2 (gac g h))
  | .neg f, h => by
    have h1 := gac f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      exact (gf_form.2 (gac g h))
    · change CoreF (match unpr' (acSimplify f) with | .TT => .FF | .FF => .TT | _ => .neg (acSimplify f))
      split <;> trivial
  | .exists _ f, h | .forall _ f, h | .label _ f, h => by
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
    have u2 := (unpr h2)
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | trivial | exact u2 | exact h1 | exact h2 | exact ⟨h1, h2⟩ | exact (gf_form.2 h2)
  | .and s fs, h => by
    simp only [acSimplifyCore]
    exact finish_and (subsumed (dedup (steps (fun _ _ => and_step) _ _ (acL fs h) gl_nil)))
  | .or s fs, h => by
    simp only [acSimplifyCore]
    exact finish_or (subsumed (dedup (steps (fun _ _ => or_step) _ _ (acL fs h) gl_nil)))
termination_by f => sizeOf f

theorem acL : ∀ (fs : List (F ν ι)), CoreL fs → CoreL (acSimplifyList fs)
  | [], _ => by simp only [acSimplifyList]; exact gl_nil
  | f :: fs, h => by
    simp only [acSimplifyList]; rw [gl_cons] at h ⊢; exact ⟨gac f h.1, acL fs h.2⟩
termination_by fs => sizeOf fs
end

mutual
/-- `pushNegs` adds no names. -/
theorem gpn (p : Bool) : ∀ (f : G ν), Core f → Core (pushNegs p f)
  | .mk f i, h => by
    rw [gf_mk] at h
    unfold pushNegs
    rw [gf_mk]
    cases f with
    | TT | FF => cases p <;> trivial
    | eqConst | pred => cases p <;> first | exact h | exact gf_mk.2 (h)
    | pred' | flet | flet' | agg | top | type => simp [CoreF] at h
    | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g =>
      cases p <;> exact gpn true g h
    | neg g => exact (gf_form.2 (gpn (!p) g h))
    | eventually _ g | always _ g => cases p <;> exact gpn _ g h
    | historically _ g => cases p <;> exact gpn false g h
    | label _ g => exact gpn p g h
    | and _ gs | or _ gs => cases p <;> exact gpnL _ gs h
    | imp _ g k => cases p <;> first | exact ⟨gpn true g h.1, gpn true k h.2⟩ | exact gl_cons.2 ⟨gpn true g h.1, gl_cons.2 ⟨gpn false k h.2, gl_nil⟩⟩
    | since _ _ g k | «until» _ _ g k =>
      cases p <;> first | exact ⟨gpn true g h.1, gpn true k h.2⟩ | exact gf_mk.2 (⟨gpn true g h.1, gpn true k h.2⟩)
theorem gpnL (p : Bool) : ∀ (fs : List (G ν)), CoreL fs → CoreL (pushNegsList p fs)
  | [], _ => by simp only [pushNegsList]; exact gl_nil
  | f :: fs, h => by simp only [pushNegsList]; rw [gl_cons] at h ⊢; exact ⟨gpn p f h.1, gpnL p fs h.2⟩
end
end

section
variable {ν : Type} [VarLike ν]
theorem gac' (f : F ν Unit) (h : Core f) : Core (acSimplify f) := gac f h
end
open Enf
def CoreT (t : Trigger) : Prop := Core t.filter ∧ ∀ g ∈ t.guards, CoreL g
theorem gt_make {f : TF} (h : Core f) : CoreT (Trigger.make f) := ⟨h, fun _ h => nomatch h⟩
theorem to_formula {p : Bool} {t : Trigger} (h : CoreT t) : Core (t.toFormula p) := by
  have h1 : Core (acSimplify (pushNegs true t.filter)) := gac _ (gpn _ _ h.1)
  unfold Trigger.toFormula
  dsimp only
  split
  · exact h1
  · have h2 : Core (mkF (.or .N (t.guards.map fun fs => mkF (.and .N fs)))) := gf_mk.2 (gl_iff.2 fun f hf => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact gf_mk.2 (h.2 g hg))
    split
    · exact gf_mk.2 (gl_cons.2 ⟨h2, gl_cons.2 ⟨h1, gl_nil⟩⟩)
    · exact gf_mk.2 ⟨h2, h1⟩
theorem nt_dedup {t : Trigger} (h : CoreT t) : CoreT t.dedup := by
  refine ⟨h.1, fun g hg => gl_iff.2 fun f hf => ?_⟩
  simp only [Trigger.dedup, List.mem_map, List.mem_filter] at hg
  obtain ⟨⟨g', i⟩, ⟨hm, -⟩, rfl⟩ := hg
  have h1 := mem_dedupBy (List.of_mem_zip hm).1
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 h1
  exact gl_iff.1 (h.2 g0 hg0) f (mem_dedupBy hf)

mutual
theorem pullAux (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, CoreL g) :
    ∀ (p : Bool) (f : TF), Core f → ∀ t, pullGuardAux m x al tr base p f = some t → CoreT t
  | p, .mk form i, h, t, ht => by
    have hg : CoreT { guards := base.map (F.mk form i :: ·), filter := mkF .TT } := ⟨gf_mk.2 trivial, fun g hg => by
      obtain ⟨g0, h0, rfl⟩ := List.mem_map.1 hg; exact gl_cons.2 ⟨h, hb g0 h0⟩⟩
    have h' := (gf_mk.1 h)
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
      exact ⟨gac _ (gf_mk.2 h0.1), h0.2⟩
    | and s fs =>
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨ts, e, rfl⟩ := ht
        have h0 := pullAll m x al tr base hb _ fs h' ts e
        exact ⟨gac _ (gf_mk.2 (gl_iff.2 fun f hf => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf; exact to_formula (h0 u hu))),
          fun g hg => by obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg; exact (h0 u hu).2 g hg⟩
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        have h0 := pullFind m x al tr base hb _ fs h' _ _ e
        exact ⟨gac _ (gf_mk.2 ((gl_append.2 ⟨CoreLsub h' fun g hg => List.mem_of_mem_take hg, gl_cons.2 ⟨h0.1,
          CoreLsub h' fun g hg => List.mem_of_mem_drop (List.mem_of_mem_drop hg)⟩⟩))), h0.2⟩
    | or s fs =>
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        have h0 := pullFind m x al tr base hb _ fs h' _ _ e
        exact ⟨gac _ (gf_mk.2 ((gl_append.2 ⟨CoreLsub h' fun g hg => List.mem_of_mem_take hg, gl_cons.2 ⟨h0.1,
          CoreLsub h' fun g hg => List.mem_of_mem_drop (List.mem_of_mem_drop hg)⟩⟩))), h0.2⟩
      · obtain ⟨ts, e, rfl⟩ := ht
        have h0 := pullAll m x al tr base hb _ fs h' ts e
        exact ⟨gac _ (gf_mk.2 (gl_iff.2 fun f hf => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf; exact to_formula (h0 u hu))),
          fun g hg => by obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg; exact (h0 u hu).2 g hg⟩
    | imp s f g =>
      cases p <;> simp only [pullGuardAux] at ht
      · split at ht
        · cases ht
          have h0 := pullAux m x al tr base hb _ f h'.1 _ ‹pullGuardAux m x al tr base true f = some _›
          exact ⟨gac _ (gf_mk.2 ⟨h0.1, h'.2⟩), h0.2⟩
        · cases ht
          have h0 := pullAux m x al tr base hb _ g h'.2 _ ‹pullGuardAux m x al tr base false g = some _›
          exact ⟨gac _ (gf_mk.2 ⟨h'.1, h0.1⟩), h0.2⟩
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
      exact ⟨gf_mk.2 (h0.1), h0.2⟩
    | agg | top => simp [CoreF] at h'
    | _ => simp [pullGuardAux] at ht
theorem pullFind (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, CoreL g) :
    ∀ (p : Bool) (fs : List TF), CoreL fs → ∀ i r, pullGuardFind m x al tr base p fs i = some r → CoreT r.2
  | p, [], _, i, r, h => by simp [pullGuardFind] at h
  | p, f :: fs, hf, i, r, h => by
    rw [gl_cons] at hf
    simp only [pullGuardFind] at h
    split at h
    · rename_i t e; cases h; exact pullAux m x al tr base hb p f hf.1 t e
    · exact pullFind m x al tr base hb p fs hf.2 _ r h
theorem pullAll (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, CoreL g) :
    ∀ (p : Bool) (fs : List TF), CoreL fs → ∀ r, pullGuardAll m x al tr base p fs = some r → ∀ t ∈ r, CoreT t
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

theorem nt_pull {ctx : Ctx} {m : LetMap} {x : TVar} {p : Bool} {t t' : Trigger} (h : CoreT t)
    (e : pullGuard ctx m x p t = some t') : CoreT t' := by
  have one : ∀ {al t1}, tryPullingGuard m x p t al = some t1 → CoreT t1 := by
    intro al t1 e
    unfold tryPullingGuard at e
    dsimp only at e
    split at e
    · cases e; exact h
    · refine pullAux m x al t _ ?_ p _ h.1 _ e
      split
      · intro g hg; rw [List.mem_singleton.1 hg]; exact gl_nil
      · exact h.2
  unfold pullGuard at e
  simp only [Option.map_eq_some_iff] at e
  obtain ⟨t1, e, rfl⟩ := e
  refine nt_dedup ?_
  repeat' split at e
  all_goals first | exact one e | (cases e; exact h) | cases e
mutual
/-- `pastUnder` never fails on such a formula. -/
theorem under : ∀ (p : Bool) (f : TF), Core f → ∃ g, pastUnder p f = .ok g
  | p, .mk f _, h => by simp only [pastUnder]; exact underF p f (gf_mk.1 h)
theorem underF : ∀ (p : Bool) (f : Form TVar Unit), CoreF f → ∃ g, pastUnderForm p f = .ok g
  | p, .TT, _ | p, .FF, _ | p, .eqConst .., _ | p, .pred .., _ | p, .next .., _ | p, .always .., _ => ⟨_, by simp only [pastUnderForm]; rfl⟩
  | p, .pred' .., h | p, .flet .., h | p, .flet' .., h | p, .agg .., h | p, .top .., h | p, .type .., h => by simp [CoreF] at h
  | p, .neg f, h | p, .exists _ f, h | p, .forall _ f, h | p, .prev _ f, h | p, .once _ f, h | p, .historically _ f, h | p, .label _ f, h => by
    obtain ⟨g, e⟩ := under true f h; obtain ⟨g', e'⟩ := under false f h
    cases p <;> simp only [pastUnderForm, Bool.not_true, Bool.not_false, e, e'] <;> exact ⟨_, rfl⟩
  | p, .eventually i f, h => by
    obtain ⟨g, e⟩ := under p f h
    simp only [pastUnderForm]; split
    · exact ⟨_, e⟩
    · exact ⟨_, rfl⟩
  | p, .until _ i _ f, h => by
    obtain ⟨g, e⟩ := under p f h.2
    simp only [pastUnderForm]; split
    · exact ⟨_, e⟩
    · exact ⟨_, rfl⟩
  | p, .and _ fs, h | p, .or _ fs, h => by
    obtain ⟨g, e⟩ := underL p fs h
    simp only [pastUnderForm, e]; exact ⟨_, rfl⟩
  | p, .imp _ f g, h | p, .since _ _ f g, h => by
    obtain ⟨a, e⟩ := under true f h.1; obtain ⟨b, e'⟩ := under true g h.2
    obtain ⟨a2, e2⟩ := under false f h.1; obtain ⟨b2, e3⟩ := under false g h.2
    cases p <;> simp only [pastUnderForm, Bool.not_true, Bool.not_false, e, e', e2, e3] <;> exact ⟨_, rfl⟩
theorem underL : ∀ (p : Bool) (fs : List TF), CoreL fs → ∃ gs, pastUnderList p fs = .ok gs
  | p, [], _ => ⟨[], by simp only [pastUnderList]; rfl⟩
  | p, f :: fs, h => by
    obtain ⟨a, e⟩ := under p f (gl_cons.1 h).1; obtain ⟨b, e'⟩ := underL p fs (gl_cons.1 h).2
    simp only [pastUnderList, e, e']; exact ⟨_, rfl⟩
end
end CoreKeep
