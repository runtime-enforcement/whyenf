/-
  **The compiler's steps on formulas and triggers add no names of events or lets**: what holds of all the names of a formula
  holds of those of the simplified formula, of the guards pulled out of it, and of its past-only versions.
-/
import Proof.Compiler.AcSimp
import Proof.Compiler.LetTrigger

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EnfflashVerified.EnfNames
open Efc

section
variable {ν ι : Type} {P : String → Prop}

/-- `P` holds of all the names of the formula. -/
def NF (P : String → Prop) (f : F ν ι) : Prop := ∀ n ∈ fNames f, P n
def NForm (P : String → Prop) (f : Form ν ι) : Prop := ∀ n ∈ formNames f, P n
def NL (P : String → Prop) (fs : List (F ν ι)) : Prop := ∀ f ∈ fs, NF P f

theorem nf_mk {f : Form ν ι} {i : ι} : NF P (.mk f i) ↔ NForm P f := by simp only [NF, NForm, fNames]
theorem nf_form {f : F ν ι} : NForm P f.form ↔ NF P f := by cases f; exact nf_mk.symm
theorem nl_iff {fs : List (F ν ι)} : (∀ n ∈ fNamesL fs, P n) ↔ NL P fs :=
  ⟨fun h f hf n hn => h n (mem_fNamesL.2 ⟨f, hf, hn⟩), fun h n hn => let ⟨f, hf, hn⟩ := mem_fNamesL.1 hn; h f hf n hn⟩
theorem nl_nil : NL P ([] : List (F ν ι)) := fun _ h => nomatch h
theorem nl_cons {f : F ν ι} {fs : List (F ν ι)} : NL P (f :: fs) ↔ NF P f ∧ NL P fs := by simp [NL]
theorem nl_append {fs gs : List (F ν ι)} : NL P (fs ++ gs) ↔ NL P fs ∧ NL P gs := by
  simp only [NL, List.mem_append, or_imp, forall_and]
theorem NL.sub {fs gs : List (F ν ι)} (h : NL P fs) (hs : ∀ g ∈ gs, g ∈ fs) : NL P gs := fun g hg => h g (hs g hg)

/-- What `P` says of the parts, by the kind of the formula. -/
def Parts (P : String → Prop) : Form ν ι → Prop
  | .TT | .FF | .eqConst .. => True
  | .pred e _ => P e
  | .pred' e _ f => P e ∧ NF P f
  | .flet e _ _ f g | .flet' e _ _ f g => P e ∧ NF P f ∧ NF P g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => NF P f
  | .and _ fs | .or _ fs => NL P fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => NF P f ∧ NF P g

theorem parts {f : Form ν ι} : NForm P f ↔ Parts P f := by
  cases f <;> simp only [NForm, formNames, Parts, ← nl_iff, NF, List.mem_cons, List.mem_append, List.not_mem_nil, or_imp,
    forall_and, forall_eq, false_implies, implies_true, or_false]

theorem unpr {f : F ν ι} (h : NF P f) : NForm P (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := nf_form.2 h; rw [hg, parts] at this; exact nf_form.2 this.2
  · exact nf_form.2 h
end

section
variable {ν ι : Type} [VarLike ν] [BEq ι] {P : String → Prop}

theorem dedup {fs : List (F ν ι)} (h : NL P fs) : NL P (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (F ν ι)), NL P fs → NL P acc → NL P (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
    intro fs
    induction fs with
    | nil => intro _ _ h; exact h
    | cons f fs ih =>
      intro acc h ha
      rw [nl_cons] at h
      rw [List.foldl_cons]
      refine ih _ h.2 ?_
      split
      · exact ha
      · exact nl_cons.2 ⟨h.1, ha⟩
  exact (this fs [] h nl_nil).sub fun g hg => List.mem_reverse.1 hg

theorem subsumed {p : F ν ι → List (F ν ι)} {fs : List (F ν ι)} (h : NL P fs) : NL P (removeSubsumed p fs) := by
  intro g hg
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : NL P fs) (hf : NF P f) : NL P (andStep s fs f) := by
  have hu := unpr hf
  have h1 : NL P (fs ++ [f]) := nl_append.2 ⟨h, nl_cons.2 ⟨hf, nl_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e, parts] at hu
    split
    · exact nl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : NL P fs) (hf : NF P f) : NL P (orStep s fs f) := by
  have hu := unpr hf
  have h1 : NL P (fs ++ [f]) := nl_append.2 ⟨h, nl_cons.2 ⟨hf, nl_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e, parts] at hu
    split
    · exact nl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem steps {st : List (F ν ι) → F ν ι → List (F ν ι)} (hst : ∀ fs f, NL P fs → NF P f → NL P (st fs f)) :
    ∀ (l acc : List (F ν ι)), NL P l → NL P acc → NL P (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => steps hst l _ (nl_cons.1 hl).2 (hst _ _ h (nl_cons.1 hl).1)

theorem finish_and {s : Side} {fs : List (F ν ι)} (h : NL P fs) : Parts P (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact parts.1 (nf_form.2 (nl_cons.1 h).1)
    · exact h

theorem finish_or {s : Side} {fs : List (F ν ι)} (h : NL P fs) : Parts P (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact parts.1 (nf_form.2 (nl_cons.1 h).1)
    · exact h

theorem keep_vars {f g : F ν ι} (hf : NF P f) (hg : NF P g) : NF P (keepVars f g) := by
  unfold keepVars; split <;> assumption

mutual
/-- **`acSimplify` adds no names.** -/
theorem ac : ∀ (f : F ν ι), NF P f → NF P (acSimplify f)
  | .mk f i, h => by rw [acSimplify, nf_mk, parts]; exact acForm f (parts.1 (nf_mk.1 h))
termination_by f => sizeOf f

theorem acForm : ∀ (f : Form ν ι), Parts P f → Parts P (acSimplifyCore f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [acSimplifyCore] using h
  | .pred' e t f, h => by simp only [acSimplifyCore]; exact ⟨h.1, ac f h.2⟩
  | .flet r e vs f g, h | .flet' r e vs f g, h => by simp only [acSimplifyCore]; exact ⟨h.1, ac f h.2.1, ac g h.2.2⟩
  | .agg s op x y f, h | .top s op x y f, h => by simp only [acSimplifyCore]; exact keep_vars h (ac f h)
  | .prev i f, h | .next i f, h => by simp only [acSimplifyCore]; exact ac f h
  | .neg (.mk (.neg g) _), h => by
    simp only [acSimplifyCore]; exact parts.1 (nf_form.2 (ac g (parts.1 (nf_mk.1 h))))
  | .neg f, h => by
    have h1 := ac f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      exact parts.1 (nf_form.2 (ac g (parts.1 (nf_mk.1 h))))
    · change Parts P (match unpr' (acSimplify f) with | .TT => .FF | .FF => .TT | _ => .neg (acSimplify f))
      split <;> trivial
  | .exists _ f, h | .forall _ f, h | .type f _, h | .label _ f, h => by
    have h1 := ac f h
    simp only [acSimplifyCore]
    split <;> trivial
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h => by
    have h1 := ac f h
    simp only [acSimplifyCore]
    repeat' split
    all_goals trivial
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by
    have h1 := ac f h.1; have h2 := ac g h.2
    have u2 := parts.1 (unpr h2)
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | trivial | exact u2 | exact h1 | exact h2 | exact ⟨h1, h2⟩ | exact parts.1 (nf_form.2 h2)
  | .and s fs, h => by
    simp only [acSimplifyCore]
    exact finish_and (subsumed (dedup (steps (fun _ _ => and_step) _ _ (acL fs h) nl_nil)))
  | .or s fs, h => by
    simp only [acSimplifyCore]
    exact finish_or (subsumed (dedup (steps (fun _ _ => or_step) _ _ (acL fs h) nl_nil)))
termination_by f => sizeOf f

theorem acL : ∀ (fs : List (F ν ι)), NL P fs → NL P (acSimplifyList fs)
  | [], _ => by simp only [acSimplifyList]; exact nl_nil
  | f :: fs, h => by
    simp only [acSimplifyList]; rw [nl_cons] at h ⊢; exact ⟨ac f h.1, acL fs h.2⟩
termination_by fs => sizeOf fs
end

mutual
/-- `pushNegs` adds no names. -/
theorem pn (p : Bool) : ∀ (f : G ν), NF P f → NF P (pushNegs p f)
  | .mk f i, h => by
    rw [nf_mk, parts] at h
    unfold pushNegs
    rw [nf_mk, parts]
    cases f with
    | TT | FF => cases p <;> trivial
    | eqConst | pred | pred' => cases p <;> first | exact h | exact nf_mk.2 (parts.2 h)
    | flet _ _ _ g k | flet' _ _ _ g k => exact ⟨h.1, pn true g h.2.1, pn p k h.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g =>
      cases p <;> exact pn true g h
    | neg g => exact parts.1 (nf_form.2 (pn (!p) g h))
    | eventually _ g | always _ g | type g _ => cases p <;> exact pn _ g h
    | historically _ g => cases p <;> exact pn false g h
    | label _ g => exact pn p g h
    | and _ gs | or _ gs => cases p <;> exact pnL _ gs h
    | imp _ g k => cases p <;> first | exact ⟨pn true g h.1, pn true k h.2⟩ | exact nl_cons.2 ⟨pn true g h.1, nl_cons.2 ⟨pn false k h.2, nl_nil⟩⟩
    | since _ _ g k | «until» _ _ g k =>
      cases p <;> first | exact ⟨pn true g h.1, pn true k h.2⟩ | exact nf_mk.2 (parts.2 ⟨pn true g h.1, pn true k h.2⟩)
theorem pnL (p : Bool) : ∀ (fs : List (G ν)), NL P fs → NL P (pushNegsList p fs)
  | [], _ => by simp only [pushNegsList]; exact nl_nil
  | f :: fs, h => by simp only [pushNegsList]; rw [nl_cons] at h ⊢; exact ⟨pn p f h.1, pnL p fs h.2⟩
end

/-- **`lformula` adds no names to the lets' bodies when it simplifies them.** -/
theorem names_acIf {b : Bool} {f : G ν} : ∀ n ∈ fNames (acIf b f), n ∈ fNames f := by
  unfold acIf; split
  · exact ac (P := (· ∈ fNames f)) f fun _ h => h
  · exact fun _ h => h

theorem letsScoped_acIf {b : Bool} : ∀ {l : List (LetDef TVar)}, letsScoped l = true →
    letsScoped (l.map fun d => { d with body := acIf b d.body }) = true
  | [], _ => rfl
  | d :: l, h => by
    simp only [letsScoped, List.map_cons, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.mem_cons, List.mem_map] at h ⊢
    refine ⟨fun e he => ?_, letsScoped_acIf h.2⟩
    have : ∃ e' ∈ d :: l, e'.name = e.name := by
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨d, .head _, rfl⟩
      · exact ⟨e', .tail _ he', rfl⟩
    obtain ⟨e', he', hn⟩ := this
    have := h.1 e' (List.mem_cons.1 he')
    rw [← hn]
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at this ⊢
    exact fun hc => this (names_acIf _ hc)
end

/-! ### Triggers -/

open Enf
variable {P : String → Prop}

theorem mk_iff {f : Form TVar Unit} : NF P (mkF f) ↔ Parts P f := nf_mk.trans parts

/-- `P` holds of all the names of the trigger. -/
def NT (P : String → Prop) (t : Trigger) : Prop := NF P t.filter ∧ ∀ g ∈ t.guards, NL P g

theorem nt_make {f : TF} (h : NF P f) : NT P (Trigger.make f) := ⟨h, fun _ h => nomatch h⟩

theorem to_formula {p : Bool} {t : Trigger} (h : NT P t) : NF P (t.toFormula p) := by
  have h1 : NF P (acSimplify (pushNegs true t.filter)) := ac _ (pn _ _ h.1)
  unfold Trigger.toFormula
  dsimp only
  split
  · exact h1
  · have h2 : NF P (mkF (.or .N (t.guards.map fun fs => mkF (.and .N fs)))) := mk_iff.2 fun f hf => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact mk_iff.2 (h.2 g hg)
    split
    · exact mk_iff.2 (nl_cons.2 ⟨h2, nl_cons.2 ⟨h1, nl_nil⟩⟩)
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

theorem nt_dedup {t : Trigger} (h : NT P t) : NT P t.dedup := by
  refine ⟨h.1, fun g hg f hf => ?_⟩
  simp only [Trigger.dedup, List.mem_map, List.mem_filter] at hg
  obtain ⟨⟨g', i⟩, ⟨hm, -⟩, rfl⟩ := hg
  have h1 := mem_dedupBy (List.of_mem_zip hm).1
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 h1
  exact h.2 g0 hg0 f (mem_dedupBy hf)

mutual
theorem pullAux (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, NL P g) :
    ∀ (p : Bool) (f : TF), NF P f → ∀ t, pullGuardAux m x al tr base p f = some t → NT P t
  | p, .mk form i, h, t, ht => by
    have hg : NT P { guards := base.map (F.mk form i :: ·), filter := mkF .TT } := ⟨mk_iff.2 trivial, fun g hg => by
      obtain ⟨g0, h0, rfl⟩ := List.mem_map.1 hg; exact nl_cons.2 ⟨h, hb g0 h0⟩⟩
    have h' := parts.1 (nf_mk.1 h)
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
      exact ⟨ac _ (mk_iff.2 h0.1), h0.2⟩
    | and s fs =>
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨ts, e, rfl⟩ := ht
        have h0 := pullAll m x al tr base hb _ fs h' ts e
        exact ⟨ac _ (mk_iff.2 fun f hf => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf; exact to_formula (h0 u hu)),
          fun g hg => by obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg; exact (h0 u hu).2 g hg⟩
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        have h0 := pullFind m x al tr base hb _ fs h' _ _ e
        exact ⟨ac _ (nf_mk.2 (parts.2 (nl_append.2 ⟨h'.sub fun g hg => List.mem_of_mem_take hg, nl_cons.2 ⟨h0.1,
          h'.sub fun g hg => List.mem_of_mem_drop (List.mem_of_mem_drop hg)⟩⟩))), h0.2⟩
    | or s fs =>
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        have h0 := pullFind m x al tr base hb _ fs h' _ _ e
        exact ⟨ac _ (nf_mk.2 (parts.2 (nl_append.2 ⟨h'.sub fun g hg => List.mem_of_mem_take hg, nl_cons.2 ⟨h0.1,
          h'.sub fun g hg => List.mem_of_mem_drop (List.mem_of_mem_drop hg)⟩⟩))), h0.2⟩
      · obtain ⟨ts, e, rfl⟩ := ht
        have h0 := pullAll m x al tr base hb _ fs h' ts e
        exact ⟨ac _ (mk_iff.2 fun f hf => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf; exact to_formula (h0 u hu)),
          fun g hg => by obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg; exact (h0 u hu).2 g hg⟩
    | imp s f g =>
      cases p <;> simp only [pullGuardAux] at ht
      · split at ht
        · cases ht
          have h0 := pullAux m x al tr base hb _ f h'.1 _ ‹pullGuardAux m x al tr base true f = some _›
          exact ⟨ac _ (mk_iff.2 ⟨h0.1, h'.2⟩), h0.2⟩
        · cases ht
          have h0 := pullAux m x al tr base hb _ g h'.2 _ ‹pullGuardAux m x al tr base false g = some _›
          exact ⟨ac _ (mk_iff.2 ⟨h'.1, h0.1⟩), h0.2⟩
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
      exact ⟨nf_mk.2 (parts.2 h0.1), h0.2⟩
    | agg _ _ _ _ f | top _ _ _ _ f =>
      simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      obtain ⟨t0, e, rfl⟩ := ht
      exact ⟨h, (pullAux m x al tr base hb _ f h' t0 e).2⟩
    | _ => simp [pullGuardAux] at ht
theorem pullFind (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, NL P g) :
    ∀ (p : Bool) (fs : List TF), NL P fs → ∀ i r, pullGuardFind m x al tr base p fs i = some r → NT P r.2
  | p, [], _, i, r, h => by simp [pullGuardFind] at h
  | p, f :: fs, hf, i, r, h => by
    rw [nl_cons] at hf
    simp only [pullGuardFind] at h
    split at h
    · rename_i t e; cases h; exact pullAux m x al tr base hb p f hf.1 t e
    · exact pullFind m x al tr base hb p fs hf.2 _ r h
theorem pullAll (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : ∀ g ∈ base, NL P g) :
    ∀ (p : Bool) (fs : List TF), NL P fs → ∀ r, pullGuardAll m x al tr base p fs = some r → ∀ t ∈ r, NT P t
  | p, [], _, r, h => by simp only [pullGuardAll, Option.some.injEq] at h; subst h; exact fun _ h => nomatch h
  | p, f :: fs, hf, r, h => by
    rw [nl_cons] at hf
    simp only [pullGuardAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, e, ts, es, rfl⟩ := h
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact pullAux m x al tr base hb p f hf.1 _ e
    · exact pullAll m x al tr base hb p fs hf.2 ts es u hu
end

theorem nt_pull {ctx : Ctx} {m : LetMap} {x : TVar} {p : Bool} {t t' : Trigger} (h : NT P t)
    (e : pullGuard ctx m x p t = some t') : NT P t' := by
  have one : ∀ {al t1}, tryPullingGuard m x p t al = some t1 → NT P t1 := by
    intro al t1 e
    unfold tryPullingGuard at e
    dsimp only at e
    split at e
    · cases e; exact h
    · refine pullAux m x al t _ ?_ p _ h.1 _ e
      split
      · intro g hg; rw [List.mem_singleton.1 hg]; exact nl_nil
      · exact h.2
  unfold pullGuard at e
  simp only [Option.map_eq_some_iff] at e
  obtain ⟨t1, e, rfl⟩ := e
  refine nt_dedup ?_
  repeat' split at e
  all_goals first | exact one e | cases e

theorem nt_normalize {ctx : Ctx} {m : LetMap} {vs : Option (List TVar)} {t : Trigger} {p : Bool} (h : NT P t) {ts : List Trigger}
    (e : normalizeTrigger ctx m vs t p = .possible ts) : ∀ t' ∈ ts, NT P t' := by
  unfold normalizeTrigger at e
  dsimp only at e
  generalize vs.getD (triggerVars t) = l at e
  induction l generalizing ts with
  | nil => cases e; intro t' h'; rw [List.mem_singleton.1 h']; exact h
  | cons x l ih =>
    rw [List.foldr_cons] at e
    split at e
    · rename_i t0 e0
      have h0 := ih e0 t0 (.head _)
      repeat' split at e
      all_goals first | cases e; done | skip
      rename_i t1 e1; cases e; intro t' h'; rw [List.mem_singleton.1 h']; exact nt_pull h0 e1
    · exact ih e

/-! ### Past-only versions -/

mutual
theorem past (p : Bool) : ∀ (f : TF), NF P f → ∀ g, makePastOnly p f = .ok g → NF P g
  | .mk f i, h, g, e => by rw [makePastOnly] at e; exact pastF p f (parts.1 (nf_mk.1 h)) g e
theorem pastF (p : Bool) : ∀ (f : Form TVar Unit), Parts P f → ∀ g, makePastOnlyF p f = .ok g → NF P g
  | .TT, h, g, e | .FF, h, g, e | .eqConst .., h, g, e | .pred .., h, g, e => by
    simp only [makePastOnlyF] at e; cases e; exact mk_iff.2 h
  | .agg .., h, g, e | .top .., h, g, e | .pred' .., h, g, e | .flet .., h, g, e | .flet' .., h, g, e | .type .., h, g, e => by
    simp only [makePastOnlyF] at e; cases e
  | .next .., h, g, e => by simp only [makePastOnlyF] at e; split at e <;> cases e <;> exact mk_iff.2 trivial
  | .neg f, h, g, e | .exists _ f, h, g, e | .forall _ f, h, g, e | .prev _ f, h, g, e | .once _ f, h, g, e
  | .historically _ f, h, g, e | .label _ f, h, g, e => by
    simp only [makePastOnlyF] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; cases e
    exact mk_iff.2 (past _ f h g1 e1)
  | .and _ fs, h, g, e | .or _ fs, h, g, e => by
    simp only [makePastOnlyF] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; cases e
    exact mk_iff.2 (pastL _ fs h g1 e1)
  | .imp _ f k, h, g, e | .since _ _ f k, h, g, e => by
    simp only [makePastOnlyF] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    exact mk_iff.2 ⟨past _ f h.1 g1 e1, past _ k h.2 g2 e2⟩
  | .until _ _ f k, h, g, e => by
    simp only [makePastOnlyF] at e
    repeat' split at e
    · exact past _ k h.2 g e
    all_goals cases e; exact mk_iff.2 trivial
  | .eventually _ f, h, g, e => by
    simp only [makePastOnlyF] at e
    repeat' split at e
    · exact past _ f h g e
    all_goals cases e; exact mk_iff.2 trivial
  | .always _ f, h, g, e => by
    simp only [makePastOnlyF] at e
    repeat' split at e
    · obtain ⟨g1, e1, e⟩ := except_bind_ok e; cases e
      exact mk_iff.2 (show NF P _ from mk_iff.2 (past _ f h g1 e1))
    all_goals cases e; exact mk_iff.2 trivial
theorem pastL (p : Bool) : ∀ (fs : List TF), NL P fs → ∀ gs, makePastOnlyL p fs = .ok gs → NL P gs
  | [], _, gs, e => by simp only [makePastOnlyL] at e; cases e; exact nl_nil
  | f :: fs, h, gs, e => by
    simp only [makePastOnlyL] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [nl_cons] at h ⊢; exact ⟨past p f h.1 g1 e1, pastL p fs h.2 g2 e2⟩
end

mutual
theorem under (p : Bool) : ∀ (f : TF), NF P f → ∀ g, pastUnder p f = .ok g → NF P g
  | .mk f i, h, g, e => by rw [pastUnder] at e; exact underF p f (parts.1 (nf_mk.1 h)) g e
theorem underF (p : Bool) : ∀ (f : Form TVar Unit), Parts P f → ∀ g, pastUnderForm p f = .ok g → NF P g
  | .TT, h, g, e | .FF, h, g, e | .eqConst .., h, g, e | .pred .., h, g, e => by
    simp only [pastUnderForm] at e; cases e; exact mk_iff.2 h
  | .agg .., h, g, e | .top .., h, g, e | .pred' .., h, g, e | .flet .., h, g, e | .flet' .., h, g, e | .type .., h, g, e => by
    simp only [pastUnderForm] at e; cases e
  | .next .., h, g, e | .always .., h, g, e => by
    simp only [pastUnderForm] at e; split at e <;> cases e <;> exact mk_iff.2 trivial
  | .neg f, h, g, e | .exists _ f, h, g, e | .forall _ f, h, g, e | .prev _ f, h, g, e | .once _ f, h, g, e
  | .historically _ f, h, g, e | .label _ f, h, g, e => by
    simp only [pastUnderForm] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; cases e
    exact mk_iff.2 (under _ f h g1 e1)
  | .and _ fs, h, g, e | .or _ fs, h, g, e => by
    simp only [pastUnderForm] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; cases e
    exact mk_iff.2 (underL _ fs h g1 e1)
  | .imp _ f k, h, g, e | .since _ _ f k, h, g, e => by
    simp only [pastUnderForm] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    exact mk_iff.2 ⟨under _ f h.1 g1 e1, under _ k h.2 g2 e2⟩
  | .until _ _ f k, h, g, e => by
    simp only [pastUnderForm] at e
    repeat' split at e
    · exact under _ k h.2 g e
    all_goals cases e; exact mk_iff.2 trivial
  | .eventually _ f, h, g, e => by
    simp only [pastUnderForm] at e
    repeat' split at e
    · exact under _ f h g e
    all_goals cases e; exact mk_iff.2 trivial
theorem underL (p : Bool) : ∀ (fs : List TF), NL P fs → ∀ gs, pastUnderList p fs = .ok gs → NL P gs
  | [], _, gs, e => by simp only [pastUnderList] at e; cases e; exact nl_nil
  | f :: fs, h, gs, e => by
    simp only [pastUnderList] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [nl_cons] at h ⊢; exact ⟨under p f h.1 g1 e1, underL p fs h.2 g2 e2⟩
end

end EnfflashVerified.EnfNames
#print axioms EnfflashVerified.EnfNames.nt_normalize
