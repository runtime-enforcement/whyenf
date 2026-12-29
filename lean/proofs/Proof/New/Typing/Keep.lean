/-
  **The compiler's steps keep the guards of the other variables.** `V G x p f`: `f` guards `x` with polarity `p` by Figure 6 of the
  paper (rule Vac included), for the events and lets of `G`. `acSimplify` and `pushNegs` keep it; pulling a guard for one variable keeps
  it for every other.
-/
import Proof.New.Typing.AllExact
import Proof.Compiler.AcSimp
import Proof.Compiler.Guard
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf

namespace GuardKeep
variable {G : String → Prop} {x : TVar}

mutual
def V (G : String → Prop) (x : TVar) : Bool → TF → Prop
  | p, .mk f _ => VF G x p f
def VF (G : String → Prop) (x : TVar) : Bool → Form TVar Unit → Prop
  | p, .TT => p = false
  | p, .FF => p = true
  | p, .eqConst t _ => p = true ∧ (t == dummyVar x) = true
  | p, .pred e ts => p = true ∧ G e ∧ (ts.any (· == dummyVar x)) = true
  | p, .pred' _ _ g => V G x p g
  | p, .neg f => V G x (!p) f
  | p, .and _ fs => if p = true then VEx G x p fs else VAll G x p fs
  | p, .or _ fs => if p = true then VAll G x p fs else VEx G x p fs
  | p, .imp _ f g => if p = true then V G x (!p) f ∧ V G x p g else V G x (!p) f ∨ V G x p g
  | p, .label _ f => V G x p f
  | _, _ => False
def VAll (G : String → Prop) (x : TVar) : Bool → List TF → Prop
  | _, [] => True
  | p, f :: fs => V G x p f ∧ VAll G x p fs
def VEx (G : String → Prop) (x : TVar) : Bool → List TF → Prop
  | _, [] => False
  | p, f :: fs => V G x p f ∨ VEx G x p fs
end

theorem all_iff {p} : ∀ {fs : List TF}, VAll G x p fs ↔ ∀ f ∈ fs, V G x p f
  | [] => by simp [VAll]
  | f :: fs => by simp [VAll, all_iff (fs := fs)]
theorem ex_iff {p} : ∀ {fs : List TF}, VEx G x p fs ↔ ∃ f ∈ fs, V G x p f
  | [] => by simp [VEx]
  | f :: fs => by simp [VEx, ex_iff (fs := fs)]

theorem v_mk {p f i} : V G x p (.mk f i) ↔ VF G x p f := by simp only [V]
theorem v_form {p} {f : TF} : VF G x p f.form ↔ V G x p f := by cases f; exact v_mk.symm
theorem v_unpr {p} {f : TF} : VF G x p (unpr' f) ↔ V G x p f := by
  unfold unpr'
  split
  · rename_i e ts g h
    rw [v_form, ← v_form (f := f), h]; simp only [VF]
  · exact v_form

/-! ## Equal formulas -/

theorem term_eq {a b : TT} {y : TVar} (h : Efc.Term.beq a b = true) : (a == dummyVar y) = (b == dummyVar y) := by
  show Efc.Term.beq a (.var y) = Efc.Term.beq b (.var y)
  cases a <;> cases b <;> simp only [Efc.Term.beq, Bool.false_eq_true] at h ⊢
  rename_i u v
  have : u = v := by
    obtain ⟨a1, a2⟩ := u; obtain ⟨b1, b2⟩ := v
    change (a1 == b1 && a2 == b2) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  rw [this]

theorem terms_eq {y : TVar} : ∀ {a b : List TT}, (a == b) = true → a.any (· == dummyVar y) = b.any (· == dummyVar y)
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | a :: as', b :: bs, h => by
    simp only [List.cons_beq_cons, Bool.and_eq_true] at h
    rw [List.any_cons, List.any_cons, term_eq h.1, terms_eq h.2]

mutual
theorem v_beq : ∀ (f g : TF) (p : Bool), F.beq f g = true → (V G x p f ↔ V G x p g)
  | .mk f _, .mk g _, p, h => by
    simp only [F.beq, Bool.and_eq_true] at h
    simp only [V]; exact vf_beq f g p h.1
theorem vf_beq : ∀ (f g : Form TVar Unit) (p : Bool), Form.beq f g = true → (VF G x p f ↔ VF G x p g)
  | .TT, g, p, h | .FF, g, p, h => by cases g <;> simp_all [Form.beq]
  | .eqConst t d, g, p, h => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [VF, term_eq h.1]
  | .pred e ts, g, p, h => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [VF, terms_eq h.2, h.1]
  | .pred' _ _ f, g, p, h => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [VF]; exact v_beq f _ p h.2
  | .neg f, g, p, h => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true] at h
    simp only [VF]; exact v_beq f _ _ h
  | .label _ f, g, p, h => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [VF]; exact v_beq f _ p h.2
  | .imp _ f f', g, p, h => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [VF, v_beq f _ (!p) h.1.2, v_beq f' _ p h.2]
  | .and _ fs, g, p, h | .or _ fs, g, p, h => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [VF, (vl_beq fs _ p h.2).1, (vl_beq fs _ p h.2).2]
  | .flet .., g, p, h | .flet' .., g, p, h | .agg .., g, p, h | .top .., g, p, h | .exists .., g, p, h | .forall .., g, p, h
  | .prev .., g, p, h | .next .., g, p, h | .once .., g, p, h | .eventually .., g, p, h | .historically .., g, p, h
  | .always .., g, p, h | .since .., g, p, h | .until .., g, p, h | .type .., g, p, h => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true] at h <;> simp only [VF]
theorem vl_beq : ∀ (fs gs : List TF) (p : Bool), Efc.listBeq fs gs = true → (VAll G x p fs ↔ VAll G x p gs) ∧ (VEx G x p fs ↔ VEx G x p gs)
  | [], gs, p, h => by cases gs <;> simp_all [Efc.listBeq]
  | f :: fs, gs, p, h => by
    cases gs <;> simp only [Efc.listBeq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [VAll, VEx, v_beq f _ p h.1, (vl_beq fs _ p h.2).1, (vl_beq fs _ p h.2).2, and_self]
end

/-! ## `acSimplify` -/

theorem and_t {fs s} {i : Unit} : V G x true (.mk (.and s fs) i) ↔ ∃ f ∈ fs, V G x true f := by simp only [V, VF, if_true, ex_iff]
theorem and_f {fs s} {i : Unit} : V G x false (.mk (.and s fs) i) ↔ ∀ f ∈ fs, V G x false f := by simp [V, VF, all_iff]
theorem or_t {fs s} {i : Unit} : V G x true (.mk (.or s fs) i) ↔ ∀ f ∈ fs, V G x true f := by simp only [V, VF, if_true, all_iff]
theorem or_f {fs s} {i : Unit} : V G x false (.mk (.or s fs) i) ↔ ∃ f ∈ fs, V G x false f := by simp [V, VF, ex_iff]

theorem conjuncts {f : TF} : V G x false f ↔ ∀ c ∈ conjunctsOf f, V G x false c := by
  unfold conjunctsOf
  split
  · rename_i s gs h; rw [← v_unpr, h, ← v_mk (i := ()), and_f]
  · simp
theorem disjuncts {f : TF} : V G x true f ↔ ∀ c ∈ disjunctsOf f, V G x true c := by
  unfold disjunctsOf
  split
  · rename_i s gs h; rw [← v_unpr, h, ← v_mk (i := ()), or_t]
  · simp

theorem and_step {s fs f} : ((∃ g ∈ fs, V G x true g) ∨ V G x true f → ∃ g ∈ andStep s fs f, V G x true g) ∧
    ((∀ g ∈ fs, V G x false g) ∧ V G x false f → ∀ g ∈ andStep s fs f, V G x false g) := by
  have base : ((∃ g ∈ fs, V G x true g) ∨ V G x true f → ∃ g ∈ fs ++ [f], V G x true g) ∧
    ((∀ g ∈ fs, V G x false g) ∧ V G x false f → ∀ g ∈ fs ++ [f], V G x false g) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨g, h, h'⟩ | h)
      · exact ⟨g, List.mem_append_left _ h, h'⟩
      · exact ⟨f, by simp, h⟩
    · rintro ⟨h, h'⟩ g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact h g hg
      · rw [List.mem_singleton.1 hg]; exact h'
  unfold andStep
  split
  · rename_i s' gs e
    split
    · refine ⟨?_, ?_⟩
      · rintro (⟨g, h, h'⟩ | h)
        · exact ⟨g, List.mem_append_left _ h, h'⟩
        · rw [← v_unpr, e, ← v_mk (i := ()), and_t] at h
          obtain ⟨g, h, h'⟩ := h; exact ⟨g, List.mem_append_right _ h, h'⟩
      · rintro ⟨h, h'⟩ g hg
        rw [← v_unpr, e, ← v_mk (i := ()), and_f] at h'
        exact (List.mem_append.1 hg).elim (h g) (h' g)
    · exact base
  · rename_i e
    refine ⟨?_, fun h => h.1⟩
    rintro (h | h)
    · exact h
    · rw [← v_unpr, e] at h; simp [VF] at h
  · exact base

theorem or_step {s fs f} : ((∃ g ∈ fs, V G x false g) ∨ V G x false f → ∃ g ∈ orStep s fs f, V G x false g) ∧
    ((∀ g ∈ fs, V G x true g) ∧ V G x true f → ∀ g ∈ orStep s fs f, V G x true g) := by
  have base : ((∃ g ∈ fs, V G x false g) ∨ V G x false f → ∃ g ∈ fs ++ [f], V G x false g) ∧
    ((∀ g ∈ fs, V G x true g) ∧ V G x true f → ∀ g ∈ fs ++ [f], V G x true g) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨g, h, h'⟩ | h)
      · exact ⟨g, List.mem_append_left _ h, h'⟩
      · exact ⟨f, by simp, h⟩
    · rintro ⟨h, h'⟩ g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact h g hg
      · rw [List.mem_singleton.1 hg]; exact h'
  unfold orStep
  split
  · rename_i s' gs e
    split
    · refine ⟨?_, ?_⟩
      · rintro (⟨g, h, h'⟩ | h)
        · exact ⟨g, List.mem_append_left _ h, h'⟩
        · rw [← v_unpr, e, ← v_mk (i := ()), or_f] at h
          obtain ⟨g, h, h'⟩ := h; exact ⟨g, List.mem_append_right _ h, h'⟩
      · rintro ⟨h, h'⟩ g hg
        rw [← v_unpr, e, ← v_mk (i := ()), or_t] at h'
        exact (List.mem_append.1 hg).elim (h g) (h' g)
    · exact base
  · rename_i e
    refine ⟨?_, fun h => h.1⟩
    rintro (h | h)
    · exact h
    · rw [← v_unpr, e] at h; simp [VF] at h
  · exact base

/-- Folding a step that keeps "some" and "all". -/
theorem fold_steps {P Q : TF → Prop} {st : List TF → TF → List TF}
    (h1 : ∀ fs f, (∃ g ∈ fs, P g) ∨ P f → ∃ g ∈ st fs f, P g) (h2 : ∀ fs f, (∀ g ∈ fs, Q g) ∧ Q f → ∀ g ∈ st fs f, Q g) :
    ∀ (l acc : List TF), ((∃ g ∈ acc, P g) ∨ (∃ g ∈ l, P g) → ∃ g ∈ l.foldl st acc, P g) ∧
      ((∀ g ∈ acc, Q g) ∧ (∀ g ∈ l, Q g) → ∀ g ∈ l.foldl st acc, Q g)
  | [], acc => ⟨fun h => h.elim id fun ⟨_, h, _⟩ => (nomatch h), fun h => h.1⟩
  | f :: l, acc => by
    obtain ⟨a, b⟩ := fold_steps h1 h2 l (st acc f)
    refine ⟨fun h => a ?_, fun h => b ⟨h2 _ _ ⟨h.1, h.2 f (.head _)⟩, fun g hg => h.2 g (.tail _ hg)⟩⟩
    rcases h with h | ⟨g, hg, hp⟩
    · exact .inl (h1 _ _ (.inl h))
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl (h1 _ _ (.inr hp))
      · exact .inr ⟨g, hg, hp⟩

theorem dedup_ex {p fs} (h : ∃ f ∈ fs, V G x p f) : ∃ g ∈ stableDedup fs, V G x p g := by
  obtain ⟨f, hf, hp⟩ := h
  obtain ⟨g, hg, e⟩ := (EnfflashVerified.stableDedup_spec fs).2 f hf
  rcases e with rfl | e
  · exact ⟨_, hg, hp⟩
  · exact ⟨g, hg, (v_beq f g p e).1 hp⟩

theorem sub_ex {p} {parts : TF → List TF} (hv : ∀ f, V G x p f ↔ ∀ c ∈ parts f, V G x p c) {fs} (h : ∃ f ∈ fs, V G x p f) :
    ∃ g ∈ removeSubsumed parts fs, V G x p g := by
  obtain ⟨f, hf, hp⟩ := h
  obtain ⟨g, hg, hi⟩ := (EnfflashVerified.removeSubsumed_spec parts fs).2 (fun g f => V G x p f → V G x p g) (fun _ h => h)
    (fun _ _ _ h h' hk => h (h' hk)) (fun g _ f _ hs hf => by
      rw [hv] at hf ⊢
      intro c hc
      obtain ⟨c', hc', e⟩ := EnfflashVerified.contains_beq (List.all_eq_true.1 hs c hc)
      exact (v_beq c c' p e).2 (hf c' hc')) f hf
  exact ⟨g, hg, hi hp⟩

theorem finish_and {s fs} : ((∃ g ∈ fs, V G x true g) → VF G x true (finishAnd s fs)) ∧ ((∀ g ∈ fs, V G x false g) → VF G x false (finishAnd s fs)) := by
  unfold finishAnd
  split
  · rename_i h
    refine ⟨fun _ => by simp [VF], fun h' => ?_⟩
    obtain ⟨g, hg, e⟩ := List.any_eq_true.1 h
    have := v_unpr.2 (h' g hg)
    cases hu : unpr' g <;> rw [hu] at e this <;> simp [isFF] at e
    simp [VF] at this
  · split
    · exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun _ => by simp [VF]⟩
    · exact ⟨fun ⟨g, h, h'⟩ => by rw [List.mem_singleton.1 h] at h'; exact v_form.2 h', fun h => v_form.2 (h _ (.head _))⟩
    · exact ⟨fun h => v_mk.1 (and_t (i := ()).2 h), fun h => v_mk.1 (and_f (i := ()).2 h)⟩

theorem finish_or {s fs} : ((∃ g ∈ fs, V G x false g) → VF G x false (finishOr s fs)) ∧ ((∀ g ∈ fs, V G x true g) → VF G x true (finishOr s fs)) := by
  unfold finishOr
  split
  · rename_i h
    refine ⟨fun _ => by simp [VF], fun h' => ?_⟩
    obtain ⟨g, hg, e⟩ := List.any_eq_true.1 h
    have := v_unpr.2 (h' g hg)
    cases hu : unpr' g <;> rw [hu] at e this <;> simp [isTT] at e
    simp [VF] at this
  · split
    · exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun _ => by simp [VF]⟩
    · exact ⟨fun ⟨g, h, h'⟩ => by rw [List.mem_singleton.1 h] at h'; exact v_form.2 h', fun h => v_form.2 (h _ (.head _))⟩
    · exact ⟨fun h => v_mk.1 (or_f (i := ()).2 h), fun h => v_mk.1 (or_t (i := ()).2 h)⟩

mutual
/-- **`acSimplify` keeps the guards.** -/
theorem ac : ∀ (f : TF) (p : Bool), V G x p f → V G x p (acSimplify f)
  | .mk f i, p, h => by rw [acSimplify, v_mk]; exact acF f p (v_mk.1 h)
termination_by f => sizeOf f
theorem acF : ∀ (f : Form TVar Unit) (p : Bool), VF G x p f → VF G x p (acSimplifyCore f)
  | .TT, p, h | .FF, p, h | .eqConst .., p, h | .pred .., p, h => by simpa only [acSimplifyCore] using h
  | .pred' e t f, p, h => by simp only [acSimplifyCore, VF] at h ⊢; exact ac f p h
  | .neg (.mk (.neg g) _), p, h => by
    simp only [VF, V, Bool.not_not] at h
    simp only [acSimplifyCore]; exact v_form.2 (ac g p h)
  | .neg f, p, h => by
    simp only [VF] at h
    have h1 := v_unpr.2 (ac f (!p) h)
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      simp only [V, VF, Bool.not_not] at h
      exact v_form.2 (ac g p h)
    · dsimp only
      split
      · rename_i e; rw [e] at h1; simpa [VF] using h1
      · rename_i e; rw [e] at h1; simpa [VF] using h1
      · simp only [VF]; exact ac f (!p) h
  | .label _ f, p, h => by
    simp only [VF] at h
    have h1 := ac f p h
    have h2 := v_unpr.2 h1
    simp only [acSimplifyCore]
    split
    · rename_i e; rw [e] at h2; exact h2
    · rename_i e; rw [e] at h2; exact h2
    · simpa only [VF] using h1
  | .imp s f g, p, h => by
    simp only [acSimplifyCore]
    cases p
    · simp only [VF, Bool.false_eq_true, if_false, Bool.not_false] at h
      have h : VF G x true (unpr' (acSimplify f)) ∨ VF G x false (unpr' (acSimplify g)) :=
        h.imp (fun h => v_unpr.2 (ac f true h)) fun h => v_unpr.2 (ac g false h)
      split
      · simp [VF]
      · simp [VF]
      · simp_all [VF]
      · exact v_form.2 (v_unpr.1 (h.resolve_left (by simp_all [VF])))
      · simp only [VF, Bool.not_false]; exact v_unpr.1 (h.resolve_right (by simp_all [VF]))
      · simp only [VF, Bool.false_eq_true, if_false, Bool.not_false]; exact h.imp v_unpr.1 v_unpr.1
    · simp only [VF, if_true, Bool.not_true] at h
      have h : VF G x false (unpr' (acSimplify f)) ∧ VF G x true (unpr' (acSimplify g)) :=
        ⟨v_unpr.2 (ac f false h.1), v_unpr.2 (ac g true h.2)⟩
      split
      · simp_all [VF]
      · simp_all [VF]
      · simp [VF]
      · exact v_form.2 (v_unpr.1 h.2)
      · simp only [VF, Bool.not_true]; exact v_unpr.1 h.1
      · simp only [VF, if_true, Bool.not_true]; exact ⟨v_unpr.1 h.1, v_unpr.1 h.2⟩
  | .and s fs, p, h => by
    have fold := fold_steps (P := V G x true) (Q := V G x false) (st := andStep s) (fun _ _ => and_step.1) (fun _ _ => and_step.2) (acSimplifyList fs) []
    simp only [acSimplifyCore]
    cases p
    · simp only [VF, Bool.false_eq_true, if_false, all_iff] at h
      refine finish_and.2 fun g hg => ?_
      exact fold.2 ⟨fun _ h => (nomatch h), (acL fs false).1 h⟩ g ((EnfflashVerified.stableDedup_spec _).1 g ((EnfflashVerified.removeSubsumed_spec _ _).1 g hg))
    · simp only [VF, if_true, ex_iff] at h
      exact finish_and.1 (sub_ex (fun _ => disjuncts) (dedup_ex (fold.1 (.inr ((acL fs true).2 h)))))
  | .or s fs, p, h => by
    have fold := fold_steps (P := V G x false) (Q := V G x true) (st := orStep s) (fun _ _ => or_step.1) (fun _ _ => or_step.2) (acSimplifyList fs) []
    simp only [acSimplifyCore]
    cases p
    · simp only [VF, Bool.false_eq_true, if_false, ex_iff] at h
      exact finish_or.1 (sub_ex (fun _ => conjuncts) (dedup_ex (fold.1 (.inr ((acL fs false).2 h)))))
    · simp only [VF, if_true, all_iff] at h
      refine finish_or.2 fun g hg => ?_
      exact fold.2 ⟨fun _ h => (nomatch h), (acL fs true).1 h⟩ g ((EnfflashVerified.stableDedup_spec _).1 g ((EnfflashVerified.removeSubsumed_spec _ _).1 g hg))
  | .flet .., p, h | .flet' .., p, h | .agg .., p, h | .top .., p, h | .exists .., p, h | .forall .., p, h | .prev .., p, h
  | .next .., p, h | .once .., p, h | .eventually .., p, h | .historically .., p, h | .always .., p, h | .since .., p, h
  | .until .., p, h | .type .., p, h => by simp [VF] at h
termination_by f => sizeOf f
theorem acL : ∀ (fs : List TF) (p : Bool), ((∀ f ∈ fs, V G x p f) → ∀ g ∈ acSimplifyList fs, V G x p g) ∧
    ((∃ f ∈ fs, V G x p f) → ∃ g ∈ acSimplifyList fs, V G x p g)
  | [], p => by simp only [acSimplifyList]; exact ⟨id, id⟩
  | f :: fs, p => by
    simp only [acSimplifyList, List.forall_mem_cons, List.exists_mem_cons_iff]
    exact ⟨fun h => ⟨ac f p h.1, (acL fs p).1 h.2⟩, fun h => h.imp (ac f p) (acL fs p).2⟩
termination_by fs => sizeOf fs
end

/-! ## `pushNegs` -/

mutual
/-- `pushNegs true` keeps the guards, `pushNegs false` turns them round. -/
theorem pn : ∀ (f : TF) (q p : Bool), V G x (if q then p else !p) f → V G x p (pushNegs q f)
  | .mk f i, q, p, h => by
    rw [v_mk] at h
    unfold pushNegs
    rw [v_mk]
    cases f with
    | TT | FF => cases q <;> cases p <;> simp_all [VF]
    | eqConst | pred | pred' => cases q <;> cases p <;> simp_all [VF, V, F.form]
    | neg g => simp only [VF] at h; exact v_form.2 (pn g (!q) p (by cases q <;> simpa using h))
    | label _ g => simp only [VF] at h ⊢; exact pn g q p h
    | and _ gs | or _ gs =>
      have h1 := (pnL gs q p).1; have h2 := (pnL gs q p).2
      cases q <;> cases p <;> simp [VF, all_iff, ex_iff] at h h1 h2 ⊢ <;> first | exact h1 h | (obtain ⟨g, hg, hh⟩ := h; exact h2 g hg hh)
    | imp _ g k =>
      have a := pn g true false; have b := pn g true true; have c := pn k true false; have d := pn k true true
      have e := pn k false false; have e' := pn k false true
      cases q <;> cases p <;> simp [VF, all_iff, ex_iff, VAll, VEx] at h a b c d e e' ⊢ <;> tauto
    | _ => simp [VF] at h
theorem pnL : ∀ (fs : List TF) (q p : Bool), ((∀ f ∈ fs, V G x (if q then p else !p) f) → ∀ g ∈ pushNegsList q fs, V G x p g) ∧
    (∀ f ∈ fs, V G x (if q then p else !p) f → ∃ g ∈ pushNegsList q fs, V G x p g)
  | [], q, p => by simp [pushNegsList]
  | f :: fs, q, p => by
    simp only [pushNegsList, List.forall_mem_cons, List.exists_mem_cons_iff]
    exact ⟨fun h => ⟨pn f q p h.1, (pnL fs q p).1 h.2⟩, fun h => .inl (pn f q p h), fun g hg h => .inr ((pnL fs q p).2 g hg h)⟩
end

end GuardKeep
