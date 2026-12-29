/-
  **The invariant of the triggers.** `N p f`: no `⊥` where `f` is wanted and no `⊤` where it is not (with polarity `p`), no empty
  conjunction that means `⊤` there, and no quantifier, aggregation, LET or type annotation. Below PREVIOUS and NEXT only the latter (`QF`, KeepQ.lean): `acSimplify`
  leaves these operators where they are. The compiler's steps keep `N`.
-/
import Proof.New.Typing.KeepQ
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf
namespace GuardKeep

mutual
def N : Bool → TF → Prop
  | p, .mk f _ => NF p f
def NF : Bool → Form TVar Unit → Prop
  | p, .TT => p = true
  | p, .FF => p = false
  | _, .eqConst .. | _, .pred .. => True
  | p, .neg f => N (!p) f
  | p, .and _ fs => (p = false → fs ≠ []) ∧ NL p fs
  | p, .or _ fs => (p = true → fs ≠ []) ∧ NL p fs
  | p, .imp _ f g => N (!p) f ∧ N p g
  | _, .prev _ f | _, .next _ f => QF f
  | p, .label _ f | p, .once _ f | p, .eventually _ f | p, .historically _ f | p, .always _ f => N p f
  | p, .since _ _ f g | p, .until _ _ f g => N p f ∧ N p g
  | _, .pred' .. | _, .exists .. | _, .forall .. | _, .agg .. | _, .top .. | _, .flet .. | _, .flet' .. | _, .type .. => False
def NL : Bool → List TF → Prop
  | _, [] => True
  | p, f :: fs => N p f ∧ NL p fs
end

theorem nl_iff {p} : ∀ {fs : List TF}, NL p fs ↔ ∀ f ∈ fs, N p f
  | [] => by simp [NL]
  | f :: fs => by simp [NL, nl_iff (fs := fs)]
theorem n_mk {p f i} : N p (.mk f i) ↔ NF p f := by simp only [N]
theorem n_form {p} {f : TF} : NF p f.form ↔ N p f := by cases f; exact n_mk.symm
theorem n_unpr {p} {f : TF} (h : N p f) : unpr' f = f.form := by
  unfold unpr'
  split
  · rename_i e ts g hg
    rw [← n_form, hg] at h; simp [NF] at h
  · rfl
theorem n_un {p} {f : TF} (h : N p f) : NF p (unpr' f) := by rw [n_unpr h]; exact n_form.2 h

mutual
/-- No quantifier. -/
theorem noQuant : ∀ (f : TF) (p : Bool), N p f → hasQuant f = false
  | .mk f _, p, h => by simp only [hasQuant]; exact noQuantF f p (n_mk.1 h)
theorem noQuantF : ∀ (f : Form TVar Unit) (p : Bool), NF p f → hasQuantF f = false
  | .TT, p, h | .FF, p, h | .eqConst .., p, h | .pred .., p, h => by simp [hasQuantF]
  | .neg f, p, h => by simp only [hasQuantF]; exact noQuant f _ (by simpa only [NF] using h)
  | .prev _ f, p, h | .next _ f, p, h => by simp only [hasQuantF]; exact q_noQuant f (by simpa only [NF] using h)
  | .label _ f, p, h | .once _ f, p, h | .eventually _ f, p, h | .historically _ f, p, h
  | .always _ f, p, h => by simp only [hasQuantF]; exact noQuant f _ (by simpa only [NF] using h)
  | .and _ fs, p, h | .or _ fs, p, h => by simp only [hasQuantF]; simp only [NF] at h; exact noQuantL fs p h.2
  | .imp _ f g, p, h | .since _ _ f g, p, h | .until _ _ f g, p, h => by
    simp only [NF] at h; simp only [hasQuantF, noQuant f _ h.1, noQuant g _ h.2, Bool.or_self]
  | .pred' .., p, h | .exists .., p, h | .forall .., p, h | .agg .., p, h | .top .., p, h | .flet .., p, h | .flet' .., p, h
  | .type .., p, h => by simp [NF] at h
theorem noQuantL : ∀ (fs : List TF) (p : Bool), NL p fs → hasQuantL fs = false
  | [], p, h => by simp [hasQuantL]
  | f :: fs, p, h => by simp only [NL] at h; simp only [hasQuantL, noQuant f p h.1, noQuantL fs p h.2, Bool.or_self]
end

/-! ## `acSimplify` -/

/-- What the steps keep of a list of conjuncts (`c = false`) or disjuncts (`c = true`): `N`, and that it is not empty when it must not be. -/
def LN (p : Bool) (b : Bool) (fs : List TF) : Prop := (p = b → fs ≠ []) ∧ ∀ f ∈ fs, N p f

theorem and_stepN {p s fs f} (h : ∀ g ∈ fs, N p g) (hf : N p f) : (∀ g ∈ andStep s fs f, N p g) ∧ (p = false → andStep s fs f ≠ []) := by
  have base : (∀ g ∈ fs ++ [f], N p g) ∧ (p = false → fs ++ [f] ≠ []) :=
    ⟨fun g hg => (List.mem_append.1 hg).elim (h g) fun hg => by rw [List.mem_singleton.1 hg]; exact hf, fun _ => by simp⟩
  have hu := n_un hf
  unfold andStep
  split
  · rename_i e; rw [e] at hu; simp only [NF, nl_iff] at hu
    split
    · exact ⟨fun g hg => (List.mem_append.1 hg).elim (h g) (hu.2 g), fun hp h0 => hu.1 hp (List.append_eq_nil_iff.1 h0).2⟩
    · exact base
  · rename_i e; rw [e] at hu; simp only [NF] at hu; exact ⟨h, fun hp => by rw [hp] at hu; cases hu⟩
  · exact base

theorem or_stepN {p s fs f} (h : ∀ g ∈ fs, N p g) (hf : N p f) : (∀ g ∈ orStep s fs f, N p g) ∧ (p = true → orStep s fs f ≠ []) := by
  have base : (∀ g ∈ fs ++ [f], N p g) ∧ (p = true → fs ++ [f] ≠ []) :=
    ⟨fun g hg => (List.mem_append.1 hg).elim (h g) fun hg => by rw [List.mem_singleton.1 hg]; exact hf, fun _ => by simp⟩
  have hu := n_un hf
  unfold orStep
  split
  · rename_i e; rw [e] at hu; simp only [NF, nl_iff] at hu
    split
    · exact ⟨fun g hg => (List.mem_append.1 hg).elim (h g) (hu.2 g), fun hp h0 => hu.1 hp (List.append_eq_nil_iff.1 h0).2⟩
    · exact base
  · rename_i e; rw [e] at hu; simp only [NF] at hu; exact ⟨h, fun hp => by rw [hp] at hu; cases hu⟩
  · exact base

theorem foldN {p b} {st : List TF → TF → List TF} (hst : ∀ fs f, (∀ g ∈ fs, N p g) → N p f → (∀ g ∈ st fs f, N p g) ∧ (p = b → st fs f ≠ [])) :
    ∀ (l acc : List TF), (∀ g ∈ acc, N p g) → (∀ g ∈ l, N p g) → (p = b → acc ≠ [] ∨ l ≠ []) → LN p b (l.foldl st acc)
  | [], acc, h, _, hn => ⟨fun hp => (hn hp).resolve_right (by simp), h⟩
  | f :: l, acc, h, hl, hn =>
    have h1 := hst acc f h (hl f (.head _))
    foldN hst l _ h1.1 (fun g hg => hl g (.tail _ hg)) fun hp => .inl (h1.2 hp)

theorem dedupN {p b fs} (h : LN p b fs) : LN p b (stableDedup fs) := by
  refine ⟨fun hp h0 => ?_, fun g hg => h.2 g ((EnfflashVerified.stableDedup_spec fs).1 g hg)⟩
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (h.1 hp)
  obtain ⟨g, hg, -⟩ := (EnfflashVerified.stableDedup_spec fs).2 f hf
  rw [h0] at hg; cases hg
theorem subN {p b parts fs} (h : LN p b fs) : LN p b (removeSubsumed parts fs) := by
  refine ⟨fun hp h0 => ?_, fun g hg => h.2 g ((EnfflashVerified.removeSubsumed_spec parts fs).1 g hg)⟩
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (h.1 hp)
  obtain ⟨g, hg, -⟩ := (EnfflashVerified.removeSubsumed_spec parts fs).2 (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) f hf
  rw [h0] at hg; cases hg

theorem finish_andN {p s fs} (h : LN p false fs) : NF p (finishAnd s fs) := by
  unfold finishAnd
  split
  · rename_i h'
    obtain ⟨g, hg, e⟩ := List.any_eq_true.1 h'
    have := n_un (h.2 g hg)
    cases hu : unpr' g <;> rw [hu] at e this <;> simp [isFF] at e
    exact this
  · split
    · simp only [NF]; cases p
      · exact absurd rfl (h.1 rfl)
      · rfl
    · exact n_form.2 (h.2 _ (.head _))
    · simp only [NF, nl_iff]; exact h
theorem finish_orN {p s fs} (h : LN p true fs) : NF p (finishOr s fs) := by
  unfold finishOr
  split
  · rename_i h'
    obtain ⟨g, hg, e⟩ := List.any_eq_true.1 h'
    have := n_un (h.2 g hg)
    cases hu : unpr' g <;> rw [hu] at e this <;> simp [isTT] at e
    exact this
  · split
    · simp only [NF]; cases p
      · rfl
      · exact absurd rfl (h.1 rfl)
    · exact n_form.2 (h.2 _ (.head _))
    · simp only [NF, nl_iff]; exact h

mutual
theorem acN : ∀ (f : TF) (p : Bool), N p f → N p (acSimplify f)
  | .mk f i, p, h => by rw [acSimplify, n_mk]; exact acNF f p (n_mk.1 h)
termination_by f => sizeOf f
theorem acNF : ∀ (f : Form TVar Unit) (p : Bool), NF p f → NF p (acSimplifyCore f)
  | .TT, p, h | .FF, p, h | .eqConst .., p, h | .pred .., p, h => by simpa only [acSimplifyCore] using h
  | .neg (.mk (.neg g) _), p, h => by
    simp only [NF, N, Bool.not_not] at h
    simp only [acSimplifyCore]; exact n_form.2 (acN g p h)
  | .neg f, p, h => by
    simp only [NF] at h
    have h1 := n_un (acN f (!p) h)
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      simp only [N, NF, Bool.not_not] at h
      exact n_form.2 (acN g p h)
    · dsimp only
      split
      · rename_i e; rw [e] at h1; simpa [NF] using h1
      · rename_i e; rw [e] at h1; simpa [NF] using h1
      · simp only [NF]; exact acN f (!p) h
  | .label _ f, p, h | .once _ f, p, h | .eventually _ f, p, h | .historically _ f, p, h | .always _ f, p, h => by
    simp only [NF] at h
    have h1 := acN f p h
    have h2 := n_un h1
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | (simp only [NF]; exact h1) | (rename_i e; rw [e] at h2; exact h2) | (rename_i e _; rw [e] at h2; exact h2)
  | .prev _ f, p, h | .next _ f, p, h => by simp only [NF] at h; simp only [acSimplifyCore, NF]; exact q_ac f h
  | .imp s f g, p, h => by
    simp only [NF] at h
    have h1 := acN f _ h.1; have h2 := acN g _ h.2
    have u1 := n_un h1; have u2 := n_un h2
    simp only [acSimplifyCore]
    split
    · rename_i e; rw [e] at u1; simpa [NF] using u1
    · rename_i e _; rw [e] at u2; exact u2
    · rename_i e; rw [e] at u2; exact u2
    · exact n_form.2 h2
    · simp only [NF]; exact h1
    · simp only [NF]; exact ⟨h1, h2⟩
  | .since s i f g, p, h | .until s i f g, p, h => by
    simp only [NF] at h
    have h1 := acN f _ h.1; have h2 := acN g _ h.2
    have u1 := n_un h1; have u2 := n_un h2
    simp only [acSimplifyCore]
    split
    · rename_i e; rw [e] at u2; exact u2
    · rename_i e _; rw [e] at u1
      split
      · exact u2
      · exact u1
    · rename_i e1 e2; rw [e2] at u2
      split
      · exact u2
      · simp only [NF]; exact h2
    · simp only [NF]; exact h2
    · simp only [NF]; exact ⟨h1, h2⟩
  | .and s fs, p, h => by
    simp only [NF, nl_iff] at h
    simp only [acSimplifyCore]
    exact finish_andN (subN (dedupN (foldN (fun _ _ => and_stepN) _ _ (fun _ h => (nomatch h)) (acNL fs p h.2).1 fun hp => .inr ((acNL fs p h.2).2 (h.1 hp)))))
  | .or s fs, p, h => by
    simp only [NF, nl_iff] at h
    simp only [acSimplifyCore]
    exact finish_orN (subN (dedupN (foldN (fun _ _ => or_stepN) _ _ (fun _ h => (nomatch h)) (acNL fs p h.2).1 fun hp => .inr ((acNL fs p h.2).2 (h.1 hp)))))
  | .pred' .., p, h | .exists .., p, h | .forall .., p, h | .agg .., p, h | .top .., p, h | .flet .., p, h | .flet' .., p, h
  | .type .., p, h => by simp [NF] at h
termination_by f => sizeOf f
theorem acNL : ∀ (fs : List TF) (p : Bool), (∀ f ∈ fs, N p f) → (∀ g ∈ acSimplifyList fs, N p g) ∧ (fs ≠ [] → acSimplifyList fs ≠ [])
  | [], p, _ => by simp [acSimplifyList]
  | f :: fs, p, h => by
    simp only [acSimplifyList, List.forall_mem_cons] at h ⊢
    exact ⟨⟨acN f p h.1, (acNL fs p h.2).1⟩, fun _ => by simp⟩
termination_by fs => sizeOf fs
end

/-! ## `pushNegs` -/
set_option maxHeartbeats 2000000

mutual
theorem pnN : ∀ (f : TF) (q p : Bool), N (if q then p else !p) f → N p (pushNegs q f)
  | .mk f i, q, p, h => by
    rw [n_mk] at h
    unfold pushNegs
    rw [n_mk]
    cases f with
    | TT | FF => cases q <;> cases p <;> simp_all [NF]
    | eqConst | pred => cases q <;> cases p <;> simp [NF, N, F.form]
    | neg g => simp only [NF] at h; exact n_form.2 (pnN g (!q) p (by cases q <;> simpa using h))
    | label _ g => simp only [NF] at h ⊢; exact pnN g q p h
    | prev _ g | next _ g => simp only [NF] at h; cases q <;> simp only [NF, N, Bool.false_eq_true, if_false, if_true] <;> exact q_pn true g h
    | once _ g | eventually _ g | historically _ g | always _ g =>
      have a := pnN g true p; have b := pnN g true (!p); have c := pnN g false p; have d := pnN g false (!p)
      cases q <;> cases p <;> simp [NF, N] at h a b c d ⊢ <;> tauto
    | and _ gs | or _ gs =>
      have h1 := pnNL gs q p
      cases q <;> cases p <;> simp [NF, nl_iff] at h h1 ⊢ <;> tauto
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      have a := pnN g true p; have b := pnN g true (!p); have c := pnN g false p; have d := pnN g false (!p)
      have a' := pnN k true p; have b' := pnN k true (!p); have c' := pnN k false p; have d' := pnN k false (!p)
      cases q <;> cases p <;> simp [NF, N, NL] at h a b c d a' b' c' d' ⊢ <;> tauto
    | _ => simp [NF] at h
theorem pnNL : ∀ (fs : List TF) (q p : Bool), (∀ f ∈ fs, N (if q then p else !p) f) → (∀ g ∈ pushNegsList q fs, N p g) ∧
    (fs ≠ [] → pushNegsList q fs ≠ [])
  | [], q, p, _ => by simp [pushNegsList]
  | f :: fs, q, p, h => by
    simp only [pushNegsList, List.forall_mem_cons] at h ⊢
    exact ⟨⟨pnN f q p h.1, (pnNL fs q p h.2).1⟩, fun _ => by simp⟩
end
end GuardKeep
