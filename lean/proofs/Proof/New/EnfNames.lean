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
open Efc.Enf (except_map_ok)

section
variable {ν ι : Type} {E L : String → Prop}

mutual
/-- The names of the lets of the formula, also of those that `pred'` applies. -/
def lNames {ν ι : Type} : F ν ι → List String
  | .mk f _ => lForm f
def lForm {ν ι : Type} : Form ν ι → List String
  | .TT | .FF | .eqConst .. | .pred .. => []
  | .pred' e _ f => e :: lNames f
  | .flet e _ _ f g | .flet' e _ _ f g => e :: (lNames f ++ lNames g)
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => lNames f
  | .and _ fs | .or _ fs => lNamesL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => lNames f ++ lNames g
def lNamesL {ν ι : Type} : List (F ν ι) → List String
  | [] => []
  | f :: fs => lNames f ++ lNamesL fs
end

/-- `E` holds of all the names of the formula, and `L` of those of its lets. -/
def HasN (E L : String → Prop) (f : F ν ι) : Prop := (∀ n ∈ fNames f, E n) ∧ ∀ n ∈ lNames f, L n
def FormN (E L : String → Prop) (f : Form ν ι) : Prop := (∀ n ∈ formNames f, E n) ∧ ∀ n ∈ lForm f, L n
def AllN (E L : String → Prop) (fs : List (F ν ι)) : Prop := ∀ f ∈ fs, HasN E L f

theorem gf_mk {f : Form ν ι} {i : ι} : HasN E L (.mk f i) ↔ FormN E L f := by simp only [HasN, FormN, fNames, lNames]
theorem gf_form {f : F ν ι} : FormN E L f.form ↔ HasN E L f := by cases f; exact gf_mk.symm
theorem gl_nil : AllN E L ([] : List (F ν ι)) := fun _ h => nomatch h
theorem gl_cons {f : F ν ι} {fs : List (F ν ι)} : AllN E L (f :: fs) ↔ HasN E L f ∧ AllN E L fs := by simp [AllN]
theorem gl_append {fs gs : List (F ν ι)} : AllN E L (fs ++ gs) ↔ AllN E L fs ∧ AllN E L gs := by
  simp only [AllN, List.mem_append, or_imp, forall_and]
theorem AllN.sub {fs gs : List (F ν ι)} (h : AllN E L fs) (hs : ∀ g ∈ gs, g ∈ fs) : AllN E L gs := fun g hg => h g (hs g hg)
theorem gl_iff : ∀ {fs : List (F ν ι)}, AllN E L fs ↔ (∀ n ∈ fNamesL fs, E n) ∧ ∀ n ∈ lNamesL fs, L n
  | [] => by simp [AllN, fNamesL, lNamesL]
  | f :: fs => by
    rw [gl_cons, gl_iff]; simp only [HasN, fNamesL, lNamesL, List.mem_append, or_imp, forall_and]; tauto

/-- What `E` and `L` say of the parts, by the kind of the formula. -/
def PartsN (E L : String → Prop) : Form ν ι → Prop
  | .TT | .FF | .eqConst .. => True
  | .pred e _ => E e
  | .pred' e _ f => (E e ∧ L e) ∧ HasN E L f
  | .flet e _ _ f g | .flet' e _ _ f g => (E e ∧ L e) ∧ HasN E L f ∧ HasN E L g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => HasN E L f
  | .and _ fs | .or _ fs => AllN E L fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => HasN E L f ∧ HasN E L g

theorem gparts {f : Form ν ι} : FormN E L f ↔ PartsN E L f := by
  cases f <;> simp only [FormN, formNames, lForm, PartsN, gl_iff, HasN, List.mem_cons, List.mem_append, List.not_mem_nil, or_imp,
    forall_and, forall_eq, false_implies, implies_true, and_true, or_false] <;> tauto

/-! The same with the numbers of parameters and arguments. The passes are proved in this form. -/

/-- How a name occurs: bound by a let of `n` parameters, applied to `n` arguments, or applied by `pred'`. -/
inductive Occ where
  | binds (n : ℕ)
  | use (n : ℕ)
  | prime (n : ℕ)

/-- The name is a let's. -/
def Occ.isLet : Occ → Bool
  | .use _ => false
  | .binds _ | .prime _ => true

@[simp] theorem Occ.isLet_use (n : ℕ) : (Occ.use n).isLet = false := rfl
@[simp] theorem Occ.isLet_binds (n : ℕ) : (Occ.binds n).isLet = true := rfl
@[simp] theorem Occ.isLet_prime (n : ℕ) : (Occ.prime n).isLet = true := rfl

mutual
/-- The occurrences of names in the formula. -/
def lArs {ν ι : Type} : F ν ι → List (String × Occ)
  | .mk f _ => aForm f
def aForm {ν ι : Type} : Form ν ι → List (String × Occ)
  | .TT | .FF | .eqConst .. => []
  | .pred e ts => [(e, .use ts.length)]
  | .pred' e ts f => (e, .prime ts.length) :: lArs f
  | .flet e _ vs f g | .flet' e _ vs f g => (e, .binds vs.length) :: (lArs f ++ lArs g)
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => lArs f
  | .and _ fs | .or _ fs => lArsL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => lArs f ++ lArs g
def lArsL {ν ι : Type} : List (F ν ι) → List (String × Occ)
  | [] => []
  | f :: fs => lArs f ++ lArsL fs
end

mutual
theorem lArs_names : ∀ f : F ν ι, ((lArs f).filter (·.2.isLet)).map (·.1) = lNames f
  | .mk f _ => by rw [lArs, lNames]; exact aForm_names f
theorem aForm_names : ∀ f : Form ν ι, ((aForm f).filter (·.2.isLet)).map (·.1) = lForm f
  | .TT | .FF | .eqConst .. | .pred .. => by simp [aForm, lForm]
  | .pred' _ _ f => by simp [aForm, lForm, lArs_names f]
  | .flet _ _ _ f g | .flet' _ _ _ f g => by simp [aForm, lForm, lArs_names f, lArs_names g]
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => by simp only [aForm, lForm, lArs_names f]
  | .and _ fs | .or _ fs => by simp only [aForm, lForm, lArsL_names fs]
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by simp only [aForm, lForm, List.filter_append, List.map_append, lArs_names f, lArs_names g]
theorem lArsL_names : ∀ fs : List (F ν ι), ((lArsL fs).filter (·.2.isLet)).map (·.1) = lNamesL fs
  | [] => by simp [lArsL, lNamesL]
  | f :: fs => by simp only [lArsL, lNamesL, List.filter_append, List.map_append, lArs_names f, lArsL_names fs]
end

variable {A : String → Occ → Prop}

/-- `E` holds of all the names of the formula, and `A` of its occurrences of names. -/
def HasA (E : String → Prop) (A : String → Occ → Prop) (f : F ν ι) : Prop := (∀ n ∈ fNames f, E n) ∧ ∀ p ∈ lArs f, A p.1 p.2
def FormA (E : String → Prop) (A : String → Occ → Prop) (f : Form ν ι) : Prop := (∀ n ∈ formNames f, E n) ∧ ∀ p ∈ aForm f, A p.1 p.2
def AllA (E : String → Prop) (A : String → Occ → Prop) (fs : List (F ν ι)) : Prop := ∀ f ∈ fs, HasA E A f

theorem hasN_iff {f : F ν ι} : HasN E L f ↔ HasA E (fun r o => o.isLet = true → L r) f := by
  simp only [HasN, HasA, ← lArs_names, List.forall_mem_map, List.mem_filter, and_imp]

theorem ga_mk {f : Form ν ι} {i : ι} : HasA E A (.mk f i) ↔ FormA E A f := by simp only [HasA, FormA, fNames, lArs]
theorem ga_form {f : F ν ι} : FormA E A f.form ↔ HasA E A f := by cases f; exact ga_mk.symm
theorem la_nil : AllA E A ([] : List (F ν ι)) := fun _ h => nomatch h
theorem la_cons {f : F ν ι} {fs : List (F ν ι)} : AllA E A (f :: fs) ↔ HasA E A f ∧ AllA E A fs := by simp [AllA]
theorem la_append {fs gs : List (F ν ι)} : AllA E A (fs ++ gs) ↔ AllA E A fs ∧ AllA E A gs := by
  simp only [AllA, List.mem_append, or_imp, forall_and]
theorem AllA.sub {fs gs : List (F ν ι)} (h : AllA E A fs) (hs : ∀ g ∈ gs, g ∈ fs) : AllA E A gs := fun g hg => h g (hs g hg)
theorem la_iff : ∀ {fs : List (F ν ι)}, AllA E A fs ↔ (∀ n ∈ fNamesL fs, E n) ∧ ∀ p ∈ lArsL fs, A p.1 p.2
  | [] => by simp [AllA, fNamesL, lArsL]
  | f :: fs => by
    rw [la_cons, la_iff]; simp only [HasA, fNamesL, lArsL, List.mem_append, or_imp, forall_and]; tauto

/-- What `E` and `A` say of the parts, by the kind of the formula. -/
def PartsA (E : String → Prop) (A : String → Occ → Prop) : Form ν ι → Prop
  | .TT | .FF | .eqConst .. => True
  | .pred e ts => E e ∧ A e (.use ts.length)
  | .pred' e ts f => (E e ∧ A e (.prime ts.length)) ∧ HasA E A f
  | .flet e _ vs f g | .flet' e _ vs f g => (E e ∧ A e (.binds vs.length)) ∧ HasA E A f ∧ HasA E A g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => HasA E A f
  | .and _ fs | .or _ fs => AllA E A fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => HasA E A f ∧ HasA E A g

theorem aparts {f : Form ν ι} : FormA E A f ↔ PartsA E A f := by
  cases f <;> simp only [FormA, formNames, aForm, PartsA, la_iff, HasA, List.mem_cons, List.mem_append, List.not_mem_nil, or_imp,
    forall_and, forall_eq, false_implies, implies_true, and_true, or_false] <;> tauto

theorem unprA {f : F ν ι} (h : HasA E A f) : FormA E A (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := ga_form.2 h; rw [hg, aparts] at this; exact ga_form.2 this.2
  · exact ga_form.2 h
end

section
variable {ν ι : Type} [VarLike ν] [BEq ι] {E L : String → Prop} {A : String → Occ → Prop}

theorem dedupA {fs : List (F ν ι)} (h : AllA E A fs) : AllA E A (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (F ν ι)), AllA E A fs → AllA E A acc → AllA E A (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
    intro fs
    induction fs with
    | nil => intro _ _ h; exact h
    | cons f fs ih =>
      intro acc h ha
      rw [la_cons] at h
      rw [List.foldl_cons]
      refine ih _ h.2 ?_
      split
      · exact ha
      · exact la_cons.2 ⟨h.1, ha⟩
  exact (this fs [] h la_nil).sub fun g hg => List.mem_reverse.1 hg

theorem subsumedA {p : F ν ι → List (F ν ι)} {fs : List (F ν ι)} (h : AllA E A fs) : AllA E A (removeSubsumed p fs) := by
  intro g hg
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_stepA {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : AllA E A fs) (hf : HasA E A f) : AllA E A (andStep s fs f) := by
  have hu := unprA hf
  have h1 : AllA E A (fs ++ [f]) := la_append.2 ⟨h, la_cons.2 ⟨hf, la_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e, aparts] at hu
    split
    · exact la_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_stepA {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : AllA E A fs) (hf : HasA E A f) : AllA E A (orStep s fs f) := by
  have hu := unprA hf
  have h1 : AllA E A (fs ++ [f]) := la_append.2 ⟨h, la_cons.2 ⟨hf, la_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e, aparts] at hu
    split
    · exact la_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem stepsA {st : List (F ν ι) → F ν ι → List (F ν ι)} (hst : ∀ fs f, AllA E A fs → HasA E A f → AllA E A (st fs f)) :
    ∀ (l acc : List (F ν ι)), AllA E A l → AllA E A acc → AllA E A (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => stepsA hst l _ (la_cons.1 hl).2 (hst _ _ h (la_cons.1 hl).1)

theorem finish_andA {s : Side} {fs : List (F ν ι)} (h : AllA E A fs) : PartsA E A (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact aparts.1 (ga_form.2 (la_cons.1 h).1)
    · exact h

theorem finish_orA {s : Side} {fs : List (F ν ι)} (h : AllA E A fs) : PartsA E A (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact aparts.1 (ga_form.2 (la_cons.1 h).1)
    · exact h

theorem keep_varsA {f g : F ν ι} (hf : HasA E A f) (hg : HasA E A g) : HasA E A (keepVars f g) := by
  unfold keepVars; split <;> assumption

theorem keep_parsA {xs : List String} {f g : F ν ι} (hf : HasA E A f) (hg : HasA E A g) : HasA E A (keepPars xs f g) := by
  unfold keepPars; split <;> assumption

mutual
/-- **`acSimplify` adds no names.** -/
theorem gacA : ∀ (f : F ν ι), HasA E A f → HasA E A (acSimplify f)
  | .mk f i, h => by rw [acSimplify, ga_mk, aparts]; exact acFormA f (aparts.1 (ga_mk.1 h))
termination_by f => sizeOf f

theorem acFormA : ∀ (f : Form ν ι), PartsA E A f → PartsA E A (acSimplifyCore f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [acSimplifyCore] using h
  | .pred' e t f, h => by simp only [acSimplifyCore]; exact ⟨h.1, gacA f h.2⟩
  | .flet r e vs f g, h | .flet' r e vs f g, h => by simp only [acSimplifyCore]; exact ⟨h.1, keep_parsA h.2.1 (gacA f h.2.1), gacA g h.2.2⟩
  | .agg s op x y f, h | .top s op x y f, h => by simp only [acSimplifyCore]; exact keep_varsA h (gacA f h)
  | .prev i f, h | .next i f, h => by simp only [acSimplifyCore]; exact gacA f h
  | .neg (.mk (.neg g) _), h => by
    simp only [acSimplifyCore]; exact aparts.1 (ga_form.2 (gacA g (aparts.1 (ga_mk.1 h))))
  | .neg f, h => by
    have h1 := gacA f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      exact aparts.1 (ga_form.2 (gacA g (aparts.1 (ga_mk.1 h))))
    · change PartsA E A (match unpr' (acSimplify f) with | .TT => .FF | .FF => .TT | _ => .neg (acSimplify f))
      split <;> trivial
  | .exists _ f, h | .forall _ f, h | .type f _, h | .label _ f, h => by
    have h1 := gacA f h
    simp only [acSimplifyCore]
    split <;> trivial
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h => by
    have h1 := gacA f h
    simp only [acSimplifyCore]
    repeat' split
    all_goals trivial
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by
    have h1 := gacA f h.1; have h2 := gacA g h.2
    have u2 := aparts.1 (unprA h2)
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | trivial | exact u2 | exact h1 | exact h2 | exact ⟨h1, h2⟩ | exact aparts.1 (ga_form.2 h2)
  | .and s fs, h => by
    simp only [acSimplifyCore]
    exact finish_andA (subsumedA (dedupA (stepsA (fun _ _ => and_stepA) _ _ (acLA fs h) la_nil)))
  | .or s fs, h => by
    simp only [acSimplifyCore]
    exact finish_orA (subsumedA (dedupA (stepsA (fun _ _ => or_stepA) _ _ (acLA fs h) la_nil)))
termination_by f => sizeOf f

theorem acLA : ∀ (fs : List (F ν ι)), AllA E A fs → AllA E A (acSimplifyList fs)
  | [], _ => by simp only [acSimplifyList]; exact la_nil
  | f :: fs, h => by
    simp only [acSimplifyList]; rw [la_cons] at h ⊢; exact ⟨gacA f h.1, acLA fs h.2⟩
termination_by fs => sizeOf fs
end

end

/-! ### The same with the lets in scope -/

/-- The lets in scope, with their numbers of parameters. -/
abbrev Scope := String → Option ℕ
/-- `s` with the let `r` of `n` parameters. -/
def Scope.on (s : Scope) (r : String) (n : ℕ) : Scope := fun x => if x = r then some n else s x

section
variable {ν ι : Type}

mutual
/-- `I` holds of the occurrences of names in the formula, each with the lets in whose scope it is. -/
def Sc (I : Scope → String → Occ → Prop) (s : Scope) : F ν ι → Prop
  | .mk f _ => ScF I s f
def ScF (I : Scope → String → Occ → Prop) (s : Scope) : Form ν ι → Prop
  | .TT | .FF | .eqConst .. => True
  | .pred e ts => I s e (.use ts.length)
  | .pred' e ts f => I s e (.prime ts.length) ∧ Sc I s f
  | .flet e _ vs f g => I s e (.binds vs.length) ∧ Sc I s f ∧ Sc I (s.on e vs.length) g
  | .flet' e _ vs f g => I s e (.binds vs.length) ∧ Sc I s f ∧ Sc I s g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => Sc I s f
  | .and _ fs | .or _ fs => ScL I s fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => Sc I s f ∧ Sc I s g
def ScL (I : Scope → String → Occ → Prop) (s : Scope) : List (F ν ι) → Prop
  | [] => True
  | f :: fs => Sc I s f ∧ ScL I s fs
end

variable {E : String → Prop} {A : String → Occ → Prop} {I J : Scope → String → Occ → Prop} {s : Scope}

theorem sc_mk {f : Form ν ι} {i : ι} : Sc I s (.mk f i) ↔ ScF I s f := by rw [Sc]
theorem sc_form {f : F ν ι} : ScF I s f.form ↔ Sc I s f := by cases f; exact sc_mk.symm

mutual
theorem lArs_fst : ∀ f : F ν ι, (lArs f).map (·.1) = fNames f
  | .mk f _ => by rw [lArs, fNames]; exact aForm_fst f
theorem aForm_fst : ∀ f : Form ν ι, (aForm f).map (·.1) = formNames f
  | .TT | .FF | .eqConst .. | .pred .. => by simp [aForm, formNames]
  | .pred' _ _ f => by simp [aForm, formNames, lArs_fst f]
  | .flet _ _ _ f g | .flet' _ _ _ f g => by simp [aForm, formNames, lArs_fst f, lArs_fst g]
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => by simp only [aForm, formNames, lArs_fst f]
  | .and _ fs | .or _ fs => by simp only [aForm, formNames, lArsL_fst fs]
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by simp only [aForm, formNames, List.map_append, lArs_fst f, lArs_fst g]
theorem lArsL_fst : ∀ fs : List (F ν ι), (lArsL fs).map (·.1) = fNamesL fs
  | [] => by simp [lArsL, fNamesL]
  | f :: fs => by simp only [lArsL, fNamesL, List.map_append, lArs_fst f, lArsL_fst fs]
end

/-- What holds of the names is one with what holds of their occurrences. -/
theorem hasA_occ {f : F ν ι} : HasA E A f ↔ HasA (fun _ => True) (fun r o => E r ∧ A r o) f := by
  simp only [HasA, ← lArs_fst, List.forall_mem_map, implies_true, true_and, forall_and]

theorem HasA.mono {A' : String → Occ → Prop} {f : F ν ι} (h : HasA E A f) (hA : ∀ r o, E r → A r o → A' r o) : HasA (fun _ => True) A' f :=
  ⟨fun _ _ => trivial, fun p hp => let h := (hasA_occ.1 h).2 p hp; hA _ _ h.1 h.2⟩

mutual
/-- What holds of an occurrence whatever the scope, holds of all of them. -/
theorem sc_mono (h : ∀ s r o, I s r o → A r o) : ∀ (f : F ν ι) (s : Scope), Sc I s f → HasA (fun _ => True) A f
  | .mk f _, s, hf => ga_mk.2 (aparts.2 (scF_mono h f s (sc_mk.1 hf)))
theorem scF_mono (h : ∀ s r o, I s r o → A r o) : ∀ (f : Form ν ι) (s : Scope), ScF I s f → PartsA (fun _ => True) A f
  | .TT, _, _ | .FF, _, _ | .eqConst .., _, _ => trivial
  | .pred .., _, hf => ⟨trivial, h _ _ _ hf⟩
  | .pred' _ _ f, s, hf => ⟨⟨trivial, h _ _ _ hf.1⟩, sc_mono h f s hf.2⟩
  | .flet _ _ _ f g, s, hf | .flet' _ _ _ f g, s, hf => ⟨⟨trivial, h _ _ _ hf.1⟩, sc_mono h f s hf.2.1, sc_mono h g _ hf.2.2⟩
  | .agg _ _ _ _ f, s, hf | .top _ _ _ _ f, s, hf | .neg f, s, hf | .exists _ f, s, hf | .forall _ f, s, hf | .prev _ f, s, hf | .next _ f, s, hf
  | .once _ f, s, hf | .eventually _ f, s, hf | .historically _ f, s, hf | .always _ f, s, hf | .type f _, s, hf | .label _ f, s, hf => sc_mono h f s hf
  | .and _ fs, s, hf | .or _ fs, s, hf => scL_mono h fs s hf
  | .imp _ f g, s, hf | .since _ _ f g, s, hf | .until _ _ f g, s, hf => ⟨sc_mono h f s hf.1, sc_mono h g s hf.2⟩
theorem scL_mono (h : ∀ s r o, I s r o → A r o) : ∀ (fs : List (F ν ι)) (s : Scope), ScL I s fs → AllA (fun _ => True) A fs
  | [], _, _ => la_nil
  | f :: fs, s, hf => la_cons.2 ⟨sc_mono h f s hf.1, scL_mono h fs s hf.2⟩
end

mutual
theorem sc_of : ∀ (f : F ν ι) (s : Scope), HasA E A f → Sc (fun _ r o => E r ∧ A r o) s f
  | .mk f _, s, hf => sc_mk.2 (scF_of f s (aparts.1 (ga_mk.1 hf)))
theorem scF_of : ∀ (f : Form ν ι) (s : Scope), PartsA E A f → ScF (fun _ r o => E r ∧ A r o) s f
  | .TT, _, _ | .FF, _, _ | .eqConst .., _, _ => trivial
  | .pred .., _, hf => hf
  | .pred' _ _ f, s, hf => ⟨hf.1, sc_of f s hf.2⟩
  | .flet _ _ _ f g, s, hf | .flet' _ _ _ f g, s, hf => ⟨hf.1, sc_of f s hf.2.1, sc_of g _ hf.2.2⟩
  | .agg _ _ _ _ f, s, hf | .top _ _ _ _ f, s, hf | .neg f, s, hf | .exists _ f, s, hf | .forall _ f, s, hf | .prev _ f, s, hf | .next _ f, s, hf
  | .once _ f, s, hf | .eventually _ f, s, hf | .historically _ f, s, hf | .always _ f, s, hf | .type f _, s, hf | .label _ f, s, hf => sc_of f s hf
  | .and _ fs, s, hf | .or _ fs, s, hf => scL_of fs s hf
  | .imp _ f g, s, hf | .since _ _ f g, s, hf | .until _ _ f g, s, hf => ⟨sc_of f s hf.1, sc_of g s hf.2⟩
theorem scL_of : ∀ (fs : List (F ν ι)) (s : Scope), AllA E A fs → ScL (fun _ r o => E r ∧ A r o) s fs
  | [], _, _ => trivial
  | f :: fs, s, hf => ⟨sc_of f s (la_cons.1 hf).1, scL_of fs s (la_cons.1 hf).2⟩
end

/-- `HasA` is `Sc` where the scope does not matter. -/
theorem sc_iff {f : F ν ι} (s : Scope) : HasA E A f ↔ Sc (fun _ r o => E r ∧ A r o) s f :=
  ⟨sc_of f s, fun h => hasA_occ.2 (sc_mono (A := fun r o => E r ∧ A r o) (fun _ _ _ h => h) f s h)⟩

theorem hasN_sc {L : String → Prop} {f : F ν ι} (s : Scope) : HasN E L f ↔ Sc (fun _ r o => E r ∧ (o.isLet = true → L r)) s f :=
  hasN_iff.trans (sc_iff s)

variable [VarLike ν]

mutual
/-- **`pushNegs` keeps the names and their scopes.** -/
theorem gpnS (p : Bool) : ∀ (f : G ν) (s : Scope), Sc I s f → Sc I s (pushNegs p f)
  | .mk f i, s, h => by
    have h := sc_mk.1 h
    unfold pushNegs
    refine sc_mk.2 ?_
    cases f with
    | TT | FF => cases p <;> trivial
    | eqConst | pred | pred' => cases p <;> exact h
    | flet _ _ _ g k | flet' _ _ _ g k => exact ⟨h.1, gpnS true g _ h.2.1, gpnS p k _ h.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g =>
      cases p <;> exact gpnS true g s h
    | neg g => exact sc_form.2 (gpnS (!p) g s h)
    | eventually _ g | always _ g | type g _ => cases p <;> exact gpnS _ g s h
    | historically _ g => cases p <;> exact gpnS false g s h
    | label _ g => exact gpnS p g s h
    | and _ gs | or _ gs => cases p <;> exact gpnSL _ gs s h
    | imp _ g k => cases p <;> first | exact ⟨gpnS true g s h.1, gpnS true k s h.2⟩ | exact ⟨gpnS true g s h.1, gpnS false k s h.2, trivial⟩
    | since _ _ g k | «until» _ _ g k =>
      cases p <;> exact ⟨gpnS true g s h.1, gpnS true k s h.2⟩
theorem gpnSL (p : Bool) : ∀ (fs : List (G ν)) (s : Scope), ScL I s fs → ScL I s (pushNegsList p fs)
  | [], _, _ => by simp only [pushNegsList]; trivial
  | f :: fs, s, h => by simp only [pushNegsList]; exact ⟨gpnS p f s h.1, gpnSL p fs s h.2⟩
end

/-- `pushNegs` adds no names. -/
theorem gpnA (p : Bool) (f : G ν) (h : HasA E A f) : HasA E A (pushNegs p f) := (sc_iff fun _ => none).2 (gpnS p f _ ((sc_iff _).1 h))
end

section
variable {ν : Type} [VarLike ν] {E L : String → Prop} {A : String → Occ → Prop}

theorem mk' {f : Form ν Unit} {u : Unit} (h : PartsN E L f) : HasN E L (F.mk f u) := gf_mk.2 (gparts.2 h)
theorem un {f : Form ν Unit} {u : Unit} (h : HasN E L (F.mk f u)) : PartsN E L f := gparts.1 (gf_mk.1 h)
theorem ofForm {f : G ν} (h : HasN E L f) : PartsN E L f.form := gparts.1 (gf_form.2 h)
theorem mkA {f : Form ν Unit} {u : Unit} (h : PartsA E A f) : HasA E A (F.mk f u) := ga_mk.2 (aparts.2 h)
theorem unA {f : Form ν Unit} {u : Unit} (h : HasA E A (F.mk f u)) : PartsA E A f := aparts.1 (ga_mk.1 h)
theorem ofFormA {f : G ν} (h : HasA E A f) : PartsA E A f.form := aparts.1 (ga_form.2 h)

mutual
/-- `subst` adds no names. -/
theorem sbA (v : VMap ν (Term ν)) : ∀ (f : G ν), HasA E A f → ∀ g, subst v f = .ok g → HasA E A g
  | .mk f u, h, g, e => by
    have h := unA h
    unfold subst at e
    cases f with
    | TT | FF | eqConst =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mkA h
    | pred =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mkA (by simpa only [PartsA, List.length_map] using h)
    | pred' _ _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mkA ⟨by simpa only [List.length_map] using h.1, sbA _ f h.2 _ e1⟩
    | «exists» _ f | «forall» _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mkA (sbA _ f h _ e1)
    | flet _ _ _ f k | flet' _ _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mkA ⟨h.1, h.2.1, sbA _ k h.2.2 _ e1⟩
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mkA (sbA _ f h _ e1)
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mkA (sbLA _ fs h _ e1)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      exact mkA ⟨sbA _ f h.1 _ e1, sbA _ k h.2 _ e2⟩
    | agg _ _ _ _ f | top _ _ _ _ f =>
      obtain ⟨_, -, e⟩ := except_bind_ok e; obtain ⟨_, -, e⟩ := except_bind_ok e
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mkA (sbA _ f h _ e1)
theorem sbLA (v : VMap ν (Term ν)) : ∀ (fs : List (G ν)), AllA E A fs → ∀ gs, substList v fs = .ok gs → AllA E A gs
  | [], _, gs, e => by simp only [substList] at e; cases e; exact la_nil
  | f :: fs, h, gs, e => by
    simp only [substList] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [la_cons] at h ⊢; exact ⟨sbA v f h.1 _ e1, sbLA v fs h.2 _ e2⟩
end
end

/-! ### The passes, for the names alone -/

section
variable {E L : String → Prop}
/-- **`acSimplify` adds no names.** -/
theorem gac {ν ι : Type} [VarLike ν] [BEq ι] (f : F ν ι) (h : HasN E L f) : HasN E L (acSimplify f) := hasN_iff.2 (gacA f (hasN_iff.1 h))
/-- `pushNegs` adds no names. -/
theorem gpn {ν : Type} [VarLike ν] (p : Bool) (f : G ν) (h : HasN E L f) : HasN E L (pushNegs p f) := hasN_iff.2 (gpnA p f (hasN_iff.1 h))
/-- `subst` adds no names. -/
theorem sb {ν : Type} [VarLike ν] (v : VMap ν (Term ν)) (f : G ν) (h : HasN E L f) (g : G ν) (e : subst v f = .ok g) : HasN E L g :=
  hasN_iff.2 (sbA v f (hasN_iff.1 h) g e)
end

/-! ### All names -/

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

theorem nf_iff {f : F ν ι} : NF P f ↔ HasN P (fun _ => True) f := by simp [NF, HasN]

/-- **`acSimplify` adds no names.** -/
theorem ac [VarLike ν] [BEq ι] (f : F ν ι) (h : NF P f) : NF P (acSimplify f) := nf_iff.2 (gac f (nf_iff.1 h))
end

section
variable {ν : Type} [VarLike ν] {P : String → Prop}
/-- `pushNegs` adds no names. -/
theorem pn (p : Bool) (f : G ν) (h : NF P f) : NF P (pushNegs p f) := nf_iff.2 (gpn p f (nf_iff.1 h))

/-- `subst` adds no names. -/
theorem subst_names (v : VMap ν (Term ν)) (f : G ν) (h : NF P f) (g : G ν) (e : subst v f = .ok g) : NF P g :=
  nf_iff.2 (sb v f (nf_iff.1 h) g e)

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
  all_goals first | exact one e | (cases e; exact h) | cases e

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
