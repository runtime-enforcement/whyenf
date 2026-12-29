/-
  **From the spec's type to the compiler's** (`tyD_of`): a formula of a normal form (`Ok`) with a type by the spec's rules (`Typ`) has a type `TyD`.
  `Ok` is what is still to be shown of the front end's result. What it leaves out for now: `UNTIL`; `NEXT` under `NEXT` or a label; `NEXT` that suppresses;
  `EVENTUALLY` of a formula that needs no action.
-/
import Proof.New.Typing.PutValue
import Proof.New.Typing.TyD
import Proof.Compiler.Next
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
open EnfflashVerified (MFOTL)
open EnfflashVerified.Accept
namespace GuardKeep
abbrev SC := EnfflashVerified.Accept.Clause

/-! ## Guards of a clause -/

/-- `c` has a guard for `y`, or its condition gives one. -/
def GC (m : Set String) (c : SC) (y : String) : Prop := (∀ κ ∈ c.π, Binds κ y) ∨ Grd m y .pos c.ψ

theorem binds_app {κ κ' : Guard} {y} : Binds (κ ++ κ') y ↔ Binds κ y ∨ Binds κ' y := by
  unfold Binds
  constructor
  · rintro ⟨γ, h, h'⟩
    exact (List.mem_append.1 h).imp (fun h => ⟨γ, h, h'⟩) fun h => ⟨γ, h, h'⟩
  · rintro (⟨γ, h, h'⟩ | ⟨γ, h, h'⟩)
    · exact ⟨γ, List.mem_append_left _ h, h'⟩
    · exact ⟨γ, List.mem_append_right _ h, h'⟩
theorem binds_nil {y} : ¬ Binds [] y := by rintro ⟨_, h, -⟩; cases h

theorem binds_prod {π π' : List Guard} {y} (h : ∀ κ ∈ π.flatMap fun κ => π'.map (κ ++ ·), Binds κ y) : (∀ κ ∈ π, Binds κ y) ∨ ∀ κ ∈ π', Binds κ y := by
  by_contra hn
  push_neg at hn
  obtain ⟨⟨a, ha, na⟩, b, hb, nb⟩ := hn
  exact (binds_app.1 (h _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩))).elim na nb

/-- Guards that all bind `y` were taken from a formula that gives a value to `y`. -/
theorem ext_binds {m p X φ π ψ y} (h : Extract m p X φ π ψ) (hb : ∀ κ ∈ π, Binds κ y) : Grd m y p φ := by
  induction h with
  | None => exact (binds_nil (hb [] (by simp))).elim
  | Vac => exact .Vac
  | Pred X e ts he _ =>
    obtain ⟨γ, h1, h2⟩ := hb _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at h1; subst h1
    rcases h2 with ⟨e', ts', h, h3⟩ | ⟨c, h⟩
    · cases h; exact .Pred he h3
    · cases h
  | Eq X x c _ =>
    obtain ⟨γ, h1, h2⟩ := hb _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at h1; subst h1
    rcases h2 with ⟨e', ts', h, h3⟩ | ⟨c, h⟩
    · cases h
    · cases h; exact .Eq
  | And_pos _ _ _ ih ih' => exact (binds_prod hb).elim (fun h => .And_pos_L (ih h)) fun h => .And_pos_R (ih' h)
  | And_neg _ _ ih ih' => exact .And_neg (ih fun κ h => hb κ (List.mem_append_left _ h)) (ih' fun κ h => hb κ (List.mem_append_right _ h))
  | Neg _ ih => exact .Neg (ih hb)

theorem grd_guard {m y} {κ : Guard} (h : Grd m y .pos (bigAnd (κ.map GAtom.toFormula))) : Binds κ y := by
  obtain ⟨φ, hm, h⟩ := grd_bigAnd h
  obtain ⟨γ, hg, rfl⟩ := List.mem_map.1 hm
  refine ⟨γ, hg, ?_⟩
  cases γ with
  | pred e ts => cases h with | Pred _ h => exact .inl ⟨_, _, rfl, h⟩
  | eq x c =>
    have : (.eq (.var x) c : MFOTL) = GAtom.toFormula (.eq x c) := rfl
    cases h; exact .inr ⟨_, rfl⟩
theorem grd_guards {m y} {π : List Guard} (h : Grd m y .pos (guardFormula π)) : ∀ κ ∈ π, Binds κ y := by
  intro κ hκ
  unfold guardFormula at h
  cases h with
  | Neg h =>
    have := grd_bigAnd_neg h _ (List.mem_map.2 ⟨κ, hκ, rfl⟩)
    cases this with | Neg h => exact grd_guard h

/-- What is left of the formula gives no more variables than the formula. -/
theorem ext_grd {m p X φ π ψ y} (h : Extract m p X φ π ψ) (hg : Grd m y p ψ) : Grd m y p φ := by
  induction h with
  | None => exact hg
  | Vac => exact hg
  | Pred => cases hg
  | Eq => cases hg
  | And_pos _ _ _ ih ih' =>
    cases hg with
    | And_pos_L h => exact .And_pos_L (ih h)
    | And_pos_R h => exact .And_pos_R (ih' h)
  | And_neg h1 h2 ih ih' =>
    cases hg with
    | And_neg a b =>
      constructor
      · cases a with
        | Neg a => cases a with
          | And_pos_L a => exact ext_binds h1 (grd_guards a)
          | And_pos_R a => cases a with | Neg a => exact ih a
      · cases b with
        | Neg a => cases a with
          | And_pos_L a => exact ext_binds h2 (grd_guards a)
          | And_pos_R a => cases a with | Neg a => exact ih' a
  | Neg _ ih => cases hg with | Neg hg => exact .Neg (ih hg)

theorem pull_back {m z y} {a b : SC} (h : Pull m z a b) (hg : GC m b y) : GC m a y := by
  obtain ⟨π, ψ, he, rfl⟩ := h
  rcases hg with hg | hg
  · exact (binds_prod hg).imp id fun h => ext_binds he h
  · exact .inr (ext_grd he hg)

/-- The same effect. -/
def SameE (c c' : SC) : Prop := c'.sup = c.sup ∧ c'.time = c.time ∧ c'.e = c.e ∧ c'.ts = c.ts
theorem SameE.symm {c c' : SC} (h : SameE c c') : SameE c' c := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
theorem SameE.trans {a b c : SC} (h : SameE a b) (h' : SameE b c) : SameE a c := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem pulled_back {m x} {a b : SC} (h : Pulled m x a b) : SameE a b ∧ ∀ y, GC m b y → GC m a y := by
  obtain ⟨h, -⟩ := h
  induction h with
  | refl => exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h⟩
  | tail _ h ih =>
    obtain ⟨z, h⟩ := h
    refine ⟨?_, fun y hy => ih.2 y (pull_back h hy)⟩
    obtain ⟨π, ψ, -, rfl⟩ := h
    exact ih.1

/-! ## One part of a conjunction made false -/

/-- `Δ` is `Δ₀`, clause by clause, with more guards only for the variables of `E`. -/
def Under (m : Set String) (E : String → Prop) (Δ Δ₀ : List SC) : Prop :=
  (∀ c ∈ Δ, ∃ c₀ ∈ Δ₀, SameE c₀ c ∧ ∀ y, GC m c y → GC m c₀ y ∨ E y) ∧ ∀ c₀ ∈ Δ₀, ∃ c ∈ Δ, SameE c₀ c ∧ ∀ y, GC m c y → GC m c₀ y ∨ E y

theorem under_also {m Δ χ} : Under m (fun y => Grd m y .pos χ) (also Δ χ) Δ := by
  have one : ∀ c : SC, SameE c { c with ψ := .and c.ψ χ } ∧ ∀ y, GC m { c with ψ := .and c.ψ χ } y → GC m c y ∨ Grd m y .pos χ := fun c =>
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun y h => by
      rcases h with h | h
      · exact .inl (.inl h)
      · cases h with
        | And_pos_L h => exact .inl (.inr h)
        | And_pos_R h => exact .inr h⟩
  refine ⟨fun c hc => ?_, fun c hc => ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, one c⟩⟩
  obtain ⟨c₀, h, rfl⟩ := List.mem_map.1 hc
  exact ⟨c₀, h, one c₀⟩
theorem Under.mono {m E E' Δ Δ₀} (h : Under m E Δ Δ₀) (hE : ∀ y, E y → E' y) : Under m E' Δ Δ₀ :=
  ⟨fun c hc => let ⟨c₀, a, b, d⟩ := h.1 c hc; ⟨c₀, a, b, fun y hy => (d y hy).imp id (hE y)⟩,
    fun c hc => let ⟨c₀, a, b, d⟩ := h.2 c hc; ⟨c₀, a, b, fun y hy => (d y hy).imp id (hE y)⟩⟩
theorem Under.trans {m E E' Δ Δ₁ Δ₀} (h : Under m E Δ Δ₁) (h' : Under m E' Δ₁ Δ₀) : Under m (fun y => E y ∨ E' y) Δ Δ₀ := by
  constructor
  · intro c hc
    obtain ⟨c₁, a, b, d⟩ := h.1 c hc
    obtain ⟨c₀, a', b', d'⟩ := h'.1 c₁ a
    exact ⟨c₀, a', b'.trans b, fun y hy => (d y hy).elim (fun h => (d' y h).imp id .inr) fun h => .inr (.inl h)⟩
  · intro c₀ hc
    obtain ⟨c₁, a, b, d⟩ := h'.2 c₀ hc
    obtain ⟨c, a', b', d'⟩ := h.2 c₁ a
    exact ⟨c, a', b.trans b', fun y hy => (d' y hy).elim (fun h => (d y h).imp id .inr) fun h => .inr (.inl h)⟩
theorem Under.refl {m Δ} : Under m (fun _ => False) Δ Δ :=
  ⟨fun c hc => ⟨c, hc, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => .inl h⟩, fun c hc => ⟨c, hc, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => .inl h⟩⟩

variable {sg : EnfflashVerified.Sig} {val : String → EnfflashVerified.Const} {Γ : EnfflashVerified.Accept.Ctx}

theorem testable_bigAnd : ∀ {φs : List MFOTL}, (∀ φ ∈ φs, Testable φ) → Testable (bigAnd φs)
  | [], _ => trivial
  | [φ], h => h φ (by simp)
  | φ :: ψ :: φs, h => ⟨h φ (by simp), testable_bigAnd fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)⟩
theorem of_testable_bigAnd : ∀ {φs : List MFOTL}, Testable (bigAnd φs) → ∀ φ ∈ φs, Testable φ
  | [], _ => by simp
  | [φ], h => fun χ hm => by rw [List.mem_singleton.1 hm]; exact h
  | φ :: ψ :: φs, h => fun χ hm => (List.mem_cons.1 hm).elim (fun e => e ▸ h.1) (of_testable_bigAnd h.2 χ)

theorem bigAnd_two {l r : List MFOTL} {φ} (h : l ++ r ≠ []) : ∃ a b, bigAnd (l ++ φ :: r) = Lang.Formula.and a b := by
  match l, r with
  | [], [] => exact absurd rfl h
  | [], ψ :: r => exact ⟨_, _, rfl⟩
  | [χ], r => exact ⟨_, _, rfl⟩
  | χ :: χ' :: l, r => exact ⟨_, _, rfl⟩
theorem nextN_next {n : ℕ} {φ : MFOTL} (h : 1 ≤ n) : ∃ I ψ, nextN n φ = Lang.Formula.next I ψ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨_, _, by unfold nextN; rw [Function.iterate_succ_apply']⟩

/-- `¬ a` made true or false. -/
theorem neg_inv {α a Δ} (h : Typ sg val Γ α (Lang.Formula.neg a) Δ) : (α = .C ∧ Typ sg val Γ .S a Δ) ∨ α = .S ∧ Typ sg val Γ .C a Δ := by
  generalize e : Lang.Formula.neg a = φ at h
  cases h with
  | Neg_C h => cases e; exact .inl ⟨rfl, h⟩
  | Neg_S h => cases e; exact .inr ⟨rfl, h⟩
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
  | _ => cases e
theorem neg_C {a Δ} (h : Typ sg val Γ .C (Lang.Formula.neg a) Δ) : Typ sg val Γ .S a Δ := (neg_inv h).elim (·.2) fun h => nomatch h.1
theorem neg_S {a Δ} (h : Typ sg val Γ .S (Lang.Formula.neg a) Δ) : Typ sg val Γ .C a Δ := (neg_inv h).elim (fun h => nomatch h.1) (·.2)
theorem grd_neg_pos {m y} {a : MFOTL} (h : Grd m y .pos (Lang.Formula.neg a)) : Grd m y .neg a := grd_neg h

/-- `a ∧ b` made false: one of the two is, under the other. -/
theorem and_S {m a b Δ} (h : Typ sg val Γ .S (.and a b) Δ) :
    (∃ Δ₀, Typ sg val Γ .S a Δ₀ ∧ Testable b ∧ Under m (fun y => Grd m y .pos b) Δ Δ₀) ∨
      ∃ Δ₀, Typ sg val Γ .S b Δ₀ ∧ Testable a ∧ Under m (fun y => Grd m y .pos a) Δ Δ₀ := by
  generalize e : Lang.Formula.and a b = φ at h
  cases h with
  | @And_S l r φ Δ₀ hne h hp =>
    cases l with
    | nil =>
      cases r with
      | nil => exact absurd rfl hne
      | cons ψ r =>
        simp only [List.nil_append, bigAnd] at e
        injection e with e1 e2
        subst e1 e2
        exact .inl ⟨Δ₀, h, testable_bigAnd hp, under_also⟩
    | cons χ l =>
      have e' : bigAnd (χ :: l ++ φ :: r) = Lang.Formula.and χ (bigAnd (l ++ φ :: r)) := by cases l <;> rfl
      rw [e'] at e
      injection e with e1 e2
      subst e1 e2
      refine .inr ?_
      by_cases hlr : l ++ r = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hlr
        exact ⟨Δ₀, h, hp a (by simp), under_also⟩
      · refine ⟨_, .And_S hlr h fun ψ hψ => hp ψ (List.mem_cons_of_mem _ hψ), hp a (by simp), ?_⟩
        have e3 : bigAnd (a :: l ++ r) = Lang.Formula.and a (bigAnd (l ++ r)) := by
          cases l with
          | nil => cases r with
            | nil => exact absurd rfl hlr
            | cons => rfl
          | cons => rfl
        rw [e3]
        have one : ∀ c : SC, SameE { c with ψ := .and c.ψ (bigAnd (l ++ r)) } { c with ψ := .and c.ψ (.and a (bigAnd (l ++ r))) } ∧
            ∀ y, GC m { c with ψ := .and c.ψ (.and a (bigAnd (l ++ r))) } y → GC m { c with ψ := .and c.ψ (bigAnd (l ++ r)) } y ∨ Grd m y .pos a := fun c =>
          ⟨⟨rfl, rfl, rfl, rfl⟩, fun y h => by
            rcases h with h | h
            · exact .inl (.inl h)
            · cases h with
              | And_pos_L h => exact .inl (.inr (.And_pos_L h))
              | And_pos_R h => cases h with
                | And_pos_L h => exact .inr h
                | And_pos_R h => exact .inl (.inr (.And_pos_R h))⟩
        constructor
        · intro c hc
          obtain ⟨c₀, h, rfl⟩ := List.mem_map.1 hc
          exact ⟨_, List.mem_map.2 ⟨c₀, h, rfl⟩, one c₀⟩
        · intro c hc
          obtain ⟨c₀, h, rfl⟩ := List.mem_map.1 hc
          exact ⟨_, List.mem_map.2 ⟨c₀, h, rfl⟩, one c₀⟩
  | _ => cases e

/-- The others. -/
def Others (φs : List MFOTL) (k : ℕ) (ψ : MFOTL) : Prop := ∃ j, j ≠ k ∧ φs[j]? = some ψ
theorem others_zero {φ φs ψ} (h : ψ ∈ φs) : Others (φ :: φs) 0 ψ := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h; exact ⟨j + 1, by omega, by simpa using hj⟩
theorem others_succ {φ φs k ψ} (h : Others φs k ψ) : Others (φ :: φs) (k + 1) ψ := by
  obtain ⟨j, h1, h2⟩ := h; exact ⟨j + 1, by omega, by simpa using h2⟩
theorem others_inv_zero {φ φs ψ} (h : Others (φ :: φs) 0 ψ) : ψ ∈ φs := by
  obtain ⟨j, h1, h2⟩ := h
  cases j with
  | zero => exact absurd rfl h1
  | succ j => exact List.mem_of_getElem? (by simpa using h2)
theorem others_inv_succ {φ φs k ψ} (h : Others (φ :: φs) (k + 1) ψ) : ψ = φ ∨ Others φs k ψ := by
  obtain ⟨j, h1, h2⟩ := h
  cases j with
  | zero => exact .inl (by simpa using h2.symm)
  | succ j => exact .inr ⟨j, by omega, by simpa using h2⟩

/-- `⋀ φs` made false: one is, under the others. -/
theorem bigAnd_S {m} : ∀ {φs : List MFOTL} {Δ}, φs ≠ [] → Typ sg val Γ .S (bigAnd φs) Δ →
    ∃ k φ Δ₀, φs[k]? = some φ ∧ Typ sg val Γ .S φ Δ₀ ∧ (∀ ψ, Others φs k ψ → Testable ψ) ∧ Under m (fun y => ∃ ψ, Others φs k ψ ∧ Grd m y .pos ψ) Δ Δ₀
  | [], _, h, _ => absurd rfl h
  | [φ], Δ, _, h => ⟨0, φ, Δ, rfl, h, fun ψ h => (by have := others_inv_zero h; cases this), Under.refl.mono fun _ h => h.elim⟩
  | φ :: φ' :: φs, Δ, _, h => by
    rcases and_S (m := m) h with ⟨Δ₀, h1, h2, h3⟩ | ⟨Δ₀, h1, h2, h3⟩
    · refine ⟨0, φ, Δ₀, rfl, h1, fun ψ hψ => of_testable_bigAnd h2 ψ (others_inv_zero hψ), h3.mono fun y hy => ?_⟩
      obtain ⟨ψ, hm, h⟩ := grd_bigAnd hy
      exact ⟨ψ, others_zero hm, h⟩
    · obtain ⟨k, ψ, Δ₁, a, b, d, e⟩ := bigAnd_S (φs := φ' :: φs) (by simp) h1
      refine ⟨k + 1, ψ, Δ₁, by simpa using a, b, fun χ hχ => (others_inv_succ hχ).elim (fun e => e ▸ h2) (d χ), (h3.trans e).mono fun y hy => ?_⟩
      rcases hy with hy | ⟨χ, h, h'⟩
      · exact ⟨φ, ⟨0, by omega, rfl⟩, hy⟩
      · exact ⟨χ, others_succ h, h'⟩

theorem or_C {m a b Δ} (h : Typ sg val Γ .C (.neg (.and (.neg a) (.neg b))) Δ) :
    (∃ Δ₀, Typ sg val Γ .C a Δ₀ ∧ TestableNot b ∧ Under m (fun y => Grd m y .neg b) Δ Δ₀) ∨
      ∃ Δ₀, Typ sg val Γ .C b Δ₀ ∧ TestableNot a ∧ Under m (fun y => Grd m y .neg a) Δ Δ₀ := by
  rcases and_S (m := m) (neg_C h) with ⟨Δ₀, h1, h2, h3⟩ | ⟨Δ₀, h1, h2, h3⟩
  · exact .inl ⟨Δ₀, neg_S h1, h2, h3.mono fun y hy => grd_neg_pos hy⟩
  · exact .inr ⟨Δ₀, neg_S h1, h2, h3.mono fun y hy => grd_neg_pos hy⟩

theorem of_testable_disj : ∀ {φs : List MFOTL}, TestableNot (Pol.disj φs) → ∀ φ ∈ φs, TestableNot φ
  | [], _ => by simp
  | [φ], h => fun χ hm => by rw [List.mem_singleton.1 hm]; exact h
  | φ :: ψ :: φs, h => fun χ hm => (List.mem_cons.1 hm).elim (fun e => e ▸ h.1) (of_testable_disj h.2 χ)

/-- `⋁ φs` made true: one is, if the others are false. -/
theorem disj_C {m} : ∀ {φs : List MFOTL} {Δ}, φs ≠ [] → Typ sg val Γ .C (Pol.disj φs) Δ →
    ∃ k φ Δ₀, φs[k]? = some φ ∧ Typ sg val Γ .C φ Δ₀ ∧ (∀ ψ, Others φs k ψ → TestableNot ψ) ∧ Under m (fun y => ∃ ψ, Others φs k ψ ∧ Grd m y .neg ψ) Δ Δ₀
  | [], _, h, _ => absurd rfl h
  | [φ], Δ, _, h => ⟨0, φ, Δ, rfl, h, fun ψ h => (by have := others_inv_zero h; cases this), Under.refl.mono fun _ h => h.elim⟩
  | φ :: φ' :: φs, Δ, _, h => by
    rcases or_C (m := m) h with ⟨Δ₀, h1, h2, h3⟩ | ⟨Δ₀, h1, h2, h3⟩
    · refine ⟨0, φ, Δ₀, rfl, h1, fun ψ hψ => of_testable_disj h2 ψ (others_inv_zero hψ), h3.mono fun y hy => ?_⟩
      obtain ⟨ψ, hm, h⟩ := grd_disj_neg hy
      exact ⟨ψ, others_zero hm, h⟩
    · obtain ⟨k, ψ, Δ₁, a, b, d, e⟩ := disj_C (φs := φ' :: φs) (by simp) h1
      refine ⟨k + 1, ψ, Δ₁, by simpa using a, b, fun χ hχ => (others_inv_succ hχ).elim (fun e => e ▸ h2) (d χ), (h3.trans e).mono fun y hy => ?_⟩
      rcases hy with hy | ⟨χ, h, h'⟩
      · exact ⟨φ, ⟨0, by omega, rfl⟩, hy⟩
      · exact ⟨χ, others_succ h, h'⟩
end GuardKeep
