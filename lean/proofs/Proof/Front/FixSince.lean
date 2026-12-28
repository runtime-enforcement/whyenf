/-
  **`fixS` keeps the meaning** (`formula_fixS`): the rewriting of `S` that `-fix-since` asks for,
  `f S g` to `◆g ∧ ¬((¬g ∨ ¬◆x) S x)` with `x = ¬f ∧ ¬g ∧ ●◆g` (full interval, `fv f ⊄ fv g`), and
  `f S_I g` to `(f ∨ ¬◆g) S_I g` (`fv g ⊄ fv f`), gives an equivalent formula.
-/
import Proof.Front.Equiv
import Proof.Compiler.FormVars
import Proof.Compiler.PastUnder
import Efc.Normalize

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)

variable {V : Type} {S : EnfflashCore.Sem V}

section Sem

/-- `x = ¬f ∧ ¬g ∧ ●◆g`. -/
def fixX (U : Interval) (a b : UFormula S.voc) : UFormula S.voc :=
  .and (.neg a) (.and (.neg b) (.prev U (UFormula.once U b)))

/-- `◆g ∧ ¬((¬g ∨ ¬◆x) S x)`. -/
def fixAU (U : Interval) (a b : UFormula S.voc) : UFormula S.voc :=
  .and (UFormula.once U b)
    (.neg (.since U (UFormula.or (.neg b) (.neg (UFormula.once U (fixX U a b)))) (fixX U a b)))

/-- `(f ∨ ¬◆g) S_I g`. -/
def fixBU (I U : Interval) (a b : UFormula S.voc) : UFormula S.voc :=
  .since I (UFormula.or a (.neg (UFormula.once U b))) b

theorem fixA_equiv {I U : Interval} (hI : ∀ n, n ∈ I) (hU : ∀ n, n ∈ U) (a b : UFormula S.voc) :
    Equiv (.since I a b) (fixAU U a b) := by
  refine ⟨?_, fun σ v i => ?_⟩
  · ext y; simp only [fixAU, fixX, UFormula.once, UFormula.or, Formula.fv, Set.mem_union, Set.mem_sdiff]
    simp only [Set.empty_union, Set.mem_empty_iff_false]
    tauto
  simp only [fixAU, fixX, Formula.sat, UFormula.once, UFormula.or, hI, hU, true_and, and_true, not_not]
  constructor
  · rintro ⟨j, hj, hb, ha⟩
    refine ⟨⟨j, hj, hb, fun _ _ _ => trivial⟩, ?_⟩
    rintro ⟨m, hm, hx, hk⟩
    have ⟨hna, hnb, _⟩ := hx
    rcases Nat.lt_trichotomy m j with h | h | h
    · exact hk j h hj ⟨hb, m, h.le, hx, fun _ _ _ => trivial⟩
    · subst h; exact hnb hb
    · exact hna (ha m h hm)
  · rintro ⟨⟨j0, hj0, hb0, -⟩, hn⟩
    classical
    let P := fun j => b.sat σ v j
    let J := Nat.findGreatest P i
    have hJ : P J := Nat.findGreatest_spec (P := P) hj0 hb0
    have hJi : J ≤ i := Nat.findGreatest_le i
    have hmax : ∀ k, k ≤ i → P k → k ≤ J := fun k hk hp => Nat.le_findGreatest hk hp
    refine ⟨J, hJi, hJ, ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨m, hJm, hmi, hna⟩ := hc
    have hnb : ¬ b.sat σ v m := fun h => by have := hmax m hmi h; omega
    apply hn
    refine ⟨m, hmi, ⟨hna, hnb, by omega, ⟨J, by omega, hJ, fun _ _ _ => trivial⟩⟩, fun k hmk hki h => ?_⟩
    have := hmax k hki h.1; omega

theorem fixB_equiv (I : Interval) {U : Interval} (hU : ∀ n, n ∈ U) (a b : UFormula S.voc) :
    Equiv (.since I a b) (fixBU I U a b) := by
  refine ⟨?_, fun σ v i => ?_⟩
  · ext y; simp only [fixBU, UFormula.once, UFormula.or, Formula.fv, Set.mem_union]
    tauto
  simp only [fixBU, Formula.sat, UFormula.once, UFormula.or, hU, true_and, not_not]
  constructor
  · rintro ⟨j, hj, hI, hb, ha⟩
    exact ⟨j, hj, hI, hb, fun k h1 h2 h => h.1 (ha k h1 h2)⟩
  · rintro ⟨j, hj, hI, hb, ha⟩
    refine ⟨j, hj, hI, hb, fun k h1 h2 => ?_⟩
    by_contra hn
    exact ha k h1 h2 ⟨hn, j, by omega, hb, fun _ _ _ => trivial⟩

end Sem

variable {ν : Type} [Efc.VarLike ν] {N : Names ν V}

/-- `[0, ∞)`. -/
def univI : Interval := ⟨0, none⟩

theorem interval_full : interval Efc.Interval.full = some univI := by
  simp [interval, Efc.Interval.full, Efc.Span.zero, seconds, univI]

theorem univI_mem (n : ℕ) : n ∈ univI := ⟨Nat.zero_le n, by simp [univI]⟩

theorem isFull_all {i : Efc.Interval} {I : Interval} (hf : i.isFull = true) (h : interval i = some I) :
    ∀ n, n ∈ I := by
  cases i with
  | B a b => simp [Efc.Interval.isFull] at hf
  | U a =>
    have h0 := interval_zero (by simpa [Efc.Interval.hasZero, Efc.Interval.isFull] using hf) h
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h
    cases h
    intro n
    have h0' : x ≤ 0 := h0.1
    exact ⟨h0'.trans (Nat.zero_le n), by simp⟩

theorem formula_fixSA {f g : Efc.G ν} {a b : UFormula S.voc} (hf : formula N f = some a)
    (hg : formula N g = some b) : formula N (Efc.fixSA f g) = some (fixAU univI a b) := by
  simp [Efc.fixSA, Efc.dummy, formula, form, conj, disj, hf, hg, interval_full, fixAU, fixX]

theorem formula_fixSB {s : Efc.Side} {itv : Efc.Interval} {I : Interval} (hI : interval itv = some I)
    {f g : Efc.G ν} {a b : UFormula S.voc} (hf : formula N f = some a)
    (hg : formula N g = some b) :
    formula N (Efc.dummy (.since s itv (Efc.dummy (.or .N [f, Efc.dummy (.neg (Efc.dummy (.once Efc.Interval.full g)))])) g)) =
      some (fixBU I univI a b) := by
  simp [Efc.dummy, formula, form, disj, hf, hg, hI, interval_full, fixBU]

mutual
theorem form_fixS : ∀ (f : Efc.Form ν Unit) {φ : UFormula S.voc}, form N f = some φ →
    ∃ ψ, formula N (Efc.fixS (.mk f ())) = some ψ ∧ Equiv φ ψ
  | .TT, φ, h | .FF, φ, h | .eqConst _ _, φ, h | .pred _ _, φ, h => by
    simp only [Efc.fixS]; exact ⟨φ, h, Equiv.refl _⟩
  | .pred' _ _ _, φ, h => by
    simp only [Efc.fixS]; exact ⟨φ, h, Equiv.refl _⟩
  | .flet r e vs a b, φ, h | .flet' r e vs a b, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    obtain ⟨z', hz', ez⟩ := formula_fixS b hz
    exact ⟨_, by simp only [Efc.fixS, formula, form, hx', hz']; rfl, Equiv.letin _ _ ex ez⟩
  | .agg y op t gs a, φ, h | .top y op t gs a, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    exact ⟨_, by simp only [Efc.fixS, formula, form, hx']; rfl, Equiv.agg _ _ _ _ ex⟩
  | .neg a, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    exact ⟨_, by simp only [Efc.fixS, formula, form, hx']; rfl, ex.neg⟩
  | .and sd fs, φ, h => by
    simp only [form] at h
    obtain ⟨x', hx', ex⟩ := conj_fixS fs h
    exact ⟨x', by simp only [Efc.fixS, formula, form]; exact hx', ex⟩
  | .or sd fs, φ, h => by
    simp only [form] at h
    obtain ⟨x', hx', ex⟩ := disj_fixS fs h
    exact ⟨x', by simp only [Efc.fixS, formula, form]; exact hx', ex⟩
  | .imp sd a b, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    obtain ⟨z', hz', ez⟩ := formula_fixS b hz
    exact ⟨_, by simp only [Efc.fixS, formula, form, hx', hz']; rfl, (Equiv.and ex ez.neg).neg⟩
  | .exists y a, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    exact ⟨_, by simp only [Efc.fixS, formula, form, hx']; rfl, Equiv.ex _ ex⟩
  | .forall y a, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    exact ⟨_, by simp only [Efc.fixS, formula, form, hx']; rfl, (Equiv.ex _ ex.neg).neg⟩
  | .prev i a, φ, h | .next i a, φ, h | .once i a, φ, h | .eventually i a, φ, h
  | .historically i a, φ, h | .always i a, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    refine ⟨_, by simp only [Efc.fixS, formula, form, hx', hI]; rfl, ?_⟩
    first
      | exact Equiv.prev _ ex
      | exact Equiv.next _ ex
      | exact Equiv.since _ (Equiv.refl _) ex
      | exact Equiv.until _ (Equiv.refl _) ex
      | exact (Equiv.since _ (Equiv.refl _) ex.neg).neg
      | exact (Equiv.until _ (Equiv.refl _) ex.neg).neg
  | .until sd i a b, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    obtain ⟨z', hz', ez⟩ := formula_fixS b hz
    exact ⟨_, by simp only [Efc.fixS, formula, form, hx', hz', hI]; rfl, Equiv.until _ ex ez⟩
  | .since sd itv a b, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS a hx
    obtain ⟨z', hz', ez⟩ := formula_fixS b hz
    have e0 := Equiv.since I ex ez
    simp only [Efc.fixS]
    split
    · rename_i hc
      have hall := isFull_all (Bool.and_eq_true _ _ ▸ hc).1 hI
      exact ⟨_, formula_fixSA hx' hz', e0.trans (fixA_equiv hall univI_mem x' z')⟩
    · split
      · exact ⟨_, formula_fixSB hI hx' hz', e0.trans (fixB_equiv I univI_mem x' z')⟩
      · exact ⟨_, by simp only [formula, form, hx', hz', hI]; rfl, e0⟩
  | .type a ty, φ, h => by
    simp only [form] at h
    obtain ⟨x', hx', ex⟩ := formula_fixS a h
    exact ⟨x', by simp only [Efc.fixS, formula, form]; exact hx', ex⟩
  | .label sd a, φ, h => by
    simp only [form] at h
    obtain ⟨x', hx', ex⟩ := formula_fixS a h
    exact ⟨x', by simp only [Efc.fixS, formula, form]; exact hx', ex⟩

theorem formula_fixS : ∀ (f : Efc.G ν) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ ψ, formula N (Efc.fixS f) = some ψ ∧ Equiv φ ψ
  | .mk f (), φ, h => form_fixS f h

theorem conj_fixS : ∀ (fs : List (Efc.G ν)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∃ ψ, conj N (Efc.fixSL fs) = some ψ ∧ Equiv φ ψ
  | [], φ, h => by simp only [conj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, Equiv.refl _⟩
  | [f], φ, h => by
    obtain ⟨x', hx', ex⟩ := formula_fixS f h
    exact ⟨x', by simp only [Efc.fixSL, conj]; exact hx', ex⟩
  | f :: g :: fs, φ, h => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS f hx
    obtain ⟨z', hz', ez⟩ := conj_fixS (g :: fs) hz
    refine ⟨_, ?_, Equiv.and ex ez⟩
    simp only [Efc.fixSL] at hz' ⊢
    simp only [conj, hx', hz']; rfl

theorem disj_fixS : ∀ (fs : List (Efc.G ν)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∃ ψ, disj N (Efc.fixSL fs) = some ψ ∧ Equiv φ ψ
  | [], φ, h => by simp only [disj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, Equiv.refl _⟩
  | [f], φ, h => by
    obtain ⟨x', hx', ex⟩ := formula_fixS f h
    exact ⟨x', by simp only [Efc.fixSL, disj]; exact hx', ex⟩
  | f :: g :: fs, φ, h => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_fixS f hx
    obtain ⟨z', hz', ez⟩ := disj_fixS (g :: fs) hz
    refine ⟨_, ?_, (Equiv.and ex.neg ez.neg).neg⟩
    simp only [Efc.fixSL] at hz' ⊢
    simp only [disj, hx', hz']; rfl
end

/-- `fixIf` keeps the meaning. -/
theorem formula_fixIf (b : Bool) {f : Efc.G ν} {φ : UFormula S.voc} (h : formula N f = some φ) :
    ∃ ψ, formula N (Efc.fixIf b f) = some ψ ∧ Equiv φ ψ := by
  cases b
  · exact ⟨φ, h, Equiv.refl _⟩
  · exact formula_fixS f h

end EnfflashVerified.Front
