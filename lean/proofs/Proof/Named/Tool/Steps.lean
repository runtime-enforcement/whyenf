/-
  **One step of the ideal enforcer** for a log (`Loop.ideal`), when Algorithm 1 does not fail afterwards.
-/
import Proof.Named.Tool.Ideal

namespace EnfflashVerified.Gen.OnLoaded.Loop
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {sg : Efc.Sig} {l : Efc.Core.Loaded} {S : Sem V}
  {inN : ℕ → Set (U32 × List V)} {X : Ext.XProgram S.voc} {Cau Sup : Set U32}

theorem ideal_none : ∀ (ts : List ℕ) (σ : Trace (voc M E).toSignature),
    proLoop (ideal M E sg l inN X Cau Sup) ts (none, σ) = some (none, σ)
  | [], σ => rfl
  | t :: ts, σ => by
    have hν : (ideal M E sg l inN X Cau Sup).ν none σ.len t = (none, none) := rfl
    simp only [proLoop, hν]; exact ideal_none ts σ

theorem ideal_not_good (ts : List ℕ) (σ : Trace (voc M E).toSignature) :
    ¬ GoodS (proLoop (ideal M E sg l inN X Cau Sup) ts (none, σ)) := by
  rintro ⟨st, h, hs⟩
  rw [ideal_none] at h; cases h; cases hs

variable {xs s' : Ext.XState S.voc} {j t : ℕ} {σ : Trace (voc M E).toSignature} {C N : Set (U32 × List V)}

theorem pro_none (h : Ext.nu X xs σ.len t (fixedEvents X (true, σ.len, t)) = some (s', none)) :
    proLoop (ideal M E sg l inN X Cau Sup) [t] (some (xs, j), σ) = some (some (s', j), σ) := by
  simp only [proLoop, ideal, h]

theorem pro_some (h : Ext.nu X xs σ.len t (fixedEvents X (true, σ.len, t)) = some (s', some (C, N))) {ts : List ℕ}
    (hg : GoodS (proLoop (ideal M E sg l inN X Cau Sup) (t :: ts) (some (xs, j), σ))) :
    InDB (V := S.voc) ∅ Cau C ∧ ∃ σ', σ.snoc? t (visible M E l (Causable M E sg) C).1 = some σ' ∧
      proLoop (ideal M E sg l inN X Cau Sup) [t] (some (xs, j), σ) = some (some (s', j), σ') := by
  by_cases hin : InDB (V := S.voc) ∅ Cau C
  · refine ⟨hin, ?_⟩
    have hν : (ideal M E sg l inN X Cau Sup).ν (some (xs, j)) σ.len t = (some (s', j), some (visible M E l _ C)) := by
      simp only [ideal, h, if_pos hin]
    simp only [proLoop, hν] at hg ⊢
    cases hs : σ.snoc? t (visible M E l (Causable M E sg) C).1 with
    | none => rw [hs] at hg; obtain ⟨_, h, _⟩ := hg; cases h
    | some σ' => exact ⟨σ', rfl, rfl⟩
  · exfalso
    have hν : (ideal M E sg l inN X Cau Sup).ν (some (xs, j)) σ.len t = (none, none) := by
      simp only [ideal, h, if_neg hin]
    simp only [proLoop, hν] at hg
    exact ideal_not_good ts σ hg

theorem mu_some {D : DB (voc M E).toSignature} (h : Ext.mu X xs σ.len t (inN j ∪ fixedEvents X (false, σ.len, t)) = some (s', C, N)) {ts : List ℕ}
    (hg : GoodS ((mu1 (ideal M E sg l inN X Cau Sup) t D (some (xs, j), σ)).bind (proLoop (ideal M E sg l inN X Cau Sup) ts))) :
    InDB (V := S.voc) ∅ Cau C ∧ InDB (V := S.voc) ∅ Sup N ∧
      ∃ σ', σ.snoc? t ((D \ (visible M E l (Suppressable M E sg) N).1) ∪ (visible M E l (Causable M E sg) C).1) = some σ' ∧
        mu1 (ideal M E sg l inN X Cau Sup) t D (some (xs, j), σ) = some (some (s', j + 1), σ') := by
  by_cases hin : InDB (V := S.voc) ∅ Cau C ∧ InDB (V := S.voc) ∅ Sup N
  · refine ⟨hin.1, hin.2, ?_⟩
    have hμ : (ideal M E sg l inN X Cau Sup).μ (some (xs, j)) σ.len t D = (some (s', j + 1), visible M E l _ C, visible M E l _ N) := by
      simp only [ideal, h, if_pos hin]
    simp only [mu1, hμ] at hg ⊢
    cases hs : σ.snoc? t ((D \ (visible M E l (Suppressable M E sg) N).1) ∪ (visible M E l (Causable M E sg) C).1) with
    | none => rw [hs] at hg; obtain ⟨_, h, _⟩ := hg; cases h
    | some σ' => exact ⟨σ', rfl, rfl⟩
  · exfalso
    have hμ : (ideal M E sg l inN X Cau Sup).μ (some (xs, j)) σ.len t D = (none, visible M E l _ ∅, visible M E l _ ∅) := by
      simp only [ideal, h, if_neg hin]
    simp only [mu1, hμ] at hg
    obtain ⟨st, h, hs⟩ := hg
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨σ', -, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ideal_not_good ts σ' ⟨st, h2, hs⟩

/-- On the initial state `ν` inserts nothing. -/
theorem nu_init (len t : ℕ) (D : Set (U32 × List V)) :
    Ext.nu X ⟨fun _ => ∅, ∅⟩ len t D = some (⟨fun _ => ∅, ∅⟩, none) := by
  unfold Ext.nu Ext.required; simp

end

end EnfflashVerified.Gen.OnLoaded.Loop
