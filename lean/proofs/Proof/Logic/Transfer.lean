/-
  **The transfer** (C4, logic part): if the main formula `f` holds at every time-point of `S'`
  under the lets' conditions (`ChainOk`), then any formula `φ` that holds on every structure
  without let events where `let x₁(xs₁) = B₁ in … in f` holds at every time-point, and that does
  not name the lets, holds on `S'` (`transfer`). What remains is the normal forms: the user's
  formula is such a `φ` for the compiler's lets and main formula.
-/
import Proof.Logic.LetChain
import Proof.Logic.Agree

namespace EnfflashVerified.Logic
open Draft (Vocabulary Term Formula Str Interval)
open Classical

variable {Voc : Vocabulary}

theorem transfer (v : Voc.𝕍 → Voc.𝔻) (S' : Str Voc) (P : Voc.ℰ → Pol) (L : List (LetB Voc))
    (f φ : UFormula Voc) (hch : ChainOk S' P L) (hocc : OccP P true f)
    (hn : ∀ e ∈ φ.names, e ∉ L.map (·.1))
    (hnf : ∀ σ0 : Str Voc, (∀ j, ∀ ev ∈ σ0.D j, ev.1 ∉ L.map (·.1)) →
      (∀ i, (letins L f).sat σ0 v i) → φ.sat σ0 v 0)
    (hf : ∀ i, f.sat S' v i) : φ.sat S' v 0 := by
  obtain ⟨hrel, hfree⟩ := chain_start S' P L
  have h0 := hnf _ hfree fun i => chain_sat S' P L _ f v i hch hrel hfree hocc (hf i)
  refine (sat_agree φ (Str.strip S' {e | e ∈ L.map (·.1)}) S' {e | e ∉ L.map (·.1)} rfl
    (fun i ev he => ?_) (fun e h => by simpa using hn e h) v 0).1 h0
  show ev ∈ S'.D i ∧ ev.1 ∉ {e | e ∈ L.map (·.1)} ↔ ev ∈ S'.D i
  exact ⟨fun h => h.1, fun h => ⟨h, he⟩⟩

end EnfflashVerified.Logic
