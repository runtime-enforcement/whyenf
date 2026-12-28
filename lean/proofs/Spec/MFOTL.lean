/-
  Abbreviations for the formulas of the proofs, which are OneEF's (`UFormula`, `UFormula.lean`): `⊥ = ¬⊤`,
  `φ ∨ ψ = ¬(¬φ ∧ ¬ψ)`, `φ → ψ = ¬(φ ∧ ¬ψ)`, `∀x. φ = ¬∃x. ¬φ`, `◆_I φ = ⊤ S_I φ`, `■_I φ = ¬◆_I ¬φ`,
  `◇_I φ = ⊤ U_I φ`, `□_I φ = ¬◇_I ¬φ`.
-/
import Spec.Engine
import Spec.UFormula

namespace EnfflashVerified

variable {Voc : Draft.Vocabulary}

namespace UFormula
def bot : UFormula Voc := .neg .top
def or (φ ψ : UFormula Voc) : UFormula Voc := .neg (.and (.neg φ) (.neg ψ))
def imp (φ ψ : UFormula Voc) : UFormula Voc := .neg (.and φ (.neg ψ))
def all (x : Voc.𝕍) (φ : UFormula Voc) : UFormula Voc := .neg (.ex x (.neg φ))
def once (I : Draft.Interval) (φ : UFormula Voc) : UFormula Voc := .since I .top φ
def historically (I : Draft.Interval) (φ : UFormula Voc) : UFormula Voc := .neg (once I (.neg φ))
def eventually (I : Draft.Interval) (φ : UFormula Voc) : UFormula Voc := .«until» I .top φ
def alwaysI (I : Draft.Interval) (φ : UFormula Voc) : UFormula Voc := .neg (eventually I (.neg φ))
def always (φ : UFormula Voc) : UFormula Voc := alwaysI ⟨0, none⟩ φ
end UFormula

end EnfflashVerified
