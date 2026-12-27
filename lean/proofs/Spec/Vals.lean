/-
  **The values of the engine, and those of the compiler's constants.** The proofs of the compiler and of the engine's
  semantics hold for every type `V` of values with a value for each constant of the compiler (`Vals.of`).
-/
import trusted.Ef.Meaning
import Spec.UFormula
import Efc.Formula

namespace EnfflashVerified

/-- A type of values, with the value of each constant of the compiler. -/
class Vals (V : Type) where
  of : Efc.EF.Val → V

/-- The values of the compiler themselves. -/
instance : Vals Efc.EF.Val := ⟨fun c => c⟩

/-- Constants equal for the compiler have one value. -/
def ConstsOk (V : Type) [Vals V] : Prop :=
  ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → (Vals.of (Efc.EF.domToEf a) : V) = Vals.of (Efc.EF.domToEf b)

end EnfflashVerified
