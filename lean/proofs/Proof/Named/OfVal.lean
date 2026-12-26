/-
  For the values of the compiler, `Vals.of` changes nothing.
-/
import Spec.Vals

namespace EnfflashVerified

@[simp] theorem of_val (c : Efc.EF.Val) : (Vals.of c : Efc.EF.Val) = c := rfl

end EnfflashVerified
