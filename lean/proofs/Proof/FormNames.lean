/-
  The events of the meaning of a formula are the numbers of the names of the formula.
  (`formula_names` of `Proof/Compiler/FormNames.lean`, with the numbering explicit.)
-/
import Proof.Compiler.FormNames

namespace EnfflashVerified

theorem formula_names' {ν V : Type} {S : EnfflashCore.Sem V} (N : Names ν V) (f : Efc.F ν Unit)
    {φ : UFormula S.voc} (h : formula N f = some φ) : ∀ e ∈ φ.names, ∃ n ∈ Efc.fNames f, N.ev n = e :=
  fun e he => let ⟨n, hn, hev⟩ := formula_names f h e he; ⟨n, hn, hev.symm⟩

end EnfflashVerified
