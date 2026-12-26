/-
  **The compiler and the engine enforce the policy** (`OnLoaded.enforces`, stated in
  `Spec/OnLoaded.lean`: the engine starts from the program itself; from its bytes: `Bytes/Final.lean`), without hypotheses: the assembly `enforces_of` with lemma 4
  (`engine_ideal`), and the step from ideal hosts to real ones (`enforces_of_ideal`).
-/
import Proof.Named.Enforces
import Proof.Named.Engine
import Proof.Named.RealHost

namespace EnfflashVerified.Gen.OnLoaded

open Named

variable {V : Type} [Vals V]

theorem engineIdeal : EngineIdeal V := by
  intro M E H sg l ord G hc hf hG X hX hnew Cau Sup hCau hSup hin hnd hlen hord ρ hρ hsig hrun k
  apply engine_ideal <;> assumption

theorem enforces : Enforces V := enforces_of_ideal (enforces_of engineIdeal)

end EnfflashVerified.Gen.OnLoaded
