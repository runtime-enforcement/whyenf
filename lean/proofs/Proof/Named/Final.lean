/-
  **The compiler and the engine enforce the policy** (`enforces : Enforces`, stated in
  `trusted/Enforces.lean`), without hypotheses: the assembly `enforces_of` with lemma 4
  (`engine_ideal`), and the step from ideal hosts to real ones (`enforces_of_ideal`).
-/
import Proof.Named.Enforces
import Proof.Named.Engine
import Proof.Named.RealHost

namespace EnfflashVerified.Named

theorem engineIdeal : EngineIdeal := by
  intro M E H sg l ord G hc hf hG X hX hnew Cau Sup hCau hSup hin hnd hlen hord ρ hρ hsig hrun k
  apply engine_ideal <;> assumption

theorem enforces : Enforces := enforces_of_ideal (enforces_of engineIdeal)

end EnfflashVerified.Named
