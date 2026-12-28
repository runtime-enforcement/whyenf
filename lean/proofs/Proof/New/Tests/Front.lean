import trusted.Program.Compiler.Parser
import Efc.Pol

/-! `Pol.front` accepts these policies: the theorems whose premise is `front sg φ = .ok …` are about something. Lean stops with an
error if one is refused, or if one of the last two is accepted. -/
namespace EnfflashVerified.Tests
open Efc

def frontOf (sig policy : String) : Except String Unit := do
  let s ← parseSig sig
  discard <| Pol.front ⟨Pol.sigEvents s, sig⟩ (← Pol.desugar (← parseFormula policy >>= Formula.init))

def accepts (sig policy : String) : Bool := (frontOf sig policy).toOption.isSome

def sig1 : String := "h(x:int)\nb(x:int)+\nk(x:int)+-\nr(x:int, y:int)\n"

#guard accepts sig1 "ALWAYS (FORALL x. (h(x) IMPLIES b(x)))"
#guard accepts sig1 "ALWAYS (FORALL x. ((k(x) AND tp(x)) IMPLIES EVENTUALLY[0,5] b(x)))"
#guard accepts sig1 "LET e(x) = (ONCE h(x)) IN ALWAYS (FORALL x. (e(x) IMPLIES b(x)))"
#guard !accepts sig1 "ALWAYS (FORALL x. (tick(x) IMPLIES b(x)))"
#guard !accepts "Cau_b(x:int)\nb(x:int)+\n" "ALWAYS (FORALL x. (b(x) IMPLIES b(x)))"

end EnfflashVerified.Tests
