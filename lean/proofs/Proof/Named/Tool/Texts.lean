/-
  **From the texts of the policy and the signature** (`enforces_texts`): a corollary of `Enforces`. That the parsers
  read the texts as their author means them is trusted.
-/
import Proof.Named.Tool.Final

namespace EnfflashVerified.Named
open Paper Aeneas Aeneas.Std enfflash_core

/-- The texts parse, as the signature `sg` and the policy `f`, and the compiler accepts `f` and gives `c`. -/
def CompilesTexts (text sig : String) (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula)
    (c : Efc.Core.Compiled) : Prop :=
  Efc.parseSig sig = .ok sg ∧ (Efc.parseFormula text >>= Efc.Formula.init) = .ok f ∧ Efc.Compiles py fixSince sg f c

/-- **The compiler and the tool enforce the policy whose text is given.** The conclusion is that of `Enforces`. -/
theorem enforces_texts (text sig : String) (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula)
    (c : Efc.Core.Compiled) (h : CompilesTexts text sig py fixSince sg f c) :
  -- the tool reads from the bytes `c.tables` what `c` says of the numbers in the program
  (∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c) ∧
  -- the functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : Meaning, M.Ok sg → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  -- the policy is a closed formula `φ`, over events `E` that include those of the log
  ∃ E : Finset (String × ℕ), (∀ n k, IsEvent sg n k → (n, k) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of c ∧
  ∀ H : Host, Behaves M H c num →
  -- every infinite log in which time passes every bound at some entry other than `tick()`
  ∀ inp : ℕ → Entry, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) →
  -- one trace that satisfies `φ` at every time-point, and that all runs of the tool give
  ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧ Runs M E H sg c inp σ' :=
  enforces py fixSince sg f c h.2.2

end EnfflashVerified.Named
