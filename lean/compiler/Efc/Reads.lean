import Efc.LetMore

/-!
  **A policy that names `tp` or `ts` where they do not matter** (`reads`), such as `k(x) IMPLIES (b(x) OR (b(x) AND tp(x)))`: the
  rule for it is `k(x) → b(x)`, the program does not read `tp`, and the tool gives the program the events `tp` and `ts` only if it
  reads them (`Sizes.builtinsRead`). So a condition that is never true is added: `g` becomes `((EXISTS t. (tp(t) AND NOT tp(t)))
  IMPLIES g) AND g`. That means the same (`Proof/New/Reads`), and the program reads `tp`.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-- `EXISTS t. (e(t) AND NOT e(t))`; the notes are those that the parser gives. -/
def neverRead (t e : String) : MFOTL :=
  let a : MFOTL := .note (words ["pred"]) (.pred e [.var t])
  .note (words ["ex"]) (.ex t (.note (words ["and", "N", "2"]) (.and a (.note (words ["neg"]) (.neg a)))))

/-- `g`, and for each event of `es` once more `g` under a condition that reads it. -/
def twice (es : List String) (t : String) (g : MFOTL) : MFOTL :=
  es.foldr (fun e φ => .note (words ["and", "N", "2"]) (.and (.note (words ["imp", "N"]) (Draft.Formula.imp (neverRead t e) g)) φ)) g

/-- `twice` for the parts of a conjunction, below `ALWAYS` and `LET … IN`. A part with a `LET` inside stays. -/
def readIn (es : List String) (t : String) : MFOTL → MFOTL
  | .note h (.letin e xs α β) => .note h (.letin e xs α (readIn es t β))
  | .note h (.and φ ψ) => .note h (.and (readIn es t φ) (readIn es t ψ))
  | .and φ ψ => .and (readIn es t φ) (readIn es t ψ)
  | .note h (.neg (.«until» ⟨0, none⟩ .top (.neg φ))) => .note h (.neg (.«until» ⟨0, none⟩ .top (.neg (readIn es t φ))))
  | φ => if (lets φ).isEmpty then twice es t φ else φ

/-- `φ`, so that the program reads `tp` and `ts` if `φ` names them. -/
def reads (φ : MFOTL) : Option MFOTL :=
  let es := ["tp", "ts"].filter (names φ).contains
  if es.isEmpty || !(fvL φ).isEmpty then none else some (readIn es (freshName (varsAll φ) "t") φ)

end Efc.Pol
