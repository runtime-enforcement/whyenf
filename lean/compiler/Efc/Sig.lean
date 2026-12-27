import Efc.Formula
import trusted.Program.Compiler.Signature

/-! Lookups in a signature that the compiler uses (`src/sig.ml`). The table and its parser are in
`../../trusted/Program/Compiler/Signature.lean`. -/

namespace Efc

namespace Sig

def findExn (s : Sig) (k : String) : Except String SigEntry :=
  match s.find? k with
  | some e => .ok e
  | none => .error s!"Not_found: {k}"

def unpred : SigEntry → Except String Pred
  | .pred p => .ok p
  | .func _ => .error "unpred is undefined for Funs"

def unfunc : SigEntry → Except String Func
  | .func f => .ok f
  | .pred _ => .error "unfunc is undefined for Preds"

def arity : SigEntry → Nat | .pred p => p.arity | .func f => f.arity

end Sig

end Efc
