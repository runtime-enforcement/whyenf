import trusted.Program.Compiler.Python

/-! The names of the compiled program: sanitized names (`sanitize_name`). -/

namespace Efc
namespace EF

def isAlnum (c : Char) : Bool := c.isAlphanum

/-- A character that `sanitize_name` keeps. -/
def plainChar (c : Char) : Bool := (c.toNat < 128 && isAlnum c) || c == '_'

/-- `sanitize_name`, byte by byte. -/
def sanSlow (s : String) : String :=
  String.join (s.toList.map fun c =>
    if plainChar c then c.toString
    else String.ofList (List.replicate (String.utf8ByteSize c.toString) '_'))

/-- `sanSlow`, with the name itself when it has no character to replace (`san_eq_slow`). -/
def san (s : String) : String := if s.toList.all plainChar then s else sanSlow s

/-- A sanitized name of an obligation event (`Cau_…`, `Sup_…`): the compiler's own. -/
def reservedName (n : String) : Bool := isPrefix (san n) "Cau_" || isPrefix (san n) "Sup_"

/-! ### Fresh names -/

/-- What the made names begin with. -/
def stems : List String := ["Agg", "Exists", "Historically", "Let", "Once", "Prev", "Since", "Top"]

/-- The number of a made name, `stem ++ toString n`; also with `_pos` or `_neg`, the names of a let's two parts. -/
def madeNum (s : String) : Option Nat :=
  let cs := (san s).toList
  let cs := if ['_', 'p', 'o', 's'].isSuffixOf cs || ['_', 'n', 'e', 'g'].isSuffixOf cs then cs.take (cs.length - 4) else cs
  let ds := (cs.reverse.takeWhile Char.isDigit).reverse
  if ds.isEmpty || !stems.any (·.toList == cs.take (cs.length - ds.length)) then none
  else some (Nat.ofDigitChars 10 ds 0)

/-- **Fresh names**: `stem ++ toString n`, for a stem of `stems` and `n` from here on, alone or with `_pos` or `_neg`, is not
    (sanitized) in `used`; `0` if no name in `used` is of this kind. -/
def startAt (used : List String) : Nat :=
  used.foldl (fun n s => match madeNum s with | some k => max n (k + 1) | none => n) 0

end EF

/-- The events of the signature. -/
def Sig.eventNames (sg : Sig) : List String := sg.filterMap fun (n, e) => match e with | .pred _ => some n | _ => none
end Efc
