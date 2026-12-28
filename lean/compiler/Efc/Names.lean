import trusted.Program.Compiler.Python

/-! The names of the compiled program. -/

namespace Efc
namespace EF

/-- The name of an event, a let or a variable in the program: the same, whatever its characters. (`sanitize_name` in OCaml put
    `_` for all others than letters, digits and `_`, so `h'` and `h_` had one name.) -/
def san (s : String) : String := s

/-- The name of an obligation event (`Cau_…`, `Sup_…`): the compiler's own. -/
def reservedName (n : String) : Bool := isPrefix (san n) "Cau_" || isPrefix (san n) "Sup_"

/-! ### Fresh names -/

/-- A variable that the compiler names itself: `_start`, `_held`, `_ep0`, `_h0`, … -/
def ownVar (x : String) : Bool :=
  x == "_start" || x == "_held" || isPrefix x "_ep" || (match x.toList with | '_' :: 'h' :: c :: _ => c.isDigit | _ => false)

/-- The names of the comparisons in the program. -/
def cmpNames : List String := ["==", "!=", "<", "<=", ">", ">="]

/-- What the made names begin with. -/
def stems : List String := ["Agg", "Exists", "Held", "Historically", "Let", "Once", "Prev", "Since", "Top"]

/-- What the compiler appends to the name of a let: a number (`A_1`) if the policy has two lets of this name,
    `_dd` if the let loses parameters, `_pos` or `_neg` for its two parts; one of them or several, in this order. -/
def isEnding (e : List Char) : Bool :=
  let e1 := match e with | '_' :: c :: t => if c.isDigit then t.dropWhile Char.isDigit else e | _ => e
  let e2 := if ['_', 'd', 'd'].isPrefixOf e1 then e1.drop 3 else e1
  !e.isEmpty && (e2.isEmpty || e2 == ['_', 'p', 'o', 's'] || e2 == ['_', 'n', 'e', 'g'])

/-- The number of a made name, `stem ++ toString n`, alone or with an ending. -/
def madeNum (s : String) : Option Nat :=
  let cs := (san s).toList
  stems.findSome? fun stem =>
    let r := cs.drop stem.toList.length
    let ds := r.takeWhile Char.isDigit
    let e := r.dropWhile Char.isDigit
    if stem.toList.isPrefixOf cs && !ds.isEmpty && (e.isEmpty || isEnding e) then some (Nat.ofDigitChars 10 ds 0) else none

/-- **Fresh names**: `stem ++ toString n`, for a stem of `stems` and `n` from here on, alone or with an ending, is not
    in `used`; `0` if no name in `used` is of this kind. -/
def startAt (used : List String) : Nat :=
  used.foldl (fun n s => match madeNum s with | some k => max n (k + 1) | none => n) 0

end EF

/-- The events of the signature. -/
def Sig.eventNames (sg : Sig) : List String := sg.filterMap fun (n, e) => match e with | .pred _ => some n | _ => none
end Efc
