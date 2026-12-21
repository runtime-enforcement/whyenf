/-! S-expressions, printed as Base's `Sexp.to_string` prints them, so that the stages of
the compiler can be compared with those of the OCaml one. -/

namespace Efc

inductive Sexp where
  | atom : String → Sexp
  | list : List Sexp → Sexp
  deriving Inhabited, BEq, Repr

namespace Sexp

/-- Whether Base quotes the atom. -/
def mustEscape (s : String) : Bool :=
  s.isEmpty || s.toUTF8.toList.any (fun c => c ≤ 32 || c ≥ 127 ||
    c == '('.toNat.toUInt8 || c == ')'.toNat.toUInt8 || c == '"'.toNat.toUInt8 ||
    c == ';'.toNat.toUInt8 || c == '\\'.toNat.toUInt8) ||
  (s.splitOn "#|").length > 1 || (s.splitOn "|#").length > 1

/-- OCaml's `String.escaped`, byte by byte. -/
def escaped (s : String) : String := Id.run do
  let mut out : List Char := []
  for b in s.toUTF8.toList do
    let c := Char.ofNat b.toNat
    out := out ++ match c with
      | '"' => ['\\', '"']
      | '\\' => ['\\', '\\']
      | '\n' => ['\\', 'n']
      | '\t' => ['\\', 't']
      | '\r' => ['\\', 'r']
      | '\x08' => ['\\', 'b']
      | _ =>
        if b ≥ 32 && b < 127 then [c]
        else
          let n := b.toNat
          ['\\', Char.ofNat (48 + n / 100), Char.ofNat (48 + n / 10 % 10), Char.ofNat (48 + n % 10)]
  return String.ofList out

def atomStr (s : String) : String :=
  if mustEscape s then "\"" ++ escaped s ++ "\"" else s

/-- The machine format: a space only between two atoms. -/
partial def render : Sexp → String
  | atom s => atomStr s
  | list xs => Id.run do
    let mut out := "("
    let mut lastAtom := false
    for x in xs do
      match x with
      | atom s =>
        let plain := !mustEscape s
        if lastAtom && plain then out := out ++ " "
        out := out ++ atomStr s
        lastAtom := plain
      | l@(list _) =>
        out := out ++ render l
        lastAtom := false
    return out ++ ")"

end Sexp

/-- Types that print as Base's `sexp_of_t`. -/
class ToSexp (α : Type) where
  toSexp : α → Sexp

export ToSexp (toSexp)

instance : ToSexp String := ⟨.atom⟩
instance : ToSexp Int := ⟨fun i => .atom (toString i)⟩
instance : ToSexp Bool := ⟨fun b => .atom (if b then "true" else "false")⟩
instance {α} [ToSexp α] : ToSexp (List α) := ⟨fun xs => .list (xs.map toSexp)⟩
instance {α} [ToSexp α] : ToSexp (Option α) :=
  ⟨fun o => match o with | none => .list [] | some x => .list [toSexp x]⟩
instance {α β} [ToSexp α] [ToSexp β] : ToSexp (α × β) :=
  ⟨fun (a, b) => .list [toSexp a, toSexp b]⟩

/-- A constructor with arguments: `(C a b)`, or `C` alone. -/
def Sexp.ctor (c : String) : List Sexp → Sexp
  | [] => .atom c
  | args => .list (.atom c :: args)

end Efc
