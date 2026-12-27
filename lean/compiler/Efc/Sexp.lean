import trusted.Program.Compiler.Formula

/-! S-expressions, printed as Base's `Sexp.to_string` prints them, so that the stages of
the compiler can be compared with those of the OCaml one. -/

namespace Efc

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

mutual
/-- The machine format: a space only between two atoms. -/
def render : Sexp → String
  | atom s => atomStr s
  | list xs => renderL "(" false xs ++ ")"

/-- `out`, then the elements; `lastAtom`: the one before is an atom without quotes. -/
def renderL (out : String) (lastAtom : Bool) : List Sexp → String
  | [] => out
  | atom s :: xs =>
    let plain := !mustEscape s
    let out := if lastAtom && plain then out ++ " " else out
    renderL (out ++ atomStr s) plain xs
  | list ys :: xs => renderL (out ++ render (list ys)) false xs
end

end Sexp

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
