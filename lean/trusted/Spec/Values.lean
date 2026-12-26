/-
  # Values, events and functions, as the Rust program has them (draft 12)

  The translated Rust code uses these same definitions: the script that translates it compares them with those of the Rust
  code, and puts them in their place.
-/
import Aeneas

namespace EnfflashVerified
open Aeneas Aeneas.Std

/-- A value: a 64-bit integer, a truth value, a float (its bits), or a string (its bytes). (`alloc.vec.Vec α` is a list that
    fits in memory, and `v.val` is the list.) -/
inductive Value where
  | Int (i : I64)
  | Bool (b : Bool)
  | Float (bits : U64)
  | Str (bytes : alloc.vec.Vec U8)

/-- A name, in UTF-8. -/
abbrev Name := alloc.vec.Vec U8

/-- The name written `s` (for names that fit in memory). -/
def str (s : String) : Name :=
  let bytes := s.toByteArray.data.toList.map fun b => UScalar.ofNatCore b.toNat b.toNat_lt
  if h : bytes.length ≤ Usize.max then alloc.vec.Vec.from bytes h else alloc.vec.Vec.new U8

/-- An event: its name and its arguments. -/
abbrev Event := Name × alloc.vec.Vec Value

/-- The functions that the tool calls, the user's and the built-in ones, by name. An aggregation gets rows, and the number of
    columns that its result has. `F` is anything that provides them. -/
structure Funs (F : Type) where
  call : F → Name → alloc.vec.Vec Value → Result Value
  aggregate : F → Name → Usize → alloc.vec.Vec (alloc.vec.Vec Value) → Result (alloc.vec.Vec (alloc.vec.Vec Value))

end EnfflashVerified
