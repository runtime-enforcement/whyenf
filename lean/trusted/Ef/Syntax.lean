/-
  **EF: the syntax of programs** (§3 of OneEF, Figure 3). Without Mathlib, so that the reader needs no more.
  The text is the approved one (OneEF), cut by whole lines (alice/one/layout.py); see OneEF for the departures.
-/
import trusted.Spec.Mfotl

set_option autoImplicit false
/-- `ℕ` as in Mathlib (this file does not import it). -/
local notation "ℕ" => Nat

namespace Draft

/-! # §3 EF: syntax (Figure 3) -/

section Syntax
variable (L : Names)

/-- `X (sep X)*` -/
structure NList (α : Type) where
  head : α
  tail : List α

def NList.toList {α : Type} (l : NList α) : List α := l.head :: l.tail

/-- `τ ::= int ∣ float ∣ str ∣ bool` -/
inductive Ty | int | float | str | bool

/-- `c ::= id : τ` -/
structure Col where
  var : L.𝕍
  ty : Ty

/-- `ℓ ::= @id` -/
structure Label where
  id : String

/-- An argument `id ∣ v` of a guard atom. -/
inductive GArg where
  | var (x : L.𝕍)
  | val (c : L.𝕂)

/-- `γ ::= id(id ∣ v, …) ∣ id == v` -/
inductive Atom where
  | pred (p : L.ℰ) (args : List (GArg L))
  | eq (x : L.𝕍) (c : L.𝕂)

/-- `κ ::= γ (& γ)*` -/
abbrev EGuard := NList (Atom L)

/-- `π ::= κ (or κ)*` -/
abbrev EGuards := NList (EGuard L)

/-- `φ ::= true ∣ false ∣ id(t̄) ∣ φ & φ ∣ φ | φ ∣ !φ`.
    DEPARTURE (E3): `t == c`, as in formulas (F2): the tool's comparisons `s < t` are `lt(s, t) == 1`. -/
inductive Filter where
  | tt
  | ff
  | pred (p : L.ℰ) (ts : List (Term L))
  | eq (t : Term L) (c : L.𝕂)
  | and (φ ψ : Filter)
  | or (φ ψ : Filter)
  | not (φ : Filter)

/-- `cl ::= π [if φ] ∣ if φ` -/
inductive Clause where
  | guarded (π : EGuards L) (φ : Option (Filter L))
  | filter (φ : Filter L)

/-- `(+ ∣ −)` -/
inductive Sign | plus | minus

/-- `(fixpoint ∣ once)` -/
inductive SecKind | fixpoint | once

/-- `item ::= table ∣ let ∣ agg ∣ rule ∣ sec` -/
inductive Item where
  /-- `[ℓ] [lagged] table id(c̄) [[window n b]] := add {cl} [remove {cl}];` (`b = *` is `none`) -/
  | table (ℓ : Option Label) (lagged : Bool) (p : L.ℰ) (cols : List (Col L)) (window : Option (ℕ × Option ℕ))
      (add : Clause L) (remove : Option (Clause L))
  /-- `[ℓ] [filter] let id(c̄) := {cl};` -/
  | let_ (ℓ : Option Label) (filter : Bool) (p : L.ℰ) (cols : List (Col L)) (c : Clause L)
  /-- `[ℓ] agg let id(c̄) := id(t̄) group_by id̄ over {cl};`
      DEPARTURE (E6): the result columns are named (`results`, in the operator's order), and the columns `c̄` may list
      groups and results in any order: the tool's aggregations put them where the policy has them. -/
  | agg (ℓ : Option Label) (p : L.ℰ) (cols : List (Col L)) (ω : L.Ω) (args : List (Term L)) (groupBy : List L.𝕍)
      (results : List L.𝕍) (overCl : Clause L)
  /-- `[ℓ] rule (+ ∣ −) id(t̄) [[delay n]] [[next n]] := trigger {cl};`
      DEPARTURE (E4): `validate {φ}`, the condition under which a delayed effect still takes place when it is due
      (`tt` if there is none). The compiler needs it for `□(A → ◇_I B)` with `B` caused only if still needed. -/
  | rule (ℓ : Option Label) (sign : Sign) (p : L.ℰ) (args : List (Term L)) (delay next : Option ℕ)
      (trigger : Clause L) (validate : Filter L)
  /-- `section (fixpoint ∣ once);` -/
  | sec (kind : SecKind)

/-- `prog ::= evdecl* [pyinit] fun* tfun* item*`. The Python code has no role in the meaning: each `fun` declares an `fhat`
    and each `tfun` an `ωhat` of the vocabulary (l.858).
    DEPARTURE (E8): a `fun` may be declared stable (`sfun`), for the checks only. -/
structure Program where
  evdecls : List (L.ℰ × List Ty)
  pyinit : Option String
  funs : List (L.𝔽 × List (Col L) × Ty × Bool)
  tfuns : List (L.Ω × String)
  items : List (Item L)

end Syntax

end Draft
