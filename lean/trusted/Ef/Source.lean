/-
  **What an `.ef` file says**, as the reader (`parse`) gives it. The grammar is that of the paper (Figure 3), with names
  as strings. The reader gives each `_` a variable of its own, whose name no file can have.
-/
import trusted.Ef.Program

namespace Efc.EF.Src

inductive TE where
  | var (x : String) | lit (v : Val) | app (f : String) (args : List TE)

inductive PA where
  | var (x : String) | lit (v : Val)

/-- A guard: `p(x, …)` or `x == v`. -/
inductive GP where
  | event (p : String) (args : List PA)
  | eqConst (x : String) (v : Val)

inductive FE where
  | bool (b : Bool)
  | lookup (p : String) (args : List TE)
  | cmp (l : TE) (op : Cmp) (r : TE)
  | and (a b : FE) | or (a b : FE) | not (a : FE)

/-- `κ₁ or … or κₙ if φ`; no guards is `if φ`. -/
structure EClause where
  patterns : List (List GP)
  filter : FE

inductive SrcItem where
  | table (lagged : Bool) (p : String) (cols : List (String × Ty)) (window : Option (Nat × Option Nat)) (add : EClause)
      (remove : Option EClause)
  | let_ (filter : Bool) (p : String) (cols : List (String × Ty)) (c : EClause)
  /-- Each column is one of the `groups` or of the `results`, in any order. (`results`: in the order of the operator.) -/
  | agg (p : String) (cols : List (String × Ty)) (op : Core.Operator) (args : List TE) (groups results : List String)
      (c : EClause)
  /-- `validate`: the condition for a delayed effect when it is due (`true` if the file has none). -/
  | rule (cause : Bool) (p : String) (args : List TE) (delay next : Option Nat) (c : EClause) (validate : FE)
  | sec (fixpoint : Bool)

/-- The bodies of the functions are Python text, which the theorem does not use. `stable`: the functions that the file
    declares with `sfun` instead of `fun`. -/
structure Source where
  events : List (String × List Ty)
  funs : List (String × List Ty × Ty)
  stable : List String
  items : List SrcItem

end Efc.EF.Src
