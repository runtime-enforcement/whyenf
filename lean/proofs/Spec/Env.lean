/-
  **The definitions the end theorem's hypotheses name** (`Final.lean`): how the user's
  semantics must type the program's names (`Typed`, `FunTyped`, `TermsArity`), how the rules
  may act (`CauSup`), and how the compiler numbers the names of the formula (`mkNames`,
  `strNames`, `liftN`).
-/
import Spec.Formula
import Spec.Readback
import Efc.Compile
import Efc.Load

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

/-! ### Typing -/

section
variable {Voc : Paper.Vocabulary}

mutual
/-- Every application in a term has the arity of its function. -/
def TermArity : Paper.Term Voc → Prop
  | .var _ | .const _ => True
  | .app f ts => ts.length = Voc.ιF f ∧ TermsArity ts
def TermsArity : List (Paper.Term Voc) → Prop
  | [] => True
  | t :: ts => TermArity t ∧ TermsArity ts
end
end

/-- The semantics gives each relation of rows the width the program gives it (check relations,
    such as comparisons, keep the arity of their tests). -/
def Typed (S : Sem V) (l : Efc.Core.Loaded) : Prop :=
  ∀ (p : U32) (w : ℕ), Efc.Check.width l.rels p.val = some w → S.ι p = w

/-- The functions of the semantics have the arities that the rules' arguments use. -/
def FunTyped (S : Sem V) (l : Efc.Core.Loaded) : Prop :=
  ∀ r₀ ∈ Efc.Check.rules l.prog, ∀ ets : eval.Terms V, liftTerms r₀.args = some ets → TermsArity (Terms.abs S ets)

/-- The rules cause only causable names, and suppress only suppressable ones. -/
def CauSup (l : Efc.Core.Loaded) (Cau Sup : Set U32) : Prop :=
  ∀ r ∈ Efc.Check.rules l.prog, ∀ p, u32 r.event = some p → (r.cause = true → p ∈ Cau) ∧ (r.cause = false → p ∈ Sup)

/-- The functions declared stable. -/
def stabOf (stable : ℕ → Bool) : Set U32 := {f | stable f.val = true}

/-! ### The numbers of the names -/

/-- The numbers of the names of the `.ef` program, and the values of its constants. -/
structure EFNames (V : Type) where
  rel : String → Aeneas.Std.U32
  var : String → Aeneas.Std.U32
  fn : String → Aeneas.Std.U32
  val : EF.Val → V
  /-- The relation of each comparison. -/
  cmp : EF.Cmp → Aeneas.Std.U32

/-- A number below `2³²` as a `U32` (`0` otherwise). -/
def toU32 (n : ℕ) : U32 := (u32 n).getD (UScalar.ofNatCore 0 (by decide))

/-- The number of a name: the one `find` gives, else `base` plus its place in `extra` (so
    `base + extra.length` for all the other names). -/
def numOf (find : String → Option ℕ) (base : ℕ) (extra : List String) (s : String) : ℕ :=
  match find s with
  | some k => k
  | none => base + extra.idxOf s

/-- The number of a name: the one `find` gives, else `off`'s. -/
def numOfF (find : String → Option ℕ) (off : String → ℕ) (s : String) : ℕ :=
  match find s with
  | some k => k
  | none => off s

/-- The offsets of the names that the loader does not know: those of `D` in order, then one
    for all the others. -/
def offD (base : ℕ) (D : List String) (s : String) : ℕ := base + D.idxOf s

/-- **The names of the program**: the loader's numbers; for the relations it does not know,
    `off`'s; for the variables it does not know, numbers above its own (`Xs` in order, all
    others share one). -/
def mkNames (sf : Load.St) (off : String → ℕ) (Xs : List String) (fnOff : String → ℕ := fun _ => 0) :
    EFNames V where
  rel n := toU32 (numOfF sf.numbers.find off n)
  var x := toU32 (numOf sf.vars.find sf.nvars Xs x)
  fn f := toU32 ((sf.calls.findIdx? (· == f)).getD (fnOff f))
  val c := c
  cmp op := toU32 (numOfF sf.numbers.find off (Load.cmpName op))

/-- The number of the aggregation `op` among the engine's operators `ops`: that of the first
    operator that is it. -/
def aggNum (ops : List Core.Operator) (op : Efc.AggOp) : U32 :=
  toU32 (ops.idxOf (.builtin (EF.aggOpOf op)))

/-- The number of the table operator `fn` among the engine's operators `ops`: that of the first
    Python operator of that name. -/
def topNum (ops : List Core.Operator) (fn : String) : U32 :=
  toU32 (ops.idxOf (.python fn))

/-- The numbering of the names of formulas over strings that `namesOf M` lifts, an aggregation
    or a table operator being the engine's operator of it among `ops`. -/
def strNames (M : EFNames V) (ops : List Core.Operator := []) : Names String V where
  ev e := M.rel (EF.san e)
  fn := M.fn
  agg := aggNum ops
  op := topNum ops
  var x := M.var (EF.san x)
  dom d := M.val (EF.domToEf d)

/-- The function of the formulas that a comparison stands for. -/
def opFn : EF.Cmp → String
  | .eq => "eq" | .neq => "neq" | .lt => "lt" | .le => "leq" | .gt => "gt" | .ge => "geq"

/-- The lets among `its` that are dropped (their names are not in `kept`). -/
def Dropped (kept : List String) (its : List EF.Item) (a : EF.LetDef) : Prop :=
  EF.Item.let_ a ∈ its ∧ a.name ∉ kept

end EnfflashVerified

namespace EnfflashVerified.Front
open Paper

variable {V : Type}

/-- The numbers of typed variables: those of their names. -/
def liftN (N : Names String V) : Names Efc.TVar V :=
  { ev := N.ev, fn := N.fn, agg := N.agg, op := N.op, var := fun x => N.var x.1, dom := N.dom }

end EnfflashVerified.Front
