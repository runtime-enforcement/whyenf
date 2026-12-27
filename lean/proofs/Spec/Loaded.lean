/-
  **The compiler's program in the engine's types, constructor to constructor.** Until the engine read the program
  from bytes, this copy was the Rust code of `lean/trusted/Program/Rust/lean_ffi.rs`, and these definitions were trusted
  (`trusted/Ef/Engine.lean`). The proofs still go through them: `load_encode` (`Proof/Named/Bytes/Load.lean`) proves
  that the engine reads from the bytes what this copy gives.
-/
import trusted.Ef.Engine
import Spec.Vals
import Efc.Loaded

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core EnfflashCore

variable {V : Type} [Vals V]

def u32 (n : ℕ) : Option U32 := if h : n < 2 ^ 32 then some (UScalar.ofNatCore n h) else none

theorem pow32_le_usize : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])

def usize (n : ℕ) : Option Usize :=
  if h : n < 2 ^ 32 then some (UScalar.ofNatCore n (lt_of_lt_of_le h pow32_le_usize)) else none

def vec {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then some (.from l h) else none

/-- A list, element by element. -/
def liftList {α β : Type} (f : α → Option β) (l : List α) : Option (alloc.vec.Vec β) :=
  l.mapM f >>= vec

def liftOpt {α β : Type} (f : α → Option β) : Option α → Option (Option β)
  | none => some none
  | some a => some <$> f a

mutual
def liftTerm : Efc.Core.Term → Option (eval.Term V)
  | .var x => .Var <$> u32 x
  | .const v => some (.Const (Vals.of v))
  | .app f ts => do pure (.App (← u32 f) (← liftTerms ts))
def liftTerms : List Efc.Core.Term → Option (eval.Terms V)
  | [] => some .Nil
  | t :: ts => do pure (.Cons (← liftTerm t) (← liftTerms ts))
end

def liftArg : Efc.Core.Arg → Option (eval.Arg V)
  | .var x => .Var <$> u32 x
  | .val v => some (.Val (Vals.of v))

def liftAtom : Efc.Core.Atom → Option (eval.Atom V)
  | .pred p args => do pure (.Pred (← u32 p) (← liftList liftArg args))
  | .eq x v => do pure (.Eq (← u32 x) (Vals.of v))

def liftFilter : Efc.Core.Filter → Option (eval.Filter V)
  | .tt => some .True
  | .ff => some .False
  | .pred p ts => do pure (.Pred (← u32 p) (← liftTerms ts))
  | .and a b => do pure (.And (← liftFilter a) (← liftFilter b))
  | .or a b => do pure (.Or (← liftFilter a) (← liftFilter b))
  | .not a => do pure (.Not (← liftFilter a))

def liftClause (c : Efc.Core.Clause) : Option (eval.Clause V) := do
  pure ⟨← liftList (liftList liftAtom) c.guards, ← liftFilter c.filter⟩

def liftWhen : Efc.Core.When → Option engine.When
  | .now => some .Now
  | .delay n e => do pure (.Delay (← u64? n) (← usize e))
  | .next n e => do pure (.Next (← u64? n) (← usize e))

def liftRule (r : Efc.Core.Rule) : Option (engine.Rule V) := do
  pure ⟨r.cause, ← u32 r.event, ← liftTerms r.args, ← liftWhen r.when, ← liftClause r.trigger⟩

def liftSection (s : Efc.Core.Section) : Option (engine.Section V) := do
  pure ⟨s.fixpoint, ← liftList liftRule s.rules⟩

def liftDef : Efc.Core.Def → Option (engine.Def V)
  | .table p cols a r => do
    pure (.Table (← u32 p) (← liftList u32 cols) (← liftClause a) (← liftOpt liftClause r))
  | .lagged p cols a b c => do
    pure (.Lagged (← u32 p) (← liftList u32 cols) (← u64? a) (← liftOpt u64? b) (← liftClause c))
  | .let_ p cols c => do pure (.Let (← u32 p) (← liftList u32 cols) (← liftClause c))
  | .agg p f args groups vars c => do
    pure (.Agg (← u32 p) (← u32 f) (← liftTerms args) (← liftList u32 groups) (← liftList u32 vars)
      (← liftClause c))

def liftProgram (pg : Efc.Core.Program) : Option (engine.Program V) := do
  pure ⟨← liftList liftDef pg.defs, ← liftList liftSection pg.sections,
    ← liftList (liftList usize) pg.readers, ← liftList (liftList liftClause) pg.excuses⟩

/-- A relation, given the table that the engine makes for a relation with rows. -/
def liftRel {R : Type} (table : ℕ → table.Table V R) (p : ℕ) : Efc.Core.Rel → Option (eval.Relation V R)
  | .rows .. => some (.Rows (table p))
  | .test args c => do pure (.Test (← liftList liftArg args) (← liftClause c))
  | .check f => .Check <$> u32 f

def liftRels {R : Type} (table : ℕ → table.Table V R) (rels : List Efc.Core.Rel) :
    Option (List (eval.Relation V R)) :=
  (rels.zip (List.range rels.length)).mapM fun (r, p) => liftRel table p r

def liftWindow (w : ℕ × ℕ × Option ℕ) : Option (U32 × U64 × Option U64) := do
  pure (← u32 w.1, ← u64? w.2.1, ← liftOpt u64? w.2.2)

/-- The number of the event `n` in the program (`numbers.get(name)`). -/
def number (l : Efc.Core.Loaded) (n : String) : Option U32 := if n ∈ l.names then u32 (l.names.idxOf n) else none

/-- The event `_tp(n)`, if the program reads it (`builtins[2]`). -/
def outTpEv (l : Efc.Core.Loaded) (n : ℕ) : List (U32 × List V) :=
  if l.builtins.2.2 then ((number l "_tp").map fun p => (p, [Vals.of (Efc.EF.domToEf (.int n))])).toList else []

end EnfflashVerified
