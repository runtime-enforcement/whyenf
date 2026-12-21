/-
  The program of the compiler (`Efc.Core.Loaded`, the program that `efc_compile` gives) in
  the types of the engine (`engine.Program V`, the types that Aeneas extracts from the Rust
  code), one constructor to one constructor. This is what `enfflash/src/lean_ffi.rs` does,
  and it fails as that code does: on a number or a list too large for the engine's types.
-/
import EnfflashCore.EngineRun
import Efc.Check

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

/-- The values of the engine are those of the compiler. -/
abbrev V := Efc.EF.Val

theorem pow32_le_usize : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])

def u32 (n : ℕ) : Option U32 := if h : n < 2 ^ 32 then some (UScalar.ofNatCore n h) else none
def u64 (n : ℕ) : Option U64 := if h : n < 2 ^ 64 then some (UScalar.ofNatCore n h) else none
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
  | .const v => some (.Const v)
  | .app f ts => do pure (.App (← u32 f) (← liftTerms ts))
def liftTerms : List Efc.Core.Term → Option (eval.Terms V)
  | [] => some .Nil
  | t :: ts => do pure (.Cons (← liftTerm t) (← liftTerms ts))
end

def liftArg : Efc.Core.Arg → Option (eval.Arg V)
  | .var x => .Var <$> u32 x
  | .val v => some (.Val v)

def liftAtom : Efc.Core.Atom → Option (eval.Atom V)
  | .pred p args => do pure (.Pred (← u32 p) (← liftList liftArg args))
  | .eq x v => do pure (.Eq (← u32 x) v)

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
  | .delay n e => do pure (.Delay (← u64 n) (← usize e))
  | .next n e => do pure (.Next (← u64 n) (← usize e))

def liftRule (r : Efc.Core.Rule) : Option (engine.Rule V) := do
  pure ⟨r.cause, ← u32 r.event, ← liftTerms r.args, ← liftWhen r.when, ← liftClause r.trigger⟩

def liftSection (s : Efc.Core.Section) : Option (engine.Section V) := do
  pure ⟨s.fixpoint, ← liftList liftRule s.rules⟩

def liftDef : Efc.Core.Def → Option (engine.Def V)
  | .table p cols a r => do
    pure (.Table (← u32 p) (← liftList u32 cols) (← liftClause a) (← liftOpt liftClause r))
  | .lagged p cols a b c => do
    pure (.Lagged (← u32 p) (← liftList u32 cols) (← u64 a) (← liftOpt u64 b) (← liftClause c))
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
  pure (← u32 w.1, ← u64 w.2.1, ← liftOpt u64 w.2.2)

/-! ### What the engine's proof is told about the program -/

/-- The filter lets, in order. -/
def testsOf {R : Type} (kinds : List (eval.Relation V R)) : List (TestDef V) :=
  (List.range kinds.length).filterMap fun q =>
    match kinds[q]?, u32 q with
    | some (eval.Relation.Test a c), some q' => some (q', a.val, c)
    | _, _ => none

/-- The window of a table: that of the first of `ws` for it, or none. -/
def winOf (ws : List (U32 × U64 × Option U64)) (p : U32) : ℕ × ℕ∞ :=
  match ws.find? (·.1 == p) with
  | some w => (w.2.1.val, match w.2.2 with | none => ⊤ | some b => (b.val : ℕ∞))
  | none => (0, ⊤)

/-- The setup of the engine's proof for the program `l` of the compiler, lifted to `prog`,
    `kinds` and `ws`, with the semantics `S` of its functions and the rows `cells`. -/
def setupOf {R : Type} (S : Sem V) (cells : R → List V) (l : Efc.Core.Loaded) (prog : engine.Program V)
    (kinds : List (eval.Relation V R)) (ws : List (U32 × U64 × Option U64)) : Setup R V where
  S := S
  cells := cells
  prog := prog
  kinds := kinds
  ts := testsOf kinds
  ar p := (Efc.Check.width l.rels p.val).getD 0
  win := winOf ws

/-- The functions and aggregation operators that the engine is given have the arities that
    the program uses them with. -/
def AggArity (S : Sem V) (l : Efc.Core.Loaded) : Prop :=
  ∀ p f args groups vars c, Efc.Core.Def.agg p f args groups vars c ∈ l.prog.defs →
    ∀ f', u32 f = some f' →
      S.ι' f' = (args.length, (Efc.Check.width l.rels p).getD 0 - groups.length)

end EnfflashVerified
