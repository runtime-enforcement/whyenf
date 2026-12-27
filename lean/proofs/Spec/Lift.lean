/-
  The program of the compiler (`Efc.Core.Loaded`, the program that `efc_compile` gives) in
  the types of the engine (`engine.Program V`, the types that Aeneas extracts from the Rust
  code), one constructor to one constructor. This is what `lean/trusted/Program/Rust/lean_ffi.rs` does,
  and it fails as that code does: on a number or a list too large for the engine's types.
-/
import EnfflashCore.EngineRun
import Efc.Check
import Efc.RunCheck
import Spec.Loaded

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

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

/-- The numbers of functions, tests and operators in the program are of those that `S` allows. -/
structure NumsOk (S : Sem V) (l : Efc.Core.Loaded) : Prop where
  fns : ∀ t ∈ Efc.RunCheck.allTerms l, ∀ q ∈ Efc.Arity.termApps t, ∀ f, u32 q.1 = some f → S.fdom f
  tests : ∀ (p : ℕ) k, l.rels[p]? = some (.check k) → ∀ f, u32 k = some f → S.tdom f
  ops : ∀ p k args groups vars c, Efc.Core.Def.agg p k args groups vars c ∈ l.prog.defs → ∀ f, u32 k = some f → S.odom f

/-- The aggregation operators that the engine is given have the arities that the program uses them with, and so do
    the functions in the arguments of the aggregations. -/
def AggArity (S : Sem V) (l : Efc.Core.Loaded) : Prop :=
  (∀ p f args groups vars c, Efc.Core.Def.agg p f args groups vars c ∈ l.prog.defs →
    ∀ f', u32 f = some f' →
      S.ι' f' = (args.length, (Efc.Check.width l.rels p).getD 0 - groups.length)) ∧
  (∀ p f args groups vars c, Efc.Core.Def.agg p f args groups vars c ∈ l.prog.defs →
    ∀ args' : eval.Terms V, liftTerms args = some args' → TermsArity (Terms.abs S args')) ∧
  NumsOk S l

end EnfflashVerified
