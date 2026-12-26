/-
  What the engine does with a program that the compiler gives it.

  For a program `l` that passes the check of the compiler (`Efc.Check.ok`), lifted into the
  engine's types as the Rust driver does (`Spec/Lift.lean`), with functions that behave as
  the semantics `S` says (`Lawful`, with the arities the program uses: `AggArity`), and
  rows that are lists of values (`Rowlike`): whatever steps the engine is given (times that
  do not decrease, events of the program), the engine starts and produces exactly the
  output of the semantics (`runSpec`, from `../engine/EnfflashCore/EngineRun.lean`) of
  the EF program that the engine's program reads back as (`Spec/Readback.lean`).

  `Proof/Engine.lean` proves it (`engine_runs_its_program`).
-/
import Spec.Readback

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

variable (V) in
def EngineRunsItsProgram : Prop :=
  ∀ {R F : Type} (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) (S : Sem V)
    (cells : R → List V) (funs : F), Rowlike I cells → Lawful J funs S →
  ∀ (l : Efc.Core.Loaded), Efc.Check.ok l = true → AggArity S l →
  ∀ (prog : engine.Program V), liftProgram l.prog = some prog →
  ∀ (table : ℕ → table.Table V R) (kinds : List (eval.Relation V R)), liftRels table l.rels = some kinds →
  ∀ (ws : List (U32 × U64 × Option U64)), l.windows.mapM liftWindow = some ws →
  -- the values of `_tp(n)`, which the semantics of the engine does not read
  ∀ (tpv : Ext.Place → V),
  -- the relations and windows that the engine starts with
  ∀ (rels : alloc.vec.Vec (eval.Relation V R)), rels.val = kinds →
  ∀ (windows : alloc.vec.Vec (U32 × U64 × Option U64)), windows.val = ws →
  -- the tables are new, with as many columns as their relation
  (∀ p < l.rels.length, Blank cells (table p) ∧ (table p).width.val = (Efc.Check.width l.rels p).getD 0) →
  ∀ (steps : List (Step R)), StepsOk (setupOf S cells l prog kinds ws) 0 steps →
    Ret (do
      let e ← engine.Engine.new K I prog rels windows
      runEngine K I J (setupOf S cells l prog kinds ws) funs e steps) fun out =>
        runSpec (setupOf S cells l prog kinds ws) (readback S l prog kinds ws tpv) ⟨fun _ => ∅, ∅⟩ 0 steps =
          some out

end EnfflashVerified
