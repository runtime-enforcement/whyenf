/-
  The EF program that the engine runs: the program of the engine (lifted from the
  compiler's, `Spec/Lift.lean`) read back in the syntax of OneEF (`../../trusted/Ef/Syntax.lean`), with
  the excuses of deferred effects (`Ext.XProgram`). Its semantics (`Ext.runSpec`) is what
  the engine does (`Spec/Engine.lean`).

  The definitions and filter lets come in the order of evaluation that the check verified
  (`Efc.Check.evalOrder`), then the sections and their rules. Each rule has a label of its
  own (its number, as a string of that length), by which its excuse is found: the excuses are not in the items
  (`validate` is `tt` in all of them), since the engine evaluates them as clauses. The program by names, about which the
  theorems speak, has them as `validate` (`Proof/Named/EfMu.lean`).
-/
import Spec.Lift

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V)

/-- A non-empty list (conjunctions of guards are not empty in programs that pass the check). -/
def nlist {α : Type} (d : α) : List α → Draft.NList α
  | [] => ⟨d, []⟩
  | a :: l => ⟨a, l⟩

/-- A clause of the engine, as one of OneEF. -/
def clauseBack (c : eval.Clause V) : Draft.Clause S.voc.toNames :=
  match c.guards.val.map (fun κ => nlist (.pred 0#u32 []) (κ.val.map (Atom.abs S))) with
  | [] => .filter (Filter.abs S c.filter)
  | k :: ks => .guarded ⟨k, ks⟩ (some (Filter.abs S c.filter))

/-- Columns (their types do not matter to the semantics). -/
def colsBack (xs : List U32) : List (Draft.Col S.voc.toNames) := xs.map (⟨·, .int⟩)

/-- `k` variables not in `gs`, all different: the names of the results of an aggregation, which the engine does not name. -/
def freshVars (gs : List U32) (k : ℕ) : List U32 :=
  (((List.finRange (2 ^ 32)).map fun i => (UScalar.ofNatCore i.val i.isLt : U32)).filter fun x => decide (x ∉ gs)).take k

/-- A definition of the engine, as an item; `win` gives the windows of the tables. -/
def defBack (win : U32 → Option (ℕ × Option ℕ)) : engine.Def V → Draft.Item S.voc.toNames
  | .Table p xs a r => .table none false p (colsBack S xs.val) (win p) (clauseBack S a)
      (r.map (clauseBack S))
  | .Lagged p xs a b c => .table none true p (colsBack S xs.val)
      (some (a.val, b.map fun x : U64 => x.val)) (clauseBack S c) none
  | .Let p xs c => .let_ none false p (colsBack S xs.val) (clauseBack S c)
  | .Agg p f args groups _ c => .agg none p
      (colsBack S (groups.val ++ freshVars groups.val (S.ι' f).2)) f (Terms.abs S args) groups.val
      (freshVars groups.val (S.ι' f).2) (clauseBack S c)

def argCol : eval.Arg V → Draft.Col S.voc.toNames
  | .Var x => ⟨x, .int⟩
  | .Val _ => ⟨0#u32, .int⟩

/-- A filter let of the engine, as a filter let of OneEF. -/
def testBack (t : TestDef V) : Draft.Item S.voc.toNames :=
  .let_ none true t.1 (t.2.1.map (argCol S)) (clauseBack S t.2.2)

/-- The label of the rule number `k`. -/
def label (k : ℕ) : Draft.Label := ⟨String.ofList (List.replicate k 'r')⟩

def whenBack : engine.When → Option ℕ × Option ℕ
  | .Now => (none, none)
  | .Delay n _ => (some n.val, none)
  | .Next n _ => (none, some n.val)

def whenExcuse : engine.When → ℕ
  | .Now => 0
  | .Delay _ x | .Next _ x => x.val

/-- The rule number `k`. -/
def ruleBack (k : ℕ) (r : engine.Rule V) : Draft.Item S.voc.toNames :=
  .rule (some (label k)) (signOf r.cause) r.event (Terms.abs S r.args) (whenBack r.when).1
    (whenBack r.when).2 (clauseBack S r.trigger) .tt

/-- The sections, the first of whose rules has the number `k`. -/
def secItems : ℕ → List (engine.Section V) → List (Draft.Item S.voc.toNames)
  | _, [] => []
  | k, s :: ss => .sec (if s.fixpoint then .fixpoint else .once) ::
      ((s.rules.val.zipIdx k).map fun (r, i) => ruleBack S i r) ++ secItems (k + s.rules.val.length) ss

def allRules (prog : engine.Program V) : List (engine.Rule V) := prog.sections.val.flatMap (·.rules.val)

/-- The definition or filter let named `p`. -/
def itemOf (prog : engine.Program V) (kinds : List (eval.Relation V R)) (win : U32 → Option (ℕ × Option ℕ))
    (p : ℕ) : Option (Draft.Item S.voc.toNames) :=
  match prog.defs.val.find? (fun d => (defName d).val == p) with
  | some d => some (defBack S win d)
  | none => ((testsOf kinds).find? (·.1.val == p)).map (testBack S)

/-- The EF program that the engine runs, for the program `l` of the compiler lifted to
    `prog`, `kinds` and `ws`. -/
def readback (l : Efc.Core.Loaded) (prog : engine.Program V) (kinds : List (eval.Relation V R))
    (ws : List (U32 × U64 × Option U64)) (tpv : Ext.Place → V) : Ext.XProgram S.voc where
  prog := ⟨[], none, [], [],
    (Efc.Check.evalOrder l).filterMap (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val⟩
  excuse it := match it with
    | .rule (some ℓ) .. => (((allRules prog)[ℓ.id.length]?).map (whenExcuse ·.when)).getD 0
    | _ => 0
  applies i RI E := ∃ c ∈ ((prog.excuses.val[i]?).map (·.val)).getD [], Sat RI E c
  fixed p := match kinds[p.val]? with
    | some (.Check f) => S.test f
    | _ => ∅
  outTp n := {e | l.builtins.2.2 = true ∧ l.names[e.1.val]? = some "_tp" ∧ e.2 = [tpv n]}

end EnfflashVerified
