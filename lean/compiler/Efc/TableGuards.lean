import Efc.Compile

/-!
  **The table-guard warnings** of the OCaml compiler (`Enforceability.table_guard_warnings`, printed by
  `Compiler.run`). Enforceability first tries without tables as guards, and only if that fails with them
  (`Enf.enforce`, `allowTable`). A table here is a let whose positive switch is `once`, `prev`, `since`, `agg` or
  `top` (`guardQuality`). If the result `nf` comes from the second pass, the warning names each table that a
  trigger of `nf` uses as a guard and that the program scans at each time-point (a relation of its complexity, as
  `scanned_relation_names`). Such a rule reads the rows of the table at each time-point, so a time-point can cost
  more as the table grows.

  Only a message: nothing here changes the program, and no theorem is about it. The text of a body is the OCaml's
  `Tyformula.to_string` (`MFOTL/MFOTL.ml`, `to_string_core_rec`).
-/
namespace Efc
namespace TableGuards
open Enf

/-! ### The OCaml's text of a formula -/

def paren (l k : Nat) (s : String) : String := if l > k then s!"({s})" else s

def side : Side → String | .N => "" | .L => ":L" | .R => ":R" | .LR => ":LR"

def span : Span → String
  | .second u => s!"{u}s"
  | .minute u o => off s!"{u}m" o | .hour u o => off s!"{u}h" o | .day u o => off s!"{u}d" o
  | .month u o => off s!"{u}M" o | .year u o => off s!"{u}y" o
where off (s : String) (o : Int) : String := if o == 0 then s else s!"{s}+{o}s"

def interval : Interval → String
  | .B i j => s!"[{span i},{span j}]"
  | .U i => s!"[{span i},∞)"

def ty : Ty → String | .int => "int" | .str => "string" | .float => "float"

def dom : Dom → String
  | .int i => toString i
  | .str s => s!"\"{s}\""
  | .float f => FloatFmt.sexpFloat f

def var (x : TVar) : String := s!"{x.1}:{ty x.2}"

partial def term : Term TVar → String
  | .var x => var x
  | .const d => dom d
  | .app f ts => s!"{f}({", ".intercalate (ts.map term)})"

def terms (ts : List (Term TVar)) : String := ", ".intercalate (ts.map term)

def aggOp : AggOp → String
  | .sum => "SUM" | .avg => "AVG" | .med => "MED" | .cnt => "CNT" | .min => "MIN" | .max => "MAX"
  | .std => "STD" | .assign => "ASSIGN"

def letVar : TVar × Option Ty → String
  | (x, none) => var x
  | (x, some t) => s!"{var x} : {ty t}"

partial def fmt (l : Nat) : TF → String
  | .mk f _ => match f with
    | .TT => "⊤"
    | .FF => "⊥"
    | .eqConst t c => paren l 40 s!"({term t}) = {dom c}"
    | .pred r ts => s!"{r}({terms ts})"
    | .pred' r ts _ => s!"{r}٭({terms ts})"
    | .flet r _ vs a b => paren l 4 s!"LET {r}({", ".intercalate (vs.map letVar)}) = {fmt 4 a} IN {fmt 4 b}"
    | .flet' r _ vs a b => paren l 4 s!"LET {r}٭({", ".intercalate (vs.map letVar)}) = {fmt 4 a} IN {fmt 4 b}"
    | .agg s .assign x _ g => paren l 5 s!"{fmt 5 g}; {var s} <- {term x}"
    | .agg s op x y g => paren l 5 s!"{var s} <- {aggOp op}({term x}; {", ".intercalate (y.map var)}; {fmt 5 g})"
    | .top s op x y g =>
      paren l 5 s!"[{", ".intercalate (s.map var)}] <- {op}([{terms x}]; {", ".intercalate (y.map var)}; {fmt 5 g})"
    | .neg g => paren l 55 s!"¬{fmt 55 g}"
    | .and s fs => paren l 50 ((s!" ∧{side s} ").intercalate (fs.map (fmt 50)))
    | .or s fs => paren l 40 ((s!" ∨{side s} ").intercalate (fs.map (fmt 40)))
    | .imp s a b => paren l 30 s!"{fmt 30 a} →{side s} {fmt 30 b}"
    | .exists x g => paren l 6 s!"∃{var x}. {fmt 6 g}"
    | .forall x g => paren l 6 s!"∀{var x}. {fmt 6 g}"
    | .prev i g => paren l 50 s!"●{interval i} {fmt 50 g}"
    | .next i g => paren l 50 s!"○{interval i} {fmt 50 g}"
    | .once i g => paren l 50 s!"⧫{interval i} {fmt 50 g}"
    | .eventually i g => paren l 50 s!"◊{interval i} {fmt 50 g}"
    | .historically i g => paren l 50 s!"■{interval i} {fmt 50 g}"
    | .always i g => paren l 50 s!"□{interval i} {fmt 50 g}"
    | .since s i a b => paren l 45 s!"{fmt 45 a} S{interval i}{side s} {fmt 45 b}"
    | .until s i a b => paren l 45 s!"{fmt 45 a} U{interval i}{side s} {fmt 45 b}"
    | .type g _ => paren l 0 (fmt 0 g)
    | .label s g => s!"\{\"{s}\"}\{{fmt 0 g}}"

/-! ### The warnings -/

def isTable : Option Switch → Bool
  | some (.once ..) | some (.prev ..) | some (.since ..) | some (.agg ..) | some (.top ..) => true
  | _ => false

def solTriggers : Sols → List Trigger
  | .possible xs => xs.flatMap fun (cs, _, _) => cs.map (·.trigger)
  | .impossible _ => []

def switchTriggers : Option Switch → List Trigger
  | some (.once _ t) | some (.prev _ t) | some (.now t) | some (.agg _ t) | some (.top _ t) => [t]
  | some (.since _ t1 t2) => [t1, t2]
  | none => []

/-- Every trigger of the result: of its solutions, and of its lets' solutions, switches and filter trigger. -/
def triggers (nf : NFormula) : List Trigger :=
  solTriggers nf.sols ++ nf.letMap.flatMap fun (_, d) =>
    solTriggers d.cauSols ++ solTriggers d.supSols ++ switchTriggers d.switchPos ++ switchTriggers d.switchNeg ++
      d.filterTrigger.toList

partial def cards : EF.Cx → List String
  | .one => []
  | .card s => [s]
  | .power c _ => cards c
  | .prod cs | .sum cs => cs.flatMap cards

/-- If `nf` was made by the pass with tables allowed: the tables that a trigger of `nf` uses as a guard and that
    `pg` scans, each once, in the order of the lets, with the text of its body. -/
def warnings (nf : NFormula) (pg : EF.Program) : List (String × String) :=
  -- only the pass with tables allowed warns; `mainReplay` keeps the context of the pass that made `nf`
  let second := match nf.mainReplay with | some ((_, allowTable, _), _, _) => allowTable | none => false
  if !second then [] else
  let guards := (triggers nf).flatMap (·.guardPredicates)
  let scanned := cards (EF.programComplexity pg)
  let names := (nf.letNames.filter fun n => guards.contains n && scanned.contains n).eraseDups
  names.filterMap fun n => (nf.letMap.find n).bind fun d =>
    if isTable d.switchPos then some (n, fmt 0 d.body) else none

/-- The text of the OCaml compiler, one line for each table. -/
def lines (nf : NFormula) (pg : EF.Program) : List String :=
  (warnings nf pg).map fun (n, b) => s!"WARNING: table {n} used as guard (body: {b})"

end TableGuards
end Efc
