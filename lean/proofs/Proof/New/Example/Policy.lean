import Efc.Pol
/-! The example `ALWAYS (A(x) IMPLIES B(x))`, with a causable `B`: see `Main.lean`. -/
namespace EnfflashVerified.New.Example
open Efc

def sigText : String := "A(x:int)\nB(x:int)+\n"
/-- The parser's tree of `ALWAYS (A(x) IMPLIES B(x))`, closed. -/
def tree : Efc.Formula :=
  let mk (g : Efc.Form String Unit) : Efc.Formula := .mk g ()
  mk (.always (.U (.second 0)) (mk (.forall "x" (mk (.imp .N (mk (.pred "A" [.var "x"])) (mk (.pred "B" [.var "x"])))))))

open Enf in
/-- The let `le`, only suppressed, with the clauses of its first solution. -/
def pickLet (recipes : List (String × LetRecipe)) (le : LetD) : TLet :=
  let lift (f : TF) : TF := ((fv f).filter (!(le.args.map (·.1)).contains ·)).foldr (fun x f => mkF (.exists x f)) f
  let (clauses, checks) := match le.supSols with
    | .possible ((cs, _, d) :: _) => (cs, letCheck recipes le.name false (some d))
    | _ => ([], [])
  { name := le.name, enftype := some Enftype.sup, args := le.args
    bodyPos := match le.switchPos with | some sw => lift (Switch.toFormula true sw) | none => le.body
    bodyNeg := le.switchNeg.map fun sw => lift (Switch.toFormula true sw)
    switchPos := le.switchPos, switchNeg := le.switchNeg, clauses, filterTrigger := le.filterTrigger, probeFilter := true, checks }

open Enf in
/-- What the extraction gives here (`Enf.trySolution`), without its questions to the solver: the first solution. -/
def pick (nf : NFormula) : Except String TNFormula :=
  match nf.sols with
  | .possible ((clauses, _, d) :: _) =>
    let letMap := nf.letMap.map fun (k, le) => (k, pickLet nf.recipes le)
    .ok { letNames := nf.letNames, letMap, clauses := clauses ++ (letMap.flatMap (·.2.clauses)).reverse
          mainCount := clauses.length, mainReplay := nf.mainReplay.map fun (c, m, f) => (c, m, f, d)
          letChecks := letMap.flatMap (·.2.checks)
          nowReplays := nf.nowReplays, tableReplays := nf.tableReplays, aggReplays := nf.aggReplays }
  | _ => .error "no solution"

/-- `ALWAYS (∀ x. A(x) IMPLIES B(x))`, as the parser writes it. -/
def policy : MFOTL :=
  .note "6:always1:U1:s1:0" (.always ⟨0, none⟩ (.note "3:all" (.all "x" (.note "3:imp1:N"
    (.imp (.note "4:pred" (.pred "A" [.var "x"])) (.note "4:pred" (.pred "B" [.var "x"])))))))

def sig : EnfflashVerified.Sig :=
  { events := [⟨"A", 1, false, false⟩, ⟨"B", 1, true, false⟩], text := sigText }

/-- The compiler's first attempt on the policy, with the extraction `pick`. -/
def run : Except String (List UInt8 × List UInt8) :=
  match Pol.compileOnceBy (m := Id) (compileWith (m := Id) pick none false) sig policy with
  | .error e => .error e
  | .ok (_, c) => .ok (c.program, c.tables)

end EnfflashVerified.New.Example
