import Efc.Check
import Efc.Parser
import Efc.Typing
import Efc.Fragment
import Efc.First
import Efc.Encode
import Efc.TableGuards

/-! # The compiler as a library for the engine

`efc_compile` compiles a formula and gives the engine its program as bytes (`Core.Compiled`,
`trusted/Ef/Program.lean`), with the Python functions it calls; `Efc/FFI.lean` gives both to
`enfflash --formula …`, which links this library. -/

namespace Efc

structure Export where
  compiled : Core.Compiled
  pyPreamble : String
  funs : List EF.FunDecl
  tfuns : List EF.TFunDecl
  events : List EF.EventDecl
  /-- The events of the signature, with their types: enfflash refuses a log event of one of these
      names with another number of arguments. -/
  declared : List EF.EventDecl
  /-- For `--label`: the label of each rule, section by section, in the order of the engine's program
      (`Load.sectionList`); not used by the theorem. -/
  labels : List (List (Option String)) := []

/-- The verified mode's front: the formula `f` given (parsed, `Formula.init`), simplified
    (`simpFirst`) and typed into `f0` (`convertVars`, `typeFormula`), and its enforcement, for
    `Enf.extract`. -/
def verifiedFront (fs : Bool) (sg : Sig) (f : Formula) : Except String (TyFormula × Enf.NFormula) := do
  let f0 ← typeFormula sg (← convertVars (simpFirst f))
  let nf ← Enf.enforce sg Span.zero true (← lformula fs false f0)
  pure (f0, nf)

/-- **The program the verified mode runs**, given the extraction's result `t`: the checks of the
    end theorem (`../proofs/Proof/Glue.lean`) on `f` and `f0`, then `Fragment.build`. -/
def verifiedBuild (fs : Bool) (sg : Sig) (f : Formula) (f0 : TyFormula) (py : Option String)
    (t : Enf.TNFormula) : Except String Fragment.Out := do
  if !frontOk (simpFirst f) f0 then throw "convertVars and typeFormula are not an α-renaming"
  if !((fv f).isEmpty && F.secsOk f) then throw "the formula is not closed or has an interval not in seconds"
  if !(decide ((F.allVars f).length + (F.allVars f0).length < 4294967296)) then throw "too many variables"
  if !((fNames f).all (· ∈ fNames f0) && (fNames f0).all (· ∈ fNames f)) then
    throw "convertVars and typeFormula change the formula's names"
  if let some e := Fragment.why fs sg f0 py t then throw e
  let o ← Fragment.build fs sg f0 py t
  Check.run o.l (Check.stableOf sg o.l)
  pure o

/-- **What the verified mode runs**, with `extract` for the extraction (which is in `IO`): the program and its
    bytes. `compileExport` calls this function, and `Compiles` is about this function. -/
def compileWith {m : Type → Type} [Monad m] (extract : Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) : m (Except String (Fragment.Out × Core.Compiled)) :=
  match verifiedFront fs sg f with
  | .error e => pure (.error e)
  | .ok (f0, nf) => do
    match ← extract nf with
    | .error e => pure (.error e)
    | .ok t => pure (do
        let o ← verifiedBuild fs sg f f0 py t
        let c ← Encode.checked sg o.l
        pure (o, c))

/-- **The compiler can give `c` for the policy `f`**: with some result `t` of the extraction,
    which is not verified (`verifiedBuild` checks `t`). The tool runs `compileExport`, below. -/
def Compiles (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) (c : Core.Compiled) : Prop :=
  ∃ (t : Except String Enf.TNFormula) (o : Fragment.Out),
    compileWith (m := Id) (fun _ => t) py fs sg f = .ok (o, c)

/-- The labels of the rules of `pg`, section by section, as the loader orders them. -/
def ruleLabels (pg : EF.Program) : List (List (Option String)) :=
  pg.sections.flatten.map fun (_, is) => is.map fun i => (pg.rules[i]?.bind (·.label))

/-- The events that the signature `sig` declares (none if it does not parse). -/
def declaredOf (sig : String) : List EF.EventDecl :=
  match parseSig sig with
  | .ok sg => EF.eventDecls sg
  | .error _ => []

/-- Why the program `l` cannot run: a function that it calls, or a Python aggregation that it
    uses, has no definition in the Python file `py` (or no Python file was given), or the file
    defines the function with another number of parameters than the signature; or a built-in has
    no definition for its number of arguments. Functions that `l` does not call do not count. -/
def missingFunction (sig : String) (py : Option String) (l : Core.Loaded) : Option String :=
  match parseSig sig with
  | .error _ => none
  | .ok sg =>
    let bodies := match py with | some s => EF.parsePythonFunctions s | none => []
    let undefined (what n : String) := if py.isSome
      then s!"the {what} {n} is declared in the signature but not defined in the Python file (the tool looks for `def {n}(…)` in it)"
      else s!"the {what} {n} is declared in the signature, but no Python file was given (--func)"
    let call (n : String) : Option String := match sg.find? n with
      | some (.func f) => match f.kind with
        | .External => match bodies.find n with
          | none => some (undefined "function" n)
          | some (ps, _) => if ps.length != f.arity then
              some s!"the function {n} has {ps.length} parameter(s) in the Python file, but the signature declares {f.arity}"
            else none
        | .Builtin => if (EF.builtinToPython n (f.argTtts.map (·.1))).isNone then
            some s!"the built-in function {n} has no definition for {f.arity} argument(s)" else none
        | _ => none
      | _ => none
    let op : Core.Operator → Option String
      | .python n => if (bodies.find n).isNone then some (undefined "aggregation function" n) else none
      | .builtin _ => none
    l.calls.findSome? call <|> l.operators.findSome? op

/-- The verified compilation that `compileExportWith` runs: with the extraction, the Python file, `--fix-since`, the
    signature (parsed, and its text) and the policy. -/
abbrev Verified := (Enf.NFormula → IO (Except String Enf.TNFormula)) → Option String → Bool → Sig → String → Formula →
  IO (Except String (Fragment.Out × Core.Compiled))

/-- Compile `formula` with the signature `sig` and the Python file `py` (if `hasPy`). In the
    verified fragment, the program is `vc`'s: the binary's is `Pol.compileFullWith`'s, that is `compileToWith`'s
    (`FFI.lean`), the one the end theorem covers. Outside it, the policy is refused with the reason, unless `unverified`: then the OCaml mode's program,
    which no theorem covers, with a warning on stderr. -/
def compileExportWith (vc : Verified) (formula sig py : String) (hasPy fixSince unverified : UInt8) :
    IO (Except String Export) := do
  let pyo := if hasPy != 0 then some py else none
  let fs := fixSince != 0
  -- the extraction's input, kept for the table-guard warnings; the extraction gives exactly `Enf.extract`'s result
  let seen ← IO.mkRef (none : Option Enf.NFormula)
  let verified ← match (do pure (← parseSig sig, ← parseFormula formula >>= Formula.init)) with
    | .error e => pure (.error e)
    | .ok (sg, f) => vc (fun nf => do seen.set (some nf); (Enf.extract sg nf).run) pyo fs sg sig f
  let why ← match verified with
    | .ok (o, c) =>
      if let some e := missingFunction sig pyo o.l then return .error e
      if (← IO.getEnv "EFC_REPORT").isSome then IO.eprintln "in the verified fragment: yes"
      if let some nf ← seen.get then (TableGuards.lines nf o.pg).forM IO.eprintln
      return .ok { compiled := c, pyPreamble := o.pg.pyPreamble, funs := o.pg.funDecls,
                   tfuns := o.pg.tfunDecls, events := o.pg.eventDecls,
                   declared := declaredOf sig, labels := ruleLabels o.pg }
    | .error e =>
      if unverified == 0 then
        return .error s!"the policy is not in the verified fragment ({e}); refused \
          (--unverified runs a program that no theorem covers)"
      pure e
  -- `unverified`: the OCaml mode's program; the warning only if there is one (otherwise the error says why)
  let warn (x : Export) : IO (Except String Export) := do
    IO.eprintln s!"warning: not in the verified fragment ({why}); running the unverified program, \
      which no theorem covers"
    return .ok x
  let nf := (do
    let sg ← parseSig sig
    let lf ← lformula fs true
      (← typeFormula sg (← parseFormula formula >>= Formula.init >>= fun f => convertVars (acSimplify f)))
    let nf ← Enf.enforce sg Span.zero true lf
    pure (sg, nf))
  match nf with
  | .error e => return .error e
  | .ok (sg, nf) =>
    match ← (Enf.extract sg nf).run with
    | .error e => return .error e
    | .ok t =>
      let r : Except String (Export × EF.Program) := (do
        let pg ← EF.compileChecked sg pyo t
        let l ← Load.load pg
        -- what the proof of the engine assumes (lean/proofs/Proof)
        Check.run l (Check.stableOf sg l)
        if let some e := missingFunction sig pyo l then throw e
        let c ← Encode.checked sg l
        let x : Export := { compiled := c, pyPreamble := pg.pyPreamble, funs := pg.funDecls, tfuns := pg.tfunDecls,
                            events := pg.eventDecls, declared := declaredOf sig, labels := ruleLabels pg }
        pure (x, pg))
      match r with
      | .ok (x, pg) => let r ← warn x; (TableGuards.lines nf pg).forM IO.eprintln; return r
      | .error e' => return .error e'

/-- **What `efc` runs** (and `compileExport` names it for C): `compileWith`. -/
@[export efc_compile]
def compileExport (formula sig py : String) (hasPy fixSince unverified : UInt8) : IO (Except String Export) :=
  compileExportWith (fun ex pyo fs sg _ f => compileWith ex pyo fs sg f) formula sig py hasPy fixSince unverified

end Efc
