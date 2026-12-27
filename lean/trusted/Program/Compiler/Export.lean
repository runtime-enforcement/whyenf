/-
  **The compiler as a library for the engine**: `compileExportWith` parses the policy and the signature, runs the compiler
  (`vc`: in the binary, that of the theorem, see `FFI.lean`) and gives its result (`Export`, `Blocks.lean`), with the Python
  functions that the program calls. The part of `--unverified` runs only with this option; no theorem covers it.
-/
import trusted.Program.Compiler.Parser
import trusted.Program.Compiler.Blocks
import Efc.Export
import Efc.TableGuards

namespace Efc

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

end Efc
