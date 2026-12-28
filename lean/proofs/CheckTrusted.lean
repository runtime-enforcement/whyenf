/-
  **Is the trusted part complete?** (`lean/check-trusted.sh` runs this file.) It follows the definitions that the statements
  `Enforces` and `KeepsRunning` (`trusted/Spec/`, for policies) and `RunsEF` and `KeepsRunningEF` (`trusted/Ef/RunsEF.lean`, for
  `.ef` programs) depend on, and the theorems that prove them (`goals`). It fails if
  1. a statement uses a definition that is not in
     * `trusted/`,
     * the engine that Aeneas translates (`EnfflashCore/Extracted/Types.lean`, `Funs.lean`),
     * the compiler, which each statement enters only through the names given in `goals`, or
     * the libraries of Lean, Mathlib and Aeneas;
  2. a theorem of `goals` does not prove its statement, or uses other axioms than the three of Lean; the axioms of the
     theorems in `more`, whose statements are not in `trusted/`, are checked too;
  3. a definition in `trusted/` is used by no statement, except the abbreviations in `forWriting` and the definitions in
     `forPaper`, which only the paper's statements in `Theorems.lean` use, and the parts of `Source` in `partsOfSource`
     (the check prints both lists);
  4. the text for policies uses something of `trusted/Ef/` (which is about `.ef` programs only; formulas and what they
     mean are in `trusted/Spec/Mfotl.lean` and `Semantics.lean`, for both texts);
  5. `trusted/Spec/` names something of the translated engine that is not in `imported`;
  6. the program code of the compiler is not all in `trusted/`: what runs, from the functions that C can call to what the
     theorems speak of, except `exceptions`; or one of the lists for this check is out of date; or a statement uses a
     definition of `trusted/Program/`.
  Proofs inside definitions are not followed: Lean checks them, and they do not change what a definition says.
  `trusted/Ef/ReadEF.lean`, the reader of `.ef` files, is trusted but in no statement: of it, the imports are checked, and it is
  part of the program code in 6. Of `trusted/Program/`, what is not used is listed, and nothing more: rule 3 is not for it.
-/
import Proof.New.Final
import Proof.New.EfFeed
import Proof.New.RunsEF
import trusted.Ef.RunsEF
import trusted.Ef.ReadEF
import trusted.Program.Compiler.FFI

open Lean Elab Command

namespace CheckTrusted

/-- Our own code: all other modules must be of `libraries`. -/
def ours : List Name := [`trusted, `Efc, `EnfflashCore, `Paper, `Spec, `Proof]
def libraries : List Name := [`Init, `Std, `Lean, `Batteries, `Mathlib, `Aeneas, `AeneasMeta]
def engine : List Name := [`EnfflashCore.Extracted.Types, `EnfflashCore.Extracted.Funs]

/-- The statements about the tool, their proofs, and the only names of the compiler that each may use. (`none` in place of a
    proof would mark a statement not proved yet; there is none.) -/
def goals : List (Name × Option Name × List Name) :=
  [(``EnfflashVerified.Enforces, some ``EnfflashVerified.New.enforces, [``Efc.Pol.CompilesTo]),
   (``EnfflashVerified.KeepsRunning, some ``EnfflashVerified.New.keepsRunning, [``Efc.Pol.CompilesTo]),
   (``EnfflashVerified.EfNew.RunsEF, some ``EnfflashVerified.New.EfText.runsEF, [``EfRead.toSource, ``Efc.EfLoad.Loads, ``Efc.EF.Src.Source]),
   (``EnfflashVerified.EfNew.KeepsRunningEF, some ``EnfflashVerified.New.EfText.keepsRunningEF,
     [``EfRead.toSource, ``Efc.EfLoad.Loads, ``Efc.EF.Src.Source])]

/-- The statements for `.ef` programs. -/
def efGoals : List Name := [``EnfflashVerified.EfNew.RunsEF, ``EnfflashVerified.EfNew.KeepsRunningEF]


/-- What is proved of `Tool.feed` on `.ef` programs: not in `trusted/`, so only the axioms are checked. -/
def more : List Name := [``EnfflashVerified.New.ef_output, ``EnfflashVerified.New.ef_keepsRunning]

/-- What `trusted/Spec/` names of the translated engine: the tool, and its rows (`value.Value` abbreviates `Value` of
    `Spec/Values.lean`; `coll.Tuple` is the type of the instance for rows). -/
def imported : List Name :=
  [``enfflash_core.tool.Tool, ``enfflash_core.tool.Tool.start, ``enfflash_core.tool.Tool.feed, ``enfflash_core.tool.Tool.save,
   ``enfflash_core.tool.Tool.restore, ``enfflash_core.value.Row, ``enfflash_core.value.Row.Insts.Enfflash_coreCollTupleValue,
   ``enfflash_core.value.Value, ``enfflash_core.coll.Tuple]

/-- Abbreviations for writing a policy (`Spec/Mfotl.lean`, `Spec/Policy.lean`): in no statement. -/
def forWriting : List Name :=
  [``Draft.Formula.bot, ``Draft.Formula.or, ``Draft.Formula.imp, ``Draft.Formula.iff,
   ``Draft.Formula.all, ``Draft.Formula.once, ``EnfflashVerified.MFOTL.historically,
   ``Draft.Formula.eventually, ``Draft.Formula.always, ``EnfflashVerified.MFOTL.release,
   ``EnfflashVerified.MFOTL.trigger, ``EnfflashVerified.MFOTL.holds, ``EnfflashVerified.MFOTL.assign,
   ``EnfflashVerified.minutes, ``EnfflashVerified.hours, ``EnfflashVerified.days, ``EnfflashVerified.months, ``EnfflashVerified.years,
   ``EnfflashVerified.Term, ``EnfflashVerified.Interval]

/-- Definitions of `trusted/` that only the paper's statements in `Theorems.lean` use (no goal of this check): exempt from
    rule 3, and printed when the check runs. -/
def forPaper : List Name :=
  [``Draft.noTP, ``Draft.Formula.IsMFOTL, ``Draft.Formula.Always, ``Draft.Term.ArityOK, ``Draft.Formula.ArityOK,
   ``Draft.Atom.varsOf, ``Draft.Filter.Plain, ``Draft.Clause.Plain, ``Draft.Item.Plain, ``Draft.Program.Plain]

/-- The parts of `Source`, the type between `toSource` and the loader that the `.ef` statements name; the theorems hold for
    whatever value of it `toSource` gives. Exempt from rule 3, and printed when the check runs. -/
def partsOfSource : List Name :=
  [``Efc.EF.Src.FE, ``Efc.EF.Src.GP, ``Efc.EF.Src.TE, ``Efc.EF.Src.SrcItem, ``Efc.EF.Src.PA, ``Efc.EF.Src.EClause]

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.modules[i.toNat]!.module
  | none => .anonymous

/-- Trusted, but in no statement. -/
def reader : Name := `trusted.Ef.ReadEF

def isTrusted (m : Name) : Bool := m.getRoot == `trusted

/-- The modules that a statement must not use: the text for policies uses nothing of `trusted/Ef/`. -/
def foreign (goal m : Name) : Bool :=
  !efGoals.contains goal && (`trusted.Ef).isPrefixOf m

/-- What the definition `n` mentions. -/
def uses (ci : ConstantInfo) : List Name :=
  let l := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
  (match ci with | .inductInfo i => l ++ i.ctors.toArray | .ctorInfo c => l.push c.induct | .recInfo r => l ++ r.all.toArray | _ => l).toList

structure Found where
  seen : NameSet := {}
  bad : List (Name × Name × String) := []

/-- Follow the definitions in `todo` (each with the one that uses it), into the compiler only up to `entries`. -/
partial def follow (env : Environment) (entries : List Name) (todo : List (Name × Name)) (s : Found) : Found :=
  match todo with
  | [] => s
  | (n, from') :: rest =>
    if s.seen.contains n then follow env entries rest s else
    let s := { s with seen := s.seen.insert n }
    match env.find? n with
    | none => follow env entries rest { s with bad := (n, from', "unknown") :: s.bad }
    | some (.thmInfo _) => follow env entries rest s
    | some ci =>
      let m := moduleOf env n
      if entries.contains n then follow env entries rest s
      else if isTrusted m || engine.contains m then
        let s := match ci with
          | .axiomInfo _ => { s with bad := (n, from', "an axiom") :: s.bad }
          | _ => s
        follow env entries ((uses ci).map (·, n) ++ rest) s
      else if libraries.contains m.getRoot then follow env entries rest s
      else follow env entries rest { s with bad := (n, from', s!"in {m}") :: s.bad }

/-- The declarations that a person wrote, among those of a module. -/
def written (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  !n.isInternal && !ci.isTheorem && !ci.isCtor && !(env.isProjectionFn n) && !(isAuxRecursor env n) &&
    !(isNoConfusion env n) && (match ci with | .recInfo _ => false | _ => true)

/-- What `s` uses, for the count. Functions defined together are used if one of them is: their equations name the
    others. -/
def withEquations (s : NameSet) : CoreM NameSet := do
  let env ← getEnv
  let mut used := s
  let mut todo := s.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if isTrusted (moduleOf env n) && (env.find? n).any (written env n) then
      for e in (← Meta.MetaM.run' (Meta.getEqnsFor? n)).getD #[] do
        if let some c := (← getEnv).find? e then for u in c.type.getUsedConstants do
          unless used.contains u do used := used.insert u; todo := u :: todo
  return used

/-! ## The program code: is all of it in `trusted/`? -/

/-- Where the program code of the compiler must be: here, or among the files that `.ef` statements share with it. -/
def isProgram (m : Name) : Bool := (`trusted.Program).isPrefixOf m

/-- The functions of the compiler that the theorems speak of (`goals`): what they do is proved, so the check of the program
    code stops there. -/
def covered : List Name := [``Efc.Pol.compileFullWith, ``Efc.EfLoad.efLoad, ``Efc.EfLoad.sig, ``Efc.Encode.checked,
  ``EfRead.toSource]

/-- Parts of the result of `compileFullWith` that no theorem speaks of: the Python text. So these are program code too.
    Two more such parts are inside the compiler and cannot be separated from it, so this check does not see them:
    * the three lines of `EF.compile` (`Efc/Compile.lean`) that put the Python into the program: `pyPreamble`, `funDecls` and
      `tfunDecls`. They choose the text of the Python file and the table functions;
    * the labels of the rules for `--label`, made in many places of the compiler. -/
def besides : List Name := [``Efc.EF.funDecls, ``Efc.EF.tfunDecls]

/-- **The exceptions**: what the program code uses, though it is not in `trusted/`, each with its reason. -/
def exceptions : List (Name × String) :=
  let prints := "only prints; which policies are refused, and what runs, is decided elsewhere"
  let search := "searches how to enforce the policy; `compileFullWith` checks its result, and the theorems hold for any result"
  let unverified := "called here only for `--unverified`, which no theorem covers and which prints a warning"
  let type := "a type of the compiler; the program code reads only fields of its values, or hands them on"
  [(``Efc.Explain.explain, prints), (``Efc.TableGuards.lines, prints), (``Efc.complexityBytes, prints),
   (``Efc.compileExport, "nothing calls it"),
   (``Efc.Enf.extract, search),
   (``Efc.acSimplify, unverified), (``Efc.convertVars, unverified), (``Efc.typeFormula, unverified), (``Efc.lformula, unverified),
   (``Efc.instVarLikeTVar, unverified), (``Efc.Enf.enforce, unverified), (``Efc.EF.compileChecked, unverified),
   (``Efc.Load.load, unverified), (``Efc.Check.run, unverified), (``Efc.Check.stableOf, unverified),
   (``Efc.Fragment.Out, type), (``Efc.EF.Program, type), (``Efc.EF.RuleDef, type), (``Efc.Core.Loaded, type),
   (``Efc.TVar, type), (``Efc.TyFormula, type), (``Efc.LFormula, type), (``Efc.Enf.NFormula, type), (``Efc.Enf.TNFormula, type)]

/-- What the compiled code of `n` uses: as `uses`, with the code that Lean compiles for a `partial` function, and the code
    that `@[implemented_by]` puts in the place of a definition. -/
def usesCompiled (env : Environment) (n : Name) (ci : ConstantInfo) : List Name :=
  let r := Compiler.mkUnsafeRecName n
  uses ci ++ (if env.contains r then [r] else []) ++ (Compiler.getImplementedBy? env n).toList

/-- `n`, or a part of its name (`n` may be a field or a constructor), is in `l`. -/
partial def partOf (l : List Name) (n : Name) : Option Name :=
  if l.contains n then some n else if n.isAnonymous then none else partOf l n.getPrefix

/-- The definitions of ours that the compiled code of `todo` uses, each with one that uses it. Not beyond `stops`. -/
partial def followCode (env : Environment) (stops : List Name) : List (Name × Name) → NameMap Name → NameMap Name
  | [], s => s
  | (n, from') :: rest, s =>
    if s.contains n || !ours.contains (moduleOf env n).getRoot then followCode env stops rest s else
    match env.find? n with
    | none | some (.thmInfo _) => followCode env stops rest s
    | some ci =>
      let s := s.insert n from'
      if (partOf stops n).isSome then followCode env stops rest s
      else followCode env stops ((usesCompiled env n ci).map (·, n) ++ rest) s

/-- Checks the program code of the compiler, and prints what it is. `true`: something is wrong. -/
def checkProgram : CoreM Bool := do
  let env ← getEnv
  let mut failed := false
  -- the functions that C can call: all of ours with `@[export]`, so that a new one is not forgotten
  let mut roots := besides
  for (n, _) in env.constants.map₁.toList do
    if ours.contains (moduleOf env n).getRoot && (getExportNameFor? env n).isSome && !(exceptions.any (·.1 == n)) then
      roots := n :: roots
  let stops := covered ++ exceptions.map (·.1)
  let mut s := followCode env stops (roots.map (·, .anonymous)) {}
  for (n, from') in s.toList do   -- the compiled code of a `partial` function counts as the function
    if n == Compiler.mkUnsafeRecName n.getPrefix && !s.contains n.getPrefix then s := s.insert n.getPrefix from'
  let mut lines : Std.HashMap Name (Nat × Nat) := {}
  for (n, from') in s.toList do
    let m := moduleOf env n
    if (partOf stops n).isSome then continue
    if !isTrusted m then
      failed := true; logError m!"{n} ({m}) is program code that nobody proves, and it is not in trusted/; {from'} uses it"
    else if env.find? n |>.any (written env n) then if let some r ← findDeclarationRanges? n then
      let (k, l) := lines.getD m (0, 0)
      lines := lines.insert m (k + 1, l + r.range.endPos.line + 1 - r.range.pos.line)
  IO.println s!"The program code of the compiler, from {roots.filter (!besides.contains ·)}, and {besides}:"
  for (m, k, l) in lines.toArray.qsort (fun a b => a.1.lt b.1) do
    IO.println s!"  {m}: {k} definitions, {l} lines with their comments"
  -- the lists above must be right
  let entered := followCode env [] ((goals.flatMap (·.2.2)).map (·, .anonymous)) {}
  for n in covered do
    unless entered.contains n do failed := true; logError m!"no statement speaks of {n}, but `covered` has it"
    unless s.contains n do failed := true; logError m!"the program code does not use {n}, but `covered` has it"
  IO.println s!"It ends at what the theorems speak of: {covered}, and at these exceptions:"
  for (n, why) in exceptions do
    IO.println s!"  {n} ({moduleOf env n}): {why}"
    if isTrusted (moduleOf env n) then failed := true; logError m!"{n} is an exception, but it is in trusted/"
    unless s.contains n || (getExportNameFor? env n).isSome do
      failed := true; logError m!"the program code does not use {n}, but `exceptions` has it"
  -- what is in trusted/Program and not used (functions defined together count as used if one of them is)
  let used ← withEquations (s.toList.foldl (fun u (n, _) => u.insert n) {})
  let mut unused : List Name := []
  for (n, ci) in env.constants.map₁.toList do
    if isProgram (moduleOf env n) && written env n ci && !used.contains n then
      if (← findDeclarationRanges? n).isSome && !(← Meta.MetaM.run' (Meta.isInstance n)) &&
          !(← Meta.MetaM.run' (Meta.isInstance n.getPrefix)) then unused := n :: unused
  IO.println s!"In trusted/Program, but not used by this code: {unused}"
  return failed

run_cmd liftCoreM do
  let env ← getEnv
  let mut failed := false
  let mut perGoal : List (Name × NameSet) := []
  let mut lines : List String := []
  for (goal, proof?, entries) in goals do
    -- 1. what the statement uses
    let s := follow env entries [(goal, .anonymous)] {}
    for (n, f, why) in s.bad do
      failed := true
      logError m!"{n} ({why}) is not in the trusted part, and {f} uses it, for {goal}"
    -- 4. the text for policies uses nothing of `trusted/Ef/`
    for n in s.seen.toList do
      if foreign goal (moduleOf env n) || isProgram (moduleOf env n) then failed := true; logError m!"{goal} uses {n} of {moduleOf env n}"
    for entry in entries do
      unless s.seen.contains entry do failed := true; logError m!"{goal} does not use {entry}"
    -- 2. its proof
    match proof? with
    | none => lines := lines ++ [s!"{goal}: OPEN, not proved yet; enters the compiler at {entries}"]
    | some proof =>
      let some ci := env.find? proof | throwError "{proof} is missing"
      unless ci.isTheorem && ci.type == .const goal [] do failed := true; logError m!"{proof} does not prove {goal}"
      let ax ← collectAxioms proof
      lines := lines ++ [s!"{goal}: proved by {proof}, axioms {ax.toList}, enters the compiler at {entries}"]
    perGoal := perGoal ++ [(goal, ← withEquations s.seen)]
  for proof in goals.filterMap (·.2.1) ++ more do
    for a in ← collectAxioms proof do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do failed := true; logError m!"{proof} uses the axiom {a}"
  for proof in more do lines := lines ++ [s!"{proof}: axioms {(← collectAxioms proof).toList}, statement not in trusted/"]
  -- 3. for each file: its definitions, and how many of them each statement uses
  let mut files : Std.HashMap Name (Nat × List Nat) := {}
  let mut inReader := 0
  for (n, ci) in env.constants.map₁.toList do
    let m := moduleOf env n
    if isTrusted m && written env n ci then
      if let some r ← findDeclarationRanges? n then
        -- what `deriving` makes is an instance, or a function of one
        if (← Meta.MetaM.run' (Meta.isInstance n)) || (← Meta.MetaM.run' (Meta.isInstance n.getPrefix)) then continue
        if m == reader then inReader := inReader + 1; continue
        if isProgram m then continue
        let us := perGoal.map fun (_, s) => if s.contains n then 1 else 0
        let (k, l) := files.getD m (0, us.map fun _ => 0)
        files := files.insert m (k + 1, List.zipWith (· + ·) l us)
        if us.all (· == 0) != (forWriting.contains n || forPaper.contains n || partsOfSource.contains n) then
          failed := true
          logError m!"{n} ({m}, line {r.range.pos.line}) {if us.all (· == 0) then "is in trusted/, but no statement uses it"
            else "is used by a statement: it need not be in the list forWriting, forPaper or partsOfSource"}"
  IO.println s!"Used only by the paper's statements in Theorems.lean (`forPaper`, exempt from rule 3): {forPaper}"
  IO.println s!"The parts of `Source`, which the .ef statements name as an entry (`partsOfSource`, exempt from rule 3): {partsOfSource}"
  -- 5. what the texts name of the translated engine
  let named (p : Name) (s : NameSet) : NameSet := s.toList.foldl (init := {}) fun r n => match env.find? n with
    | some c => if p.isPrefixOf (moduleOf env n) && !c.isTheorem then (uses c).foldl (init := r) fun r u =>
        if engine.contains (moduleOf env u) && (env.find? u).any (written env u) then r.insert u else r else r
    | none => r
  for (goal, s) in perGoal do
    unless efGoals.contains goal do for u in (named `trusted.Spec s).toList do
      unless imported.contains u do failed := true; logError m!"{goal} names {u} of the translated engine, which is not in the list imported"
  let some i := env.getModuleIdx? reader | throwError "{reader} is missing"
  for d in env.header.moduleData[i.toNat]!.imports do
    unless isTrusted d.module || libraries.contains d.module.getRoot do
      failed := true; logError m!"{reader} imports {d.module}"
  -- 6. the program code
  if ← checkProgram then failed := true
  for l in lines do IO.println l
  IO.println s!"In trusted/ (how many definitions, and how many each of {goals.map (·.1)} uses):"
  for (m, k, l) in files.toList.mergeSort (fun a b => a.1.toString ≤ b.1.toString) do IO.println s!"  {m}: {k} {l}"
  IO.println s!"  {reader}: {inReader} definitions, trusted but in no statement: the reader of .ef files"
  for (goal, s) in perGoal do
    let all := s.toList.filter fun n => engine.contains (moduleOf env n) && (env.find? n).any (written env n)
    IO.println s!"{goal} reaches {all.length} definitions of the translated engine; it names these {(named `trusted s).toList.length}:"
    IO.println s!"  {(named `trusted s).toList}"
  let open_ := goals.filterMap fun (g, p, _) => if p.isNone then some g else none
  if failed then logError "FAILED" else
    IO.println s!"The trusted part is complete.{if open_.isEmpty then "" else s!" NOT PROVED YET: {open_}"}"

end CheckTrusted
