/-
  **Is the trusted part complete?** (`lean/check-trusted.sh` runs this file.) It follows the definitions that
  the statements `Enforces` and `RunsEF` depend on, and fails if one of them is not in
  * `trusted/`,
  * the engine that Aeneas translates (`EnfflashCore/Extracted/Types.lean`, `Funs.lean`),
  * the compiler, which is entered only through `Efc.Compiles` for policies and `Efc.EfLoad.Loads` for `.ef` programs,
    or
  * the libraries of Lean, Mathlib and Aeneas.
  It also fails if a definition in `trusted/` is not used by the statements, if `enforces` does not prove
  `Enforces` or `runsEF` does not prove `RunsEF`, or if a proof uses other axioms than the three of Lean. The last two
  are also checked of a third theorem, `enforces_traces` (`EnforcesTraces`, `Spec/Algorithm.lean`). Proofs inside
  definitions are not followed: Lean checks them, and they do not change what a definition says.
  `trusted/ReadEF.lean`, the reader of `.ef` files, is trusted but in no statement: of it, only the imports are checked.

  `trusted/Spec/` is a **draft**: a new text for policies, `Policy.lean`, `Values.lean` and `Tool.lean`, with the theorems `Enforces` and
  `KeepsRunning` (in `EnfflashVerified`, not in `EnfflashVerified.Named` as those above). The same is checked of it, apart
  from the above: the compiler is entered only through `Efc.Pol.CompilesTo`, and `New.enforces` and `New.keepsRunning` must
  prove the two statements. Its definitions that no statement uses are listed (the parser needs some of them). A definition
  in the rest of `trusted/` may also be used by these two statements alone; such definitions are listed.
-/
import Proof.Named.Tool.Final
import Proof.Named.Tool.Traces
import Proof.Named.EfFinal
import trusted.ReadEF
import Proof.New.Final

open Lean Elab Command

namespace CheckTrusted

/-- Our own code: all other modules must be of `libraries`. -/
def ours : List Name := [`trusted, `Efc, `EnfflashCore, `Paper, `Spec, `Proof]
def libraries : List Name := [`Init, `Std, `Lean, `Batteries, `Mathlib, `Aeneas, `AeneasMeta]
def engine : List Name := [`EnfflashCore.Extracted.Types, `EnfflashCore.Extracted.Funs]
def compiler : List Name := [``Efc.Compiles, ``Efc.EfLoad.Loads, ``Efc.Pol.CompilesTo]

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Trusted, but in no statement. -/
def reader : Name := `trusted.ReadEF

def isTrusted (m : Name) : Bool := m.getRoot == `trusted

/-- The new text, a draft. -/
def isDraft (m : Name) : Bool := (`trusted.Spec).isPrefixOf m

/-- What the definition `n` mentions. -/
def uses (ci : ConstantInfo) : List Name :=
  let l := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
  (match ci with | .inductInfo i => l ++ i.ctors.toArray | .ctorInfo c => l.push c.induct | .recInfo r => l ++ r.all.toArray | _ => l).toList

structure Found where
  seen : NameSet := {}
  bad : List (Name × Name × String) := []

partial def follow (env : Environment) (todo : List (Name × Name)) (s : Found) : Found :=
  match todo with
  | [] => s
  | (n, from') :: rest =>
    if s.seen.contains n then follow env rest s else
    let s := { s with seen := s.seen.insert n }
    match env.find? n with
    | none => follow env rest { s with bad := (n, from', "unknown") :: s.bad }
    | some (.thmInfo _) => follow env rest s
    | some ci =>
      let m := moduleOf env n
      if compiler.contains n then follow env rest s
      else if isTrusted m || engine.contains m then
        let s := match ci with
          | .axiomInfo _ => { s with bad := (n, from', "an axiom") :: s.bad }
          | _ => s
        follow env ((uses ci).map (·, n) ++ rest) s
      else if libraries.contains m.getRoot then follow env rest s
      else follow env rest { s with bad := (n, from', s!"in {m}") :: s.bad }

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

run_cmd liftCoreM do
  let env ← getEnv
  let goal := ``EnfflashVerified.Named.Enforces
  let proof := ``EnfflashVerified.Named.enforces
  let s := follow env [(goal, .anonymous), (``EnfflashVerified.Named.RunsEF, .anonymous)] {}
  let mut failed := false
  for (n, f, why) in s.bad do
    failed := true
    logError m!"{n} ({why}) is not in the trusted part, and {f} uses it"
  -- the draft: what its two statements use, apart from the statements above, which must not use it
  let drafts := [``EnfflashVerified.Enforces, ``EnfflashVerified.KeepsRunning]
  let d := follow env (drafts.map (·, .anonymous)) {}
  for (n, f, why) in d.bad do
    failed := true
    logError m!"{n} ({why}) is not in the trusted part, and {f} (draft) uses it"
  for n in s.seen.toList do
    if isDraft (moduleOf env n) then failed := true; logError m!"{n} is of the draft, and Enforces or RunsEF uses it"
  let draftUsed ← withEquations d.seen
  let mut draftFiles : Std.HashMap Name (Nat × List Name) := {}
  -- what is in trusted/ and not needed
  let used ← withEquations s.seen
  let forPolicies ← withEquations (follow env [(goal, .anonymous)] {}).seen
  let forEF ← withEquations (follow env [(``EnfflashVerified.Named.RunsEF, .anonymous)] {}).seen
  -- for each file: its definitions, those that `Enforces` uses, and those that `RunsEF` uses
  let mut files : Std.HashMap Name (Nat × Nat × Nat) := {}
  let mut inReader := 0
  let mut onlyDraft : List Name := []
  for (n, ci) in env.constants.map₁.toList do
    let m := moduleOf env n
    if isTrusted m && written env n ci then
      if let some r ← findDeclarationRanges? n then
        -- what `deriving` makes is an instance, or a function of one
        if (← Meta.MetaM.run' (Meta.isInstance n)) || (← Meta.MetaM.run' (Meta.isInstance n.getPrefix)) then continue
        if m == reader then inReader := inReader + 1
        else if isDraft m then
          let (k, l) := draftFiles.getD m (0, [])
          draftFiles := draftFiles.insert m (if draftUsed.contains n then (k + 1, l) else (k, n :: l))
        else if used.contains n then
          let (k, a, b) := files.getD m (0, 0, 0)
          files := files.insert m (k + 1, a + (if forPolicies.contains n then 1 else 0), b + (if forEF.contains n then 1 else 0))
        else if draftUsed.contains n then onlyDraft := n :: onlyDraft
        else
          failed := true; logError m!"{n} ({m}, line {r.range.pos.line}) is in trusted/, but the statement does not use it"
  let mut axs : List (Name × List Name) := []
  for (proof, goal) in [(proof, goal), (``EnfflashVerified.Named.EfProof.runsEF, ``EnfflashVerified.Named.RunsEF),
      (``EnfflashVerified.Named.enforces_traces, ``EnfflashVerified.Named.EnforcesTraces),
      (``EnfflashVerified.New.enforces, ``EnfflashVerified.Enforces),
      (``EnfflashVerified.New.keepsRunning, ``EnfflashVerified.KeepsRunning)] do
    let some ci := env.find? proof | throwError "{proof} is missing"
    unless ci.isTheorem && ci.type == .const goal [] do failed := true; logError m!"{proof} does not prove {goal}"
    let ax ← collectAxioms proof
    for a in ax do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do failed := true; logError m!"{proof} uses the axiom {a}"
    axs := axs ++ [(proof, ax.toList)]
  let mut direct : NameSet := {}
  for n in s.seen.toList do
    if isTrusted (moduleOf env n) then
      if let some c := env.find? n then
        unless c.isTheorem do for u in uses c do
          if engine.contains (moduleOf env u) && (env.find? u).any (written env u) then direct := direct.insert u
  let all := s.seen.toList.filter fun n => engine.contains (moduleOf env n) && (env.find? n).any (written env n)
  let some i := env.getModuleIdx? reader | throwError "{reader} is missing"
  for d in env.header.moduleData[i.toNat]!.imports do
    unless isTrusted d.module || libraries.contains d.module.getRoot do
      failed := true; logError m!"{reader} imports {d.module}"
  IO.println "In trusted/, all used by a statement (how many Enforces and RunsEF use):"
  for (m, k, a, b) in files.toList do IO.println s!"  {m}: {k} definitions ({a}, {b})"
  IO.println s!"  {reader}: {inReader} definitions, trusted but in no statement: the reader of .ef files"
  IO.println "The draft, in trusted/Spec/ (for its theorems Enforces and KeepsRunning):"
  for (m, k, l) in draftFiles.toList do
    IO.println s!"  {m}: {k} definitions used{if l.isEmpty then "" else s!"; not used by the two statements: {l}"}"
  let mut others : Std.HashMap Name (List Name) := {}
  for n in d.seen.toList do
    let m := moduleOf env n
    if isTrusted m && !isDraft m && (env.find? n).any (written env n) then others := others.insert m (n :: others.getD m [])
  for (m, l) in others.toList do
    IO.println s!"  it also uses of {m}: {if l.length ≤ 5 then toString l else s!"{l.length} definitions"}"
  IO.println s!"  of these, only the draft uses: {onlyDraft}"
  let named := (d.seen.toList.filter fun n => isDraft (moduleOf env n)).flatMap fun n =>
    ((env.find? n).map uses).getD [] |>.filter fun u =>
      (engine.contains (moduleOf env u) || compiler.contains u) && (env.find? u).any (written env u)
  IO.println s!"  outside trusted/ it names: {named.eraseDups}"
  IO.println "Outside trusted/:"
  for n in s.seen.toList do if compiler.contains n then IO.println s!"  {n} ({moduleOf env n}), not followed further"
  IO.println s!"  the translated engine: {all.length} definitions; trusted/ names these {direct.toList.length}:"
  for n in direct.toList do IO.println s!"    {n}"
  for (p, ax) in axs do IO.println s!"axioms of {p}: {ax}"
  IO.println (if failed then "FAILED" else "The trusted part is complete.")

end CheckTrusted
