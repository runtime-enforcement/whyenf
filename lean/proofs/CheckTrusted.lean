/-
  **Is the trusted part complete?** (`lean/check-trusted.sh` runs this file.) It follows the definitions that
  the statement `Enforces` depends on, and fails if one of them is not in
  * `trusted/`,
  * the engine that Aeneas translates (`EnfflashCore/Extracted/Types.lean`, `Funs.lean`),
  * the compiler, which is entered only through `Efc.Compiles`, or
  * the libraries of Lean, Mathlib and Aeneas.
  It also fails if a definition in `trusted/` is not used by the statement, if `enforces` does not prove
  `Enforces`, or if its proof uses other axioms than the three of Lean. The last two are also checked of the second
  theorem, `enforces_traces` (`EnforcesTraces`, `Spec/Algorithm.lean`). Proofs inside definitions are
  not followed: Lean checks them, and they do not change what a definition says.
-/
import Proof.Named.Tool.Final

open Lean Elab Command

namespace CheckTrusted

/-- Our own code: all other modules must be of `libraries`. -/
def ours : List Name := [`trusted, `Efc, `EnfflashCore, `Paper, `Spec, `Proof]
def libraries : List Name := [`Init, `Std, `Lean, `Batteries, `Mathlib, `Aeneas, `AeneasMeta]
def engine : List Name := [`EnfflashCore.Extracted.Types, `EnfflashCore.Extracted.Funs]
def compiler : List Name := [``Efc.Compiles]

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def isTrusted (m : Name) : Bool := m.getRoot == `trusted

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

run_cmd liftCoreM do
  let env ← getEnv
  let goal := ``EnfflashVerified.Named.Enforces
  let proof := ``EnfflashVerified.Named.enforces
  let s := follow env [(goal, .anonymous)] {}
  let mut failed := false
  for (n, f, why) in s.bad do
    failed := true
    logError m!"{n} ({why}) is not in the trusted part, and {f} uses it"
  -- what is in trusted/ and not needed. Functions defined together are used if one of them is: their
  -- equations name the others.
  let mut used := s.seen
  let mut todo := s.seen.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if isTrusted (moduleOf env n) && (env.find? n).any (written env n) then
      for e in (← Meta.MetaM.run' (Meta.getEqnsFor? n)).getD #[] do
        if let some c := (← getEnv).find? e then for u in c.type.getUsedConstants do
          unless used.contains u do used := used.insert u; todo := u :: todo
  let mut files : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.map₁.toList do
    let m := moduleOf env n
    if isTrusted m && written env n ci then
      if let some r ← findDeclarationRanges? n then
        -- what `deriving` makes is an instance, or a function of one
        if (← Meta.MetaM.run' (Meta.isInstance n)) || (← Meta.MetaM.run' (Meta.isInstance n.getPrefix)) then continue
        if used.contains n then files := files.insert m (files.getD m 0 + 1)
        else
          failed := true; logError m!"{n} ({m}, line {r.range.pos.line}) is in trusted/, but the statement does not use it"
  let mut axs : List (Name × List Name) := []
  for (proof, goal) in [(proof, goal), (``EnfflashVerified.Named.enforces_traces, ``EnfflashVerified.Named.EnforcesTraces)] do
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
  IO.println "In trusted/, all used by the statement:"
  for (m, k) in files.toList do IO.println s!"  {m}: {k} definitions"
  IO.println "Outside trusted/:"
  for n in s.seen.toList do if compiler.contains n then IO.println s!"  {n} ({moduleOf env n}), not followed further"
  IO.println s!"  the translated engine: {all.length} definitions; trusted/ names these {direct.toList.length}:"
  for n in direct.toList do IO.println s!"    {n}"
  for (p, ax) in axs do IO.println s!"axioms of {p}: {ax}"
  IO.println (if failed then "FAILED" else "The trusted part is complete.")

end CheckTrusted
