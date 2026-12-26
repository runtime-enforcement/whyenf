import Proof.New.Example.Policy
import Lean
/-! Copies of definitions with their `partial` functions as a parameter. A `Key` is a constant with its type and instance
arguments; the copy of a definition takes the operations `Ops` and uses the copies of what it uses. -/
open Lean Meta

namespace EnfflashVerified.New.Example.Copy

structure Key where
  c : Name
  us : List Level
  args : List Expr
  deriving BEq, Hashable, Inhabited

structure St where
  dep : Std.HashMap Name Bool := {}
  done : Std.HashMap Key Name := {}
  ops : Array (Key × Expr) := #[]
  n : Nat := 0

structure Ctx where
  /-- the opaque constants, and the field for a key; which arguments of the key it takes (`none` to collect them) -/
  opaques : NameSet
  field : Key → Option (Name × List Nat)
  opsType : Expr
  pre : Name
  dry : Bool

abbrev CM := ReaderT Ctx (StateRefT St MetaM)

def isU (n : Name) : Bool := n matches .str _ "_unsafe_rec"
def strip (n : Name) : Name := if isU n then n.getPrefix else n

partial def dep (c : Name) : CM Bool := do
  if (← read).opaques.contains (strip c) then return true
  if let some b := (← get).dep[c]? then return b
  modify fun s => { s with dep := s.dep.insert c false }
  let some i := (← getEnv).find? c | return false
  let vs := match i with
    | .defnInfo v => v.value.getUsedConstants ++ v.type.getUsedConstants
    | .thmInfo v => v.type.getUsedConstants
    | _ => #[]
  let mut r := false
  for d in vs do if ← dep d then r := true; break
  modify fun s => { s with dep := s.dep.insert c r }
  return r

/-- How many of the first arguments are types or instances, and closed. -/
def specs (type : Expr) (args : Array Expr) : Nat := Id.run do
  let mut t := type
  let mut k := 0
  for a in args do
    match t with
    | .forallE _ d b bi =>
      if (d.getForallBody.isSort || bi.isInstImplicit) && !a.hasLooseBVars && !a.hasFVar then k := k + 1; t := b else return k
    | _ => return k
  return k

mutual
partial def go (ops : Expr) (e : Expr) : CM Expr := do
  match e with
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .const c us := f then
      if ← dep c then
        let i ← getConstInfo c
        let k := specs i.type args
        let r ← read
        if r.opaques.contains c && (r.field ⟨c, us, (args.extract 0 k).toList⟩).isNone then
          logInfo m!"left: {mkAppN f (args.extract 0 k)}"
          return mkAppN f (← args.mapM (go ops))
        let h ← copy ⟨c, us, (args.extract 0 k).toList⟩
        let keep := if r.opaques.contains c then ((r.field ⟨c, us, (args.extract 0 k).toList⟩).map (·.2)).getD [] else []
        return mkAppN (.app h ops) (← ((keep.map (args[·]!)).toArray ++ args.extract k args.size).mapM (go ops))
    return mkAppN (← if f.isConst then pure f else go ops f) (← args.mapM (go ops))
  | .lam n d b bi => return .lam n (← go ops d) (← go (ops) b) bi
  | .forallE n d b bi => return .forallE n (← go ops d) (← go ops b) bi
  | .letE n t v b nd => return .letE n (← go ops t) (← go ops v) (← go ops b) nd
  | .mdata _ b => go ops b
  | .proj s i b => return .proj s i (← go ops b)
  | _ => return e

partial def copy (k : Key) : CM Expr := do
  if let some n := (← get).done[k]? then return .const n []
  if (← read).opaques.contains (strip k.c) then
    let k' := { k with c := strip k.c }
    match (← read).field k' with
    | some (f, _) => return .const f []
    | none =>
      let e := mkAppN (.const k'.c k.us) k.args.toArray
      unless (← get).ops.any (·.1 == k') do modify fun s => { s with ops := s.ops.push (k', e) }
      return .const k'.c k.us
  let n := (← read).pre ++ (k.c.appendIndexAfter (← get).n)
  modify fun s => { s with n := s.n + 1, done := s.done.insert k n }
  let i ← getConstInfo k.c
  let inst (e : Expr) := e.instantiateLevelParams i.levelParams k.us
  let some v := i.value? (allowOpaque := true) | throwError "no value {k.c}"
  -- the operations are a free variable while copying
  let ops := .fvar ⟨`ops⟩
  let v ← go ops ((inst v).beta k.args.toArray)
  let t ← go ops ((← instantiateForall (inst i.type) k.args.toArray))
  if !(← read).dry then
    let ab (e : Expr) := e.abstract #[ops]
    let v := .lam `ops (← read).opsType (ab v) .default
    let t := .forallE `ops (← read).opsType (ab t) .default
    let d := match i with
      | .thmInfo _ => .thmDecl { name := n, levelParams := [], type := t, value := v }
      | _ => .defnDecl { name := n, levelParams := [], type := t, value := v, safety := .safe,
                         hints := match i with | .defnInfo d => d.hints | _ => .abbrev }
    match (← getEnv).addDeclCore 0 d none with
    | .ok env => setEnv env
    | .error ex => throwError "copy of {k.c}: {ex.toMessageData {}}"
  return .const n []
end

end EnfflashVerified.New.Example.Copy
