import Proof.New.Example.Copy
/-! Evaluation in the kernel: where it stops, and values written out. -/
open Lean Meta
namespace EnfflashVerified.New.Example.Copy

def kw (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok e => return e
  | .error ex => throwError "kernel: {ex.toMessageData {}}"

/-- The application at which the evaluation of `e` stops. -/
partial def stuck (e : Expr) : MetaM Expr := do
  let e ← kw e
  let f := e.getAppFn
  match f with
  | .proj _ _ b => stuck b
  | .const c _ =>
    match (← getEnv).find? c with
    | some (.recInfo r) => match e.getAppArgs[r.getMajorIdx]? with
      | some m => stuck m
      | none => return e
    | some (.quotInfo _) => match e.getAppArgs.back? with
      | some m => if c == ``Quot.lift then stuck e.getAppArgs[5]! else stuck m
      | none => return e
    | some (.ctorInfo _) => return e
    | _ =>
      -- arithmetic on literals: one of the arguments
      if [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
          ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow, ``Nat.log2, ``Nat.gcd].contains c then
        for a in e.getAppArgs do
          let a ← stuck a
          unless a.isRawNatLit do return a
      return e
  | _ => return e

/-- `e` written out: constructors, numbers and texts; or where its evaluation stops. -/
partial def norm (e : Expr) : ExceptT Expr MetaM Expr := do
  let t ← kw (← inferType e)
  if t.isConstOf ``String then
    let b ← norm (.app (.const ``String.toList []) e)
    let mut s := ""
    let mut l := b
    repeat
      match l.getAppFnArgs with
      | (``List.cons, #[_, c, r]) =>
        let some k ← pure (c.appArg!.rawNatLit?) | throwError "char {c}"
        s := s.push (Char.ofNat k); l := r
      | (``List.nil, _) => break
      | _ => throwError "text {b}"
    return mkStrLit s
  if t.isConstOf ``Char then
    return .app (.const ``Char.ofNat []) (← kw (.app (.const ``Char.toNat []) e))
  if t.isConstOf ``UInt8 then
    return .app (.const ``UInt8.ofNat []) (← kw (.app (.const ``UInt8.toNat []) e))
  if t.isConstOf ``UInt64 then
    return .app (.const ``UInt64.ofNat []) (← kw (.app (.const ``UInt64.toNat []) e))
  if t.isConstOf ``Float then throwError "a float"
  let e ← kw e
  if e.isRawNatLit then return mkNatLit e.rawNatLit?.get!
  match e with
  | .lam .. | .forallE .. | .sort _ => return e
  | _ =>
  let f := e.getAppFn
  let .const c _ := f | throwThe Expr (← stuck e)
  let some (.ctorInfo i) := (← getEnv).find? c | throwThe Expr (← stuck e)
  if c == ``Nat.zero then return mkNatLit 0
  if c == ``Nat.succ then
    let n ← norm e.appArg!
    return mkNatLit (n.nat?.get! + 1)
  let mut as := e.getAppArgs
  for j in [i.numParams:as.size] do
    let a := as[j]!
    unless ← Meta.isProof a <||> Meta.isType a do as := as.set! j (← norm a)
  return mkAppN f as

end EnfflashVerified.New.Example.Copy

open EnfflashVerified.New.Example.Copy in
/-- The terms on the way to where the evaluation stops. -/
partial def EnfflashVerified.New.Example.Copy.trail (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e' ← kw e
  let acc := acc.push e
  match e'.getAppFn with
  | .proj _ _ b => trail b acc
  | .const c _ => match (← getEnv).find? c with
    | some (.recInfo r) => match e'.getAppArgs[r.getMajorIdx]? with
      | some m => trail m acc
      | none => return acc.push e'
    | some (.quotInfo _) => if c == ``Quot.lift then trail e'.getAppArgs[5]! acc else return acc.push e'
    | _ => return acc.push e'
  | _ => return acc.push e'
