import Efc.Lift
import trusted.Program.Compiler.Signature

/-!
  **A value for a quantifier** (`choose`): `EXISTS y. φ` that must be made true becomes `φ[t/y]` for a term `t`, and
  `FORALL y. φ` that must be made false likewise. This is the rule Ex^C of the paper, where `t` is 0. The new policy implies
  the old one, for every `t` (`Proof/New/Choose`); `zero` says which one is taken: 0, "" or 0.0.
  It is done where the compiler has no way of its own: where the policy needs the quantifier to be made true, or where
  nothing in `φ` binds `y`.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-! ## `φ[s/x]` -/

mutual
def Term.sub (x : String) (s : PTerm) : PTerm → PTerm
  | .var z => if z = x then s else .var z
  | .const c => .const c
  | .app f ts => .app f (Term.subs x s ts)
def Term.subs (x : String) (s : PTerm) : List PTerm → List PTerm
  | [] => []
  | t :: ts => Term.sub x s t :: Term.subs x s ts
end

/-- `φ` with the term `s` for the free variable `x`. Nothing if a quantifier binds a variable of `s`, or if `x` is a variable
    of an aggregation, or of `x = c` where `s` is no variable. -/
def sub (x : String) (s : PTerm) (φ : MFOTL) : Option MFOTL :=
  if !(fvL φ).contains x && aggOk φ then some φ else
  match φ with
  | .pred e ts => some (.pred e (Term.subs x s ts))
  | .eq (.app f ts) c => some (.eq (.app f (Term.subs x s ts)) c)
  | .eq (.var z) c => match s with | .var y => if z = x then some (.eq (.var y) c) else none | _ => none
  | .neg φ => (sub x s φ).map .neg
  | .note h φ => (sub x s φ).map (.note h)
  | .ex z φ => if z = x || (Term.varsL s).contains z then none else (sub x s φ).map (.ex z)
  | .prev i φ => (sub x s φ).map (.prev i)
  | .next i φ => (sub x s φ).map (.next i)
  | .and φ ψ => (sub x s φ).bind fun φ => (sub x s ψ).map (.and φ)
  | .since i φ ψ => (sub x s φ).bind fun φ => (sub x s ψ).map (.since i φ)
  | .«until» i φ ψ => (sub x s φ).bind fun φ => (sub x s ψ).map (.«until» i φ)
  | .letin e xs φ ψ => (sub x s ψ).map (.letin e xs φ)
  | .top | .eq .. | .agg .. => none

/-! ## The values -/

/-- The types of the arguments and of the result, where known. -/
abbrev Types := List (String × List (Option Ty) × Option Ty)

def types (sig : String) : Types :=
  let ty : TTT → Option Ty := fun | .const t => some t | _ => none
  match parseSig sig with
  | .error _ => []
  | .ok sg => sg.filterMap fun (k, e) => match e with
    | .pred p => some (k, p.argTtts.map (ty ·.2), none)
    | .func f => some (k, f.argTtts.map (ty ·.2), match f.retTtts with | [t] => ty t | _ => none)

def Term.ty (T : Types) : PTerm → Option Ty
  | .const (.Int _) => some .int
  | .const (.Str _) => some .str
  | .const (.Float _) => some .float
  | .app f _ => (T.lookup f).bind (·.2)
  | _ => none

mutual
def Term.tyOf (T : Types) (x : String) : PTerm → Option Ty
  | .app f ts => Term.tysOf T x (((T.lookup f).map (·.1)).getD []) (ts.findSome? (Term.ty T)) ts
  | _ => none
/-- `x` in the arguments `ts` of types `as`; an argument of any type has the type `d` of another one (`x < 1`). -/
def Term.tysOf (T : Types) (x : String) : List (Option Ty) → Option Ty → List PTerm → Option Ty
  | _, _, [] => none
  | as, d, t :: ts => (if t == .var x then (as.head?.getD none).or d else Term.tyOf T x t).or (Term.tysOf T x as.tail d ts)
end

/-- The type of the free variable `x` of the formula, as its first use tells. -/
def tyOf (T : Types) (x : String) : MFOTL → Option Ty
  | .pred e ts => Term.tysOf T x (((T.lookup e).map (·.1)).getD []) none ts
  | .eq (.var z) c => if z = x then Term.ty T (.const c) else none
  | .eq t _ => Term.tyOf T x t
  | .neg φ | .prev _ φ | .next _ φ | .note _ φ => tyOf T x φ
  | .ex z φ => if z = x then none else tyOf T x φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => (tyOf T x φ).or (tyOf T x ψ)
  | .letin e xs φ ψ => tyOf ((e, xs.map (tyOf T · φ), none) :: T) x ψ
  | .agg _ _ _ gs φ => if gs.contains x then tyOf T x φ else none
  | .top => none

/-- The value for `x` in `φ`: 0, "" or 0.0; nothing if the type is not known. -/
def zero (T : Types) (x : String) (φ : MFOTL) : Option PTerm :=
  (tyOf T x φ).map fun | .int => .const (.Int 0) | .str => .const (.Str "") | .float => .const (.Float 0)

/-! ## Where -/

/-- Can the tool make the formula true (`p`) or false without a value for a quantifier? (Only a guess, as `canBe`.) -/
def fit (C : List (String × Bool × Bool)) : Bool → MFOTL → Bool
  | p, .pred e _ => match C.lookup e with | some (c, s) => if p then c else s | none => false
  | p, .note _ φ | p, .next _ φ => fit C p φ
  | p, .ex _ φ => !p && fit C p φ
  | p, .neg φ => fit C (!p) φ
  -- one side is made false; the other one is only read, so it may not read the future
  | p, .and φ ψ => if p then fit C p φ && fit C p ψ else fit C p φ && noFuture ψ || fit C p ψ && noFuture φ
  | p, .since I φ ψ => if p then I.lo == 0 && fit C p ψ else fit C p φ && (I.lo != 0 || fit C p ψ)
  | p, .«until» _ _ ψ => fit C p ψ
  | p, .letin e _ φ ψ => fit ((e, fit C true φ, fit C false φ) :: C) p ψ
  | p, .top => p
  | _, .eq .. | _, .agg .. | _, .prev .. => false

/-- `φ` (`p`), or `NOT φ`, has a part that gives the values of `x`. -/
def binds (x : String) : Bool → MFOTL → Bool
  | p, .pred _ ts => p && ts.contains (.var x)
  | p, .eq t _ => p && t == .var x
  | p, .top => !p
  | p, .neg φ => binds x (!p) φ
  | p, .note _ φ | p, .next _ φ | p, .prev _ φ | p, .letin _ _ _ φ => binds x p φ
  | p, .ex z φ => z != x && binds x p φ
  | p, .and φ ψ => if p then binds x p φ || binds x p ψ else binds x p φ && binds x p ψ
  | p, .since _ _ ψ | p, .«until» _ _ ψ => p && binds x p ψ
  | p, .agg ys _ _ gs _ => p && (gs ++ ys).contains x

/-- If the formula is to be true (`p`) or false, then the names of `G` are only to be true, those of `H` only to be false. -/
def mono (G H : List String) : Bool → MFOTL → Bool
  | p, .pred e _ => (p || !G.contains e) && (!p || !H.contains e)
  | _, .top | _, .eq .. => true
  | p, .neg φ => mono G H (!p) φ
  | p, .note _ φ | p, .ex _ φ | p, .prev _ φ | p, .next _ φ => mono G H p φ
  | p, .and φ ψ | p, .since _ φ ψ | p, .«until» _ φ ψ => mono G H p φ && mono G H p ψ
  | _, .agg _ _ _ _ φ => (names φ).all fun q => !(G ++ H).contains q
  | p, .letin e _ φ ψ =>
    if (names φ).all fun q => !(G ++ H).contains q then mono G H p ψ
    else okName e && !(G ++ H).contains e && (mono G H true φ && mono (e :: G) H p ψ || mono G H false φ && mono G (e :: H) p ψ)

/-- Which side to enforce, by the note of an `AND`, `OR`, `IMPLIES`: the left (`true`), the right, or any. -/
def sideOf (h : String) : Option Bool :=
  let has := fun s => ["and", "or", "imp"].any fun w => (words [w, s]).isPrefixOf h
  if has "L" then some true else if has "R" then some false else none

/-- `φ` with `t` for `x`, or `φ₀` if that is not possible. -/
def put (t : Option PTerm) (x : String) (φ φ₀ : MFOTL) : MFOTL := (t.bind fun t => sub x t φ).getD φ₀

/-- What gives the term for a quantifier: from the types of the events, the variable and the formula. -/
abbrev Pick := Types → String → MFOTL → Option PTerm

/-- What a formula implies that says `EXISTS x. φ`, from `x` and `φ`. -/
abbrev Weak := String → MFOTL → Option MFOTL

/-- If `ψ` is to be true (`p`) or false: is the let `e` only to be true, or only to be false? -/
def way (e : String) (p : Bool) (ψ : MFOTL) : Option Bool :=
  if !okName e then none else if mono [e] [] p ψ then some true else if mono [] [e] p ψ then some false else none

/-- `φ`, which is to be true (`p`) or false, with values for quantifiers. `need`: the policy needs `φ` to be made so, and
    the tool has no way without a value. `s`: which side of an `AND` to take. `weak`: for an `EXISTS` that is only read and that
    nothing binds. -/
def values (pick : Pick) (weak : Weak) (C : List (String × Bool × Bool)) (T : Types) (s : Option Bool) (need p : Bool) : MFOTL → MFOTL
  | .note h (.ex x φ) =>
    let φ' := values pick weak C T none need p φ
    if p && (!binds x true φ || need && fit C true φ') then put (pick T x φ') x φ' (.note h (.ex x φ'))
    else if !p && !binds x true φ then (weak x φ').getD (.note h (.ex x φ'))
    else .note h (.ex x φ')
  | .note h (.neg (.ex x (.neg φ))) =>
    let φ' := values pick weak C T none need p φ
    if !p && (!binds x false φ || need && fit C false φ') then put (pick T x φ') x φ' (.note h (.neg (.ex x (.neg φ'))))
    else if p && !binds x false φ then ((weak x (nt φ')).map nt).getD (.note h (.neg (.ex x (.neg φ'))))
    else .note h (.neg (.ex x (.neg φ')))
  | .note h φ => .note h (values pick weak C T (sideOf h) need p φ)
  | .neg φ => .neg (values pick weak C T s need (!p) φ)
  | .ex x φ => .ex x (values pick weak C T none need p φ)
  | .prev i φ => .prev i (values pick weak C T none false p φ)
  | .next i φ => .next i (values pick weak C T none need p φ)
  | .and φ ψ =>
    let l := values pick weak C T none (need && !fit C p φ) p φ
    let r := values pick weak C T none (need && !fit C p ψ) p ψ
    if p then .and l r
    else if s != some false && fit C p l && (s == some true || noFuture ψ || !fit C p r) then .and l (values pick weak C T none false p ψ)
    else .and (values pick weak C T none false p φ) r
  | .since i φ ψ =>
    .since i (values pick weak C T none (need && !p && !fit C p φ) p φ) (values pick weak C T none (need && i.lo == 0 && !fit C p ψ) p ψ)
  | .«until» i φ ψ => .«until» i (values pick weak C T none false p φ) (values pick weak C T none need p ψ)
  | .letin e xs φ ψ =>
    let T' := (e, xs.map (tyOf T · φ), none) :: T
    match way e p ψ with
    | none => .letin e xs φ (values pick weak ((e, fit C true φ, fit C false φ) :: C) T' none need p ψ)
    | some q =>
      let φ' := values pick weak C T none (need && !fit C q φ) q φ
      let ψ' := values pick weak ((e, fit C true φ', fit C false φ') :: C) T' none need p ψ
      if fit ((e, fit C true φ, fit C false φ) :: C) p ψ' then .letin e xs (values pick weak C T none false q φ) ψ' else .letin e xs φ' ψ'
  | φ => φ

/-- `values` for a policy. An `ALWAYS` around it stays. -/
def chosen (pick : Pick) (weak : Weak) (C : List (String × Bool × Bool)) (T : Types) : MFOTL → MFOTL
  | .note h (.neg (.«until» ⟨0, none⟩ .top (.neg φ))) =>
    .note h (.neg (.«until» ⟨0, none⟩ .top (.neg (values pick weak C T none (!fit C true φ) true φ))))
  | φ => values pick weak C T none (!fit C true φ) true φ

/-- **A policy with values for quantifiers that implies `φ`**, if there is one. -/
def choose (pick : Pick) (C : List (String × Bool × Bool)) (T : Types) (φ : MFOTL) : Option MFOTL :=
  let ψ := chosen pick (fun _ _ => none) C T φ
  if !(fvL φ).isEmpty || ψ == φ then none else some ψ
end Efc.Pol
