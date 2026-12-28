import Efc.LetNames

/-!
  **A policy that reads the future, made stronger so that it does not** (`sharpen`).

  A part `E = EVENTUALLY[0,b] e` that is only read is true or false now. For each of the two cases there is one form of the
  policy, in which `E` is replaced by `e` or `TRUE`, or by a bound where neither is right; the new policy is all the forms
  together. `go` gives nothing where no rule applies. The proof (`Proof/New/Sharpen`) has the rules one by one.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

deriving instance BEq for EnfflashVerified.Const

mutual
def Term.same : PTerm → PTerm → Bool
  | .var x, .var y => x == y
  | .const c, .const d => c == d
  | .app f ts, .app g us => f == g && Term.sames ts us
  | _, _ => false
def Term.sames : List PTerm → List PTerm → Bool
  | [], [] => true
  | t :: ts, u :: us => Term.same t u && Term.sames ts us
  | _, _ => false
end
instance : BEq PTerm := ⟨Term.same⟩

deriving instance BEq for Draft.Interval

/-- The same formula, written the same. -/
def sameF : MFOTL → MFOTL → Bool
  | .top, .top => true
  | .pred e ts, .pred e' ts' => e == e' && ts == ts'
  | .neg φ, .neg φ' => sameF φ φ'
  | .and φ ψ, .and φ' ψ' => sameF φ φ' && sameF ψ ψ'
  | .ex x φ, .ex x' φ' => x == x' && sameF φ φ'
  | .next I φ, .next I' φ' | .prev I φ, .prev I' φ' => I == I' && sameF φ φ'
  | .since I φ ψ, .since I' φ' ψ' | .«until» I φ ψ, .«until» I' φ' ψ' => I == I' && (sameF φ φ' && sameF ψ ψ')
  | .letin e xs φ ψ, .letin e' xs' φ' ψ' => e == e' && (xs == xs' && (sameF φ φ' && sameF ψ ψ'))
  | .agg ys ω ts gs φ, .agg ys' ω' ts' gs' φ' => ys == ys' && (ω == ω' && (ts == ts' && (gs == gs' && sameF φ φ')))
  | .eq t c, .eq t' c' => t == t' && c == c'
  | .note h φ, .note h' φ' => h == h' && sameF φ φ'
  | _, _ => false
instance : BEq MFOTL := ⟨sameF⟩

mutual
def Term.varsL : PTerm → List String
  | .var x => [x]
  | .const _ => []
  | .app _ ts => Term.varsLs ts
def Term.varsLs : List PTerm → List String
  | [] => []
  | t :: ts => Term.varsL t ++ Term.varsLs ts
end

def fvL : MFOTL → List String
  | .top => []
  | .pred _ ts => Term.varsLs ts
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ => fvL φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => fvL φ ++ fvL ψ
  | .ex x φ => (fvL φ).filter (· != x)
  | .letin _ _ _ ψ => fvL ψ
  | .agg ys _ _ gs _ => gs ++ ys
  | .eq t _ => Term.varsL t

/-- The variables that aggregations read are those of their formulas. -/
def aggOk : MFOTL → Bool
  | .top | .pred .. | .eq .. => true
  | .agg _ _ ts _ φ => (Term.varsLs ts).all (fvL φ).contains && aggOk φ
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .note _ φ => aggOk φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => aggOk φ && aggOk ψ

/-- The formula has no `EVENTUALLY`, `UNTIL` or `NEXT`. -/
def noFuture : MFOTL → Bool
  | .top | .eq .. | .pred .. => true
  | .next .. | .«until» .. => false
  | .neg φ | .ex _ φ | .prev _ φ | .agg _ _ _ _ φ | .note _ φ => noFuture φ
  | .and φ ψ | .since _ φ ψ | .letin _ _ φ ψ => noFuture φ && noFuture ψ

/-- Where a part stands, seen from the present time-point `i`: at `i`; at `i - 1`; where a time-point between `j` and `i` is
    as good as `j` if the part holds there (`late true`: under `ONCE[0,a]`, right of `SINCE[0,a]`) or if it fails there
    (`late false`: left of `SINCE`); or anywhere. -/
inductive Pos | now | prev | late (s : Bool) | any
  deriving DecidableEq

def Pos.neg : Pos → Pos | .late s => .late !s | c => c

/-- `E = EVENTUALLY[0,b] e`, and whether it is true now. -/
structure Part where
  b : Option Nat
  e : MFOTL
  t : Bool

/-- The names in scope: `plain` ones mean the same in both formulas, `lets` has the versions of the lets that read the
    future, `free` ones are not yet used. `can` says of a let whether it can be made true, and false. -/
structure Sc where
  plain : List String
  lets : List (String × Pos × Bool × String)
  free : List String
  can : List (String × Bool × Bool)

/-- Can the formula be made true (`p`) or false by events that may be caused or suppressed? (Only a guess: what follows from
    it is proved in each case.) -/
def canBe (C : List (String × Bool × Bool)) : Bool → MFOTL → Bool
  | p, .pred e _ => match C.lookup e with | some (c, s) => if p then c else s | none => false
  | p, .note _ φ | p, .ex _ φ | p, .prev _ φ | p, .next _ φ => canBe C p φ
  | p, .neg φ => canBe C (!p) φ
  | p, .and φ ψ => if p then canBe C p φ && canBe C p ψ else canBe C p φ || canBe C p ψ
  | p, .since _ φ ψ => φ matches .top && canBe C p ψ
  | p, .«until» _ _ ψ => canBe C p ψ
  | p, .letin e _ φ ψ => canBe ((e, canBe C true φ, canBe C false φ) :: C) p ψ
  | _, .top | _, .eq .. | _, .agg .. => false

def tt : MFOTL := .note (words ["TT"]) .top
def ff : MFOTL := .note (words ["FF"]) Draft.Formula.bot
def bound (lo : Bool) : MFOTL := if lo then ff else tt

/-- The formula means the same in both scopes and does not read the future. -/
def Sc.same (Γ : Sc) (φ : MFOTL) : Bool := (names φ).all fun q => Γ.plain.contains q || Γ.free.contains q

def versions : List (Pos × Bool) :=
  [.now, .prev, .late true, .late false, .any].flatMap fun c => [(c, true), (c, false)]

/-- `EVENTUALLY`, `UNTIL` that is no obligation. `x`: the case for it, if it is one of the parts; `ψ`: what the bound says
    of the present time-point; `ψ'`: the bound of `ψ`. With `dual`, all is negated: `ALWAYS`. -/
def future (x : Option Part) (c : Pos) (lo dual zero : Bool) (ψ : MFOTL) (ψ' : Option MFOTL) : Option MFOTL :=
  let tt := if dual then ff else tt
  let ff := if dual then Pol.tt else ff
  match x with
  | some x =>
    if x.t then some (if c == .now || c == .late true || !lo then tt else ψ)
    else some (if c != .any || lo then ψ else tt)
  | none => if !lo then some tt else if zero then ψ' else some ff

def part (T : List Part) (I : PInterval) (ψ : MFOTL) : Option Part :=
  if I.lo == 0 then T.find? fun x => x.b == I.hi && x.e == ψ else none

def secs (I : PInterval) : List String := match I.hi with
  | some b => ["B", "s", toString I.lo, "s", toString b]
  | none => ["U", "s", toString I.lo]
def once (I : PInterval) (φ : MFOTL) : MFOTL := .note (words ("once" :: secs I)) (Draft.Formula.once I φ)
def prev (I : PInterval) (φ : MFOTL) : MFOTL := .note (words ("prev" :: secs I)) (.prev I φ)
/-- What is in both intervals. -/
def meet (I J : PInterval) : PInterval :=
  ⟨max I.lo J.lo, match I.hi, J.hi with | some a, some b => some (min a b) | a, b => a <|> b⟩
def both (φ ψ : MFOTL) : MFOTL := .note (words ["and", "N", "2"]) (.and φ ψ)

/-- One form of a part: a lower bound (`lo`) or an upper one at the position `c`. `nm` names the versions of a let. -/
def go (T : List Part) (nm : String → Pos → Bool → String) (Γ : Sc) (c : Pos) (lo : Bool) (φ : MFOTL) : Option MFOTL :=
  if noFuture φ && Γ.same φ then some φ else
  match φ with
  | .top | .eq .. => some φ
  | .pred r ts =>
    match Γ.lets.find? fun x => x.1 == r && x.2.1 == c && x.2.2.1 == lo with
    | some (_, _, _, r') => some (.pred r' ts)
    | none => (Γ.lets.find? fun x => x.1 == r && x.2.1 == .any && x.2.2.1 == lo).map fun x => .pred x.2.2.2 ts
  | .note h φ =>
    let rest := (go T nm Γ c lo φ).map (.note h)
    match φ with
    | .«until» I a ψ =>
      let ev := a matches .top
      if c == .now && canBe Γ.can lo ψ && ev then
        if Γ.same ψ then some (.note h (.«until» I a ψ)) else (go T nm Γ .any lo ψ).map fun ψ' => .note h (.«until» I .top ψ')
      else future (if ev then part T I ψ else none) c lo false (I.lo == 0) ψ (go T nm Γ .any true ψ)
    | .next I ψ =>
      if c == .now && canBe Γ.can lo ψ then
        if Γ.same ψ then some (.note h (.next I ψ)) else (go T nm Γ .any lo ψ).map fun ψ' => .note h (.next I ψ')
      else some (bound lo)
    | .neg (.«until» I .top (.neg ψ)) =>
      if c == .now && canBe Γ.can lo ψ then
        if Γ.same ψ then some (.note h (.neg (.«until» I .top (.neg ψ))))
        else (go T nm Γ .any lo ψ).map fun ψ' => .note h (.neg (.«until» I .top (.neg ψ')))
      else future (part T I (.neg ψ)) c.neg (!lo) true (I.lo == 0) ψ (go T nm Γ .any false ψ)
    | .since I a ψ =>
      if c == .now && lo && I.lo == 0 && canBe Γ.can true ψ then go T nm Γ .now true ψ
      else match a, ψ with
      | .top, .note _ (.next _ χ) =>
        if !lo && I.lo != 0 then (go T nm Γ .any false χ).map fun χ' => once ⟨0, I.hi⟩ (both χ' (prev ⟨0, none⟩ tt))
        else rest
      | .top, .note _ (.«until» ⟨l, some d⟩ .top χ) =>
        if !lo && d < I.lo then (go T nm Γ .any false χ).map (once ⟨I.lo - d, I.hi.map (· - l)⟩)
        else rest
      | _, _ => rest
    | .prev I (.note _ (.next J χ)) =>
      let K := meet I J
      if K.hi.all (K.lo ≤ ·) then (go T nm Γ (if c == .now then .now else .any) lo χ).map fun χ' => both χ' (prev K tt)
      else none
    | .letin r xs φ ψ =>
      let can := (r, canBe Γ.can true φ, canBe Γ.can false φ) :: Γ.can
      if noFuture φ && Γ.same φ then
        if Γ.free.contains r then
          (go T nm { Γ with plain := r :: Γ.plain, free := Γ.free.filter (· != r), can } c lo ψ).map fun ψ' => .note h (.letin r xs φ ψ')
        else none
      else do
        let loc := (fvL φ).all xs.contains && aggOk φ
        let vs := (versions.filter fun (c, _) => loc || c != .late false).map fun (c, lo) => (c, lo, nm r c lo)
        let ns := vs.map (·.2.2)
        let ψ' ← go T nm { plain := Γ.plain, lets := vs.map (fun (c, lo, n) => (r, c, lo, n)) ++ Γ.lets.filter (·.1 != r),
                           free := Γ.free.filter fun q => q != r && !ns.contains q, can } c lo ψ
        let us := names ψ'
        let bs ← vs.mapM fun (c, lo, n) => do
          let χ ← if us.contains n then go T nm Γ c lo φ else some (bound lo)
          if (c != .late false || (fvL χ).all xs.contains && aggOk χ) && (names χ).all (!ns.contains ·) then some (n, χ) else none
        -- at most one version has LETs: their names stay distinct
        if Γ.free.contains r && ns.all Γ.free.contains && decide ns.Nodup && (bs.filter fun b => !(lets b.2).isEmpty).length ≤ 1 then
          some (bs.foldr (fun (n, χ) ω => .note h (.letin n xs χ ω)) ψ')
        else none
    | _ => rest
  | .neg φ => (go T nm Γ c.neg (!lo) φ).map .neg
  | .and φ ψ => do
    let c := if c == .late true then .any else c
    some (.and (← go T nm Γ c lo φ) (← go T nm Γ c lo ψ))
  | .ex x φ => (go T nm Γ (if c == .late false then .any else c) lo φ).map (.ex x)
  | .prev I φ => (go T nm Γ (if c == .now then .prev else .any) lo φ).map (.prev I)
  | .since I φ ψ =>
    if c == .now then do some (.since I (← go T nm Γ (.late false) lo φ) (← go T nm Γ (if I.lo == 0 then .late true else .any) lo ψ))
    else if c == .late true && I.lo == 0 && φ matches .top then (go T nm Γ (.late true) lo ψ).map (.since I .top)
    else do some (.since I (← go T nm Γ .any lo φ) (← go T nm Γ .any lo ψ))
  | .letin .. | .next .. | .«until» .. | .agg .. => none

/-- Without the lets that are not used. -/
def prune : MFOTL → MFOTL
  | .note h φ => match φ with
    | .letin e xs φ ψ => let ψ' := prune ψ; if (names ψ').contains e || !okName e then .note h (.letin e xs (prune φ) ψ') else ψ'
    | φ => .note h (prune φ)
  | .letin e xs φ ψ => .letin e xs (prune φ) (prune ψ)
  | .top => .top
  | .pred e ts => .pred e ts
  | .eq t c => .eq t c
  | .neg φ => .neg (prune φ)
  | .ex x φ => .ex x (prune φ)
  | .prev i φ => .prev i (prune φ)
  | .next i φ => .next i (prune φ)
  | .agg ys op ts gs φ => .agg ys op ts gs φ
  | .and φ ψ => .and (prune φ) (prune ψ)
  | .since i φ ψ => .since i (prune φ) (prune ψ)
  | .«until» i φ ψ => .«until» i (prune φ) (prune ψ)

/-! ## The new policy -/

/-- The parts `EVENTUALLY[0,b] e` that are only read. `now`: does the formula stand at the present time-point, and there
    positively? `R`: the lets that read the future. -/
def parts : List (String × Bool × Bool) → List String → Option Bool → MFOTL → List (Option Nat × MFOTL)
  | C, R, now, .«until» I a ψ =>
    if a matches .top && I.lo == 0 && noFuture ψ && (fvL ψ).isEmpty && (lets ψ).isEmpty && (names ψ).all (!R.contains ·) &&
      !now.any (canBe C · ψ) then [(I.hi, ψ)] else []
  | C, R, now, .neg φ => parts C R (now.map (!·)) φ
  | C, R, now, .note _ φ | C, R, now, .ex _ φ => parts C R now φ
  | C, R, now, .and φ ψ => parts C R now φ ++ parts C R now ψ
  | C, R, _, .prev _ φ => parts C R none φ
  | C, R, _, .since _ φ ψ => parts C R none φ ++ parts C R none ψ
  | C, R, now, .letin r _ φ ψ =>
    let R' := if noFuture φ && (names φ).all (!R.contains ·) then R else r :: R
    parts C R none φ ++ parts ((r, canBe C true φ, canBe C false φ) :: C) R' now ψ
  | _, _, _, .top | _, _, _, .eq .. | _, _, _, .pred .. | _, _, _, .next .. | _, _, _, .agg .. => []

/-- The cases: each part true or false now. -/
def cases : List (Option Nat × MFOTL) → List (List Part)
  | [] => [[]]
  | (b, e) :: ps => (cases ps).flatMap fun T => [⟨b, e, false⟩ :: T, ⟨b, e, true⟩ :: T]

/-- The form for one case. `evs`: the names of events; `n`: the numbers for new names. -/
def form1 (evs : List String) (can : List (String × Bool × Bool)) (n : Nat) (φ : MFOTL) (T : List Part) : Option MFOTL :=
  let ls := lets φ
  let nm := fun r c lo => "Let" ++ toString (n + ls.idxOf r * versions.length + versions.idxOf (c, lo))
  let free := ls ++ newNames n (ls.length * versions.length)
  let plain := (names φ).filter (!ls.contains ·)
  if (decide free.Nodup && free.all fun q => okName q && !evs.contains q && !plain.contains q) &&
      T.all fun x => (fvL x.e).isEmpty && aggOk x.e && (names x.e).all plain.contains then
    go T nm ⟨plain, [], free, can⟩ .now true φ
  else none

/-- Each with names of its own. -/
def allApart (evs : List String) : Nat → List MFOTL → Option (List MFOTL)
  | _, [] => some []
  | n, φ :: φs => do
    let k := (lets φ).length
    some ((← apart evs (lets φ) (newNames n k) φ) :: (← allApart evs (n + k) φs))

/-- All the forms of `φ`, which stands at every time-point; nothing if the policy only comes back. -/
def forms (evs : List String) (can : List (String × Bool × Bool)) (n : Nat) (φ : MFOTL) : Option MFOTL := do
  let ps := (parts can [] (some true) φ).eraseDups
  if ps.length > 6 || !(fvL φ).isEmpty then none else
    match (← (cases ps).mapM (form1 evs can n φ)).eraseDups with
    | [f] => if f == φ then none else some (prune f)
    | f :: fs => do
      let fs ← allApart evs (n + (lets φ).length * versions.length) fs
      some (.note (words ["and", "N", toString (fs.length + 1)]) (conj ((f :: fs).map prune)))
    | [] => none

/-- **A stronger policy that does not read the future**, if there is one by the rules. `can`: the
    events of the signature, and whether they may be caused and suppressed; the lets get names `Let` with numbers from `n`
    on. No let may have the name of an event. An `ALWAYS`
    around the policy stays: a policy is to hold at every time-point anyway. -/
def sharpen (can : List (String × Bool × Bool)) (n : Nat) : MFOTL → Option MFOTL
  | .note h (.neg (.«until» ⟨0, none⟩ .top (.neg φ))) =>
    (forms (builtins ++ can.map (·.1)) can n φ).map fun φ' => .note h (.neg (.«until» ⟨0, none⟩ .top (.neg φ')))
  | φ => forms (builtins ++ can.map (·.1)) can n φ

/-- Does an aggregation read the future? Such a part has no bound. `R`: the lets that read the future. -/
def aggFuture (R : List String) : MFOTL → Bool
  | .top | .pred .. | .eq .. => false
  | .agg _ _ _ _ φ => !noFuture φ || (names φ).any R.contains
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .note _ φ => aggFuture R φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => aggFuture R φ || aggFuture R ψ
  | .letin r _ φ ψ => aggFuture R φ || aggFuture (if noFuture φ && !(names φ).any R.contains then R else r :: R) ψ

/-- What to add to the message of a refused policy that has no stronger one. -/
def whyNot (can : List (String × Bool × Bool)) (φ : MFOTL) : String :=
  let φ := match φ with | .note _ (.neg (.«until» ⟨0, none⟩ .top (.neg φ))) => φ | φ => φ
  let n := (parts can [] (some true) φ).eraseDups.length
  if n > 6 then s!"; the policy reads {n} different parts of the future, and the tool can handle at most 6"
  else if aggFuture [] φ then "; an aggregation reads the future, which the tool cannot do" else ""
end Efc.Pol
