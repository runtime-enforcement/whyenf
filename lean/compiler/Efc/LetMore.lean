import Efc.Lift
import Efc.Pull

/-!
  **The LETs of a policy in a normal form** (`norm`), for the further attempts. First the unused LETs
  are dropped (`prune`) and grouping variables that repeat (`groups`); then four steps, each the identity where it does not apply.
  Each step gives a policy that means the same (`Proof/New/LetMore.lean`):
  * `letsUp`: every LET outside aggregations put at the top (with `raise` of `Lift.lean`). A LET under `ALWAYS` or `FORALL`
    can get an obligation that it does not get at the top.
  * `linearize`: for a use `e(t̄)` of a LET of the top that is not linear (a constant, or a variable twice), a new
    `LET e'(ȳ) = e(t̄)` right under `LET e`, with `ȳ` the variables of `t̄`, and `e'(ȳ)` for the use. The compiler copies
    the body of a LET for a use that is not linear; with the new LET, the copy is in the body of `e'`, not where the use is
    (under a deferred effect, a copy with a condition is refused, and the paper defers `Cau_e'`).
  * `flat` (before `linearize`): an argument of a use of a LET that is neither a variable nor a constant becomes a fresh
    variable `y`, under `EXISTS y. (y = t AND …)` (correct since `eq` is equality, `Meaning.Ok`). So does a constant, or a variable
    after its first place, in a use of a let with an aggregation.
  * `inline`: a LET of the top whose body reads the future, a bounded one, is replaced by its body at each use, if each use has distinct
    variables as arguments and the copy needs no renaming of bound variables.
  The meaning of `LET e(x̄) = α IN ψ` does not depend on where the LET stands: the rows of `e` are those of `α` under every
  valuation.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-! ## `letsUp` -/

/-- The lets of `φ` at the top, if that changes something. -/
def letsUp (φ : MFOTL) : MFOTL :=
  match raise φ with
  | some (ls, φ') => wrap ls φ'
  | none => φ

/-! ## Uses of a let -/

/-- `e(ts)` replaced by `A ts`; a note on the use goes with it. -/
def replE (e : String) (A : List PTerm → MFOTL) : MFOTL → MFOTL
  | .note h (.pred q ts) => if q = e then A ts else .note h (.pred q ts)
  | .pred q ts => if q = e then A ts else .pred q ts
  | .top => .top
  | .eq t c => .eq t c
  | .note h φ => .note h (replE e A φ)
  | .neg φ => .neg (replE e A φ)
  | .ex x φ => .ex x (replE e A φ)
  | .prev i φ => .prev i (replE e A φ)
  | .next i φ => .next i (replE e A φ)
  | .agg ys op ts gs φ => .agg ys op ts gs (replE e A φ)
  | .and φ ψ => .and (replE e A φ) (replE e A ψ)
  | .since i φ ψ => .since i (replE e A φ) (replE e A ψ)
  | .«until» i φ ψ => .«until» i (replE e A φ) (replE e A ψ)
  | .letin f xs φ ψ => .letin f xs (replE e A φ) (replE e A ψ)

/-- The arguments of the uses of `e`. -/
def usesOf (e : String) : MFOTL → List (List PTerm)
  | .pred q ts => if q = e then [ts] else []
  | .top | .eq .. => []
  | .note _ φ | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ => usesOf e φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => usesOf e φ ++ usesOf e ψ

/-- The arguments of the uses of `e` inside an aggregation. -/
def usesAgg (e : String) : MFOTL → List (List PTerm)
  | .agg _ _ _ _ φ => usesOf e φ
  | .top | .pred .. | .eq .. => []
  | .note _ φ | .neg φ | .ex _ φ | .prev _ φ | .next _ φ => usesAgg e φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => usesAgg e φ ++ usesAgg e ψ

def isVar : PTerm → Bool
  | .var _ => true
  | _ => false

/-- The variables of `ts`, each once, in order. -/
def varsOf (ts : List PTerm) : List String := (Term.varsLs ts).eraseDups

/-- Distinct variables. -/
def linear (ts : List PTerm) : Bool := ts.all isVar && decide (Term.varsLs ts).Nodup

/-! ## `linearize` -/

/-- `e ++ "_" ++ k` for the first `k` that gives a name not in `avoid`. -/
def freshName (avoid : List String) (e : String) : String :=
  (((List.range (avoid.length + 1)).map fun k => e ++ "_" ++ toString k).find? (!avoid.contains ·)).getD (e ++ "_")

/-- Fresh names, one for each element of `l`. -/
def freshNames {α} (avoid : List String) (e : String) : List α → List String
  | [] => []
  | _ :: l => let n := freshName avoid e; n :: freshNames (n :: avoid) e l

/-- The note of a LET with the parameters `ys` and the kinds of the note `h` (`-`: no type). -/
def letNote (h : String) (ys : List String) : String :=
  let ks := ["Abs", "Itl", "TSup", "Sup", "Obs", "NonObs"].flatMap fun s => ["Itl", "TCau", "Cau", "NonCau"].map fun c => (s, c)
  match ks.find? (fun (s, c) => h.startsWith (words ["let", s, c])) with
  | some (s, c) => words (["let", s, c] ++ ys.map fun _ => "-")
  | none => words (["let", "Obs", "NonCau"] ++ ys.map fun _ => "-")

/-- What the uses of `e` with the arguments of `tab` become. -/
def linA (e : String) (tab : List (List PTerm × String)) (ts : List PTerm) : MFOTL :=
  match tab.find? (fun p => Term.sames p.1 ts) with
  | some (us, n) => .note (words ["pred"]) (.pred n ((varsOf us).map .var))
  | none => .note (words ["pred"]) (.pred e ts)

/-- The new lets for the uses of `tab`. -/
def linLets (h e : String) (tab : List (List PTerm × String)) : List Let :=
  tab.map fun (ts, n) => ⟨letNote h (varsOf ts), n, varsOf ts, .note (words ["pred"]) (.pred e ts)⟩

/-- `linearize` on the lets `ls` of the top and the rest `β`, the inner lets first; `avoid`: the names in use. -/
def linChain (avoid : List String) : List Let → MFOTL → List Let × MFOTL
  | [], β => ([], β)
  | l :: ls, β =>
    let (rest, β') := linChain avoid ls β
    let uses := (rest.flatMap fun k => usesOf l.nm k.body) ++ usesOf l.nm β'
    let av := avoid ++ names (wrap rest β')
    let nl := (uses.filter (!linear ·)).eraseDups
    let ns := freshNames av l.nm nl
    -- not for a let that a later one hides, nor with names that the tool would not take
    let tab := if (lets (wrap rest β')).contains l.nm ||
        !(ns.all (fun n => okName n && !av.contains n) && decide ns.Nodup) then [] else nl.zip ns
    let A := linA l.nm tab
    (l :: linLets l.note l.nm tab ++ rest.map (fun k => { k with body := replE l.nm A k.body }), replE l.nm A β')

/-- The lets at the top of `φ`. -/
def chain : MFOTL → List Let × MFOTL
  | .note h (.letin e xs φ ψ) => let (ls, β) := chain ψ; (⟨h, e, xs, φ⟩ :: ls, β)
  | φ => ([], φ)

/-- `evs`: the names of the events. -/
def linearize (evs : List String) (φ : MFOTL) : MFOTL :=
  let (ls, β) := chain φ
  let (ls', β') := linChain (evs ++ names φ) ls β
  wrap ls' β'

/-! ## `inline` -/

/-- No LET and no aggregation. -/
def plainBody : MFOTL → Bool
  | .top | .pred .. | .eq .. => true
  | .letin .. | .agg .. => false
  | .note _ φ | .neg φ | .ex _ φ | .prev _ φ | .next _ φ => plainBody φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => plainBody φ && plainBody ψ

/-- Every `UNTIL` (and so every `EVENTUALLY`, `ALWAYS`) has a finite interval: the future that `φ` reads is bounded. -/
def boundedFut : MFOTL → Bool
  | .top | .pred .. | .eq .. => true
  | .«until» I φ ψ => I.hi.isSome && boundedFut φ && boundedFut ψ
  | .note _ φ | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ => boundedFut φ
  | .and φ ψ | .since _ φ ψ | .letin _ _ φ ψ => boundedFut φ && boundedFut ψ

/-- `α` with `ys` for its free variables `xs`, if no renaming of bound variables is needed: each `y ≠ x` is not a variable of
    `α` and not one of `xs`. -/
def renStep (φ : MFOTL) (p : String × String) : MFOTL := if p.1 == p.2 then φ else ren p.1 p.2 φ

def substOk (xs ys : List String) (α : MFOTL) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun p => p.1 == p.2 || (!(varsAll α).contains p.2 && !xs.contains p.2))

def substVars (xs ys : List String) (α : MFOTL) : Option MFOTL :=
  if substOk xs ys α then some ((xs.zip ys).foldl renStep α) else none

/-- The body of the let `l` at the use `e(ts)`, or `e(ts)` itself if it cannot be. -/
def inA (l : Let) (ts : List PTerm) : MFOTL :=
  match substVars l.xs (varsOf ts) l.body with
  | some α => α
  | none => .note (words ["pred"]) (.pred l.nm ts)

/-- The let `l` can go, before the lets `ls` and the rest `β`; `seen`: the names of the rows already there. -/
def inlinable (seen : List String) (l : Let) (ls : List Let) (β : MFOTL) : Bool :=
  let uses := (ls.flatMap fun k => usesOf l.nm k.body) ++ usesOf l.nm β
  !noFuture l.body && boundedFut l.body && plainBody l.body && decide l.xs.Nodup && (fvL l.body).all l.xs.contains &&
  okName l.nm && !seen.contains l.nm && !(lets (wrap ls β)).contains l.nm &&
  (names l.body).all (fun q => !(lets (wrap ls β)).contains q) && (usesAgg l.nm (wrap ls β)).isEmpty &&
  uses.all (fun ts => linear ts && ts.length == l.xs.length && (substVars l.xs (varsOf ts) l.body).isSome)

/-- `inline` on the lets `ls` of the top and the rest `β`, the inner lets first; `seen`: the names that may have rows. -/
def inChain (seen : List String) : List Let → MFOTL → List Let × MFOTL
  | [], β => ([], β)
  | l :: ls, β =>
    let (rest, β') := inChain (l.nm :: seen) ls β
    if inlinable seen l rest β' then
      (rest.map fun k => { k with body := replE l.nm (inA l) k.body }, replE l.nm (inA l) β')
    else (l :: rest, β')

/-- `evs`: the names of the events. -/
def inline (evs : List String) (φ : MFOTL) : MFOTL :=
  let (ls, β) := chain φ
  let (ls', β') := inChain evs ls β
  wrap ls' β'

/-! ## `flat` -/

/-- A variable or a constant: an argument that the compiler takes for a let. -/
def plainArg : PTerm → Bool
  | .var _ | .const _ => true
  | _ => false

/-- An argument of a use, if it stays (`p.2.2`), or the fresh variable `y` for it. -/
def flSel (p : PTerm × String × Bool) : PTerm := if p.2.2 then p.1 else .var p.2.1

/-- `EXISTS y. (y = t AND φ)` for an argument `t` that does not stay; the notes are those that the parser gives. -/
def flStep (p : PTerm × String × Bool) (φ : MFOTL) : MFOTL :=
  if p.2.2 then φ else
  .note (words ["ex"]) (.ex p.2.1 (.note (words ["and", "N", "2"])
    (.and (.note (words ["eq"]) (.eq (.app "eq" [.var p.2.1, p.1]) (.Int 1))) φ)))

/-- `e(ts)` with a fresh variable of `ys` for each argument that does not stay (`bs`). -/
def flatBy (ys : List String) (bs : List Bool) (e : String) (ts : List PTerm) : MFOTL :=
  if ys.length < ts.length || bs.length < ts.length then .note (words ["pred"]) (.pred e ts) else
  (ts.zip (ys.zip bs)).foldr flStep (.note (words ["pred"]) (.pred e ((ts.zip (ys.zip bs)).map flSel)))

/-- `e(ts)` with a fresh variable of `ys` for each argument that is not plain. -/
def flatA (ys : List String) (e : String) (ts : List PTerm) : MFOTL := flatBy ys (ts.map plainArg) e ts

/-! The compiler puts the arguments of a use into the body of the let, and an aggregation there takes only distinct variables. -/

/-- `φ` has an aggregation, or a let of `K`. -/
def hasAgg (K : List String) : MFOTL → Bool
  | .agg .. => true
  | .pred e _ => K.contains e
  | .top | .eq .. => false
  | .note _ φ | .neg φ | .ex _ φ | .prev _ φ | .next _ φ => hasAgg K φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => hasAgg K φ || hasAgg K ψ

/-- The lets of `ls` with an aggregation, also one of an earlier let. -/
def aggLets (ls : List Let) : List String := ls.foldl (fun K l => if hasAgg K l.body then l.nm :: K else K) []

/-- Which arguments of a use stay: the variables and the constants; for a let with an aggregation (`agg`) only the first place
    of each variable. `seen`: the arguments before. -/
def stays (agg : Bool) (seen : List PTerm) : List PTerm → List Bool
  | [] => []
  | t :: ts => (if agg then isVar t && !seen.any (Term.same t) else plainArg t) :: stays agg (t :: seen) ts

/-- `B`: which arguments of the uses of each let stay. -/
def flChain (ys : List String) (B : String → List PTerm → List Bool) : List Let → MFOTL → List Let × MFOTL
  | [], β => ([], β)
  | l :: ls, β =>
    let (rest, β') := flChain ys B ls β
    let A := fun ts => flatBy ys (B l.nm ts) l.nm ts
    (l :: rest.map (fun k => { k with body := replE l.nm A k.body }), replE l.nm A β')

/-- Each argument of a use of a let of the top that is neither a variable nor a constant, as a fresh variable equal to it.
    The compiler copies the body of a let that is not temporal into the place of a use, and refuses to substitute a term
    that is not a variable or a constant. For a let with an aggregation it refuses more (`stays`). -/
def flat (φ : MFOTL) : MFOTL :=
  let (ls, β) := chain φ
  let uses := ls.flatMap fun l => ((ls.flatMap fun k => usesOf l.nm k.body) ++ usesOf l.nm β).map fun ts => (l.nm, ts)
  let K := aggLets ls
  let B := fun e => stays (K.contains e) []
  let ys := freshNames (varsAll φ) "y" (List.range ((uses.map (·.2.length)).foldl max 0))
  if uses.all (fun u => (B u.1 u.2).all id) || !(decide (ls.map (·.nm)).Nodup && decide ys.Nodup && ys.all (!(varsAll φ).contains ·)) then φ else
  let (ls', β') := flChain ys B ls β
  wrap ls' β'

/-! ## `groups` -/

/-- Each grouping variable of an aggregation once. -/
def groups : MFOTL → MFOTL
  | .agg ys op ts gs φ => .agg ys op ts gs.eraseDups (groups φ)
  | .top => .top
  | .pred e ts => .pred e ts
  | .eq t c => .eq t c
  | .note h φ => .note h (groups φ)
  | .neg φ => .neg (groups φ)
  | .ex x φ => .ex x (groups φ)
  | .prev i φ => .prev i (groups φ)
  | .next i φ => .next i (groups φ)
  | .and φ ψ => .and (groups φ) (groups ψ)
  | .since i φ ψ => .since i (groups φ) (groups ψ)
  | .«until» i φ ψ => .«until» i (groups φ) (groups ψ)
  | .letin e xs φ ψ => .letin e xs (groups φ) (groups ψ)

/-- **The normal form of the LETs.** `evs`: the names of the events. -/
def norm (evs : List String) (ψ : MFOTL) : MFOTL := inline evs (linearize evs (flat (letsUp (groups (prune ψ)))))

end Efc.Pol
