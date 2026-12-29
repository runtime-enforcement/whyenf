import Efc.LetMore

/-!
  **The parameters of a LET that its formula does not use** (`trim`), dropped with the matching arguments of its uses and
  types of its note, for the further attempts. The tool takes a LET whose parameters are exactly the free variables of its
  formula; a rewriting can leave one unused (`simple`: `LET e(x) = p(x) OR TRUE`). The new policy means the same
  (`Proof/New/Trim.lean`). One pass: the formula of a LET is done before its parameters are chosen, and the uses in its scope
  get the cut afterwards; so a LET whose formula uses another LET is cut by what is left of that use.
  A LET is left as it is if rows of its name may come from elsewhere (an event, an outer LET, a LET of the same name inside
  its scope), if a use in its scope has another number of arguments or stands in an aggregation (the rows of an aggregation
  depend on the free variables of its formula), or if its parameters repeat. Aggregations are left as they are.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-- The words of `s`, if it is written as `words` writes them (moved here from `Pol.lean`). -/
def unwords (s : String) : Except String (List String) :=
  go s.toList []
where
  go : List Char → List String → Except String (List String)
  | [], acc => .ok acc.reverse
  | cs, acc =>
    let ds := cs.takeWhile Char.isDigit
    match (String.ofList ds).toNat?, h : cs.drop ds.length with
    | some n, ':' :: rest => if rest.length < n then .error "a note is cut short" else
        go (rest.drop n) (String.ofList (rest.take n) :: acc)
    | _, _ => .error "a note is not one of the compiler's"
  termination_by cs => cs.length
  decreasing_by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at this ⊢
    omega

/-- The elements of `as` at the places where `bs` is true. -/
def pick {α : Type} : List Bool → List α → List α
  | b :: bs, a :: as => if b then a :: pick bs as else pick bs as
  | _, _ => []

/-- The note of a LET with the types of the parameters that stay. -/
def cutNote (bs : List Bool) (h : String) : String :=
  match unwords h with
  | .ok ("let" :: s :: c :: tys) => words ("let" :: s :: c :: pick bs tys)
  | _ => h

/-- Which parameters of `LET e(xs) = φ' IN ψ` stay, if some go and the LET may be cut (`φ'`: the formula, done already;
    `seen`: the names that may have rows). -/
def keepOf (seen : List String) (e : String) (xs : List String) (φ' ψ : MFOTL) : Option (List Bool) :=
  let bs := xs.map (fvL φ').contains
  if bs.all id || !okName e || seen.contains e || (lets ψ).contains e || !(usesAgg e ψ).isEmpty ||
    !(usesOf e ψ).all (·.length == xs.length) || !decide xs.Nodup then none else some bs

/-- `trim` with the cuts `K` of the LETs in scope (`none`: not cut) and the names `seen` that may have rows. -/
def trimIn (K : List (String × Option (List Bool))) (seen : List String) : MFOTL → MFOTL
  | .pred e ts => match K.lookup e with
    | some (some bs) => .pred e (pick bs ts)
    | _ => .pred e ts
  | .top => .top
  | .eq t c => .eq t c
  | .agg ys op ts gs φ => .agg ys op ts gs φ
  | .note h (.letin e xs φ ψ) =>
    let φ' := trimIn K seen φ
    let m := keepOf seen e xs φ' ψ
    .note ((m.map (cutNote · h)).getD h) (.letin e ((m.map (pick · xs)).getD xs) φ' (trimIn ((e, m) :: K) (e :: seen) ψ))
  | .note h φ => .note h (trimIn K seen φ)
  | .letin e xs φ ψ =>
    let φ' := trimIn K seen φ
    let m := keepOf seen e xs φ' ψ
    .letin e ((m.map (pick · xs)).getD xs) φ' (trimIn ((e, m) :: K) (e :: seen) ψ)
  | .neg φ => .neg (trimIn K seen φ)
  | .ex x φ => .ex x (trimIn K seen φ)
  | .prev i φ => .prev i (trimIn K seen φ)
  | .next i φ => .next i (trimIn K seen φ)
  | .and φ ψ => .and (trimIn K seen φ) (trimIn K seen ψ)
  | .since i φ ψ => .since i (trimIn K seen φ) (trimIn K seen ψ)
  | .«until» i φ ψ => .«until» i (trimIn K seen φ) (trimIn K seen ψ)

/-- **`φ` without the unused parameters of its LETs**, if it is closed; `evs`: the names of the events. -/
def trim (evs : List String) (φ : MFOTL) : MFOTL := if (fvL φ).isEmpty then trimIn [] evs φ else φ

end Efc.Pol
