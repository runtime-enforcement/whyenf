import Efc.Normalize
import Efc.Names

/-! Enforceability (`src/enforceability.ml` and the types of `src/nformula.ml`,
`src/verdict.ml`). Formulas are typed (`TVar`). The OCaml code keeps the held tables
and the unguarded lets in references: here they are the state of the monad `EM`.
Where OCaml evaluates the arguments of a call from right to left and this matters
(the order in which held tables are created), the Lean code does the same. -/

namespace Efc
namespace Enf

abbrev TF := G TVar
abbrev TT := Term TVar

def mkF (f : Form TVar Unit) : TF := .mk f ()
def stableDedupBy {α} (eq : α → α → Bool) (xs : List α) : List α :=
  (xs.foldl (fun acc x => if acc.any (eq · x) then acc else x :: acc) []).reverse
def listBeq {α} [BEq α] (a b : List α) : Bool := a.length == b.length && (a.zip b).all fun (x, y) => x == y

/-! ### Triggers, effects, clauses -/

structure Trigger where
  guards : List (List TF)
  filter : TF

instance : BEq Trigger := ⟨fun a b => listBeq a.guards b.guards && a.filter == b.filter⟩

namespace Trigger
def make (f : TF) : Trigger := ⟨[], f⟩

def dedup (t : Trigger) : Trigger :=
  let guards := stableDedupBy listBeq (t.guards.map (stableDedupBy (· == ·)))
  let subsumes (smaller larger : List TF) := smaller.all fun c => larger.contains c
  let idx := guards.zip (List.range guards.length)
  let guards := (idx.filter fun (d, i) => !idx.any fun (d', j) =>
    j != i && subsumes d' d && (d'.length < d.length || (d'.length == d.length && j < i))).map (·.1)
  { t with guards }

def toFormula (pos : Bool) (t : Trigger) : TF :=
  let filter := acSimplify (pushNegs true t.filter)
  match t.guards with
  | [] => filter
  | guards =>
    let g := mkF (.or .N (guards.map fun fs => mkF (.and .N fs)))
    if pos then mkF (.and .N [g, filter]) else mkF (.imp .N g filter)

instance : ToSexp Trigger where
  toSexp t := .list [.list (t.guards.map fun fs => .list (fs.map toSexp)), toSexp t.filter]
end Trigger

structure Held where
  name : String
  args : List TT
  marker : Bool

inductive Effect where
  | cau (r : String) (ts : List TT)
  | sup (r : String) (ts : List TT)
  | evCau (i : Interval) (r : String) (ts : List TT) (h : Option Held)
  | evSup (i : Interval) (r : String) (ts : List TT) (h : Option Held)
  | nextCau (is : List Interval) (r : String) (ts : List TT)
  | nextTT (is : List Interval)
  | nextSup (is : List Interval) (r : String) (ts : List TT)

namespace Effect
def eventualize (i : Interval) (h : Option Held) : Effect → Except String Effect
  | cau r ts => .ok (evCau i r ts h)
  | sup r ts => .ok (evSup i r ts h)
  | _ => .error "Match_failure: Effect.eventualize"

def nextize (is : List Interval) : Effect → Except String Effect
  | cau r ts => .ok (nextCau is r ts)
  | sup r ts => .ok (nextSup is r ts)
  | _ => .error "Match_failure: Effect.nextize"

def mapPredicate (f : Bool → String → String) : Effect → Effect
  | cau r ts => cau (f true r) ts
  | sup r ts => sup (f false r) ts
  | evCau i r ts h => evCau i (f true r) ts h
  | evSup i r ts h => evSup i (f false r) ts h
  | nextTT n => nextTT n
  | nextCau n r ts => nextCau n (f true r) ts
  | nextSup n r ts => nextSup n (f false r) ts

/-- `Effect.fvs` (through `to_typed`, which has no case for `EventuallySup`). -/
def fvs (es : List Effect) : Except String (List TVar) := do
  let vs ← es.mapM fun
    | cau _ ts | sup _ ts | evCau _ _ ts _ | nextCau _ _ ts | nextSup _ _ ts => pure (Term.fvList ts)
    | nextTT _ => pure []
    | evSup .. => throw "Match_failure: Effect.to_typed"
  return setOfList vs.flatten

def isSimple : Effect → Bool | cau .. | sup .. => true | _ => false
end Effect

instance : ToSexp Held where
  toSexp h := .list [.atom h.name, toSexp h.args, .atom (if h.marker then "true" else "false")]

instance : ToSexp Effect where
  toSexp
    | .cau r ts => .list [.atom "Cau", .atom r, toSexp ts]
    | .sup r ts => .list [.atom "Sup", .atom r, toSexp ts]
    | .evCau i r ts h => .list [.atom "EventuallyCau", toSexp i, .atom r, toSexp ts, toSexp h]
    | .evSup i r ts h => .list [.atom "EventuallySup", toSexp i, .atom r, toSexp ts, toSexp h]
    | .nextCau is r ts => .list [.atom "NextCau", toSexp is, .atom r, toSexp ts]
    | .nextTT is => .list [.atom "NextTT", toSexp is]
    | .nextSup is r ts => .list [.atom "NextSup", toSexp is, .atom r, toSexp ts]

structure Clause where
  trigger : Trigger
  effects : List Effect
  labels : List String

instance : ToSexp Clause where
  toSexp c := .list [toSexp c.trigger, .list (c.effects.map toSexp), .list (c.labels.map .atom)]

/-! ### Constraints (`Nformula.Constraints`) -/

inductive Constr where
  | TT | FF
  | geq (s : String) (t : Enftype)
  | leq (s : String) (t : Enftype)
  | conj (cs : List Constr)
  | disj (cs : List Constr)
  deriving Inhabited

namespace Constr
mutual
def beq : Constr → Constr → Bool
  | TT, TT | FF, FF => true
  | geq s t, geq s' t' | leq s t, leq s' t' => s == s' && t == t'
  | conj cs, conj ds | disj cs, disj ds => beqL cs ds
  | _, _ => false
def beqL : List Constr → List Constr → Bool
  | [], [] => true
  | c :: cs, d :: ds => beq c d && beqL cs ds
  | _, _ => false
end
instance : BEq Constr := ⟨beq⟩

def toSexp : Constr → Sexp
  | TT => .atom "CTT" | FF => .atom "CFF"
  | geq s t => .list [.atom "CGeq", .atom s, ToSexp.toSexp t]
  | leq s t => .list [.atom "CLeq", .atom s, ToSexp.toSexp t]
  | conj cs => .list [.atom "CConj", .list (cs.map toSexp)]
  | disj cs => .list [.atom "CDisj", .list (cs.map toSexp)]
instance : ToSexp Constr := ⟨toSexp⟩

def acFlatten : Constr → Constr
  | conj cs =>
    let cs := (cs.map acFlatten).flatMap fun | conj xs => xs | TT => [] | c => [c]
    match cs with | [] => TT | [c] => c | _ => conj cs
  | disj cs =>
    let cs := (cs.map acFlatten).flatMap fun | disj xs => xs | FF => [] | c => [c]
    match cs with | [] => FF | [c] => c | _ => disj cs
  | c => c

/-- The fold of `ac_simplify` that drops the weaker clauses. -/
def dropWeaker (parts : Constr → List Constr) (cs : List Constr) : List Constr :=
  (cs.foldr (fun c (cs, ds) =>
    let d := parts c
    let isin (d' : List Constr) := d'.all fun x => d.contains x
    if ds.any isin then (cs, ds) else (c :: cs, d :: ds)) ([], [])).1

def acSimplify : Constr → Constr
  | conj cs =>
    let cs := cs.map acSimplify
    if cs.any (fun | FF => true | _ => false) then FF
    else match acFlatten (conj cs) with
      | conj cs' => conj (dropWeaker (fun | disj d => d | c => [c]) cs')
      | c => c
  | disj cs =>
    let cs := cs.map acSimplify
    if cs.any (fun | TT => true | _ => false) then TT
    else match acFlatten (disj cs) with
      | disj cs' => disj (dropWeaker (fun | conj d => d | c => [c]) cs')
      | c => c
  | c => c
end Constr

/-! ### Verdicts (`src/verdict.ml`) -/

inductive Err where
  | cast (e : String) (t t' : Enftype)
  | formula (msg : Option String) (f : TF) (t : Enftype)
  | conj (es : List Err)
  | disj (es : List Err)
  | rule (s : String)
  deriving Inhabited

namespace Err
mutual
def beq : Err → Err → Bool
  | cast e t u, cast e' t' u' => e == e' && t == t' && u == u'
  | formula m f t, formula m' f' t' => m == m' && f == f' && t == t'
  | conj es, conj ds | disj es, disj ds => beqL es ds
  | rule s, rule s' => s == s'
  | _, _ => false
def beqL : List Err → List Err → Bool
  | [], [] => true
  | c :: cs, d :: ds => beq c d && beqL cs ds
  | _, _ => false
end
instance : BEq Err := ⟨beq⟩

def toSexp : Err → Sexp
  | cast e t t' => .list [.atom "ECast", .atom e, ToSexp.toSexp t, ToSexp.toSexp t']
  | formula m f t => .list [.atom "EFormula", .atom (if m.isSome then "msg" else "nomsg"), ToSexp.toSexp f, ToSexp.toSexp t]
  | conj es => .list (.atom "EConj" :: es.map toSexp)
  | disj es => .list (.atom "EDisj" :: es.map toSexp)
  | rule _ => .atom "ERule"
instance : ToSexp Err := ⟨toSexp⟩

def acFlatten : Err → Err
  | conj es =>
    let es := (es.map acFlatten).flatMap fun | conj xs => xs | c => [c]
    match es with | [c] => c | _ => conj es
  | disj es =>
    let es := (es.map acFlatten).flatMap fun | disj xs => xs | c => [c]
    match es with | [c] => c | _ => disj es
  | c => c

def dropWeaker (parts : Err → List Err) (cs : List Err) : List Err :=
  (cs.foldr (fun c (cs, ds) =>
    let d := parts c
    let isin (d' : List Err) := d'.all fun x => d.contains x
    if ds.any isin then (cs, ds) else (c :: cs, d :: ds)) ([], [])).1

def acSimplify : Err → Err
  | conj es =>
    let es := es.map acSimplify
    if es.any (fun | disj [] => true | _ => false) then disj []
    else match acFlatten (conj es) with
      | conj es' => conj (dropWeaker (fun | disj d => d | c => [c]) es')
      | c => c
  | disj es =>
    let es := es.map acSimplify
    if es.any (fun | conj [] => true | _ => false) then conj []
    else match acFlatten (disj es) with
      | disj es' => disj (dropWeaker (fun | conj d => d | c => [c]) es')
      | c => c
  | c => c
end Err

inductive Verdict (α : Type) where
  | possible (xs : List α)
  | impossible (e : Err)
  deriving Inhabited

namespace Verdict
variable {α β : Type}
def map (f : List α → List β) : Verdict α → Verdict β
  | possible xs => possible (f xs)
  | impossible e => impossible e
def bind (x : Verdict α) (f : List α → Verdict β) : Verdict β :=
  match x with | possible xs => f xs | impossible e => impossible e
def conj (f : List α → List α → List α) : Verdict α → Verdict α → Verdict α
  | impossible c, impossible d => impossible (Err.acSimplify (.conj [c, d]))
  | impossible c, _ | _, impossible c => impossible c
  | possible c, possible d => possible (f c d)
def disj : Verdict α → Verdict α → Verdict α
  | impossible c, impossible d => impossible (Err.acSimplify (.disj [c, d]))
  | impossible _, d => d
  | c, impossible _ => c
  | possible c, possible d => possible (c ++ d)
def disjs : List (Verdict α) → Verdict α
  | [] => impossible (.disj [])
  | c :: cs => cs.foldl disj c
def all : List (Verdict α) → Verdict (List α)
  | [] => possible []
  | possible c :: cs => match all cs with
    | possible cs => possible (c :: cs)
    | impossible e => impossible e
  | impossible c :: cs => match all cs with
    | possible _ => impossible c
    | impossible d => impossible (Err.acSimplify (.disj [c, d]))
instance [ToSexp α] : ToSexp (Verdict α) where
  toSexp
    | possible xs => .list [.atom "Possible", .list (xs.map toSexp)]
    | impossible e => .list [.atom "Impossible", toSexp e]
end Verdict

/-- `Etc.cartesian`. -/
def optAll {α} (xs : List (Option α)) : Option (List α) := xs.mapM id

def cartesian {α} : List (List α) → List (List α)
  | [] => [[]]
  | l :: t => let rest := cartesian t; l.flatMap fun x => rest.map (x :: ·)

/-- How a solution was obtained: the choices of `aux` (which disjunct, which side, the held
    table of a deferred effect), from which `replay` rebuilds its clauses. -/
inductive Deriv where
  | leaf
  | one (d : Deriv)
  | all (ds : List Deriv)
  | pick (k : Nat) (d : Deriv)
  | ev (h : Option Held) (d : Deriv)
  deriving Inhabited

/-- The clauses of a solution, its constraint on the enforcement types, and its derivation. -/
abbrev Sol := List Clause × Constr × Deriv
abbrev Sols := Verdict Sol

instance : ToSexp Sol := ⟨fun (cs, c, _) => .list [.list (cs.map toSexp), toSexp c]⟩

/-- Every derivation of the solutions under `f`. -/
def wrapS (f : Deriv → Deriv) (v : Verdict Sol) : Verdict Sol :=
  v.map (List.map fun (cs, c, d) => (cs, c, f d))

/-- One solution of each part, together. -/
def tensorSol (ss : List Sol) : Sol :=
  (ss.flatMap (·.1), .conj (ss.map (·.2.1)), .all (ss.map (·.2.2)))

def tagOptions (name : String) (sols : List Sol) : List Sol :=
  match sols with
  | [] | [_] => sols
  | _ => (sols.zip (List.range sols.length)).map fun ((cs, c, d), i) =>
    (cs, Constr.acSimplify (.conj [c, .geq s!"{name}{i}" Enftype.obs]), d)

/-! ### Switches and lets -/

structure AggInfo where
  op : AggOp
  term : TT
  groups : List TVar
  result : TVar × Ty
  incremental : Option String

structure TopInfo where
  fn : String
  args : List TT
  groups : List TVar
  results : List (TVar × Ty)

inductive Switch where
  | once (i : Interval) (t : Trigger)
  | prev (i : Interval) (t : Trigger)
  | since (i : Interval) (t1 t2 : Trigger)
  | now (t : Trigger)
  | agg (ai : AggInfo) (t : Trigger)
  | top (ti : TopInfo) (t : Trigger)

instance : ToSexp Switch where
  toSexp
    | .once i t => .list [.atom "Once", toSexp i, toSexp t]
    | .prev i t => .list [.atom "Prev", toSexp i, toSexp t]
    | .since i t1 t2 => .list [.atom "Since", toSexp i, toSexp t1, toSexp t2]
    | .now t => .list [.atom "Now", toSexp t]
    | .agg ai t => .list [.atom "Agg", toSexp ai.op, toSexp ai.term, toSexp ai.groups,
        .list [toSexp ai.result.1, toSexp ai.result.2], toSexp ai.incremental, toSexp t]
    | .top ti t => .list [.atom "Top", .atom ti.fn, toSexp ti.args, toSexp ti.groups,
        .list (ti.results.map fun (v, tt) => .list [toSexp v, toSexp tt]), toSexp t]

structure LetD where
  name : String
  enftype : Option Enftype
  args : List (TVar × Option Ty)
  body : TF
  origin : TF
  cauSols : Sols
  supSols : Sols
  switchPos : Option Switch := none
  switchNeg : Option Switch := none
  filterTrigger : Option Trigger := none

instance : ToSexp LetD where
  toSexp ld := .list [.atom ld.name, toSexp ld.enftype,
    .list (ld.args.map fun (v, t) => .list [toSexp v, toSexp t]),
    toSexp ld.body, toSexp ld.origin, toSexp ld.cauSols, toSexp ld.supSols,
    toSexp ld.switchPos, toSexp ld.switchNeg, toSexp ld.filterTrigger]

abbrev LetMap := AMap LetD

/-- How one part of a let's clauses was made: `replay` of the part's body (with the context's span,
    table flag and held lets, the lets so far and the type), then `fixSols` and the guard. -/
structure LetPart where
  b : Span
  allowTable : Bool
  held : List LetD
  m : LetMap
  t : Enftype
  body : TF

/-- How the clauses of a let for one type were made: from its parts, which a solution's
    derivation lists (`.all`) when there are several, with `extra` added to each filter. -/
structure LetRecipe where
  name : String
  args : List (TVar × Option Ty)
  parts : List LetPart
  extra : Option TF := none

/-- What the switch of a `.now` let is made from: its name, the context (but its signature), the
    lets, the variables and the body (`typeLet`). -/
abbrev NowReplay := String × (Span × Bool × List LetD) × LetMap × Option (List TVar) × TF

/-- `Nformula.t`. -/
structure NFormula where
  letNames : List String
  heldNames : List String
  letMap : LetMap
  sols : Sols
  /-- What the solutions' clauses were replayed from: the context (but its signature), the lets
      and the formula. -/
  mainReplay : Option ((Span × Bool × List LetD) × LetMap × TF) := none
  /-- How the lets' clauses were made (`St.recipes`). -/
  recipes : List (String × LetRecipe) := []
  /-- What the `.now` lets' switches were made from (`St.nowReplays`). -/
  nowReplays : List NowReplay := []
  /-- What the `once` and `since` tables' switches were made from (`St.tableReplays`). -/
  tableReplays : List NowReplay := []
  /-- What the aggregations' switches were made from (`St.aggReplays`). -/
  aggReplays : List NowReplay := []

def sortedLets (m : LetMap) : List LetD :=
  (m.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)

instance : ToSexp NFormula where
  toSexp nf := .list [.list (nf.letNames.map .atom), .list (nf.heldNames.map .atom),
    .list ((sortedLets nf.letMap).map toSexp), toSexp nf.sols]

/-! ### Helpers on formulas -/

mutual
/-- The formula is past-only, of the operators `makePastOnly` handles (and leaves as they are). -/
def isPast : TF → Bool
  | .mk f _ => isPastF f
def isPastF : Form TVar Unit → Bool
  | .TT | .FF | .eqConst .. | .pred .. => true
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .once _ f | .historically _ f | .label _ f => isPast f
  | .and _ fs | .or _ fs => isPastL fs
  | .imp _ f g | .since _ _ f g => isPast f && isPast g
  | _ => false
def isPastL : List TF → Bool
  | [] => true
  | f :: fs => isPast f && isPastL fs
end

mutual
/-- `make_past_only` (no case for aggregations, `Predicate'`, lets or types). -/
def makePastOnly (p : Bool) : TF → Except String TF
  | .mk f _ => makePastOnlyF p f

def makePastOnlyF (p : Bool) : Form TVar Unit → Except String TF
  | .TT => pure (mkF .TT)
  | .FF => pure (mkF .FF)
  | .eqConst t d => pure (mkF (.eqConst t d))
  | .pred e ts => pure (mkF (.pred e ts))
  | .neg f => do pure (mkF (.neg (← makePastOnly (!p) f)))
  | .and s fs => do pure (mkF (.and s (← makePastOnlyL p fs)))
  | .or s fs => do pure (mkF (.or s (← makePastOnlyL p fs)))
  | .imp s f g => do pure (mkF (.imp s (← makePastOnly (!p) f) (← makePastOnly p g)))
  | .until _ i _ g => if p && i.hasZero then makePastOnly p g else if p then pure (mkF .FF) else pure (mkF .TT)
  | .since s i f g => do pure (mkF (.since s i (← makePastOnly (!p) f) (← makePastOnly p g)))
  | .exists x f => do pure (mkF (.exists x (← makePastOnly p f)))
  | .forall x f => do pure (mkF (.forall x (← makePastOnly p f)))
  | .prev i f => do pure (mkF (.prev i (← makePastOnly p f)))
  | .next .. => if p then pure (mkF .FF) else pure (mkF .TT)
  | .once i f => do pure (mkF (.once i (← makePastOnly p f)))
  | .eventually i f => if i.hasZero then makePastOnly p f else if p then pure (mkF .FF) else pure (mkF .TT)
  | .historically i f => do pure (mkF (.historically i (← makePastOnly p f)))
  | .always i f =>
    -- `makePastOnly (!p) (mkF (.neg f))`, unfolded
    if p && i.hasZero then do pure (mkF (.neg (mkF (.neg (← makePastOnly p f)))))
    else if p then pure (mkF .FF) else pure (mkF .TT)
  | .label s f => do pure (mkF (.label s (← makePastOnly p f)))
  | _ => throw "Match_failure: make_past_only"

def makePastOnlyL (p : Bool) : List TF → Except String (List TF)
  | [] => pure []
  | f :: fs => do pure ((← makePastOnly p f) :: (← makePastOnlyL p fs))
end

mutual
/-- A past-only formula that implies `form`, for the tables of held events (which excuse a
    deadline, so must imply what they stand for). `makePastOnly true` is not sound for this:
    the left side of `SINCE` flips its polarity, and `EVENTUALLY` and `ALWAYS` with `0` in
    their interval become their argument whatever the polarity. They agree on the formulas
    without future operators under `SINCE`, `ALWAYS` or a negated `EVENTUALLY`. -/
def pastUnder (p : Bool) : TF → Except String TF
  | .mk f _ => pastUnderForm p f

def pastUnderForm (p : Bool) : Form TVar Unit → Except String TF
  | .TT => pure (mkF .TT)
  | .FF => pure (mkF .FF)
  | .eqConst t d => pure (mkF (.eqConst t d))
  | .pred e ts => pure (mkF (.pred e ts))
  | .neg f => do pure (mkF (.neg (← pastUnder (!p) f)))
  | .and s fs => do pure (mkF (.and s (← pastUnderList p fs)))
  | .or s fs => do pure (mkF (.or s (← pastUnderList p fs)))
  | .imp s f g => do pure (mkF (.imp s (← pastUnder (!p) f) (← pastUnder p g)))
  | .until _ i _ g => if p && i.hasZero then pastUnder p g else pure (if p then mkF .FF else mkF .TT)
  | .since s i f g => do pure (mkF (.since s i (← pastUnder p f) (← pastUnder p g)))
  | .exists x f => do pure (mkF (.exists x (← pastUnder p f)))
  | .forall x f => do pure (mkF (.forall x (← pastUnder p f)))
  | .prev i f => do pure (mkF (.prev i (← pastUnder p f)))
  | .next .. => pure (if p then mkF .FF else mkF .TT)
  | .once i f => do pure (mkF (.once i (← pastUnder p f)))
  | .eventually i f => if p && i.hasZero then pastUnder p f else pure (if p then mkF .FF else mkF .TT)
  | .historically i f => do pure (mkF (.historically i (← pastUnder p f)))
  | .always .. => pure (if p then mkF .FF else mkF .TT)
  | .label s f => do pure (mkF (.label s (← pastUnder p f)))
  | _ => throw "Match_failure: make_past_only"

def pastUnderList (p : Bool) : List TF → Except String (List TF)
  | [] => pure []
  | f :: fs => do pure ((← pastUnder p f) :: (← pastUnderList p fs))
end

mutual
/-- `map_predicate`. -/
def mapPredicate (f : Bool → String → String) (pol : Bool) : TF → TF
  | .mk form0 info =>
  let form : Form TVar Unit := match form0 with
    | .TT => .TT | .FF => .FF | .eqConst t c => .eqConst t c
    | .agg s op t y g => .agg s op t y (mapPredicate f pol g)
    | .top s op t y g => .top s op t y (mapPredicate f pol g)
    | .pred r ts => .pred (f pol r) ts
    | .pred' r ts g => .pred' (f pol r) ts (mapPredicate f pol g)
    | .exists x g => .exists x (mapPredicate f pol g)
    | .forall x g => .forall x (mapPredicate f pol g)
    | .flet r e vs g h => .flet r e vs (mapPredicate f pol g) (mapPredicate f pol h)
    | .flet' r e vs g h => .flet' r e vs (mapPredicate f pol g) (mapPredicate f pol h)
    | .neg g => .neg (mapPredicate f (!pol) g)
    | .prev i g => .prev i (mapPredicate f pol g)
    | .once i g => .once i (mapPredicate f pol g)
    | .historically i g => .historically i (mapPredicate f pol g)
    | .eventually i g => .eventually i (mapPredicate f pol g)
    | .always i g => .always i (mapPredicate f pol g)
    | .next i g => .next i (mapPredicate f pol g)
    | .and s gs => .and s (mapPredicateList f pol gs)
    | .or s gs => .or s (mapPredicateList f pol gs)
    | .imp s g h => .imp s (mapPredicate f (!pol) g) (mapPredicate f pol h)
    | .since s i g h => .since s i (mapPredicate f pol g) (mapPredicate f pol h)
    | .until s i g h => .until s i (mapPredicate f pol g) (mapPredicate f pol h)
    | .type g ty => .type (mapPredicate f pol g) ty
    | .label s g => .label s (mapPredicate f pol g)
  .mk form info

/-- `gs.map (mapPredicate f pol)`. -/
def mapPredicateList (f : Bool → String → String) (pol : Bool) : List TF → List TF
  | [] => []
  | g :: gs => mapPredicate f pol g :: mapPredicateList f pol gs
end

def stripExists (f : TF) : TF := ((allExists f).2.getLast?).getD f

def destructNexts : TF → List Interval × List TF
  | .mk (.next i g) _ => let (is, fs) := destructNexts g; (i :: is, g :: fs)
  | _ => ([], [])

def Interval.isZero : Interval → Bool | .B a b => a.isZero && b.isZero | .U _ => false
def Interval.isBounded : Interval → Bool | .B .. => true | .U _ => false

/-- A value for `x`. The float is `0.0`, written by its bits, so that `(Float.ofBits 0).toBits == 0` tests that they are kept. -/
def dummyForVar (x : TVar) : TT :=
  .const (match x.2 with | .int => .int 0 | .str => .str "" | .float => .float (Float.ofBits 0))

def dummyVar (x : TVar) : TT := .var x

/-! ### Guards -/

/-- The context: the signature, the bound `b`, and whether tables may be guards. -/
structure Ctx where
  sg : Sig
  b : Span
  allowTable : Bool
  /-- The held lets made so far (for `replay`'s check of deferred effects). -/
  held : List LetD := []

def guardQuality (m : LetMap) (r : String) : Bool × Bool :=
  match m.find r with
  | some ld =>
    (ld.switchPos.isNone, match ld.switchPos with
      | some (.once ..) | some (.prev ..) | some (.since ..) | some (.agg ..) | some (.top ..) => true
      | _ => false)
  | none => (false, false)

def findMapIdx {α β} (xs : List α) (f : α → Option β) : Option (Nat × β) :=
  (xs.zip (List.range xs.length)).findSome? fun (x, i) => (f x).map (i, ·)

mutual
def pullGuardAux (m : LetMap) (x : TVar) (allowTable : Bool) (trigger : Trigger)
    (baseGuards : List (List TF)) (p : Bool) : TF → Option Trigger
  | filter@(.mk form info) =>
  let xv := dummyVar x
  let guarded : Option Trigger := some { guards := baseGuards.map (filter :: ·), filter := mkF .TT }
  match form, p with
  | .TT, false => none
  | .FF, true => none
  | .pred r trms, true =>
    if trms.any (· == xv) then
      let (unguardable, isTable) := guardQuality m r
      if unguardable || (isTable && !allowTable) then none else guarded
    else none
  | .eqConst trm _, true => if trm == xv then guarded else none
  | .neg f, _ => (pullGuardAux m x allowTable trigger baseGuards (!p) f).map fun t =>
      { t with filter := acSimplify (mkF (.neg t.filter)) }
  | .and _ fs, true =>
    (pullGuardFind m x allowTable trigger baseGuards true fs 0).map fun (i, t) =>
      let form := Form.and .N (fs.take i ++ t.filter :: (fs.drop i).drop 1)
      { t with filter := acSimplify (.mk form info) }
  | .and _ fs, false =>
    (pullGuardAll m x allowTable trigger baseGuards false fs).map fun ts =>
      { guards := ts.flatMap (·.guards), filter := acSimplify (mkF (.and .N (ts.map (Trigger.toFormula false)))) }
  | .or _ fs, false =>
    (pullGuardFind m x allowTable trigger baseGuards false fs 0).map fun (i, t) =>
      let form := Form.or .N (fs.take i ++ t.filter :: (fs.drop i).drop 1)
      { t with filter := acSimplify (.mk form info) }
  | .or _ fs, true =>
    (pullGuardAll m x allowTable trigger baseGuards true fs).map fun ts =>
      { guards := ts.flatMap (·.guards), filter := acSimplify (mkF (.or .N (ts.map (Trigger.toFormula true)))) }
  | .imp _ f1 f2, false =>
    match pullGuardAux m x allowTable trigger baseGuards true f1,
        pullGuardAux m x allowTable trigger baseGuards false f2 with
    | some t, _ => some { t with filter := acSimplify (mkF (.imp .N t.filter f2)) }
    | _, some t => some { t with filter := acSimplify (mkF (.imp .N f1 t.filter)) }
    | _, _ => none
  | .imp _ f1 f2, true =>
    match pullGuardAux m x allowTable trigger baseGuards false f1,
        pullGuardAux m x allowTable trigger baseGuards true f2 with
    | some t1, some t2 => some { guards := t1.guards ++ t2.guards, filter := filter }
    | _, _ => none
  | .exists y f, _ | .forall y f, _ =>
    if x.1 != y.1 then (pullGuardAux m x allowTable trigger baseGuards p f).map fun t => { t with filter := f }
    else none
  | .label s f, _ => (pullGuardAux m x allowTable trigger baseGuards p f).map fun t =>
      { t with filter := .mk (.label s t.filter) info }
  | .agg _ _ _ _ f, _ | .top _ _ _ _ f, _ =>
    (pullGuardAux m x allowTable trigger baseGuards p f).map fun t => { t with filter := filter }
  | _, _ => none

/-- `findMapIdx fs (pullGuardAux … p)`, counting from `i`. -/
def pullGuardFind (m : LetMap) (x : TVar) (allowTable : Bool) (trigger : Trigger)
    (baseGuards : List (List TF)) (p : Bool) : List TF → Nat → Option (Nat × Trigger)
  | [], _ => none
  | f :: fs, i =>
    match pullGuardAux m x allowTable trigger baseGuards p f with
    | some t => some (i, t)
    | none => pullGuardFind m x allowTable trigger baseGuards p fs (i + 1)

/-- `fs.mapM (pullGuardAux … p)`. -/
def pullGuardAll (m : LetMap) (x : TVar) (allowTable : Bool) (trigger : Trigger)
    (baseGuards : List (List TF)) (p : Bool) : List TF → Option (List Trigger)
  | [] => some []
  | f :: fs => do
    let t ← pullGuardAux m x allowTable trigger baseGuards p f
    let ts ← pullGuardAll m x allowTable trigger baseGuards p fs
    pure (t :: ts)
end

def tryPullingGuard (m : LetMap) (x : TVar) (p : Bool) (trigger : Trigger) (allowTable : Bool) : Option Trigger :=
  let xv := dummyVar x
  let withExisting := !trigger.guards.isEmpty && trigger.guards.all fun fs => fs.any fun g =>
    match g.form with
    | .pred r trms =>
      let (unguardable, isTable) := guardQuality m r
      if unguardable || (isTable && !allowTable) then false else trms.any (· == xv)
    | _ => false
  if withExisting then some trigger
  else
    let base := if trigger.guards.isEmpty then [[]] else trigger.guards
    pullGuardAux m x allowTable trigger base p trigger.filter

/-- Each guard of the trigger has `x = d` for some `d`. -/
def eqGuarded (x : TVar) (trigger : Trigger) : Bool :=
  !trigger.guards.isEmpty && trigger.guards.all fun fs => fs.any fun g =>
    match g.form with
    | .eqConst trm _ => trm == dummyVar x
    | _ => false

def pullGuard (ctx : Ctx) (m : LetMap) (x : TVar) (p : Bool) (trigger : Trigger) : Option Trigger :=
  let r := tryPullingGuard m x p trigger false
  let r := match r with
    | none => if ctx.allowTable then tryPullingGuard m x p trigger true else none
    | _ => r
  let r := match r with
    | none => if eqGuarded x trigger then some trigger else none
    | _ => r
  r.map Trigger.dedup

def triggerVars (t : Trigger) : List TVar := setOfList ((t.filter :: t.guards.flatten).flatMap fv)

mutual
/-- The formula has a quantifier (outside aggregations and lets, which triggers do not have). -/
def hasQuant : TF → Bool
  | .mk f _ => hasQuantF f
def hasQuantF : Form TVar Unit → Bool
  | .exists .. | .forall .. => true
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f => hasQuant f
  | .and _ fs | .or _ fs => hasQuantL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => hasQuant f || hasQuant g
  | _ => false
def hasQuantL : List TF → Bool
  | [] => false
  | f :: fs => hasQuant f || hasQuantL fs
end

def normalizeTrigger (ctx : Ctx) (m : LetMap) (vars : Option (List TVar)) (trigger : Trigger) (p : Bool) :
    Verdict Trigger :=
  let vars := vars.getD (triggerVars trigger)
  vars.foldr (fun x v => match v with
    | .possible [t] =>
      if hasQuant t.filter || t.guards.any (·.any hasQuant) then .impossible (.rule "quantified trigger") else
      match pullGuard ctx m x p t with
      | none => .impossible (.rule "not guarded")
      | some t => .possible [t]
    | other => other) (.possible [trigger])

def normalizeTriggerBestEffort (ctx : Ctx) (m : LetMap) (vars : Option (List TVar)) (trigger : Trigger) (p : Bool) :
    Trigger :=
  let vars := vars.getD (triggerVars trigger)
  vars.foldr (fun x t => (pullGuard ctx m x p t).getD t) trigger

/-- `normalizeTriggerBestEffort` with `p = true`, refusing a quantified trigger (`rebuildNow`). -/
def normalizeTriggerBestChecked (ctx : Ctx) (m : LetMap) (vars : Option (List TVar)) (trigger : Trigger) :
    Option Trigger :=
  let vars := vars.getD (triggerVars trigger)
  vars.foldr (fun x o => o.bind fun t =>
    if hasQuant t.filter || t.guards.any (·.any hasQuant) then none
    else some ((pullGuard ctx m x true t).getD t)) (some trigger)

def mergeClausesConstr (a b : List Sol) : List Sol :=
  (cartesian [a, b]).map fun ccs =>
    (ccs.flatMap (·.1), Constr.acSimplify (.conj (ccs.map (·.2.1))), .all (ccs.map (·.2.2)))

def fixPredicateNames (m : LetMap) (pol : Bool) (e : String) : String :=
  match m.find e with
  | some { switchNeg := some _, .. } => e ++ (if pol then "_pos" else "_neg")
  | _ => e

def fixSols (m : LetMap) (sols : List Sol) : List Sol :=
  sols.map fun (clauses, c) =>
    (clauses.map fun cl =>
      { trigger := { guards := cl.trigger.guards.map (·.map (mapPredicate (fixPredicateNames m) false)),
                     filter := mapPredicate (fixPredicateNames m) false cl.trigger.filter },
        effects := cl.effects.map (Effect.mapPredicate (fixPredicateNames m)), labels := cl.labels }, c)

/-! ### Typing (`types`) -/

structure St where
  held : List LetD := []
  unguarded : List Err := []
  /-- The recipes of the lets' clauses, by `name ++ "#cau"` or `name ++ "#sup"`. -/
  recipes : List (String × LetRecipe) := []
  /-- What the `.now` lets' switches were made from, latest first. -/
  nowReplays : List NowReplay := []
  /-- What the `once` and `since` tables' switches were made from, latest first. -/
  tableReplays : List NowReplay := []
  /-- What the aggregations' switches were made from, latest first. -/
  aggReplays : List NowReplay := []

abbrev EM := StateT St (Except String)

def liftE {α} (x : Except String α) : EM α := StateT.lift x

/-- `[a, ∞)` becomes `[a, b]`, or `[a, a]` if `b < a` (the deadline must be in the interval). -/
def setB (b : Span) : Interval → Interval
  | .U a => if a.minSeconds ≤ b.minSeconds then .B a b else .B a a
  | i => i

def Interval.left : Interval → Span | .B a _ => a | .U a => a


/-- A step of `normalizeTrigger` that refuses triggers with a quantifier: pulling a guard out
    of one frees its variable (no formula of the benchmarks needs it). -/
def quantStep (ctx : Ctx) (m : LetMap) (p : Bool) (x : TVar) (v : Option Trigger) : Option Trigger :=
  v.bind fun t => if hasQuant t.filter || t.guards.any (·.any hasQuant) then none else pullGuard ctx m x p t

/-- What `heldOf` makes for a formula, but its name: the parameters of the held let, its
    window, inner formula, body and trigger, and the arguments and marker of the excuse. -/
structure HeldSpec where
  params : List TVar
  window : Interval
  inner : TF
  body : TF
  trigger : Trigger
  args : List TT
  marker : Bool

def heldSpecMake (ctx : Ctx) (m : LetMap) (window : Interval) (a : Int) (params : List TVar) (f : TF)
    (args : List TT) : Except String (Option HeldSpec) := do
  if hasQuant f then return none
  match params.foldr (quantStep ctx m true) (some (Trigger.make f)) with
  | some trigger =>
    let trigger := { trigger with filter := ← pastUnder true trigger.filter }
    return some { params, window, inner := f, body := mkF (.once window f), trigger, args, marker := a == 0 }
  | none => return none

/-- The pure part of `held_of`. -/
def heldSpec (ctx : Ctx) (m : LetMap) (i : Interval) (f : TF) : Except String (Option HeldSpec) := do
  let a := (Interval.left i).minSeconds
  match i with
  | .B _ bnd =>
    if bnd.minSeconds ≥ a then
      let window := Interval.B (.second 0) (.second (bnd.minSeconds - a))
      let params := fv f
      match ← heldSpecMake ctx m window a params f (params.map dummyVar) with
      | some h => return some h
      | none =>
        match f.form with
        | .pred r trms =>
          match ctx.sg.find? r with
          | some (.pred p) =>
            let params := (p.argTtts.zip (List.range p.argTtts.length)).map fun ((_, ttt), k) =>
              match ttt with | .const tt => some (s!"_h{k}", tt) | _ => none
            match optAll params with
            | some params =>
              if params.length == trms.length then
                heldSpecMake ctx m window a params (mkF (.pred r (params.map dummyVar))) trms
              else return none
            | none => return none
          | _ => return none
        | _ => return none
    else return none
  | .U _ => return none

/-- `held_of`. -/
def heldOf (ctx : Ctx) (m : LetMap) (i : Interval) (f : TF) : EM (Option Held) := do
  match ← liftE (heldSpec ctx m i f) with
  | none => return none
  | some hs =>
    let st ← get
    let name ← match st.held.find? (·.body == hs.body) with
      | some h => pure h.name
      | none =>
        -- apart from the events; `renameLets` renames the lets called `Held…`
        let name := s!"Held{EF.startAt ctx.sg.eventNames + st.held.length}"
        let imp : Sols := .impossible (.formula none hs.inner Enftype.obs)
        let args := hs.params.map fun v => (v, (none : Option Ty))
        let h : LetD := { name, enftype := none, args, body := hs.body, origin := hs.body, cauSols := imp, supSols := imp, switchPos := some (.once hs.window hs.trigger) }
        set { st with held := st.held ++ [h] }
        pure name
    return some { name, args := hs.args, marker := hs.marker }

/-- The held let of a derivation is the one `heldOf` makes for `f` in `i`, among `hl`. -/
def heldOk (ctx : Ctx) (m : LetMap) (hl : List LetD) (i : Interval) (f : TF) : Option Held → Bool
  | none => true
  | some h =>
    match heldSpec ctx m i f with
    | .ok (some hs) =>
      h.args == hs.args && h.marker == hs.marker && (fNames f).all (!EF.reservedName ·) && hl.any fun ld =>
        ld.name == h.name && hs.body == ld.body && ld.args.map (·.1) == hs.params &&
          match ld.switchPos with
          | some (.once w t) => w == hs.window && hs.trigger == t
          | _ => false
    | _ => false

def addClauseLabel (s : String) (sols : Sols) : Sols :=
  sols.map fun ss => ss.map fun (cs, c) => (cs.map fun cl => { cl with labels := s :: cl.labels }, c)

def withFilter (f : TF → TF) (sols : List Sol) : List Sol :=
  sols.map fun (cs, c) => (cs.map fun cl => { cl with trigger := { cl.trigger with filter := acSimplify (f cl.trigger.filter) } }, c)

def andN (fs : List TF) : TF := mkF (.and .N fs)
def negF (f : TF) : TF := mkF (.neg f)

def sigEnftype (sg : Sig) (e : String) : Except String Enftype := do
  match ← sg.findExn e with
  | .pred p => pure p.enftype
  | .func _ => throw "unpred is undefined for Funs"

mutual
/-- The relation of the first conjunct that is an atom without functions and with the argument `x`: the loader makes a
    guard of it. -/
def firstAtom (x : TVar) : TF → Option String
  | .mk (.pred r ts) _ => if ts.all (·.isAtom) && ts.contains (dummyVar x) then some r else none
  | .mk (.and _ fs) _ => firstAtomL x fs
  | _ => none

def firstAtomL (x : TVar) : List TF → Option String
  | [] => none
  | f :: fs => match firstAtom x f with
    | some r => some r
    | none => firstAtomL x fs
end

/-- The loader cannot give `x` a value: the guards do not have it, and no atom among the conjuncts does, or the first
    one that does is of a let without rows. -/
def lostGuard (m : LetMap) (x : TVar) (t : Trigger) : Bool :=
  (fv t.filter).contains x && (t.guards.isEmpty || !t.guards.all (·.any fun g => (fv g).contains x)) &&
    match firstAtom x t.filter with
    | some r => (guardQuality m r).1
    | none => true

/-- The trigger with a guard for `x`, the variable of the quantifier, if it has none (the effects do not
    have it) and can be guarded. -/
def guardOwn (ctx : Ctx) (m : LetMap) (p : Bool) (x : TVar) (t : Trigger) : Trigger :=
  if lostGuard m x t then (quantStep ctx m p x (some t)).getD t else t

/-- Normalise the triggers of a quantifier's clauses (`Forall` when causing,
`Exists` when suppressing). -/
def quantClauses (ctx : Ctx) (m : LetMap) (p : Bool) (x : TVar) (sols : List Sol) : Except String Sols := do
  let vs ← sols.mapM fun (clauses, constr) => do
    let cvs ← clauses.mapM fun cl => do
      let vars ← Effect.fvs cl.effects
      match normalizeTrigger ctx m (some vars) cl.trigger p with
      | .possible [t] => pure (Verdict.possible [{ cl with trigger := guardOwn ctx m p x t }])
      | .impossible e => pure (.impossible e)
      | _ => throw "Match_failure: normalize_trigger"
    pure (match Verdict.all cvs with
      | .possible cls => Verdict.possible [(cls.flatten, constr)]
      | .impossible e => .impossible e)
  return Verdict.disjs vs

/-- The clauses of a NEXT, or none. -/
def nextClauses (is : List Interval) (requireEffect : Bool) (sols : List Sol) : Except String (List Sol) :=
  sols.filterMapM fun (clauses, constr) => do
    let cls ← clauses.mapM fun cl => do
      let suppressed := cl.effects.filterMap fun | .sup r ts => some (mkF (.pred r ts)) | _ => none
      let trivial := match cl.trigger.filter.form with
        | .TT => true
        | _ => suppressed.contains cl.trigger.filter
      if trivial && cl.effects.all Effect.isSimple && !(requireEffect && cl.effects.isEmpty) && !cl.effects.isEmpty then
        pure (some { trigger := Trigger.make (mkF .TT), effects := ← cl.effects.mapM (Effect.nextize is), labels := cl.labels })
      else pure none
    pure ((optAll cls).map (·, constr))

/-! ### `subst` and `next` keep the size (for the termination of `aux`) -/

theorem except_bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_map_ok {α β : Type} {x : Except String α} {k : α → β} {b : β}
    (h : (k <$> x) = .ok b) : ∃ a, x = .ok a ∧ k a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by injection h⟩

mutual
/-- A substitution changes terms and variables only. -/
theorem size_subst (v : VMap TVar (Term TVar)) : ∀ (f : TF) {g : TF}, subst v f = .ok g → F.size g = F.size f
  | .mk form info, g, h => by
    unfold subst at h
    cases form with
    | TT | FF | eqConst | pred =>
      obtain ⟨_, e, h⟩ := except_bind_ok h
      cases e; cases h; rfl
    | pred' _ _ f | «exists» _ f | «forall» _ f | flet _ _ _ _ f | flet' _ _ _ _ f =>
      obtain ⟨_, e, h⟩ := except_bind_ok h
      obtain ⟨_, e', h⟩ := except_bind_ok h
      cases e'; cases h
      simp only [F.size, Form.size, size_subst _ f e]
    | neg f | prev _ f | once _ f | historically _ f | eventually _ f | always _ f | next _ f | type f _ | label _ f =>
      obtain ⟨_, e, h⟩ := except_bind_ok h
      obtain ⟨_, e', rfl⟩ := except_map_ok e
      cases h
      simp only [F.size, Form.size, size_subst _ f e']
    | and _ fs | or _ fs =>
      obtain ⟨_, e, h⟩ := except_bind_ok h
      obtain ⟨_, e', rfl⟩ := except_map_ok e
      cases h
      simp only [F.size, Form.size, sizeL_subst _ fs e']
    | imp _ f g | since _ _ f g | «until» _ _ f g =>
      obtain ⟨_, e, h⟩ := except_bind_ok h
      obtain ⟨_, e', h⟩ := except_bind_ok h
      obtain ⟨_, e'', h⟩ := except_bind_ok h
      cases e''; cases h
      simp only [F.size, Form.size, size_subst _ f e, size_subst _ g e']
    | agg _ _ _ _ f | top _ _ _ _ f =>
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, e, h⟩ := except_bind_ok h
      obtain ⟨_, e', h⟩ := except_bind_ok h
      cases e'; cases h
      simp only [F.size, Form.size, size_subst _ f e]
theorem sizeL_subst (v : VMap TVar (Term TVar)) : ∀ (fs : List TF) {gs : List TF}, substList v fs = .ok gs →
    F.sizeL gs = F.sizeL fs
  | [], gs, h => by rw [substList] at h; cases h; rfl
  | f :: fs, gs, h => by
    rw [substList] at h
    obtain ⟨f', e, h⟩ := except_bind_ok h
    obtain ⟨fs', e', h⟩ := except_bind_ok h
    cases h; rw [F.sizeL, F.sizeL, size_subst v f e, sizeL_subst v fs e']
end

/-- The formula under a chain of `next`. -/
def lastNext (g : TF) : TF := (g :: (destructNexts g).2).getLast?.getD g

theorem size_destructNexts : ∀ (g : TF), ∀ x ∈ (destructNexts g).2, F.size x < F.size g
  | .mk form info, x, h => by
    cases form with
    | next i g =>
      rw [destructNexts] at h
      rw [F.size, Form.size]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := size_destructNexts g x h; omega
    | _ => simp [destructNexts] at h

theorem size_lastNext (g : TF) : F.size (lastNext g) ≤ F.size g := by
  unfold lastNext
  cases h : (g :: (destructNexts g).2).getLast? with
  | none => exact Nat.le_refl _
  | some x =>
    rcases List.mem_cons.1 (List.mem_of_getLast? h) with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (size_destructNexts g x h)

set_option linter.unusedVariables false in -- `hl`, `hs` are for the termination proof
mutual
/-- The solutions for `f`: how to cause it (`t` causable) or to make it false (`t` suppressable). -/
def aux (ctx : Ctx) (m : LetMap) (t : Enftype) (f : TF) : EM Sols := do
  let ok (sols : List Sol) : EM Sols := pure (.possible sols)
  let r : Sols ← match Enftype.isCausable t, Enftype.isSuppressable t with
  | true, true => pure (.impossible (.formula (some "both") f t))
  | true, false =>
    match hf : f.form with
    | .TT => ok [([{ trigger := Trigger.make (mkF .TT), effects := [], labels := [] }], .TT, .leaf)]
    | .pred e terms =>
      match m.find e with
      | some df => pure (df.cauSols.map fun sols => sols.map fun (_, c, _) =>
          ([{ trigger := Trigger.make (mkF .TT), effects := [.cau s!"Cau_{e}" terms], labels := [] }], c, .leaf))
      | none =>
        if (ctx.sg.find? e).isSome then
          let et ← liftE (sigEnftype ctx.sg e)
          if Enftype.isCausable et then
            ok [([{ trigger := Trigger.make (mkF .TT), effects := [.cau e terms], labels := [] }],
              .conj [.leq e et, .geq e Enftype.caubot], .leaf)]
          else pure (.impossible (.cast e Enftype.cau et))
        else pure (.impossible (.cast e Enftype.obs Enftype.cau))
    | .neg g => pure (wrapS .one (← aux ctx m (Enftype.neg t) g))
    | .and _ fs =>
      let vs ← auxL ctx m t fs
      pure ((Verdict.all vs).bind fun sols =>
        Verdict.disjs ((cartesian sols).map fun ss => .possible [tensorSol ss]))
    | .or .L (g :: fs) =>
      pure ((wrapS .one (← aux ctx m t g)).map (withFilter fun flt => andN (flt :: fs.map negF)))
    | .or .R fs =>
      match hl : fs.getLast? with
      | none => liftE (throw "List.last_exn")
      | some g =>
        let fs := fs.dropLast
        pure ((wrapS .one (← aux ctx m t g)).map (withFilter fun flt => andN (flt :: fs.map negF)))
    | .or _ fs => runOr ctx m t [] fs
    | .imp .L g h =>
      pure ((wrapS .one (← aux ctx m (Enftype.neg t) g)).map (withFilter fun flt => andN [flt, negF h]))
    | .imp .R g h =>
      pure ((wrapS .one (← aux ctx m t h)).map (withFilter fun flt => andN [flt, g]))
    | .imp _ g h =>
      let b ← aux ctx m t h
      let a ← aux ctx m (Enftype.neg t) g
      pure (Verdict.disj ((wrapS (.pick 0) a).map (withFilter fun flt => andN [flt, negF h]))
        ((wrapS (.pick 1) b).map (withFilter fun flt => andN [flt, g])))
    | .exists x g =>
      match hs : subst [(x, dummyForVar x)] g with
      | .error e => liftE (throw e)
      | .ok g => pure (wrapS .one (← aux ctx m t g))
    | .forall x g =>
      match wrapS .one (← aux ctx m t g) with
      | .impossible e => pure (.impossible e)
      | .possible sols => liftE (quantClauses ctx m false x sols)
    | .eventually i g =>
      match ← aux ctx m t g with
      | .impossible e => pure (.impossible e)
      | .possible sols =>
        let held ← heldOf ctx m (setB ctx.b i) g
        let sols := sols.map fun (cs, c, d) => (cs, c, Deriv.ev held d)
        let sols ← liftE (sols.filterMapM fun (clauses, constr) => do
          let cls ← clauses.mapM fun cl => do
            let trivial := cl.trigger.guards.isEmpty && match cl.trigger.filter.form with | .TT => true | _ => false
            -- only clauses that cause, as for ALWAYS
            if trivial && cl.effects.all (fun | .cau .. => true | _ => false) then
              pure (some { cl with effects := ← cl.effects.mapM (Effect.eventualize (setB ctx.b i) held) })
            else pure none
          pure (match optAll cls with
            | some cls => if i.hasZero || cls.any (!·.effects.isEmpty) then some (cls, constr) else none
            | none => none))
        match sols with
        | [] => pure (.impossible (.formula (some "eventually") g t))
        | sols => ok sols
    | .until _ i g h =>
      match g.form with
      | .TT => pure (wrapS .one (← aux ctx m t (.mk (.eventually i h) f.info)))
      | _ => if i.hasZero then pure (wrapS .one (← aux ctx m t h)) else pure (.impossible (.formula none f t))
    | .next i g =>
      if !Interval.isZero i && i.hasZero then
        let is := i :: (destructNexts g).1
        let chainOk := is.length ≤ 1 || is.all fun i => !Enf.Interval.isBounded i && i.hasZero
        let is := is.map (setB ctx.b)
        let g := lastNext g
        match wrapS .one (← aux ctx m t g) with
        | .impossible e => pure (.impossible e)
        | .possible sols =>
          let sols := if !chainOk then [] else sols
          match (← liftE (nextClauses is true sols)).filter (!·.1.isEmpty) with
          | [] => pure (.impossible (.formula (some "next") g t))
          | sols => ok sols
      else pure (.impossible (.formula none f t))
    | .label s g => pure (addClauseLabel s (wrapS .one (← aux ctx m t g)))
    | _ => pure (.impossible (.formula none f t))
  | false, true =>
    match hf : f.form with
    | .FF => ok [([{ trigger := Trigger.make (mkF .TT), effects := [], labels := [] }], .TT, .leaf)]
    | .pred e terms =>
      match m.find e with
      | some df => pure (df.supSols.map fun sols => sols.map fun (_, c, _) =>
          ([{ trigger := Trigger.make f, effects := [.cau s!"Sup_{e}" terms], labels := [] }], c, .leaf))
      | none =>
        if (ctx.sg.find? e).isSome then
          let et ← liftE (sigEnftype ctx.sg e)
          if Enftype.isSuppressable et then
            ok [([{ trigger := Trigger.make f, effects := [.sup e terms], labels := [] }],
              .conj [.leq e et, .geq e Enftype.sup], .leaf)]
          else pure (.impossible (.cast e et Enftype.sup))
        else pure (.impossible (.cast e Enftype.obs Enftype.sup))
    | .neg g => pure (wrapS .one (← aux ctx m (Enftype.neg t) g))
    | .or _ fs =>
      let vs ← auxL ctx m t fs
      pure ((Verdict.all vs).map fun solsList => (cartesian solsList).map tensorSol)
    | .and .L (g :: fs) =>
      pure ((wrapS .one (← aux ctx m t g)).map (withFilter fun flt => andN (flt :: fs)))
    | .and .R fs =>
      match hl : fs.getLast? with
      | none => liftE (throw "List.last_exn")
      | some g =>
        let fs := fs.dropLast
        pure ((wrapS .one (← aux ctx m t g)).map (withFilter fun flt => andN (flt :: fs)))
    | .and _ fs => runAnd ctx m t [] fs
    | .imp _ g h =>
      -- `g → h` is false only if `g` holds and `h` does not: both must be enforced, as for
      -- `¬g ∨ h` (enforcing one side under a filter on the other is unsound).
      let a ← aux ctx m (Enftype.neg t) g
      let b ← aux ctx m t h
      pure ((Verdict.all [a, b]).map fun solsList => (cartesian solsList).map tensorSol)
    | .forall x g =>
      match hs : subst [(x, dummyForVar x)] g with
      | .error e => liftE (throw e)
      | .ok g => pure (wrapS .one (← aux ctx m t g))
    | .exists x g =>
      match wrapS .one (← aux ctx m t g) with
      | .impossible e => pure (.impossible e)
      | .possible sols => liftE (quantClauses ctx m true x sols)
    | .always i g =>
      match ← aux ctx m t g with
      | .impossible e => pure (.impossible e)
      | .possible sols =>
        let held ← heldOf ctx m (setB ctx.b i) (acSimplify (negF g))
        let sols := sols.map fun (cs, c, d) => (cs, c, Deriv.ev held d)
        let sols ← liftE (sols.filterMapM fun (clauses, constr) => do
          let cls ← clauses.mapM fun cl => do
            let trivial := cl.trigger.guards.isEmpty && match cl.trigger.filter.form with | .TT => true | _ => false
            if trivial && cl.effects.all (fun | .cau .. => true | _ => false) then
              pure (some { cl with effects := ← cl.effects.mapM (Effect.eventualize (setB ctx.b i) held) })
            else pure none
          pure (match optAll cls with
            | some cls => if i.hasZero || cls.any (!·.effects.isEmpty) then some (cls, constr) else none
            | none => none))
        ok sols
    | .until s i g h =>
      -- `g U_I h` with `0 ∈ I` holds at once if `h` does, and later only if `g` holds now:
      -- both must be made false (making `g ∧ h` false is not enough).
      if i.hasZero then pure (wrapS .one (← aux ctx m t (.mk (.or s [g, h]) f.info)))
      else pure (wrapS .one (← aux ctx m t g))
    | .next i g =>
      if !Interval.isZero i && i.hasZero then
        let is := i :: (destructNexts g).1
        let chainOk := is.length ≤ 1 || !is.any Interval.isBounded
        let is := is.map (setB ctx.b)
        let g := lastNext g
        match wrapS .one (← aux ctx m t g) with
        | .impossible e => pure (.impossible e)
        | .possible sols =>
          let sols := if !chainOk then [] else sols
          match ← liftE (nextClauses is true sols) with
          | [] => pure (.impossible (.formula (some "next") g t))
          | sols => ok sols
      else pure (.impossible (.formula none f t))
    | .label s g => pure (addClauseLabel s (wrapS .one (← aux ctx m t g)))
    | _ => pure (.impossible (.formula none f t))
  | false, false => liftE (throw "Assert_failure: types")
  return r.map (fixSols m)
termination_by F.size f
decreasing_by
  all_goals first
    | (simp only [F.size_form f, hf, Form.size, F.sizeL]; omega)
    | (simp only [F.size_form f, hf, Form.size]
       have := F.size_lt_sizeL (List.mem_of_getLast? hl); omega)
    | (simp only [F.size_form f, hf, Form.size]
       have := size_subst _ _ hs; omega)
    | (refine Nat.lt_of_le_of_lt (size_lastNext _) ?_
       simp only [F.size_form f, hf, Form.size]; omega)
    | (simp only [F.size_form f, hf, Form.size, F.size, F.sizeL]; omega)

/-- `fs.mapM (aux ctx m t)`. -/
def auxL (ctx : Ctx) (m : LetMap) (t : Enftype) : List TF → EM (List Sols)
  | [] => pure []
  | f :: fs => do return (← aux ctx m t f) :: (← auxL ctx m t fs)
termination_by fs => F.sizeL fs
decreasing_by all_goals (simp only [F.sizeL]; omega)

/-- The disjunction of an OR's options (when causing), last ones first as in OCaml. -/
def runOr (ctx : Ctx) (m : LetMap) (t : Enftype) (left : List TF) : List TF → EM Sols
  | [] => pure (.impossible (.disj []))
  | g :: right => do
    let rest ← runOr ctx m t (g :: left) right
    let here := wrapS (.pick left.length) (← aux ctx m t g)
    return Verdict.disj (here.map (withFilter fun flt => andN (flt :: (left ++ right).map negF))) rest
termination_by fs => F.sizeL fs
decreasing_by all_goals (simp only [F.sizeL]; omega)

def runAnd (ctx : Ctx) (m : LetMap) (t : Enftype) (left : List TF) : List TF → EM Sols
  | [] => pure (.impossible (.disj []))
  | g :: right => do
    let rest ← runAnd ctx m t (g :: left) right
    let here := wrapS (.pick left.length) (← aux ctx m t g)
    return Verdict.disj (here.map (withFilter fun flt => andN (flt :: left ++ right))) rest
termination_by fs => F.sizeL fs
decreasing_by all_goals (simp only [F.sizeL]; omega)
end

/-! ### Replay: the clauses of a derivation -/

/-- The clause list of one solution, as `withFilter` changes it. -/
def filterCls (f : TF → TF) (cs : List Clause) : List Clause :=
  cs.map fun cl => { cl with trigger := { cl.trigger with filter := acSimplify (f cl.trigger.filter) } }


/-- The clauses of `quantClauses` for one solution: `normalizeTrigger` with `quantStep`. -/
def quantCls (ctx : Ctx) (m : LetMap) (p : Bool) (x : TVar) (cs : List Clause) : Option (List Clause) :=
  cs.mapM fun cl =>
    match Effect.fvs cl.effects with
    | .ok vars => (vars.foldr (quantStep ctx m p) (some cl.trigger)).map fun t => { cl with trigger := guardOwn ctx m p x t }
    | .error _ => none

/-- The clauses of `nextClauses` for one solution. -/
def nextCls (is : List Interval) (cs : List Clause) : Option (List Clause) :=
  match nextClauses is true [(cs, .TT, .leaf)] with
  | .ok [(cs', _, _)] => some cs'
  | _ => none

/-- The clauses of an `EVENTUALLY` (or, when suppressing, an `ALWAYS`) for one solution. -/
def evCls (i : Interval) (held : Option Held) (cauOnly : Bool) (cs : List Clause) :
    Option (List Clause) :=
  cs.mapM fun cl =>
    let trivial := cl.trigger.guards.isEmpty && match cl.trigger.filter.form with | .TT => true | _ => false
    let simple := if cauOnly then cl.effects.all (fun | .cau .. => true | _ => false)
      else cl.effects.all Effect.isSimple
    if trivial && simple then
      match cl.effects.mapM (Effect.eventualize i held) with
      | .ok effects => some { cl with effects }
      | .error _ => none
    else none

/-- The clauses that the derivation `d` gives for enforcing `f` with type `t`, rebuilt as
    `aux` builds them, or `none` if `d` is not a derivation of `aux` for `f`. -/
def replay (ctx : Ctx) (m : LetMap) (t : Enftype) (f : TF) (d : Deriv) : Option (List Clause) :=
  let r : Option (List Clause) := match Enftype.isCausable t, Enftype.isSuppressable t, f.form, d with
  -- causing
  | true, false, .TT, .leaf => some [{ trigger := Trigger.make (mkF .TT), effects := [], labels := [] }]
  | true, false, .pred e terms, .leaf =>
    match m.find e with
    | some _ => some [{ trigger := Trigger.make (mkF .TT), effects := [.cau s!"Cau_{e}" terms], labels := [] }]
    | none =>
      match sigEnftype ctx.sg e with
      | .ok et => if (ctx.sg.find? e).isSome && Enftype.isCausable et then
          some [{ trigger := Trigger.make (mkF .TT), effects := [.cau e terms], labels := [] }] else none
      | .error _ => none
  | true, false, .neg g, .one d => replay ctx m (Enftype.neg t) g d
  | true, false, .and _ fs, .all ds =>
    if fs.length = ds.length then
      ((fs.zip ds).attach.mapM fun (x : {x // x ∈ fs.zip ds}) => replay ctx m t x.1.1 x.1.2).map List.flatten
    else none
  | true, false, .or .L (g :: fs), .one d =>
    (replay ctx m t g d).map (filterCls fun flt => andN (flt :: fs.map negF))
  | true, false, .or .R fs, .one d =>
    match fs.getLast? with
    | some g => (replay ctx m t g d).map (filterCls fun flt => andN (flt :: fs.dropLast.map negF))
    | none => none
  | true, false, .or .N fs, .pick k d =>
    match fs[k]? with
    | some g =>
      let left := (fs.take k).reverse
      let right := fs.drop (k + 1)
      (replay ctx m t g d).map (filterCls fun flt => andN (flt :: (left ++ right).map negF))
    | none => none
  | true, false, .imp .L g h, .one d =>
    (replay ctx m (Enftype.neg t) g d).map (filterCls fun flt => andN [flt, negF h])
  | true, false, .imp .R g h, .one d =>
    (replay ctx m t h d).map (filterCls fun flt => andN [flt, g])
  | true, false, .imp .N g h, .pick 0 d =>
    (replay ctx m (Enftype.neg t) g d).map (filterCls fun flt => andN [flt, negF h])
  | true, false, .imp .N g h, .pick 1 d =>
    (replay ctx m t h d).map (filterCls fun flt => andN [flt, g])
  | true, false, .exists x g, .one d =>
    match subst [(x, dummyForVar x)] g with
    | .ok g' => replay ctx m t g' d
    | .error _ => none
  | true, false, .forall _ g, .one d => none
  | true, false, .eventually i g, .ev held d =>
    if !heldOk ctx m ctx.held (setB ctx.b i) g held then none else
    (replay ctx m t g d).bind fun cs => (evCls (setB ctx.b i) held true cs).bind fun cls =>
      if i.hasZero || cls.any (!·.effects.isEmpty) then some cls else none
  | true, false, .until _ i g h, .one d =>
    match g.form with
    | .TT => replay ctx m t (.mk (.eventually i h) f.info) d
    | _ => if i.hasZero then replay ctx m t h d else none
  | true, false, .next i g, .one d =>
    if !Interval.isZero i && i.hasZero then
      let (innerIs, innerFs) := destructNexts g
      let is := i :: innerIs
      let fs := g :: innerFs
      let chainOk := is.length ≤ 1 || is.all fun i => !Enf.Interval.isBounded i && i.hasZero
      let is := is.map (setB ctx.b)
      let g := fs.getLast?.getD g
      if !chainOk then none else
        (replay ctx m t g d).bind (nextCls is) |>.bind fun cls => if cls.isEmpty then none else some cls
    else none
  | true, false, .label s g, .one d =>
    (replay ctx m t g d).map (List.map fun cl => { cl with labels := s :: cl.labels })
  -- suppressing
  | false, true, .FF, .leaf => some [{ trigger := Trigger.make (mkF .TT), effects := [], labels := [] }]
  | false, true, .pred e terms, .leaf =>
    match m.find e with
    | some _ => some [{ trigger := Trigger.make f, effects := [.cau s!"Sup_{e}" terms], labels := [] }]
    | none =>
      match sigEnftype ctx.sg e with
      | .ok et => if (ctx.sg.find? e).isSome && Enftype.isSuppressable et then
          some [{ trigger := Trigger.make f, effects := [.sup e terms], labels := [] }] else none
      | .error _ => none
  | false, true, .neg g, .one d => replay ctx m (Enftype.neg t) g d
  | false, true, .or _ fs, .all ds =>
    if fs.length = ds.length then
      ((fs.zip ds).attach.mapM fun (x : {x // x ∈ fs.zip ds}) => replay ctx m t x.1.1 x.1.2).map List.flatten
    else none
  | false, true, .and .L (g :: fs), .one d =>
    (replay ctx m t g d).map (filterCls fun flt => andN (flt :: fs))
  | false, true, .and .R fs, .one d =>
    match fs.getLast? with
    | some g => (replay ctx m t g d).map (filterCls fun flt => andN (flt :: fs.dropLast))
    | none => none
  | false, true, .and .N fs, .pick k d =>
    match fs[k]? with
    | some g =>
      let left := (fs.take k).reverse
      let right := fs.drop (k + 1)
      (replay ctx m t g d).map (filterCls fun flt => andN (flt :: left ++ right))
    | none => none
  | false, true, .imp _ g h, .all [d1, d2] =>
    match replay ctx m (Enftype.neg t) g d1, replay ctx m t h d2 with
    | some c1, some c2 => some (c1 ++ c2)
    | _, _ => none
  | false, true, .forall x g, .one d =>
    match subst [(x, dummyForVar x)] g with
    | .ok g' => replay ctx m t g' d
    | .error _ => none
  | false, true, .exists x g, .one d => (replay ctx m t g d).bind (quantCls ctx m true x)
  | false, true, .always i g, .ev held d =>
    if !heldOk ctx m ctx.held (setB ctx.b i) (acSimplify (negF g)) held then none else
    (replay ctx m t g d).bind fun cs => (evCls (setB ctx.b i) held true cs).bind fun cls =>
      if i.hasZero || cls.any (!·.effects.isEmpty) then some cls else none
  | false, true, .until s i g h, .one d =>
    if i.hasZero then replay ctx m t (.mk (.or s [g, h]) f.info) d else replay ctx m t g d
  | false, true, .next i g, .one d =>
    if !Interval.isZero i && i.hasZero then
      let (innerIs, innerFs) := destructNexts g
      let is := i :: innerIs
      let fs := g :: innerFs
      let chainOk := is.length ≤ 1 || !is.any Interval.isBounded
      let is := is.map (setB ctx.b)
      let g := fs.getLast?.getD g
      if !chainOk then none else (replay ctx m t g d).bind (nextCls is)
    else none
  | false, true, .label s g, .one d =>
    (replay ctx m t g d).map (List.map fun cl => { cl with labels := s :: cl.labels })
  | _, _, _, _ => none
  r.map fun cs => (fixSols m [(cs, .TT, .leaf)]).head!.1
termination_by d
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.of_mem_zip x.2).2) (Nat.le_add_left _ _)


/-- The solutions with the clauses that `replay` rebuilds from their derivations (an error if
    one does not replay, or replays to other clauses). -/
def replaySols (ctx : Ctx) (m : LetMap) (t : Enftype) (f : TF) (v : Sols) : Except String Sols :=
  match v with
  | .impossible e => pure (.impossible e)
  | .possible sols => do
    if !f.plain then throw s!"enforcing a formula with an aggregation or a let inside: {Sexp.render (toSexp f)}"
    let sols ← sols.mapM fun (cs, c, d) => do
      match replay ctx m t f d with
      | some cs' =>
        if Sexp.render (toSexp cs') != Sexp.render (toSexp cs) then
          throw s!"replay differs:\n{Sexp.render (toSexp cs')}\n{Sexp.render (toSexp cs)}"
        pure (cs', c, d)
      | none => throw s!"replay failed: {Sexp.render (toSexp cs)}"
    pure (.possible sols)

/-! ### Lets (`type_let`) -/

/-- A let's clause: the request for the let, first in each conjunction of guards. -/
def guardLetClause (e : String) (args : List TT) (t : Enftype) (cl : Clause) : Clause :=
  let n := if Enftype.isCausable t then s!"Cau_{e}" else s!"Sup_{e}"
  let g := mkF (.pred n args)
  { cl with trigger := { guards := if cl.trigger.guards.isEmpty then [[g]] else cl.trigger.guards.map (g :: ·),
                         filter := cl.trigger.filter } }

/-- The clauses of a let for one type, rebuilt from its recipe and a solution's derivation,
    replayed with the held lets `held` (those of the whole formula: a part's own held lets are
    among them, and `replay` only checks that a held excuse's let is there). -/
def rebuildLet (sg : Sig) (held : List LetD) (r : LetRecipe) (d : Deriv) : Option (List Clause) := do
  let ds ← match r.parts, d with
    | [_], d => some [d]
    | ps, .all ds => if ds.length = ps.length then some ds else none
    | _, _ => none
  let css ← (r.parts.zip ds).mapM fun (p, d) =>
    (replay { sg, b := p.b, allowTable := p.allowTable, held } p.m p.t p.body d).map fun cs =>
      ((fixSols p.m [(cs, Constr.conj [], Deriv.leaf)]).flatMap (·.1)).map
        (guardLetClause r.name (r.args.map fun (v, _) => dummyVar v) p.t)
  let cs := css.flatten
  match r.extra with
  | some x => some ((withFilter (fun flt => andN [flt, x]) [(cs, Constr.conj [], Deriv.leaf)]).flatMap (·.1))
  | none => some cs

def typeLetAuxSols (ctx : Ctx) (m : LetMap) (ld : LetD) : EM (Sols × Sols × LetPart × LetPart) := do
  let args := ld.args.map fun (v, _) => dummyVar v
  let cau ← aux ctx m Enftype.cau ld.body
  let heldC := (← get).held
  let cau ← liftE (replaySols { ctx with held := heldC } m Enftype.cau ld.body cau)
  let sup ← aux ctx m Enftype.sup ld.body
  let heldS := (← get).held
  let sup ← liftE (replaySols { ctx with held := heldS } m Enftype.sup ld.body sup)
  let partC : LetPart := { b := ctx.b, allowTable := ctx.allowTable, held := heldC, m, t := .cau, body := ld.body }
  let partS : LetPart := { b := ctx.b, allowTable := ctx.allowTable, held := heldS, m, t := .sup, body := ld.body }
  let cau := cau.map (fixSols m)
  let sup := sup.map (fixSols m)
  let setEnftype (e : String) (t : Enftype) (s : Sol) : Sol :=
    let (clauses, constr, d) := s
    (clauses.map (guardLetClause e args t), Constr.acSimplify (.conj [constr, .geq e t, .leq e t]), d)
  return (cau.map (·.map (setEnftype ld.name Enftype.cau)), sup.map (·.map (setEnftype ld.name Enftype.sup)),
    partC, partS)

def typeLetAux (ctx : Ctx) (m : LetMap) (ld : LetD) (trigger : Trigger) :
    EM (Sols × Sols × Trigger × Option Trigger × LetPart × LetPart) := do
  let (cau, sup, partC, partS) ← typeLetAuxSols ctx m ld
  let pos := { trigger with filter := ← liftE (makePastOnly true trigger.filter) }
  let neg := { trigger with filter := ← liftE (makePastOnly false trigger.filter) }
  let negOpt := if mkF pos.filter.form == mkF neg.filter.form then none else some neg
  return (cau, sup, pos, negOpt, partC, partS)

def detectIncrementalOnce (m : LetMap) (op : AggOp) (f : TF) : Option String :=
  let fast := match op with | .sum | .cnt | .avg | .min | .max => true | _ => false
  if !fast then none
  else match (stripExists f).form with
    | .pred name _ => match m.find name with
      | some df => match (stripExists df.body).form with
        | .once i _ => if i.isFull then some name else none
        | _ => none
      | none => none
    | _ => none

/-- Record how the clauses of `ld` for a type were made. -/
def recipe (ld : LetD) (kind : String) (parts : List LetPart) (extra : Option TF) : EM Unit :=
  modify fun st => { st with recipes := (ld.name ++ kind, { name := ld.name, args := ld.args, parts, extra }) :: st.recipes }

def typeLet (ctx : Ctx) (m : LetMap) (errors : List Err) (ld : LetD) : EM (LetMap × List Err) := do
  let body := ld.body
  let args := ld.args.map fun (v, _) => dummyVar v
  let g0 := stripExists body
  let self := mkF (.pred ld.name args)
  match g0.form with
  | .since _ i f g =>
    let ft := normalizeTrigger ctx m none (Trigger.make f) false
    let gt := normalizeTrigger ctx m none (Trigger.make g) true
    match ft, gt with
    | .impossible ef, .impossible eg => return (m, ef :: eg :: errors)
    | .impossible ef, _ => return (m, ef :: errors)
    | _, .impossible eg => return (m, eg :: errors)
    | .possible [tf], .possible [tg] =>
      let (_, supF, posF, negF', _, pSF) ← typeLetAux ctx m { ld with body := f } tf
      let (cauG, supG, posG, negG', pCG, pSG) ← typeLetAux ctx m { ld with body := g } tg
      let swPos := Switch.since i posF posG
      let swNeg := match negF', negG' with | some a, some b => some (Switch.since i a b) | _, _ => none
      let (cau, sup) := if i.hasZero then (cauG, Verdict.conj mergeClausesConstr supF supG)
        else (Verdict.impossible (.formula (some "since") g Enftype.cau), supF)
      let cau := cau.map (withFilter fun flt => andN [flt, negF self])
      let sup := sup.map (withFilter fun flt => andN [flt, self])
      recipe ld "#cau" [pCG] (some (negF self))
      recipe ld "#sup" (if i.hasZero then [pSF, pSG] else [pSF]) (some self)
      modify fun st => { st with tableReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, body) :: st.tableReplays }
      return (m.set ld.name { ld with cauSols := cau, supSols := sup, switchPos := some swPos, switchNeg := swNeg }, errors)
    | _, _ => return (m, errors)
  | .once i f =>
    match normalizeTrigger ctx m none (Trigger.make f) true with
    | .impossible e => return (m, e :: errors)
    | .possible [trigger] =>
      let (cau, _, pos, neg, pC, _) ← typeLetAux ctx m { ld with body := f } trigger
      recipe ld "#cau" [pC] none
      modify fun st => { st with tableReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, body) :: st.tableReplays }
      let cau := if i.hasZero then cau else .impossible (.formula (some "once") g0 Enftype.cau)
      return (m.set ld.name { ld with cauSols := cau, switchPos := some (.once i pos), switchNeg := neg.map .now }, errors)
    | _ => return (m, errors)
  | .prev i f =>
    match normalizeTrigger ctx m none (Trigger.make f) true with
    | .impossible e => return (m, e :: errors)
    | .possible [trigger] =>
      let (_, _, pos, _, _, _) ← typeLetAux ctx m { ld with body := f } trigger
      modify fun st => { st with tableReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, body) :: st.tableReplays }
      return (m.set ld.name { ld with switchPos := some (.prev i pos) }, errors)
    | _ => return (m, errors)
  | .agg rv op term groups f =>
    match normalizeTrigger ctx m none (Trigger.make f) true with
    | .impossible e => return (m, e :: errors)
    | .possible [trigger] =>
      let (_, _, pos, _, _, _) ← typeLetAux ctx m { ld with body := f } trigger
      let ai : AggInfo := { op, term, groups, result := (rv, rv.2), incremental := detectIncrementalOnce m op f }
      modify fun st => { st with aggReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, body) :: st.aggReplays }
      return (m.set ld.name { ld with switchPos := some (.agg ai pos) }, errors)
    | _ => return (m, errors)
  | .top results fn targs groups f =>
    match normalizeTrigger ctx m none (Trigger.make f) true with
    | .impossible e => return (m, e :: errors)
    | .possible [trigger] =>
      let (_, _, pos, _, _, _) ← typeLetAux ctx m { ld with body := f } trigger
      let ti : TopInfo := { fn, args := targs, groups, results := results.map fun v => (v, v.2) }
      modify fun st => { st with aggReplays := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, none, body) :: st.aggReplays }
      return (m.set ld.name { ld with switchPos := some (.top ti pos) }, errors)
    | _ => return (m, errors)
  | _ =>
    let argSet := setOfList (ld.args.map (·.1))
    let vars := setUnion (fv g0) argSet
    match normalizeTrigger ctx m (some vars) (Trigger.make g0) true with
    | .impossible _ =>
      let ft := normalizeTriggerBestEffort ctx m (some vars) (Trigger.make g0) true
      let guardedVars := setOfList (ft.guards.flatten.flatMap fv)
      let nonArg := (fv g0).filter (!argSet.contains ·)
      let unguarded := nonArg.filter (!guardedVars.contains ·)
      let m := m.set ld.name { ld with filterTrigger := some ft }
      -- what the best-effort trigger was made from (`rebuildNow` makes it again)
      let rep : NowReplay := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, some vars, body)
      modify fun st => { st with nowReplays := rep :: st.nowReplays }
      if !unguarded.isEmpty then
        modify fun st => { st with unguarded := st.unguarded ++ [.rule "unguarded"] }
      return (m, errors)
    | .possible [trigger] =>
      let rep : NowReplay := (ld.name, (ctx.b, ctx.allowTable, ctx.held), m, some vars, body)
      modify fun st => { st with nowReplays := rep :: st.nowReplays }
      let (cau, sup, pos, neg, pC, pS) ← typeLetAux ctx m ld trigger
      recipe ld "#cau" [pC] none
      recipe ld "#sup" [pS] none
      let ld' := { ld with cauSols := cau, supSols := sup, switchPos := some (.now pos), switchNeg := neg.map .now }
      return (m.set ld.name ld', errors)
    | _ => return (m, errors)

def types (ctx : Ctx) (norm : LFormula TVar) : Except String (Verdict NFormula) := do
  let lets : List LetD := norm.lets.map fun le =>
    { name := le.name, enftype := le.enftype, args := le.args, body := le.body, origin := le.origin,
      cauSols := .impossible (.formula none le.body Enftype.cau),
      supSols := .impossible (.formula none le.body Enftype.sup) }
  let run : EM (Verdict NFormula) := do
    let (m, errors) ← lets.foldlM (fun (m, errors) le => do
      let (m, errors) ← typeLet ctx m errors le
      let tag (kind : String) (v : Sols) := v.map (tagOptions (le.name ++ kind))
      let m := match m.find le.name with
        | some df => m.set le.name { df with cauSols := tag "#cau" df.cauSols, supSols := tag "#sup" df.supSols }
        | none => m
      return (m, errors)) (([] : LetMap), ([] : List Err))
    match errors with
    | [] =>
      let sols ← aux ctx m Enftype.cau norm.formula
      let sols ← liftE (replaySols { ctx with held := (← get).held } m Enftype.cau norm.formula sols)
      let st ← get
      match sols, st.unguarded with
      | .impossible e, _ => return .impossible e
      | _, errs@(_ :: _) => return .impossible (.conj errs)
      | _, _ =>
        let letNames := (lets ++ st.held).map (·.name)
        let letMap := st.held.foldl (fun (m : LetMap) h => AMap.set m h.name h) m
        let mainReplay := some ((ctx.b, ctx.allowTable, st.held), m, norm.formula)
        let recipes := st.recipes
        let nowReplays := st.nowReplays
        let tableReplays := st.tableReplays
        let aggReplays := st.aggReplays
        return .possible [{ letNames, letMap, sols, heldNames := st.held.map (·.name), mainReplay, recipes, nowReplays, tableReplays, aggReplays }]
    | errors => return .impossible (.conj errors)
  run.run' {}

/-! ### `enforce` -/

mutual
/-- `x` is bound in the formula outside function applications. -/
def bindsVar (x : TVar) : TF → Bool
  | .mk f _ => bindsVarF x f
def bindsVarF (x : TVar) : Form TVar Unit → Bool
  | .pred _ trms | .pred' _ trms _ => trms.any (· == dummyVar x)
  | .eqConst trm _ => trm == dummyVar x
  | .TT | .FF => false
  | .agg s _ _ y f => (s :: y).any (·.1 == x.1) || bindsVar x f
  | .top s _ _ y f => (s ++ y).any (·.1 == x.1) || bindsVar x f
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .once _ f | .historically _ f | .eventually _ f
  | .always _ f | .next _ f | .type f _ | .label _ f => bindsVar x f
  | .and _ fs | .or _ fs => bindsVarL x fs
  | .imp _ a b | .since _ _ a b | .until _ _ a b => bindsVar x a || bindsVar x b
  | .flet _ _ _ f g | .flet' _ _ _ f g => bindsVar x f || bindsVar x g
def bindsVarL (x : TVar) : List TF → Bool
  | [] => false
  | f :: fs => bindsVar x f || bindsVarL x fs
end

mutual
/-- `monitorability_error`: is a quantified variable bound only inside a function
application? -/
def notMonitorable : TF → Bool
  | .mk f _ => notMonitorableF f
def notMonitorableF : Form TVar Unit → Bool
  | .TT | .FF | .eqConst .. | .pred .. => false
  | .exists x f | .forall x f => ((fv f).contains x && !bindsVar x f) || notMonitorable f
  | .pred' _ _ f | .neg f | .prev _ f | .once _ f | .historically _ f
  | .eventually _ f | .always _ f | .next _ f | .agg _ _ _ _ f | .top _ _ _ _ f | .type f _ | .label _ f => notMonitorable f
  | .and _ fs | .or _ fs => notMonitorableL fs
  | .imp _ a b | .since _ _ a b | .until _ _ a b | .flet _ _ _ a b | .flet' _ _ _ a b =>
    notMonitorable a || notMonitorable b
def notMonitorableL : List TF → Bool
  | [] => false
  | f :: fs => notMonitorable f || notMonitorableL fs
end

def enforce (sg : Sig) (b : Span) (verbose : Bool) (norm : LFormula TVar) : Except String NFormula := do
  if notMonitorable norm.origin then throw "this formula is not monitorable"
  if !(fv norm.formula).isEmpty && verbose then throw "this formula is not closed"
  let v ← match ← types { sg, b, allowTable := false } norm with
    | .impossible _ => types { sg, b, allowTable := true } norm
    | ok => pure ok
  match v with
  | .impossible _ => throw "this formula is not enforceable"
  | .possible [nf] => pure nf
  | .possible _ => throw "Assert_failure: enforce"

end Enf
end Efc
