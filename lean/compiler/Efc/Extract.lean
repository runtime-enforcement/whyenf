import Efc.Enforce
import Efc.FloatFmt
import Std.Data.HashMap

/-! Extraction (`src/extraction.ml`): solve the constraints of a solution, choose the
clauses of the lets, and accept the solution only if the event dependency graph
(`src/edg.ml`, `src/splitting.ml`, `src/graph_util.ml`) passes the cause/suppress
incompatibility check (`src/smt_check.ml`, here through the `z3` executable) and the
data-flow check (`src/dataflow.ml`). The typed formula `Tnformula.formula`, which the
compiler does not read, is not built. -/

namespace Efc
namespace Enf

/-! ### The enforcement-type lattice and bounds (`Enftype.Constraint`) -/

def Sup.join (a b : Efc.Sup) : Efc.Sup := if Sup.value a ≤ Sup.value b then b else a
def Sup.meet (a b : Efc.Sup) : Efc.Sup := if Sup.value a ≤ Sup.value b then a else b
def Cau.join (a b : Efc.Cau) : Efc.Cau := if Cau.value a ≤ Cau.value b then b else a
def Cau.meet (a b : Efc.Cau) : Efc.Cau := if Cau.value a ≤ Cau.value b then a else b

def etJoin (a b : Enftype) : Enftype := (Sup.join a.1 b.1, Cau.join a.2 b.2)
def etMeet (a b : Enftype) : Enftype := (Sup.meet a.1 b.1, Cau.meet a.2 b.2)
def etGeq (a b : Enftype) : Bool := etJoin a b == a

structure Bounds where
  lower : Option Enftype
  upper : Option Enftype
  deriving BEq

def optMerge (f : Enftype → Enftype → Enftype) : Option Enftype → Option Enftype → Option Enftype
  | some a, some b => some (f a b)
  | some a, none | none, some a => some a
  | none, none => none

def Bounds.merge (c c' : Bounds) : Option Bounds :=
  if c == c' then some c
  else
    let lower := optMerge etJoin c.lower c'.lower
    let upper := optMerge etMeet c.upper c'.upper
    let geqOpt := match upper, lower with | some u, some l => etGeq u l | _, _ => true
    if !geqOpt then none else some { lower, upper }

/-- `Enftype.Constraint.solve`. -/
def Bounds.solve (c : Bounds) : Except String Enftype :=
  match c.upper, c.lower with
  | some u, some lo =>
    if Enftype.isCausable lo && Enftype.isSuppressable lo then .ok (etMeet u Enftype.causup)
    else if !(Enftype.isCausable u && Enftype.isSuppressable u) then .ok u
    else if Enftype.isCausable lo then .ok (etMeet u (.Obs, .Cau))
    else if Enftype.isSuppressable lo then .ok (etMeet u (.Sup, .NonCau))
    else .ok (etMeet u (.Obs, .NonCau))
  | some u, none =>
    if !(Enftype.isCausable u && Enftype.isSuppressable u) then .ok u else .ok (etMeet u (.Obs, .NonCau))
  | none, _ => .error "cannot solve constraint without an upper bound"

/-- A solution: bounds per event, sorted by name. -/
abbrev BMap := List (String × Bounds)

def BMap.find (m : BMap) (k : String) : Option Bounds := (List.find? (·.1 == k) m).map (·.2)

def tryMerge (a b : BMap) : Option BMap := do
  let keys := ((a.map (·.1)) ++ (b.map (·.1))).mergeSort (fun x y => decide (x ≤ y)) |>.eraseDups
  keys.mapM fun k => do
    match a.find k, b.find k with
    | some c, some c' => return (k, ← c.merge c')
    | some c, none | none, some c => return (k, c)
    | none, none => none

def entails (sol sub : BMap) : Bool :=
  match tryMerge sol sub with
  | some merged => merged == sol
  | none => false

/-- `Nformula.Constraints.cartesian`. -/
def cartesian2 {α β} (a : List α) : List β → List (α × β)
  | [] => []
  | h :: t => a.map (·, h) ++ cartesian2 a t

mutual
def Constr.solve : Constr → List BMap
  | .TT => [[]]
  | .FF => []
  | .geq s t => [[(s, { lower := some t, upper := none })]]
  | .leq s t => [[(s, { lower := none, upper := some t })]]
  | .conj [] => [[]]
  | .conj (c :: cs) => Constr.solveConj (Constr.solve c) cs
  | .disj cs => Constr.solveDisj cs

/-- The solutions `sol`, merged with those of each constraint. -/
def Constr.solveConj (sol : List BMap) : List Constr → List BMap
  | [] => sol
  | d :: ds => Constr.solveConj ((cartesian2 sol (Constr.solve d)).filterMap fun (x, y) => tryMerge x y) ds

/-- `cs.flatMap Constr.solve`. -/
def Constr.solveDisj : List Constr → List BMap
  | [] => []
  | c :: cs => Constr.solve c ++ Constr.solveDisj cs
end

/-! ### Formulas of switches -/

def Switch.toFormula (pos : Bool) : Switch → TF
  | .once i t => mkF (.once i (t.toFormula pos))
  | .prev i t => mkF (.prev i (t.toFormula pos))
  | .since i lt rt => mkF (.since .N i (lt.toFormula (!pos)) (rt.toFormula pos))
  | .now t => t.toFormula pos
  | .agg _ t | .top _ t => t.toFormula pos

/-- The predicates each let stands for (a hash map: the maps of all the lets are large). -/
abbrev SMap := Std.HashMap String (List String)

/-- The same keys and values. -/
def smapEq (x y : SMap) : Bool :=
  x.size == y.size && x.fold (fun b k v => b && y.get? k == some v) true

def sSet (xs : List String) : List String := (xs.mergeSort fun a b => decide (a ≤ b)).eraseDups

mutual
/-- `predicates ~lets`. -/
def predicates (lets : SMap) : TF → List String
  | .mk form _ => predicatesF lets form

def predicatesF (lets : SMap) : Form TVar Unit → List String
  | .TT | .FF | .eqConst .. => []
  | .pred r _ => lets.getD r [r]
  | .flet r _ _ g h => predicates (lets.insert r (predicates lets g)) h
  | .pred' _ _ g | .flet' _ _ _ _ g | .neg g | .exists _ g | .forall _ g | .prev _ g | .next _ g
  | .once _ g | .eventually _ g | .historically _ g | .always _ g | .agg _ _ _ _ g | .top _ _ _ _ g
  | .type g _ | .label _ g => predicates lets g
  | .imp _ g h | .since _ _ g h | .until _ _ g h => sSet (predicates lets g ++ predicates lets h)
  | .and _ gs | .or _ gs => sSet (predicatesL lets gs)

/-- `gs.flatMap (predicates lets)`. -/
def predicatesL (lets : SMap) : List TF → List String
  | [] => []
  | g :: gs => predicates lets g ++ predicatesL lets gs
end

def sortedStrings (xs : List String) : List String := (xs.mergeSort fun a b => decide (a ≤ b)).eraseDups

def Trigger.predicates (lets : SMap) (t : Trigger) : List String :=
  sortedStrings ((t.filter :: t.guards.flatten).flatMap (Enf.predicates lets))

def Trigger.guardPredicates (t : Trigger) : List String :=
  sortedStrings (t.guards.flatten.flatMap (Enf.predicates {}))

/-! ### Lets of the result (`Tnformula.let_def`) -/

structure TLet where
  name : String
  enftype : Option Enftype
  args : List (TVar × Option Ty)
  bodyPos : TF
  bodyNeg : Option TF
  switchPos : Option Switch
  switchNeg : Option Switch
  clauses : List Clause
  filterTrigger : Option Trigger
  forceFilter : Bool := false
  probeFilter : Bool := false
  /-- The clause of the let must hold only where its trigger does (`snowExactTriggerToClause`):
      set by `rebuildNow` for a suppressed filter let. -/
  exactClause : Bool := false
  /-- A suppressed let whose body reads the future (`rebuildNow`): its rows over-approximate
      its body (`pastUnder false`), and its meaning is its body's. -/
  future : Bool := false
  /-- How `clauses` were made: a recipe and the chosen solution's derivation, per type. -/
  checks : List (LetRecipe × Deriv) := []

instance : ToSexp TLet where
  toSexp ld := .list [.atom ld.name, toSexp ld.enftype,
    .list (ld.args.map fun (v, t) => .list [toSexp v, toSexp t]),
    toSexp ld.bodyPos, toSexp ld.bodyNeg, toSexp ld.switchPos, toSexp ld.switchNeg,
    .list (ld.clauses.map toSexp), toSexp ld.filterTrigger,
    .atom (if ld.forceFilter then "true" else "false"), .atom (if ld.probeFilter then "true" else "false")]

/-- `Tnformula.t`, without `formula`. -/
structure TNFormula where
  letNames : List String
  letMap : AMap TLet
  clauses : List Clause
  /-- The clauses of the formula come first, then those of the lets. -/
  mainCount : Nat := 0
  /-- What the clauses of the formula are replayed from: the context, the lets, the formula and
      the derivation of the solution. -/
  mainReplay : Option ((Span × Bool × List LetD) × LetMap × TF × Deriv) := none
  /-- How the lets' clauses were made: `clauses.drop mainCount` is their rebuilt clauses, reversed. -/
  letChecks : List (LetRecipe × Deriv) := []
  /-- What the `.now` lets' switches were made from. -/
  nowReplays : List NowReplay := []
  /-- What the `once` and `since` tables' switches were made from. -/
  tableReplays : List NowReplay := []
  /-- What the aggregations' switches were made from. -/
  aggReplays : List NowReplay := []

instance : ToSexp TNFormula where
  toSexp t := .list [.list (t.letNames.map .atom),
    .list (((t.letMap.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)).map toSexp),
    .list (t.clauses.map toSexp)]

/-- `find_let_clauses`; `none` stands for the exception `No_let_clauses`. -/
def findLetClauses (m : LetMap) (sol : BMap) (key : String) (cau : Bool) : Option (List Clause × Option Deriv) :=
  match m.find key with
  | some df =>
    if (sol.find key).isSome then
      let chosen := match (if cau then df.cauSols else df.supSols) with
        | .impossible _ => none
        | .possible sols => sols.find? fun (s : Sol) => (Constr.solve (Constr.acSimplify s.2.1)).any (entails sol)
      chosen.map fun s => (s.1, some s.2.2)
    else some ([], none)
  | none => some ([], none)

/-- The recipe of the clauses `findLetClauses` found, with their derivation. -/
def letCheck (recipes : List (String × LetRecipe)) (key : String) (cau : Bool) :
    Option Deriv → List (LetRecipe × Deriv)
  | some d => match recipes.lookup (key ++ if cau then "#cau" else "#sup") with
    | some r => [(r, d)]
    | none => []
  | none => []

def compileLets (m : LetMap) (sol : BMap) (recipes : List (String × LetRecipe) := []) :
    Except String (Option (AMap TLet)) := do
  let out ← m.mapM fun (k, le) => do
    let enftype : Option Enftype ← match sol.find le.name with
      | some c => do let e ← c.solve; pure (some e)
      | none => pure le.enftype
    let lift (f : TF) : TF :=
      let argVars := le.args.map (·.1)
      let vars := (fv f).filter (!argVars.contains ·)
      vars.foldr (fun x f => mkF (.exists x f)) f
    let bodyPos := match le.switchPos with
      | some sw => lift (Switch.toFormula true sw)
      | none => le.body
    let bodyNeg := le.switchNeg.map fun sw => lift (Switch.toFormula true sw)
    let one (cau : Bool) : Option (List Clause × List (LetRecipe × Deriv)) :=
      (findLetClauses m sol le.name cau).map fun (cs, d) => (cs, letCheck recipes le.name cau d)
    let clauses : Option (List Clause × List (LetRecipe × Deriv)) := match enftype with
      | some et =>
        if Enftype.isCausable et && Enftype.isSuppressable et then
          (fun (a, x) (b, y) => (a ++ b, x ++ y)) <$> one true <*> one false
        else if Enftype.isCausable et then one true
        else if Enftype.isSuppressable et then one false
        else some ([], [])
      | none => some ([], [])
    let mkT (clauses : List Clause) (checks : List (LetRecipe × Deriv)) : TLet :=
      { name := le.name, enftype, args := le.args, bodyPos, bodyNeg, switchPos := le.switchPos,
        switchNeg := le.switchNeg, clauses, filterTrigger := le.filterTrigger, checks }
    return clauses.map fun (clauses, checks) => (k, mkT clauses checks)
  return out.mapM id

/-! ### `downgrade_filter_lets` -/

def isTableSwitch : Option Switch → Bool
  | some (.once ..) | some (.since ..) | some (.prev ..) | some (.agg ..) | some (.top ..) => true
  | _ => false

def tableGuardRefs : Option Switch → List String
  | some (.once _ t) | some (.prev _ t) | some (.agg _ t) | some (.top _ t) => t.guardPredicates
  | some (.since _ lt rt) => lt.guardPredicates ++ rt.guardPredicates
  | _ => []

def nowGuardRefs (d : TLet) : List String :=
  let one : Option Switch → List String := fun | some (.now t) => t.guardPredicates | _ => []
  one d.switchPos ++ one d.switchNeg

mutual
/-- The conjuncts that are atoms. -/
def conjAtoms : TF → List (String × List TT)
  | .mk (.pred r ts) _ => [(r, ts)]
  | .mk (.and _ fs) _ => conjAtomsL fs
  | _ => []

def conjAtomsL : List TF → List (String × List TT)
  | [] => []
  | f :: fs => conjAtoms f ++ conjAtomsL fs
end

/-- The atoms of the filter that the loader makes guards of (`Load.guardFilterVariables`), since they give a value
    to a variable that the guards do not have. -/
def Trigger.loaderGuards (t : Trigger) : List String :=
  let bound := if t.guards.isEmpty then [[]] else t.guards.map (·.flatMap fv)
  ((conjAtoms t.filter).foldl (fun (bound, out) (r, ts) =>
    let xs := Term.fvList ts
    if ts.all (·.isAtom) && bound.any (fun b => xs.any (!b.contains ·)) then (bound.map (· ++ xs), out ++ [r])
    else (bound, out)) (bound, ([] : List String))).2

def argClosed (d : TLet) : Bool :=
  let argVars := d.args.map (·.1)
  let bodies := [d.switchPos, d.switchNeg].filterMap (·.map (Switch.toFormula true))
  (bodies.flatMap fv).all argVars.contains

theorem filter_length_lt {α : Type} {p q : α → Bool} {l : List α} {a : α} (ha : a ∈ l) (hp : p a = true)
    (hq : q a = false) (h : ∀ x, q x = true → p x = true) : (l.filter q).length < (l.filter p).length := by
  have hle : ∀ l : List α, (l.filter q).length ≤ (l.filter p).length := fun l => by
    simpa only [List.countP_eq_length_filter] using List.countP_mono_left (l := l) fun x _ => h x
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · have := hle l
      simp only [List.filter_cons, hp, hq, if_true, Bool.false_eq_true, if_false, List.length_cons]; omega
    · have := ih ha
      simp only [List.filter_cons]
      cases hqb : q b with
      | true => simp only [h b hqb, if_true, List.length_cons]; omega
      | false => cases p b <;> simp <;> omega

/-- The lets of `full`, and those that the guards of their `.now` switches read, and so on. Each round adds a let
    of `m`, so it ends. -/
def closeGuardRefs (m : AMap TLet) (full : List String) : List String :=
  let new := full.flatMap (fun n => match m.find n with | some d => nowGuardRefs d | none => [])
    |>.filter (fun g => (m.find g).isSome && !full.contains g)
  if h : new.isEmpty then full else closeGuardRefs m (sortedStrings (full ++ new))
termination_by ((m.map (·.1)).filter fun k => !full.contains k).length
decreasing_by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil new (by simpa using h)
  have hg' := (List.mem_filter.1 hg).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', AMap.find, Option.isSome_map, List.find?_isSome] at hg'
  obtain ⟨⟨p, hp, hpg⟩, hf⟩ := hg'
  have hpg : p.1 = g := by simpa using hpg
  have hsub : ∀ k, full.contains k = true → (sortedStrings (full ++ new)).contains k = true := by
    intro k hk
    simp only [List.contains_iff_mem, sortedStrings, List.mem_eraseDups, List.mem_mergeSort, List.mem_append] at hk ⊢
    exact .inl hk
  have hin : (sortedStrings (full ++ new)).contains g = true := by
    simp only [List.contains_iff_mem, sortedStrings, List.mem_eraseDups, List.mem_mergeSort, List.mem_append]
    exact .inr hg
  exact filter_length_lt (List.mem_map.2 ⟨p, hp, hpg⟩) (by simpa using hf) (by rw [hin]; rfl)
    fun k hk => by
      cases hc : full.contains k with
      | false => rfl
      | true => rw [hsub k hc] at hk; exact hk

def downgradeFilterLets (m : AMap TLet) (clauses : List Clause) : AMap TLet :=
  let defs := m.map (·.2)
  let mem (n : String) := (m.find n).isSome
  -- a let that the loader makes a guard of must have rows
  let isNow (n : String) := (m.find n).any fun d => d.switchPos matches some (.now _)
  let loader := (clauses.flatMap (·.trigger.loaderGuards)).filter isNow
  let seed := clauses.flatMap (·.trigger.guardPredicates) ++ loader
    ++ defs.filterMap (fun d => if argClosed d then none else some d.name)
    ++ defs.flatMap (fun d => (if isTableSwitch d.switchPos then tableGuardRefs d.switchPos else [])
        ++ (match d.filterTrigger with | some t => t.guardPredicates | none => []))
  let full := closeGuardRefs m (sortedStrings (seed.filter mem))
  let enumerated := clauses.flatMap (·.trigger.guardPredicates) ++ loader
    ++ defs.flatMap (fun d => (if isTableSwitch d.switchPos then tableGuardRefs d.switchPos else [])
        ++ (match d.filterTrigger with | some t => t.guardPredicates | none => [])
        ++ (if full.contains d.name then nowGuardRefs d else []))
  m.map fun (k, d) =>
    let probe := full.contains k && !argClosed d && !enumerated.contains k && d.filterTrigger.isNone
      && (match d.switchPos with | some (.now _) => true | _ => false) && d.switchNeg.isNone
    (k, { d with forceFilter := !full.contains k, probeFilter := probe })

/-! ### Graphs (`src/graph_util.ml`) -/

/-- Successor lists of a graph over `0 … n-1`, deduplicated and sorted. -/
structure Graph where
  n : Nat
  succ : Array (List Nat)

def Graph.ofEdges (n : Nat) (edges : List (Nat × Nat)) : Graph :=
  let succ := edges.foldl (fun (a : Array (List Nat)) (u, v) => a.modify u (v :: ·)) (Array.replicate n [])
  { n, succ := succ.map fun vs => (vs.mergeSort (· ≤ ·)).eraseDups }

/-- Tarjan's algorithm, as in `Graph_util.tarjan`: SCC ids in reverse topological order. -/
def tarjan (g : Graph) : Nat × Array Nat := Id.run do
  let mut index : Array Int := Array.replicate g.n (-1)
  let mut low : Array Int := Array.replicate g.n 0
  let mut onStk : Array Bool := Array.replicate g.n false
  let mut sccOf : Array Nat := Array.replicate g.n 0
  let mut stk : List Nat := []
  let mut cnt : Int := 0
  let mut nSccs := 0
  -- an explicit stack of (vertex, remaining successors)
  for v0 in List.range g.n do
    if index[v0]! != -1 then continue
    let mut work : List (Nat × List Nat) := []
    index := index.set! v0 cnt; low := low.set! v0 cnt; cnt := cnt + 1
    stk := v0 :: stk; onStk := onStk.set! v0 true
    work := [(v0, g.succ[v0]!)]
    while !work.isEmpty do
      match work with
      | [] => pure ()
      | (v, ws) :: rest =>
        match ws with
        | w :: ws' =>
          work := (v, ws') :: rest
          if index[w]! == -1 then
            index := index.set! w cnt; low := low.set! w cnt; cnt := cnt + 1
            stk := w :: stk; onStk := onStk.set! w true
            work := (w, g.succ[w]!) :: work
          else if onStk[w]! then
            low := low.set! v (min low[v]! index[w]!)
        | [] =>
          work := rest
          if low[v]! == index[v]! then
            let id := nSccs
            nSccs := nSccs + 1
            let mut fin := false
            while !fin do
              match stk with
              | [] => fin := true
              | w :: r =>
                stk := r; onStk := onStk.set! w false; sccOf := sccOf.set! w id
                if w == v then fin := true
          match rest with
          | (u, _) :: _ => low := low.set! u (min low[u]! low[v]!)
          | [] => pure ()
  return (nSccs, sccOf)

/-- The vertices reachable from `start`. -/
partial def Graph.reachable (g : Graph) (start : Nat) : List Nat :=
  let rec dfs (visited : List Nat) : List Nat → List Nat
    | [] => visited
    | v :: rest => if visited.contains v then dfs visited rest else dfs (v :: visited) (g.succ[v]! ++ rest)
  dfs [] [start]

/-! ### The event dependency graph (`Edg.build`) and the SMT check -/

inductive Action | cau | sup deriving BEq

def effectAction : Effect → Option (String × Action)
  | .cau r _ | .evCau _ r _ _ | .nextCau _ r _ => some (r, .cau)
  | .sup r _ | .evSup _ r _ _ | .nextSup _ r _ => some (r, .sup)
  | .nextTT _ => none

structure Edg where
  nodes : Array String
  sccCount : Nat
  sccOf : Array Nat
  /-- For each SCC, the events of the SCCs upstream of it. -/
  upstream : Array (List String)

def Edg.build (lets : SMap) (clauses : List Clause) : Edg :=
  let trig := clauses.map (·.trigger.predicates lets)
  let effs := clauses.map (·.effects.filterMap effectAction)
  let nodes := (sortedStrings (trig.flatten ++ effs.flatten.map (·.1))).toArray
  let id (n : String) : Nat := (nodes.findIdx? (· == n)).getD 0
  let edges := (trig.zip effs).flatMap fun (ts, es) => es.flatMap fun (f, _) => ts.map fun e => (id e, id f)
  let g := Graph.ofEdges nodes.size edges
  let (sccCount, sccOf) := tarjan g
  -- the transposed condensation
  let condT := Graph.ofEdges sccCount (edges.filterMap fun (u, v) =>
    if sccOf[u]! == sccOf[v]! then none else some (sccOf[v]!, sccOf[u]!))
  let upstream := (List.range sccCount).toArray.map fun s =>
    let anc := (condT.reachable s).filter (· != s)
    ((List.range nodes.size).filter fun v => anc.contains sccOf[v]!).map (nodes[·]!)
  { nodes, sccCount, sccOf, upstream }

namespace Smt

inductive Sort' | int | real | str | bool deriving BEq, Inhabited

def Sort'.name : Sort' → String | .int => "Int" | .real => "Real" | .str => "String" | .bool => "Bool"

def sortOfTt : Ty → Sort' | .int => .int | .float => .real | .str => .str

mutual
partial def ttOfTerm : TT → Ty
  | .var (_, tt) => tt
  | .const (.int _) => .int
  | .const (.str _) => .str
  | .const (.float _) => .float
  | .app f args => ttOfFunc f args
partial def ttOfFunc (f : String) (args : List TT) : Ty :=
  if ["eq", "neq", "lt", "leq", "gt", "geq", "feq", "seq", "not", "add", "sub", "mul", "div", "pow", "usub"].contains f then .int
  else if ["fadd", "fsub", "fmul", "fdiv", "fpow"].contains f then .float
  else if ["conc", "substr"].contains f then .str
  else match args with | a :: _ => ttOfTerm a | [] => .int
end

/-- The encoder's state: declarations (in order) and the fresh counter. -/
structure Env where
  decls : List (String × String) := []
  fresh : Nat := 0
  upstream : List String

abbrev EncM := StateM Env

def quote (s : String) : String := "|" ++ s ++ "|"

def declare (key : String) (decl : String) : EncM Unit :=
  modify fun e => if e.decls.any (·.1 == key) then e else { e with decls := e.decls ++ [(key, decl)] }

def freshBool : EncM String := do
  let e ← get
  let n := e.fresh + 1
  set { e with fresh := n }
  let name := s!"__op{n}"
  declare name s!"(declare-const {quote name} Bool)"
  return quote name

def intLit (i : Int) : String := if i < 0 then s!"(- {-i})" else toString i

/-- An exact real literal for the decimal notation of a float. -/
def realLit (x : Float) : String :=
  let s := FloatFmt.sexpFloat x
  let (neg, s) := if s.startsWith "-" then (true, String.mk (s.toList.drop 1)) else (false, s)
  let (mant, ex) := match s.splitOn "E" with
    | [m, e] => (m, (if e.startsWith "+" then String.mk (e.toList.drop 1) else e).toInt?.getD 0)
    | _ => (s, 0)
  let (ip, fp) := match mant.splitOn "." with | [a, b] => (a, b) | _ => (mant, "")
  let digits := (ip ++ fp).toNat?.getD 0
  let e := ex - fp.length
  let lit := if e ≥ 0 then s!"{digits * 10 ^ e.toNat}.0" else s!"(/ {digits}.0 {10 ^ (-e).toNat}.0)"
  if neg then s!"(- {lit})" else lit

def strLit (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""

def constOfDom : Dom → String × Sort'
  | .int i => (intLit i, .int)
  | .float f => (realLit f, .real)
  | .str s => (strLit s, .str)

mutual
partial def encTerm (side : String) : TT → EncM (String × Sort')
  | .var (name, tt) => do
    let key := s!"{side}${name}"
    declare key s!"(declare-const {quote key} {(sortOfTt tt).name})"
    return (quote key, sortOfTt tt)
  | .const d => return constOfDom d
  | .app f args => encApp side f args

partial def encApp (side : String) (f : String) (args : List TT) : EncM (String × Sort') := do
  let bin (op : String) : EncM (String × Sort') := do
    match args with
    | [a, b] => let (ea, sa) ← encTerm side a; let (eb, _) ← encTerm side b; return (s!"({op} {ea} {eb})", sa)
    | _ => return (← freshBool, .bool)
  let rel (mk : String → String → String) : EncM (String × Sort') := do
    match args with
    | [a, b] => let (ea, _) ← encTerm side a; let (eb, _) ← encTerm side b; return (s!"(ite {mk ea eb} 1 0)", .int)
    | _ => return ("0", .int)
  match f with
  | "add" | "fadd" => bin "+"
  | "sub" | "fsub" => bin "-"
  | "mul" | "fmul" => bin "*"
  | "div" | "fdiv" =>
    match args with
    | [a, b] =>
      let (ea, sa) ← encTerm side a
      let (eb, _) ← encTerm side b
      return (s!"({if sa == .int then "div" else "/"} {ea} {eb})", sa)
    | _ => return (← freshBool, .bool)
  | "usub" => match args with
    | [a] => let (ea, sa) ← encTerm side a; return (s!"(- {ea})", sa)
    | _ => return ("0", .int)
  | "eq" | "feq" | "seq" => rel fun a b => s!"(= {a} {b})"
  | "neq" => rel fun a b => s!"(not (= {a} {b}))"
  | "lt" => rel fun a b => s!"(< {a} {b})"
  | "leq" => rel fun a b => s!"(<= {a} {b})"
  | "gt" => rel fun a b => s!"(> {a} {b})"
  | "geq" => rel fun a b => s!"(>= {a} {b})"
  | "not" => match args with
    | [a] => let (ea, _) ← encTerm side a; return (s!"(ite (= {ea} 0) 1 0)", .int)
    | _ => return ("0", .int)
  | _ =>
    let dom := args.map fun a => (sortOfTt (ttOfTerm a)).name
    let ret := sortOfTt (ttOfFunc f args)
    let key := s!"fn${f}/{args.length}"
    declare key s!"(declare-fun {quote key} ({" ".intercalate dom}) {ret.name})"
    let es ← args.mapM fun a => (·.1) <$> encTerm side a
    return (if es.isEmpty then quote key else s!"({quote key} {" ".intercalate es})", ret)
end

def encAtom (side : String) (name : String) (args : List TT) : EncM String := do
  let e ← get
  let sym := if e.upstream.contains name then s!"ev${name}" else s!"ev${side}${name}"
  let key := s!"{sym}/{args.length}"
  let dom := args.map fun a => (sortOfTt (ttOfTerm a)).name
  declare key s!"(declare-fun {quote key} ({" ".intercalate dom}) Bool)"
  let es ← args.mapM fun a => (·.1) <$> encTerm side a
  return (if es.isEmpty then quote key else s!"({quote key} {" ".intercalate es})")

partial def encForm (side : String) (f : TF) : EncM String := do
  match f.form with
  | .TT => return "true"
  | .FF => return "false"
  | .eqConst t d => let (et, _) ← encTerm side t; return s!"(= {et} {(constOfDom d).1})"
  | .pred name args | .pred' name args _ => encAtom side name args
  | .neg g => return s!"(not {← encForm side g})"
  | .and _ gs => let es ← gs.mapM (encForm side); return (match es with | [] => "true" | [e] => e | _ => s!"(and {" ".intercalate es})")
  | .or _ gs => let es ← gs.mapM (encForm side); return (match es with | [] => "false" | [e] => e | _ => s!"(or {" ".intercalate es})")
  | .imp _ g h => return s!"(=> {← encForm side g} {← encForm side h})"
  | .type g _ | .label _ g => encForm side g
  | .top .. => throw' "Match_failure: Smt_check.enc_form"
  | _ => freshBool
where throw' (_ : String) : EncM String := freshBool

/-- The SMT-LIB query of `pair_satisfiable`. -/
def pairQuery (upstream : List String) (cause : Clause) (cargs : List TT) (supp : Clause) (sargs : List TT) : String :=
  let enc : EncM (List String) := do
    let tc ← encForm "c" (cause.trigger.toFormula true)
    let td ← encForm "s" (supp.trigger.toFormula true)
    let eqs ← if cargs.length == sargs.length then
        (cargs.zip sargs).mapM fun (a, b) => do
          let (ea, _) ← encTerm "c" a
          let (eb, _) ← encTerm "s" b
          return s!"(= {ea} {eb})"
      else pure []
    return tc :: td :: eqs
  let (asserts, env) := enc.run { upstream }
  "(push)\n" ++ "\n".intercalate (env.decls.map (·.2)) ++ "\n"
    ++ "\n".intercalate (asserts.map (s!"(assert {·})")) ++ "\n(check-sat)\n(pop)\n"

def effectsOn (ev : String) (c : Clause) : List (Action × List TT × Bool) :=
  c.effects.filterMap fun
    | .cau r a => if r == ev then some (.cau, a, false) else none
    | .evCau _ r a _ | .nextCau _ r a => if r == ev then some (.cau, a, true) else none
    | .sup r a => if r == ev then some (.sup, a, false) else none
    | .evSup _ r a _ | .nextSup _ r a => if r == ev then some (.sup, a, true) else none
    | .nextTT _ => none

/-- The queries of `Smt_check.run`, one per (causing, suppressing) pair. -/
def queries (edg : Edg) (clauses : List Clause) : List String := Id.run do
  let mut out := []
  for s in List.range edg.sccCount do
    let events := ((List.range edg.nodes.size).filter (edg.sccOf[·]! == s)).map (edg.nodes[·]!)
    for ev in events do
      let effs := clauses.flatMap fun c => (effectsOn ev c).map (c, ·)
      for (cc, (act, cargs, dc)) in effs do
        if act != .cau then continue
        for (cd, (act', sargs, ds)) in effs do
          if act' != .sup then continue
          let upstream := if dc || ds then [] else edg.upstream[s]!
          out := out ++ [pairQuery upstream cc cargs cd sargs]
  return out

/-- Is any pair satisfiable (or unknown)? Runs all the queries in one `z3` process. -/
def anyConflict (qs : List String) : IO Bool := do
  if qs.isEmpty then return false
  let child ← IO.Process.spawn { cmd := "z3", args := #["-in", "-smt2"], stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr ("(set-option :produce-models false)\n" ++ String.join qs)
  stdin.flush
  let out ← child.stdout.readToEnd
  let _ ← child.wait
  let answers := (out.splitOn "\n").filter (· != "")
  if answers.length != qs.length || answers.any (fun a => a != "sat" && a != "unsat" && a != "unknown") then
    throw (IO.userError s!"z3: unexpected answer:\n{out}")
  return answers.any (· != "unsat")

end Smt

/-! ### The data-flow check (`Dataflow.run`) -/

def stableFunc (sg : Sig) (f : String) : Bool :=
  match sg.find? f with | some (.func fn) => fn.strict | _ => false

mutual
def termStable (sg : Sig) : TT → Bool
  | .var _ | .const _ => true
  | .app f args => stableFunc sg f && termStableL sg args

/-- `args.all (termStable sg)`. -/
def termStableL (sg : Sig) : List TT → Bool
  | [] => true
  | t :: ts => termStable sg t && termStableL sg ts
end

mutual
/-- The atoms of `f`, the last one first, before those of `acc`. -/
def collectAtoms : TF → List (String × List TT) → Except String (List (String × List TT))
  | .mk form _, acc => collectAtomsF form acc

def collectAtomsF : Form TVar Unit → List (String × List TT) → Except String (List (String × List TT))
  | .pred name args, acc | .pred' name args _, acc => pure ((name, args) :: acc)
  | .neg g, acc | .exists _ g, acc | .forall _ g, acc | .prev _ g, acc | .next _ g, acc | .once _ g, acc
  | .eventually _ g, acc | .historically _ g, acc | .always _ g, acc | .type g _, acc | .label _ g, acc
  | .agg _ _ _ _ g, acc => collectAtoms g acc
  | .and _ gs, acc | .or _ gs, acc => collectAtomsL gs acc
  | .imp _ g h, acc | .since _ _ g h, acc | .until _ _ g h, acc | .flet _ _ _ g h, acc
  | .flet' _ _ _ g h, acc => do
    collectAtoms h (← collectAtoms g acc)
  | .TT, acc | .FF, acc | .eqConst .., acc => pure acc
  | .top .., _ => throw "Match_failure: Dataflow.collect_atoms"

def collectAtomsL : List TF → List (String × List TT) → Except String (List (String × List TT))
  | [], acc => pure acc
  | g :: gs, acc => do collectAtomsL gs (← collectAtoms g acc)
end

def effectTargets (c : Clause) : List (String × List TT) :=
  c.effects.filterMap fun
    | .cau r a | .sup r a | .evCau _ r a _ | .evSup _ r a _ | .nextCau _ r a | .nextSup _ r a => some (r, a)
    | .nextTT _ => none

def letSource (ld : LetD) : Option (Trigger × List String) :=
  match ld.switchPos with
  | some (.now t) | some (.once _ t) | some (.since _ _ t) => some (t, [])
  | some (.agg ai t) => some (t, [ai.result.1.1])
  | some (.top ti t) => some (t, ti.results.map (·.1.1))
  | _ => none

/-- Does a non-stable data flow lie on a cycle? -/
def dataflowViolation (sg : Sig) (lets : LetMap) (clauses : List Clause) : Except String Bool := do
  let mut edges : List ((String × Nat) × (String × Nat) × Bool) := []
  for c in clauses do
    let atoms ← collectAtoms (c.trigger.toFormula true) []
    let occ (v : String) : List (String × Nat) :=
      atoms.flatMap fun (e, args) => (args.zip (List.range args.length)).filterMap fun
        | (.var (x, _), i) => if x == v then some (e, i) else none
        | _ => none
    for (fe, targs) in effectTargets c do
      for (t, j) in targs.zip (List.range targs.length) do
        let st := termStable sg t
        for (v, _) in Term.fvList [t] do
          for (e, i) in occ v do
            edges := ((e, i), (fe, j), st) :: edges
  for (p, ld) in lets do
    match letSource ld with
    | none => pure ()
    | some (trig, results) =>
      let atoms ← collectAtoms (trig.toFormula true) []
      for (((x, _), _), j) in ld.args.zip (List.range ld.args.length) do
        let isRes := results.contains x
        for (e, args) in atoms do
          for (a, i) in args.zip (List.range args.length) do
            match a with
            | .var (v, _) => if isRes || v == x then edges := ((e, i), (p, j), !isRes) :: edges
            | _ => pure ()
  let nodes := (edges.flatMap fun (u, v, _) => [u, v]).eraseDups.toArray
  let id (n : String × Nat) : Nat := (nodes.findIdx? (· == n)).getD 0
  let g := Graph.ofEdges nodes.size (edges.map fun (u, v, _) => (id u, id v))
  let (_, sccOf) := tarjan g
  return edges.any fun (u, v, st) => !st && sccOf[id u]! == sccOf[id v]!

/-! ### `extract` -/

/-- `step` until a round changes nothing (`same`), but at most `n` more rounds than the first: `none` if the
    last one still changes something. With `n` lets that read only lets before them, `n` rounds are enough
    (`Proof/Compiler/Rounds.lean`). -/
def rounds {σ : Type} (same : σ → σ → Bool) (step : σ → σ) : Nat → σ → Option σ
  | n, x =>
    let y := step x
    if same x y then some x else match n with
      | 0 => none
      | n + 1 => rounds same step n y

/-- The error if `rounds` finds no end. -/
def circle : String := "lets use each other in a circle"

/-- One let of a round of `predMap`. -/
def predStep (lets : SMap) (le : TLet) : SMap :=
  let preds := predicates lets le.bodyPos
  let lets := (lets.insert le.name preds).insert (le.name ++ "_pos") preds
  match le.bodyNeg with
  | some bn => lets.insert (le.name ++ "_neg") (predicates lets bn)
  | none => lets

/-- `Splitting.maps_of_lets`: the predicates each let stands for. -/
def predMap (m : AMap TLet) : Except String SMap :=
  let sorted := (m.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)
  match rounds smapEq (sorted.foldl predStep) sorted.length {} with
  | some x => pure x
  | none => throw circle

/-- The result of one solution, with the questions to z3 about its conflicts; `none` if it is rejected without them. -/
def solution (sg : Sig) (nf : NFormula) (clauses : List Clause) (constr : Constr) (d : Deriv) :
    Except String (Option (TNFormula × (Unit → List String))) := do
  let constr := Constr.acSimplify constr
  match Constr.solve constr with
  | [] => return none
  | sol :: _ =>
    match ← compileLets nf.letMap sol nf.recipes with
    | none => return none
    | some letMap =>
      let letClauses := ((letMap.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)).flatMap (·.clauses)
      let letChecks := ((letMap.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)).flatMap (·.checks)
      let mainCount := clauses.length
      let clauses := clauses ++ letClauses.reverse
      let held := clauses.flatMap fun c => c.effects.filterMap fun
        | .evCau _ _ _ (some h) | .evSup _ _ _ (some h) => some h.name
        | _ => none
      let keep (n : String) := held.contains n || !nf.heldNames.contains n
      let nfLetNames := nf.letNames.filter keep
      let nfLetMap := nf.letMap.filter (keep ·.1)
      let letMap := letMap.filter (keep ·.1)
      let edg := Edg.build (← predMap letMap) clauses
      if ← dataflowViolation sg nfLetMap clauses then return none
      let questions := fun () => Smt.queries edg clauses
      let letMap := downgradeFilterLets letMap clauses
      let r : TNFormula :=
        { letNames := nfLetNames, letMap, clauses, mainCount,
          mainReplay := nf.mainReplay.map fun (c, m, f) => (c, m, f, d), letChecks,
          nowReplays := nf.nowReplays, tableReplays := nf.tableReplays, aggReplays := nf.aggReplays }
      return some (r, questions)

/-- The result of one solution: `none` if it is rejected, by z3 or before. -/
def trySolution (sg : Sig) (nf : NFormula) (clauses : List Clause) (constr : Constr) (d : Deriv) :
    ExceptT String IO (Option TNFormula) := do
  match ← (solution sg nf clauses constr d : Except String _) with
  | none => return none
  | some (t, questions) => return if ← (Smt.anyConflict (questions ()) : IO Bool) then none else some t

/-- The first solution that `build` accepts, without z3. -/
def firstGood {α : Type} (build : TNFormula → Except String α) (sg : Sig) (nf : NFormula) : Option α :=
  match nf.sols with
  | .impossible _ => none
  | .possible sols => sols.findSome? fun (clauses, constr, d) =>
    match solution sg nf clauses constr d with
    | .ok (some (t, _)) => (build t).toOption
    | _ => none

/-- Is a name both caused and suppressed? -/
def causesAndSuppresses (clauses : List Clause) : Bool :=
  let effs := clauses.flatMap (·.effects.filterMap effectAction)
  effs.any fun (e, a) => a == .cau && effs.any fun (e', a') => a' == .sup && e == e'

/-- The first solution that `good` accepts and that does not cause and suppress the same name; if there is none, the
    first one that can be compiled. -/
def extractWith (good : TNFormula → Bool) (sg : Sig) (nf : NFormula) : ExceptT String IO TNFormula := do
  match nf.sols with
  | .impossible _ => throw "no satisfying enforcement assignment"
  | .possible sols =>
    -- `Check.ruleOk` refuses a program that both causes and suppresses events of one name: such a
    -- solution is the last resort
    let mut both := none
    let mut bad := none
    for (clauses, constr, d) in sols do
      if let some r ← trySolution sg nf clauses constr d then
        if causesAndSuppresses r.clauses then
          if both.isNone then both := some r
        else if good r then return r
        else if bad.isNone then bad := some r
    let some r := bad.or both | throw "no satisfying enforcement assignment"
    return r

end Enf
end Efc
