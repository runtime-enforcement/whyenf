import trusted.Ef.Source
import Efc.Load
import Efc.Sig
import Efc.Check
import Efc.Arity
import Efc.Sizes
import Efc.RunCheck
import Efc.Encode

/-! # From an `.ef` file to the program of the engine

`efLoad` takes the program of a file (`trusted/Ef/Source.lean`) to that of the engine, with the loader of the
compiler (`Load.load`):

* `expand` gives a clause the guards that it needs. If the filter of a clause asks a filter let for some value of a
  variable (`p(x) if Q(x, y)`, where no guard has `y`), the engine cannot find `y`: a filter let is only tested. So
  the guards of `Q`, with the arguments for its parameters, become guards of the clause. The test stays.
* `convert` gives each rule a number and puts the rules into sections.
* The checks below, and those of the compiler for the engine (`Check`, `Sizes`, `RunCheck`). -/

namespace Efc.EfLoad
open EF (Val)
open EF.Src

/-! ### Terms, as the compiler has them -/

mutual
def te : TE → EF.TE
  | .var x => .var x
  | .lit v => .lit v
  | .app f ts => .app f (tes ts)
def tes : List TE → List EF.TE
  | [] => []
  | t :: ts => te t :: tes ts
end

def pa : PA → EF.PA
  | .var x => .var x
  | .lit v => .lit v

def gp : GP → EF.GP
  | .event p as => .event ⟨p, as.map pa⟩
  | .eqConst x v => .eqConst x v

def fe : FE → EF.FE
  | .bool b => .bool b
  | .lookup p ts => .lookup p (tes ts)
  | .cmp s op t => .cmp (te s) op (te t)
  | .and a b => .and (fe a) (fe b)
  | .or a b => .or (fe a) (fe b)
  | .not a => .not (fe a)

def ec (c : EClause) : EF.EClause := { patterns := c.patterns.map (·.map gp), filter := fe c.filter }

/-! ### Variables -/

mutual
def teVars : TE → List String
  | .var x => [x]
  | .lit _ => []
  | .app _ ts => tesVars ts
def tesVars : List TE → List String
  | [] => []
  | t :: ts => teVars t ++ tesVars ts
end

def paVars : PA → List String
  | .var x => [x]
  | .lit _ => []

def gpVars : GP → List String
  | .event _ as => as.flatMap paVars
  | .eqConst x _ => [x]

def feVars : FE → List String
  | .bool _ => []
  | .lookup _ ts => tesVars ts
  | .cmp s _ t => teVars s ++ teVars t
  | .and a b | .or a b => feVars a ++ feVars b
  | .not a => feVars a

def split : FE → List FE
  | .and a b => split a ++ split b
  | f => [f]

/-! ### The guards of filter lets -/

/-- A filter let that has been read: its parameters and its guards. -/
structure FLet where
  params : List String
  guards : List (List GP)

/-- The arguments, if all are variables or constants. -/
def plain : List TE → Option (List PA)
  | [] => some []
  | .var x :: ts => (plain ts).map (.var x :: ·)
  | .lit v :: ts => (plain ts).map (.lit v :: ·)
  | .app .. :: _ => none

/-- The variable `x` of a filter let: the argument for it, or a name of its own. -/
def inst (pre : String) (σ : List (String × PA)) (x : String) : PA := (σ.lookup x).getD (.var (pre ++ x))

/-- A guard of a filter let, for the arguments `σ`. (The test stays, so a guard may be left out.) -/
def instGP (pre : String) (σ : List (String × PA)) : GP → Option GP
  | .event p as => some (.event p (as.map fun | .var x => inst pre σ x | .lit v => .lit v))
  | .eqConst x v => match inst pre σ x with
    | .var y => some (.eqConst y v)
    | .lit _ => none

/-- `part` asks a filter let for the value of a variable that is not in `bound`: the guards that give it, if the names
    `pre ++ x` for the filter let's own variables are not in `avoid`. -/
def needed (lets : List (String × FLet)) (bound avoid : List String) (pre : String) (part : FE) :
    Option (List (List GP)) :=
  match part with
  | .lookup q ts => match lets.lookup q, plain ts with
    | some d, some as =>
      let σ := d.params.zip as
      if !d.guards.isEmpty && (tesVars ts).any (!bound.contains ·) &&
          (d.guards.flatten.flatMap gpVars).all fun x => (σ.lookup x).isSome || !avoid.contains (pre ++ x) then
        some (d.guards.map (·.filterMap (instGP pre σ)))
      else none
    | _, _ => none
  | _ => none

/-- The variables to which the loader gives a value by turning conjuncts of the filter into guards. -/
def moved (lets : List (String × FLet)) (part : FE) : List String :=
  match part with
  | .lookup q ts => if (lets.lookup q).isNone && (plain ts).isSome then tesVars ts else []
  | _ => []

/-- The guards `ks`, each together with each of `new`. -/
def both (ks new : List (List GP)) : List (List GP) := ks.flatMap fun κ => new.map (κ ++ ·)

/-- One conjunct of the filter, the `n`-th. -/
def expandStep (lets : List (String × FLet)) (given avoid : List String) (ks : List (List GP)) (part : FE × Nat) :
    List (List GP) :=
  match ks.findSome? fun κ => needed lets (given ++ κ.flatMap gpVars) (avoid ++ ks.flatten.flatMap gpVars)
      s!"~{part.2}~" part.1 with
  | some new => both ks new
  | none => ks

/-- The clause with the guards that it needs from filter lets. `params`: the variables that have a value already;
    `others`: the other variables of the item. -/
def expand (lets : List (String × FLet)) (params others : List String) (c : EClause) : EClause :=
  let parts := split c.filter
  let ks := parts.zipIdx.foldl (expandStep lets (params ++ parts.flatMap (moved lets)) (params ++ others ++ feVars c.filter))
    (if c.patterns.isEmpty then [[]] else c.patterns)
  { c with patterns := if ks.all (·.isEmpty) then [] else ks }

/-- `d` with its clauses expanded; for a filter let, also what later clauses need of it. An aggregation counts
    valuations, so its clause must stay as it is. -/
def expandItem (lets : List (String × FLet)) : SrcItem → SrcItem
  | .table l p cols w a r =>
    let xs := cols.map (·.1)
    .table l p cols w (expand lets [] xs a) (r.map (expand lets [] xs))
  | .let_ true p cols c => .let_ true p cols (expand lets (cols.map (·.1)) [] c)
  | .let_ false p cols c => .let_ false p cols (expand lets [] (cols.map (·.1)) c)
  | .rule cause p ts d n c φ => .rule cause p ts d n (expand lets [] (tesVars ts ++ feVars φ) c) φ
  | d => d

def expandItems (lets : List (String × FLet)) : List SrcItem → List SrcItem
  | [] => []
  | d :: ds =>
    let d := expandItem lets d
    d :: expandItems (match d with | .let_ true p cols c => (p, ⟨cols.map (·.1), c.patterns⟩) :: lets | _ => lets) ds

/-! ### Rules and sections -/

def pyResults (cols : List (String × Ty)) (rs : List String) : List (String × Ty) :=
  rs.map fun r => (r, (cols.lookup r).getD .int)

/-- The variables of the first conjunction of guards. -/
def firstVars (c : EClause) : List String := (c.patterns.headD []).flatMap gpVars

/-- The definition of an item (`none`: it is a rule or a section). -/
def defOf : SrcItem → Except String (Option EF.Item)
  | .table l p cols w a r => pure (some (.table
      { label := none, lagged := l, name := p, columns := cols, add := ec a, remove := r.map ec
        window := w.map fun (a, b) => ((a : Int), b.map Int.ofNat) }))
  | .let_ fl p cols c => pure (some (.let_ { label := none, isFilter := fl, name := p, params := cols, clause := ec c }))
  | .agg p cols (.builtin op) ts gs rs c => match ts, pyResults cols rs with
    | [t], [r] => pure (some (.agg
        { label := none, name := p, columns := cols, op, term := te t, groups := gs, result := r, clause := ec c
          incremental := none, bodyVars := firstVars c }))
    | _, _ => throw s!"{p}: an aggregation has one argument and one result"
  | .agg p cols (.python f) ts gs rs c => pure (some (.top
      { label := none, name := p, columns := cols, fn := f, args := tes ts, groups := gs, results := pyResults cols rs
        clause := ec c, bodyVars := firstVars c }))
  | _ => pure none

def ruleOf : SrcItem → Option EF.RuleDef
  | .rule cause p ts d n c φ => some
      { label := none, event := p, params := tes ts, action := if cause then .cause else .suppress
        delay := d.map Int.ofNat, tpOffset := n, trigger := ec c
        validate := match φ with | .bool true => none | φ => some (fe φ) }
  | _ => none

/-- The sections, with the numbers of their rules (the next one is `k`). -/
def sectionsOf : Nat → List SrcItem → List (Bool × List Nat)
  | _, [] => []
  | k, .sec fix :: ds => (fix, List.range' k (((ds.takeWhile fun | .sec _ => false | _ => true).filterMap ruleOf).length)) ::
      sectionsOf k ds
  | k, .rule .. :: ds => sectionsOf (k + 1) ds
  | k, _ :: ds => sectionsOf k ds

def convert (s : Source) : Except String EF.Program := do
  let items := (← s.items.mapM defOf).filterMap id
  pure
    { eventDecls := s.events.map fun (n, ts) => { name := n, types := ts }
      pyPreamble := "", funDecls := [], tfunDecls := [], letDefs := [], aggLets := [], topLets := []
      tables := items.filterMap fun | .table t => some t | _ => none
      rules := s.items.filterMap ruleOf, items, sections := [sectionsOf 0 s.items] }

/-! ### Checks -/

/-- `stable` of the trusted part. -/
def stableFun (s : Source) (f : String) : Bool :=
  (s.stable ++ ["eq", "neq", "lt", "leq", "gt", "geq", "usub", "ufsub", "not"]).contains f

/-- The signature of a file for the compiler's functions: `sigOf` of the trusted part, and the events of every log. -/
def sig (s : Source) : Sig :=
  let args := List.map fun t => ("", TTT.const t)
  let builtin (n : String) (ts : List Ty) (k : PredKind) : String × SigEntry :=
    (n, .pred ⟨ts.length, args ts, Enftype.obs, 0, k⟩)
  (s.events.filter (!Arity.isInternal ·.1)).map (fun (p, ts) => (p, .pred ⟨ts.length, args ts, (.Sup, .Cau), 0, .Trace⟩)) ++
    s.funs.map (fun (f, ts, t) => (f, .func ⟨ts.length, args ts, [.const t], .External, stableFun s f⟩)) ++
    [builtin "tp" [.int] .Builtin, builtin "ts" [.int] .Builtin, builtin "tick" [] .Trace]

def reads (c : EClause) : List String :=
  c.patterns.flatten.filterMap (fun | .event p _ => some p | _ => none) ++ go c.filter
where go : FE → List String
  | .lookup p _ => [p]
  | .and a b | .or a b => go a ++ go b
  | .not a => go a
  | _ => []

def clausesOf : SrcItem → List EClause
  | .table _ _ _ _ a r => a :: r.toList
  | .let_ _ _ _ c | .agg _ _ _ _ _ _ c | .rule _ _ _ _ _ c _ => [c]
  | .sec _ => []

def nameOf : SrcItem → Option String
  | .table _ p .. | .let_ _ p .. | .agg p .. => some p
  | _ => none

/-- Each definition reads only what stands before it. -/
def inOrder : List String → List SrcItem → Bool
  | _, [] => true
  | later, d :: ds => match nameOf d with
    | some p => ((clausesOf d).flatMap reads).all (!(later).contains ·) && inOrder (later.erase p) ds
    | none => inOrder later ds

/-- What `validate` needs: a `delay`, and each of its variables in every conjunction of the trigger or in none
    (the loader allows only `_held` in none). -/
def validateOk : SrcItem → Bool
  | .rule _ _ _ d _ c φ => (match φ with | .bool true => true | _ => d.isSome) &&
      (feVars φ).all fun x => c.patterns.all (fun κ => (κ.flatMap gpVars).contains x) ||
        c.patterns.all (fun κ => !(κ.flatMap gpVars).contains x)
  | _ => true

/-- The relations that an item reads or a rule writes are events (a rule), definitions or `tp`, `ts` and `_tp`. -/
def declared (events defs : List String) (d : SrcItem) : Bool :=
  ((clausesOf d).flatMap reads).all (events ++ defs ++ ["tp", "ts", "_tp"]).contains &&
    match d with
    | .rule _ p _ _ _ _ φ => events.contains p && (reads.go φ).all (events ++ defs ++ ["tp", "ts", "_tp"]).contains
    | _ => true

def names (s : Source) : List String := s.events.map (·.1) ++ s.funs.map (·.1)

/-- The events and functions of the program are used with their numbers of arguments. -/
def fnsOk (s : Source) (l : Core.Loaded) : Bool :=
  let sg := sig s
  Sizes.callsOk sg l && l.prog.defs.all (fun
    | .agg _ f args _ _ _ => f < l.operators.length && (Arity.termsApps args).all fun q =>
        ((l.calls[q.1]?).bind (Arity.sigArity sg ·)) == some q.2
    | _ => true) &&
  (let O := Arity.opClaims l; O.all fun (p, a) => O.all fun (q, b) => p != q || a == b)

/-- The built-in function `n`, with its number of arguments. The tool runs its own function for these names. -/
def builtinArity (n : String) : Option Nat := Arity.sigArity Sig.builtins n

/-- `k argument(s)`. -/
def nArgs (k : Nat) : String := if k == 1 then "1 argument" else s!"{k} arguments"

mutual
/-- The function applications of a term: name and number of arguments. -/
def teApps : TE → List (String × Nat)
  | .var _ | .lit _ => []
  | .app f ts => (f, ts.length) :: tesApps ts
def tesApps : List TE → List (String × Nat)
  | [] => []
  | t :: ts => teApps t ++ tesApps ts
end

def feApps : FE → List (String × Nat)
  | .bool _ => []
  | .lookup _ ts => tesApps ts
  | .cmp l _ r => teApps l ++ teApps r
  | .and a b | .or a b => feApps a ++ feApps b
  | .not a => feApps a

/-- The function applications of an item (a guard's arguments are variables and constants). -/
def itemApps (d : SrcItem) : List (String × Nat) :=
  (clausesOf d).flatMap (feApps ·.filter) ++ match d with
    | .agg _ _ _ ts _ _ _ => tesApps ts
    | .rule _ _ ts _ _ _ φ => tesApps ts ++ feApps φ
    | _ => []

/-- A function applied to another number of arguments than the signature's (`Arity.sigArity`, as `Sizes.callsOk` on
    the loaded program), with the message. On the items with the filter lets inlined, which `convert` gets: inlining
    renames variables and keeps the applications. -/
def badApp (s : Source) : Option String :=
  ((expandItems [] s.items).flatMap itemApps).findSome? fun (f, k) => match Arity.sigArity (sig s) f with
    | some a => if a == k then none else some s!"the function {f} is applied to {nArgs k}; it is declared with {nArgs a}"
    | none => some s!"the function {f} is applied, but not declared"

/-- A rule whose event is an event of the signature has another number of arguments than the signature's arity
    (`Sizes.sigArity` with `Check`'s "rules on events" on the loaded program), with the message. Obligation events
    `Cau_…`/`Sup_…` are not in `sig s`; the check on the loaded program covers them. -/
def badRule (s : Source) : Option String :=
  s.items.findSome? fun
    | .rule _ p ts _ _ _ _ => match (sig s).find? p with
      | some (.pred q) => if q.arity == ts.length then none else
          some s!"a rule for {p} has {nArgs ts.length}; {p} is declared with {nArgs q.arity}"
      | _ => none
    | _ => none


/-- The conditions on a file, each with its message. -/
def conds (s : Source) : List (String × Bool) :=
  let defs := s.items.filterMap nameOf
  [ ("a name is declared twice", decide (names s ++ defs).Nodup),
    ("a name is reserved", (names s ++ defs).all fun n => !["tp", "ts", "_tp", "tick", "~tp"].contains n),
    ("a built-in function is declared with another number of arguments", s.funs.all fun (f, ts, _) =>
      (builtinArity f).all (· == ts.length)),
    ("a function declared with sfun has no arguments", s.funs.all fun (f, ts, _) => !(stableFun s f && ts.isEmpty)),
    ("an event or a definition has the name of a built-in function",
      (s.events.map (·.1) ++ defs).all fun n => (builtinArity n).isNone),
    ("a relation is not declared, or a rule's event is not an event", s.items.all (declared (s.events.map (·.1)) defs)),
    ("a definition is read before it is defined", inOrder defs s.items),
    ("validate needs a delay, and its variables in every guard of the trigger", (expandItems [] s.items).all validateOk),
    ("the first item must be a section or a definition", match s.items.find? (nameOf · |>.isNone) with
      | some (.sec _) | none => true | _ => false),
    ((badRule s).getD "", (badRule s).isNone),
    ((badApp s).getD "", (badApp s).isNone) ]

/-- The names of the events that a time-point of the program can have: those of the file, and `tp`, `ts` and `_tp` if
    the program reads them. -/
def eventNames (s : Source) (l : Core.Loaded) : List String :=
  s.events.map (·.1) ++ (if l.builtins.1 then ["tp"] else []) ++ (if l.builtins.2.1 then ["ts"] else []) ++
    if l.builtins.2.2 then ["_tp"] else []

/-- The relation of the event `n` has rows, and no definition writes it. -/
def eventOk (l : Core.Loaded) (n : String) : Bool :=
  (match l.rels[l.names.idxOf n]? with | some (.rows ..) => true | _ => false) &&
    l.prog.defs.all (Check.defName · != l.names.idxOf n)

/-- The relation of the comparison `op` is its test. -/
def cmpOk (l : Core.Loaded) (op : EF.Cmp) : Bool :=
  match l.rels[l.names.idxOf (Load.cmpName op)]? with
  | some (.check f) => l.tests[f]? == some op
  | _ => false

/-- What the items read, with the conditions of `validate`. -/
def allReads (s : Source) : List String := s.items.flatMap fun d => (clausesOf d).flatMap reads ++
  match d with | .rule _ _ _ _ _ _ φ => reads.go φ | _ => []

/-- The conditions on the program of the engine, each with its message. -/
def loadedConds (s : Source) (l : Core.Loaded) : List (String × Bool) :=
  let sg := sig s
  let rd := allReads s
  [ ("the program does not pass the engine's checks", Check.ok l),
    ("a fixpoint section might not end: it may make new values for ever (a stable function is declared with sfun)",
      Check.flowOk l (Check.stableOf sg l)),
    ("the program is too large", Sizes.sizesOk l && decide (l.names.length < 4294967296) &&
      decide (l.calls.length < 4294967296) && decide (l.operators.length < 4294967296)),
    ("an event is declared with another number of arguments than its relation has", Sizes.sigArity sg l),
    ("an event is also a definition", Sizes.inputsOk sg l),
    ("a function that is called is not declared, or a function or an operator is used with different numbers of arguments",
      fnsOk s l),
    ((RunCheck.badCall sg l).getD "", RunCheck.callArOk sg l),
    ("a rule causes or suppresses something that is not an event of the file", Arity.effectsOk sg l),
    ("tp has one argument", Sizes.builtinOk sg l l.builtins.1 "tp"),
    ("ts has one argument", Sizes.builtinOk sg l l.builtins.2.1 "ts"),
    ("a relation has no name", RunCheck.namesOk l),
    ("tp, ts or tick is declared in the file", Sizes.builtinEvents sg),
    ("two relations have the same name", decide l.names.Nodup),
    ("an event, or one of tp, ts and _tp, is also a definition", (eventNames s l).all (eventOk l)),
    ("the name of a comparison (==, !=, <, <=, >, >=) is used for another relation",
      [EF.Cmp.eq, .neq, .lt, .le, .gt, .ge].all (cmpOk l)),
    ("the program reads tp, ts or _tp, but the compiler did not record it",
      (!rd.contains "tp" || l.builtins.1) && (!rd.contains "ts" || l.builtins.2.1) && (!rd.contains "_tp" || l.builtins.2.2)) ]

/-- The program of the engine for the file. -/
def efLoad (s : Source) : Except String Core.Loaded := do
  if let some (why, _) := (conds s).find? (!·.2) then throw why
  let l ← Load.load (← convert { s with items := expandItems [] s.items })
  if let some (why, _) := (loadedConds s l).find? (!·.2) then throw why
  pure l

/-- The tool accepts the program `s` and makes `c` of it. -/
def Loads (s : Source) (c : Core.Compiled) : Prop := ∃ l, efLoad s = .ok l ∧ Encode.checked (sig s) l = .ok c

end Efc.EfLoad
