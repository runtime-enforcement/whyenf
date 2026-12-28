/-
  **The conclusion of Theorem 4.3 for the tool's own compiler** (`ToolSound`, `ToolSoundPolicy`).

  `named M ar l` is the program that the compiler hands to the engine, `l`, written as an EF program (`Draft.Program`): each
  number of an event, a table or a let is written with its name (`l.names`), each function and operator with its own, the
  variable number `n` as `xn`, a comparison as `lt(s, t) == 1`, and what a deferred effect waits for as `validate`.
  The conclusion is `SoundEnforcer` (`Spec/Enforce.lean`), about the enforcer `Draft.Program.enforcer`
  (`trusted/Ef/Enforcer.lean`), as in the paper's Theorem 4.3.
-/
import Proof.Named.Final
import Spec.Enforce
import Efc.Export

namespace EnfflashVerified.Gen.ToolSound
open Draft (Vocabulary REv)
open EnfflashVerified.EfNew (Trace)
open Efc Aeneas Aeneas.Std enfflash_core EnfflashCore

variable {V : Type} [Vals V]

/-! ## The program by names -/

/-- The vocabulary of the program: names are strings, a constant is written as its value, and an operator comes with its
    numbers of arguments and results. `ar` are the numbers of arguments of the events. (As `Gen.voc`, without the numbers of
    arguments in the names of the events.) -/
@[reducible] def vocP (M : Meaning V) (ar : String → ℕ) : Vocabulary where
  𝔻 := V
  ℰ := String
  ι := ar
  𝕍 := String
  𝔽 := String
  Ω := Core.Operator × ℕ × ℕ
  𝕂 := V
  ne𝔻 := ⟨Vals.of (.int 0)⟩
  ιF := M.arity
  ι' ω := ω.2
  fhat := M.fn
  ωhat ω m X := (M.agg ω.1 ω.2.1 m X).filter (·.length = m)
  val c := c

section
variable (M : Meaning V) (ar : String → ℕ) (l : Core.Loaded)

abbrev NP : Draft.Names := (vocP M ar).toNames

def nmVar (x : ℕ) : String := "x" ++ toString x
def nmEv (p : ℕ) : String := l.names.getD p ""
def nmFn (f : ℕ) : String := l.calls.getD f ""
def nmOp (k : ℕ) : Core.Operator × ℕ × ℕ :=
  match l.operators[k]? with
  | some op => (op, Arity.opOf l op)
  | none => (.python "", 0, 0)
/-- The comparison that the relation `p` stands for, if it does. -/
def nmCmp (p : ℕ) : Option EF.Cmp :=
  match l.rels[p]? with
  | some (.check f) => l.tests[f]?
  | _ => none

mutual
def pTerm : Core.Term → Draft.Term (NP M ar)
  | .var x => .var (nmVar x)
  | .const c => .const (Vals.of c)
  | .app f ts => .app (nmFn l f) (pTerms ts)
def pTerms : List Core.Term → List (Draft.Term (NP M ar))
  | [] => []
  | t :: ts => pTerm t :: pTerms ts
end

def pArg : Core.Arg → Draft.GArg (NP M ar)
  | .var x => .var (nmVar x)
  | .val c => .val (Vals.of c)

def pAtom : Core.Atom → Draft.Atom (NP M ar)
  | .pred p args => .pred (nmEv l p) (args.map (pArg M ar))
  | .eq x c => .eq (nmVar x) (Vals.of c)

/-- `p(t̄)` in a filter. (A comparison has two arguments; with another number it would be false.) -/
def pPred (p : ℕ) (ts : List (Draft.Term (NP M ar))) : Draft.Filter (NP M ar) :=
  match nmCmp l p with
  | some op => if ts.length = 2 then .eq (.app (opFn op) ts) (Vals.of (.int 1))
      else .and (.eq (.app (opFn op) ts) (Vals.of (.int 1))) .ff
  | none => .pred (nmEv l p) ts

def pFilter : Core.Filter → Draft.Filter (NP M ar)
  | .tt => .tt
  | .ff => .ff
  | .pred p ts => pPred M ar l p (pTerms M ar l ts)
  | .and a b => .and (pFilter a) (pFilter b)
  | .or a b => .or (pFilter a) (pFilter b)
  | .not a => .not (pFilter a)

/-- (No conjunction of guards is empty.) -/
def pGuard (κ : List Core.Atom) : Draft.EGuard (NP M ar) := nlist (.pred "" []) (κ.map (pAtom M ar l))

def pClause (c : Core.Clause) : Draft.Clause (NP M ar) :=
  match c.guards.map (pGuard M ar l) with
  | [] => .filter (pFilter M ar l c.filter)
  | κ :: κs => .guarded ⟨κ, κs⟩ (some (pFilter M ar l c.filter))

/-- (The types of the columns have no meaning.) -/
def pCols (xs : List ℕ) : List (Draft.Col (NP M ar)) := xs.map fun x => ⟨nmVar x, .int⟩

def pWin (p : ℕ) : Option (ℕ × Option ℕ) := (l.windows.find? (·.1 == p)).map (·.2)

/-- `k` variables that are not in `gs`: the results of an aggregation, which the engine does not name. -/
def fresh (gs : List ℕ) (k : ℕ) : List ℕ := ((List.range (2 ^ 32)).filter (· ∉ gs)).take k

def pDef : Core.Def → Draft.Item (NP M ar)
  | .table p cols a r => .table none false (nmEv l p) (pCols M ar cols) (pWin l p) (pClause M ar l a) (r.map (pClause M ar l))
  | .lagged p cols a b c => .table none true (nmEv l p) (pCols M ar cols) (some (a, b)) (pClause M ar l c) none
  | .let_ p cols c => .let_ none false (nmEv l p) (pCols M ar cols) (pClause M ar l c)
  | .agg p f args gs _ c =>
    let ys := fresh gs (nmOp l f).2.2
    .agg none (nmEv l p) (pCols M ar (gs ++ ys)) (nmOp l f) (pTerms M ar l args) (gs.map nmVar) (ys.map nmVar) (pClause M ar l c)

def pLet (p : ℕ) (args : List Core.Arg) (c : Core.Clause) : Draft.Item (NP M ar) :=
  .let_ none true (nmEv l p) (args.map fun | .var x => ⟨nmVar x, .int⟩ | .val _ => ⟨nmVar 0, .int⟩) (pClause M ar l c)

/-! ### Rules -/

def andF : List (Draft.Filter (NP M ar)) → Draft.Filter (NP M ar)
  | [] => .tt
  | φ :: φs => .and φ (andF φs)
def orF : List (Draft.Filter (NP M ar)) → Draft.Filter (NP M ar)
  | [] => .ff
  | φ :: φs => .or φ (orF φs)

def atomF : Core.Atom → Draft.Filter (NP M ar)
  | .pred p args => .pred (nmEv l p) (args.map fun a => match a with | .var x => .var (nmVar x) | .val c => .const (Vals.of c))
  | .eq x c => .eq (.var (nmVar x)) (Vals.of c)

/-- A clause as a filter: some of its conjunctions of guards, and its filter. -/
def clauseF (c : Core.Clause) : Draft.Filter (NP M ar) :=
  if c.guards.isEmpty then pFilter M ar l c.filter
  else .and (orF M ar (c.guards.map fun κ => andF M ar (κ.map (atomF M ar l)))) (pFilter M ar l c.filter)

/-- `validate` of a rule: none of the clauses that excuse its deferred effect holds. -/
def pValidate (e : ℕ) : Draft.Filter (NP M ar) :=
  match (l.prog.excuses[e]?).getD [] with
  | [] => .tt
  | cs => .not (orF M ar (cs.map (clauseF M ar l)))

def pRule (r : Core.Rule) : Draft.Item (NP M ar) :=
  let (delay, next, e) := match r.when with
    | .now => (none, none, 0)
    | .delay n e => (some n, none, e)
    | .next n e => (none, some n, e)
  .rule none (if r.cause then .plus else .minus) (nmEv l r.event) (pTerms M ar l r.args) delay next (pClause M ar l r.trigger)
    (pValidate M ar l e)

/-- The definition or filter let number `p`. -/
def pItem (p : ℕ) : Option (Draft.Item (NP M ar)) :=
  match l.prog.defs.find? (Check.defName · == p) with
  | some d => some (pDef M ar l d)
  | none => match l.rels[p]? with
    | some (.test args c) => some (pLet M ar l p args c)
    | _ => none

/-- **The program `l`, written in EF**: its definitions, each after those that it reads, and its sections with their rules. -/
def named : Draft.Program (NP M ar) :=
  ⟨[], none, [], [], (Check.evalOrder l).filterMap (pItem M ar l) ++
    l.prog.sections.flatMap fun s => .sec (if s.fixpoint then .fixpoint else .once) :: s.rules.map (pRule M ar l)⟩
end

/-! ## The policy by names -/

/-- The formula with `e` for the name `(e, n)` of an event. -/
def plain {M : Meaning V} {E : Finset (String × ℕ)} (ar : String → ℕ) : UFormula (voc M E) → UFormula (vocP M ar)
  | .top => .top
  | .pred e ts => .pred e.1.1 (ts.map tm)
  | .neg φ => .neg (plain ar φ)
  | .and φ ψ => .and (plain ar φ) (plain ar ψ)
  | .ex x φ => .ex x (plain ar φ)
  | .next I φ => .next I (plain ar φ)
  | .prev I φ => .prev I (plain ar φ)
  | .since I φ ψ => .since I (plain ar φ) (plain ar ψ)
  | .«until» I φ ψ => .«until» I (plain ar φ) (plain ar ψ)
  | .letin e xs φ ψ => .letin e.1.1 xs (plain ar φ) (plain ar ψ)
  | .agg ys ω ts gs φ => .agg ys ω (ts.map tm) gs (plain ar φ)
  | .eq t c => .eq (tm t) c
  | .note s φ => .note s (plain ar φ)
where tm : Draft.Term (voc M E).toNames → Draft.Term (vocP M ar).toNames
  | .var x => .var x
  | .const c => .const c
  | .app f ts => .app f (ts.map tm)

/-! ## The statement -/

/-- The number of arguments of an event of the signature. -/
def arOf (sg : Efc.Sig) (n : String) : ℕ := match sg.find? n with | some (.pred p) => p.arity | _ => 0

/-- `_tp(n)` at the time-point `n`: the event by which the tool tells its programs the number of the time-point. -/
def tpEv (M : Meaning V) (ar : String → ℕ) : ℕ → Set (REv (vocP M ar)) := fun n => {("_tp", [Vals.of (.int n)])}

/-- The events that the output leaves out: the obligations `Cau_…` and `Sup_…`. -/
def obligations : Set String := {n | Named.hidden n = true}

/-- The events of the signature whose enforcement type satisfies `ok`. -/
def eventsWith (sg : Efc.Sig) (ok : Enftype → Bool) : Set String := {n | ∃ p, sg.find? n = some (.pred p) ∧ ok p.enftype = true}

/-- The traces of events of the signature. -/
def OfSig {M : Meaning V} {ar : String → ℕ} (sg : Efc.Sig) (σ : Trace (vocP M ar).toSignature) : Prop :=
  ∀ i, ∀ ev ∈ σ.D i, ∃ p, sg.find? ev.e = some (.pred p)

variable (V) in
/-- **The conclusion of Theorem 4.3 for the tool's compiler**: if it accepts the policy `f`, the program that it hands to the
    engine is a sound enforcer of `□ f`. -/
def ToolSound : Prop :=
  ∀ (py : Option String) (fs : Bool) (sg : Efc.Sig) (f : Efc.Formula) (l : Core.Loaded), OnLoaded.Compiles py fs sg f l →
  -- the functions; `Geq` asks that the values have integers of any size
  ∀ M : Meaning V, M.Ok sg → M.Geq → ConstsOk V →
  -- the policy is a closed formula, over the names `E` with their numbers of arguments
  ∃ E : Finset (String × ℕ), ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  SoundEnforcer (Voc := vocP M (arOf sg)) (named M (arOf sg) l) (tpEv M (arOf sg)) obligations
    (eventsWith sg Enftype.isCausable) (eventsWith sg Enftype.isSuppressable) (OfSig sg)
    (plain (arOf sg) φ).Always

end EnfflashVerified.Gen.ToolSound
