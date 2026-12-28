import Efc.Export
import Efc.Sizes
import trusted.Program.Compiler.Desugar
import Efc.Cover
import Efc.Flat
import Efc.Hoist
import Efc.Firm
import Efc.Reads
import Efc.LetNames

/-!
  **The way from the compiler's formulas to the theorem's (`MFOTL`), and back.**

  - `MFOTL` is in `../trusted/Spec/Policy.lean` (the text to read), which imports nothing.
  - `desugar` (`../../trusted/Program/Compiler/Desugar.lean`) makes a `MFOTL` from a formula of the parser: each operator is written with the definitions of the
    theorem (`or`, `once`, …), and a `note` tells how it was written. With today's parser, it is the parser of policies.
  - `resugar` reads the notes back: the formula that `desugar` was given. It refuses a part without its note, or not
    written as its note says, so that the formula it gives means what the `MFOTL` means.
  - `ok`: the facts of a policy that the proof needs and the compiler does not check before (functions with their
    numbers of arguments, aggregations over free variables, fewer than 2³² parameters of a `LET`).
-/

namespace Efc.Pol
open EnfflashVerified (MFOTL EventDecl)

abbrev PSig := EnfflashVerified.Sig

deriving instance BEq for EventDecl

/-- The constant of the compiler for a value: there is none for truth values; a float must come back to its bits. -/
def dom : PConst → Except String Dom
  | .Int i => .ok (.int i.toInt)
  | .Str s => .ok (.str s)
  | .Float b => if (Float.ofBits b).toBits == b then .ok (.float (Float.ofBits b)) else
      .error s!"the float with the bits {b} does not keep them in Lean"
  | .Bool _ => .error "a truth value is no constant of a policy"

mutual
def unterm : PTerm → Except String (Efc.Term String)
  | .var x => .ok (.var x)
  | .const c => do .ok (.const (← dom c))
  | .app f ts => do .ok (.app f (← unterms ts))
def unterms : List PTerm → Except String (List (Efc.Term String))
  | [] => .ok []
  | t :: ts => do .ok ((← unterm t) :: (← unterms ts))
end

/-- The words of `s`, if it is written as `words` writes them. -/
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

def int (s : String) : Except String Int := match s.toInt? with
  | some i => .ok i
  | none => .error "a note is not one of the compiler's"

/-- A span at the start of `ws`, and the rest. -/
def unspan : List String → Except String (Efc.Span × List String)
  | "s" :: u :: r => do .ok (.second (← int u), r)
  | "m" :: u :: o :: r => do .ok (.minute (← int u) (← int o), r)
  | "h" :: u :: o :: r => do .ok (.hour (← int u) (← int o), r)
  | "d" :: u :: o :: r => do .ok (.day (← int u) (← int o), r)
  | "M" :: u :: o :: r => do .ok (.month (← int u) (← int o), r)
  | "y" :: u :: o :: r => do .ok (.year (← int u) (← int o), r)
  | _ => .error "a note is not one of the compiler's"

def uninterval : List String → Except String (Efc.Interval × List String)
  | "B" :: r => do let (a, r) ← unspan r; let (b, r) ← unspan r; .ok (.B a b, r)
  | "U" :: r => do let (a, r) ← unspan r; .ok (.U a, r)
  | _ => .error "a note is not one of the compiler's"

def unside : String → Except String Efc.Side
  | "N" => .ok .N | "L" => .ok .L | "R" => .ok .R | "LR" => .ok .LR
  | _ => .error "a note is not one of the compiler's"

def unsup : String → Except String Efc.Sup
  | "Abs" => .ok .Abs | "Itl" => .ok .Itl | "TSup" => .ok .TSup | "Sup" => .ok .Sup | "Obs" => .ok .Obs
  | "NonObs" => .ok .NonObs | _ => .error "a note is not one of the compiler's"
def uncau : String → Except String Efc.Cau
  | "Itl" => .ok .Itl | "TCau" => .ok .TCau | "Cau" => .ok .Cau | "NonCau" => .ok .NonCau
  | _ => .error "a note is not one of the compiler's"

def unty : String → Except String (Option Efc.Ty)
  | "-" => .ok none | "int" => .ok (some .int) | "string" => .ok (some .str) | "float" => .ok (some .float)
  | _ => .error "a note is not one of the compiler's"

def unagg : String → Except String Efc.AggOp
  | "sum" => .ok .sum | "avg" => .ok .avg | "med" => .ok .med | "cnt" => .ok .cnt | "min" => .ok .min
  | "max" => .ok .max | "std" => .ok .std | "assign" => .ok .assign
  | _ => .error "a note is not one of the compiler's"

/-! ## Back to the compiler's formulas -/

def no {α} : Except String α := .error "this formula was not written by the parser of policies (its notes)"

/-- The interval of the note, if it is `I` in seconds. -/
def sameIval (i : Efc.Interval) (I : PInterval) : Except String Efc.Interval := do
  if (← ival i) == I then .ok i else no

def mk (f : Efc.Form String Unit) : Efc.F String Unit := .mk f ()

mutual
/-- **The formula of the compiler that `φ` stands for**, as its notes say; refused unless it means what `φ` means. -/
def resugar : MFOTL → Except String (Efc.F String Unit)
  | .note h φ => do
    let ws ← unwords h
    match ws, φ with
    | ["TT"], .top => .ok (mk .TT)
    | ["FF"], .neg .top => .ok (mk .FF)
    | ["eq"], .eq t c => do .ok (mk (.eqConst (← unterm t) (← dom c)))
    | ["pred"], .pred e ts => do .ok (mk (.pred e (← unterms ts)))
    | "let" :: s :: c :: tys, .letin e xs φ ψ => do
      if tys.length != xs.length then no
      let tys ← tys.mapM unty
      .ok (mk (.flet e (← unsup s, ← uncau c) (xs.zip tys) (← resugar φ) (← resugar ψ)))
    | ["agg", op], .agg [y] n [t] gs φ => do
      let op ← unagg op
      if n != aggName op then no
      .ok (mk (.agg y op (← unterm t) gs (← resugar φ)))
    | ["table"], .agg ys op ts gs φ => do .ok (mk (.top ys op (← unterms ts) gs (← resugar φ)))
    | ["neg"], .neg φ => do .ok (mk (.neg (← resugar φ)))
    | ["and", s, n], φ => do
      let n ← match n.toNat? with | some n => pure n | none => no
      .ok (mk (.and (← unside s) (← unconj n φ)))
    | ["or", s, n], φ => do
      let n ← match n.toNat? with | some n => pure n | none => no
      .ok (mk (.or (← unside s) (← undisj n φ)))
    | ["imp", s], .neg (.and φ (.neg ψ)) => do .ok (mk (.imp (← unside s) (← resugar φ) (← resugar ψ)))
    | ["ex"], .ex x φ => do .ok (mk (.exists x (← resugar φ)))
    | ["all"], .neg (.ex x (.neg φ)) => do .ok (mk (.forall x (← resugar φ)))
    | "prev" :: r, .prev I φ => do let (i, _) ← uninterval r; .ok (mk (.prev (← sameIval i I) (← resugar φ)))
    | "next" :: r, .next I φ => do let (i, _) ← uninterval r; .ok (mk (.next (← sameIval i I) (← resugar φ)))
    | "once" :: r, .since I .top φ => do
      let (i, _) ← uninterval r; .ok (mk (.once (← sameIval i I) (← resugar φ)))
    | "eventually" :: r, .«until» I .top φ => do
      let (i, _) ← uninterval r; .ok (mk (.eventually (← sameIval i I) (← resugar φ)))
    | "historically" :: r, .neg (.since I .top (.neg φ)) => do
      let (i, _) ← uninterval r; .ok (mk (.historically (← sameIval i I) (← resugar φ)))
    | "always" :: r, .neg (.«until» I .top (.neg φ)) => do
      let (i, _) ← uninterval r; .ok (mk (.always (← sameIval i I) (← resugar φ)))
    | "since" :: s :: r, .since I φ ψ => do
      let (i, _) ← uninterval r; .ok (mk (.since (← unside s) (← sameIval i I) (← resugar φ) (← resugar ψ)))
    | "until" :: s :: r, .«until» I φ ψ => do
      let (i, _) ← uninterval r; .ok (mk (.until (← unside s) (← sameIval i I) (← resugar φ) (← resugar ψ)))
    | ["type", s, c], φ => do .ok (mk (.type (← resugar φ) (← unsup s, ← uncau c)))
    | ["label", l], φ => do .ok (mk (.label l (← resugar φ)))
    | _, _ => no
  | _ => no

/-- The `n` conjuncts of `φ`, as `conj` writes them. -/
def unconj : Nat → MFOTL → Except String (List (Efc.F String Unit))
  | 0, .top => .ok []
  | 1, φ => do .ok [← resugar φ]
  | n + 2, .and φ ψ => do .ok ((← resugar φ) :: (← unconj (n + 1) ψ))
  | _, _ => no

/-- The `n` disjuncts of `φ`, as `disj` writes them. -/
def undisj : Nat → MFOTL → Except String (List (Efc.F String Unit))
  | 0, .neg .top => .ok []
  | 1, φ => do .ok [← resugar φ]
  | n + 2, .neg (.and (.neg φ) (.neg ψ)) => do .ok ((← resugar φ) :: (← undisj (n + 1) ψ))
  | _, _ => no
end

/-! ## What the proof needs of a policy (`MFOTL.ok`) -/

mutual
def Term.arOk (ar : String → Option Nat) : PTerm → Bool
  | .var _ | .const _ => true
  | .app f ts => ar f == some ts.length && Term.arOks ar ts
def Term.arOks (ar : String → Option Nat) : List PTerm → Bool
  | [] => true
  | t :: ts => Term.arOk ar t && Term.arOks ar ts
end

/-- **The check** (`MFOTL.ok`): functions have their numbers of arguments; an aggregation groups by, and aggregates
    over, free variables of its formula; a `LET` has fewer than `2³²` parameters. -/
def ok (ar : String → Option Nat) : MFOTL → Bool
  | .top => true
  | .pred _ ts => Term.arOks ar ts
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ | .ex _ φ => ok ar φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => ok ar φ && ok ar ψ
  | .letin _ xs φ ψ => decide (xs.length < 4294967296) && ok ar φ && ok ar ψ
  | .agg _ _ ts gs φ => (gs ++ Term.varsLs ts).all (fvL φ).contains && Term.arOks ar ts && ok ar φ
  | .eq t _ => Term.arOk ar t

/-! ## Sizes: names and strings of fewer than `2³²` bytes (so that the theorem's `str` never fails) -/

def small (s : String) : Bool := decide (s.utf8ByteSize < 4294967296)

mutual
def Term.sized : PTerm → Bool
  | .var _ => true
  | .const (.Str s) => small s
  | .const _ => true
  | .app f ts => small f && Term.sizeds ts
def Term.sizeds : List PTerm → Bool
  | [] => true
  | t :: ts => Term.sized t && Term.sizeds ts
end

/-- Events, `LET`s, functions and aggregations have names of fewer than `2³²` bytes, and string constants too. -/
def sized : MFOTL → Bool
  | .top => true
  | .pred e ts => small e && Term.sizeds ts
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ | .ex _ φ => sized φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => sized φ && sized ψ
  | .letin e _ φ ψ => small e && sized φ && sized ψ
  | .agg _ op ts _ φ => small op && Term.sizeds ts && sized φ
  | .eq t c => Term.sized t && Term.sized (.const c)

/-! ## The signature -/

/-- The number of arguments of each function of the signature, built-in ones included. -/
def arities (sg : Efc.Sig) (f : String) : Option Nat :=
  match sg.find? f with
  | some (.func fn) => some fn.arity
  | _ => none

/-- What `parseSig` gives (its functions are `partial`, so it is checked); `tp`, `ts` and `tick` are as they are built in. -/
def sigOk (sg : Efc.Sig) : Bool := Sizes.builtinEvents sg && sg.all fun (k, e) => match e with
  | .pred p => p.arity == p.argTtts.length &&
      (!(p.enftype.isCausable || p.enftype.isSuppressable) || (p.kind == .Trace && k != "tick" && k != "~tp"))
  | _ => true

/-! ## The compiler, on the theorem's policies -/

/-- The signature without the events that no log has (`ext`, and `~tp` of the initial table): a policy cannot use them, and a
    `LET` may have their names. -/
def readable (sg : Efc.Sig) : Efc.Sig := sg.filter fun (n, e) => match e with
  | .pred p => (p.kind == .Trace && n != "~tp") || builtins.contains n
  | _ => true

/-- The signature and the policy for the compiler, if they pass the checks. -/
def front (sg : PSig) (φ : MFOTL) : Except String (Efc.Sig × Efc.Formula) := do
  let s := readable (← parseSig sg.text)
  if !sigOk s then
    throw "the signature is not as its parser should make it"
  if sigEvents s != sg.events then
    throw "the signature's text does not declare the events of the signature"
  let evs := builtins ++ sg.events.map (·.event)
  if let some e := (evs ++ s.eventNames).find? EF.reservedName then
    throw s!"the event {e} of the signature: names that begin with Cau_ or Sup_ are those of the compiler's own \
      events; rename it"
  if let some e := (evs ++ s.eventNames.filter (· != "~tp")).find? ownNames.contains then
    throw s!"the event {e} of the signature has the name of a relation of the program itself; rename it"
  if let some e := (lets φ).find? evs.contains then
    throw s!"the LET {e} has the name of an event; rename it"
  if (names φ).contains "tick" then
    throw "tick is a kind of log entry, not an event: a policy cannot name it"
  let some φ := renameLets evs φ | throw "no new names for the LETs"
  if !(sg.events.all (small ·.event) && sized φ) then
    throw "a name or a string of 2³² bytes or more"
  if !ok (arities s) φ then
    throw "a function without its number of arguments, an aggregation over a variable that is not free, \
      or a LET with 2³² parameters or more"
  pure (s, ← resugar φ)

/-- `compile` on the signature and the policy that pass the checks; the program must not have a relation named `~tp`. -/
def compileOnceBy {m : Type → Type} [Monad m] (compile : Efc.Sig → Efc.Formula → m (Except String (Fragment.Out × Core.Compiled)))
    (sg : PSig) (φ : MFOTL) : m (Except String (Fragment.Out × Core.Compiled)) :=
  match front sg φ with
  | .error e => pure (.error e)
  | .ok (s, f) => do
    match ← compile s f with
    | .error e => pure (.error e)
    | .ok (o, c) =>
      if c.names.contains "~tp" then pure (.error "the program has a relation named ~tp")
      else pure (.ok (o, c))

/-- **What the binary runs** (`compileAny`, on `MFOTL`), with `extract` for the extraction (which is in `IO`): the
    signature's text must declare the events of `sg`; names and strings must be `small`; `φ` must pass `ok`, and be one that the parser writes (`resugar`).
    The result is all of `compileAny`'s: what the program needs besides (`Fragment.Out`: declarations, labels, Python) and
    the compiled program. -/
def compileOnceWith {m : Type → Type} [Monad m] (extract : Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : PSig) (φ : MFOTL) : m (Except String (Fragment.Out × Core.Compiled)) :=
  compileOnceBy (compileAny extract py fs) sg φ

/-- `ψ` without the future, with its quantifiers pulled out, and itself. -/
def ofOne (can : List (String × Bool × Bool)) (n : Nat) (ψ : MFOTL) : List MFOTL :=
  (sharpen can n ψ).toList ++ (pull ψ).toList ++ [ψ]

/-- `ofOne` for `ψ`, and for `ψ` with values for the quantifiers that need them. -/
def withChoose (can : List (String × Bool × Bool)) (T : Types) (n : Nat) (ψ : MFOTL) : List MFOTL :=
  ofOne can n ψ ++ ((choose zero can T ψ).map (ofOne can n)).getD []

/-- `withChoose` for `ψ`, and for `ψ` with its quantifiers covered. -/
def withCover (can : List (String × Bool × Bool)) (T : Types) (n : Nat) (ψ : MFOTL) : List MFOTL :=
  withChoose can T n ψ ++ ((cover (builtins ++ can.map (·.1)) ψ).map (withChoose can T n)).getD []

/-- The policies for the further attempts, in this order. First `ψ`, the policy without useless constants and quantifiers and
    with its LETs apart (`prepare`): one that does not read the future (`sharpen`), one with its quantifiers pulled out
    (`pull`), and `ψ` itself; then the same for `ω`, that is `ψ` with values for the quantifiers that need them (`choose`);
    then all these for `ψ` with its quantifiers covered (`cover`). Then the same for `ν`, `ψ` with its LETs in the normal
    form of `LetMore.lean` (`norm`), if that changes it; then for `ψ` and `ν` with plain arguments in their conditions
    (`flattens`); then all these for `φ` with firm constants in its LETs (`firm`); then `φ` and all these with `reads`. `T`: the types of the events and
    functions. -/
def candidatesOf (can : List (String × Bool × Bool)) (T : Types) (n : Nat) (φ : MFOTL) : List MFOTL :=
  let ψ := (prepare φ).getD φ
  let ν := if (fvL φ).isEmpty then norm (builtins ++ can.map (·.1)) ψ else ψ
  let ψs := if ν == ψ then [ψ] else [ψ, ν]
  ψs.flatMap (withCover can T n) ++ (ψs.flatMap (flattens can)).flatMap (withCover can T n)

/-- The policies made of `ν` with the terms in the uses of its LETs before them (`spread`). -/
def spreads (can : List (String × Bool × Bool)) (T : Types) (n : Nat) (φ : MFOTL) : List MFOTL :=
  if (fvL φ).isEmpty then ((spread (norm (builtins ++ can.map (·.1)) ((prepare φ).getD φ))).map (withCover can T n)).getD [] else []

/-- `candidatesOf` for `φ`, then for `φ` with `TRUE` and `FALSE` in its LETs firm (`firm`; on `φ` as given, since `prepare`
    removes the constants); then `φ` and each of these without the parts that name `tp` or `ts` and simplify away
    (`reads`); last `spreads`. -/
def candidates (can : List (String × Bool × Bool)) (T : Types) (n : Nat) (φ : MFOTL) : List MFOTL :=
  let φs := candidatesOf can T n φ ++ ((firm φ).map (candidatesOf can T n)).getD []
  ((φs ++ (φ :: φs).filterMap reads ++ spreads can T n φ).filter (· != φ)).eraseDups

/-- The first of the policies that compiles. The extraction is told the number of the attempt. -/
def tryAll {m : Type → Type} [Monad m] (extract : Nat → Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : PSig) : List MFOTL → m (Option (Fragment.Out × Core.Compiled))
  | [] => pure none
  | φ :: φs => do
    match ← compileOnceWith (extract 0) py fs sg φ with
    | .ok r => pure (some r)
    | .error _ => tryAll (fun k => extract (k + 1)) py fs sg φs

/-- The LETs that `plain` is under: name, new name, and which parameters their bodies have. -/
abbrev Seen := List (String × String × List Bool)

mutual
/-- `f` for the test `fits`: every LET with its own name (`"0 e"`, `"1 e"`, …), with `d` without the parameters that its body
    (after this change) does not have; a use with another number of arguments, and a body with other variables, become the event `""`, which no signature has. -/
def plain (d : Bool) (S : Seen) : Efc.Formula → Efc.Formula
  | .mk f i => .mk (plainForm d S f) i
def plainForm (d : Bool) (S : Seen) : Form String Unit → Form String Unit
  | .TT => .TT
  | .FF => .FF
  | .eqConst t d => .eqConst t d
  | .pred e ts => match S.find? (·.1 == e) with
    | some (_, r, ks) => .pred (if ts.length == ks.length then r else "") (((ts.zip ks).filter (·.2)).map (·.1))
    | none => .pred e ts
  | .pred' e ts g => .pred' e ts (plain d S g)
  | .flet r e xs g h =>
    let n := s!"{S.length} {r}"
    let g' := if (fv g).all (xs.map (·.1)).contains then plain d S g else mk (.pred "" [])
    let vs := if d then fv g' else xs.map (·.1)
    .flet n e (xs.filter (vs.contains ·.1)) g' (plain d ((r, n, xs.map (vs.contains ·.1)) :: S) h)
  | .flet' r e xs g h => .flet' r e xs (plain d S g) (plain d S h)
  | .agg s op x y g => .agg s op x y (plain d S g)
  | .top s op x y g => .top s op x y (plain d S g)
  | .neg g => .neg (plain d S g)
  | .and s fs => .and s (plains d S fs)
  | .or s fs => .or s (plains d S fs)
  | .imp s g h => .imp s (plain d S g) (plain d S h)
  | .exists x g => .exists x (plain d S g)
  | .forall x g => .forall x (plain d S g)
  | .prev i g => .prev i (plain d S g)
  | .next i g => .next i (plain d S g)
  | .once i g => .once i (plain d S g)
  | .eventually i g => .eventually i (plain d S g)
  | .historically i g => .historically i (plain d S g)
  | .always i g => .always i (plain d S g)
  | .since s i g h => .since s i (plain d S g) (plain d S h)
  | .until s i g h => .until s i (plain d S g) (plain d S h)
  | .type g t => .type (plain d S g) t
  | .label s g => .label s (plain d S g)
def plains (d : Bool) (S : Seen) : List Efc.Formula → List Efc.Formula
  | [] => []
  | f :: fs => plain d S f :: plains d S fs
end

/-- `φ` has declared names with the right numbers and types of arguments, and the variables in the body of a LET are its
    parameters (with `d` only: are parameters). A variable without a type is no mistake (`lenient`), nor are two LETs with one name. -/
def wellFormed (d : Bool) (s : Efc.Sig) (φ : MFOTL) : Bool :=
  match resugar φ with
  | .ok f => let g := plain d [] f
    [convertVars g, convertVarsOwn g].any fun r => (r >>= Typing.ofFormula (readable s) [] { lenient := true }).toBool
  | .error _ => true

/-- The policy as given fits the signature. If not, it is refused; a candidate could hide the mistake. A parameter that the body
    does not have is allowed only in a LET that nothing reads, or that goes with a constant (`prepare`). -/
def fits (sg : PSig) (φ : MFOTL) : Bool :=
  match parseSig sg.text with
  | .ok s => wellFormed true s φ && (wellFormed false s φ || ((prepare φ).map (wellFormed false s)).getD false)
  | .error _ => true

/-- **What the binary runs**: the policy as it is; if that is refused and `fits`, the first of `candidates` that is not. `extract` is told
    the number of the attempt. The binary calls this once; the theorem is about its program and tables (`compileToWith`). -/
def compileFullWith {m : Type → Type} [Monad m] (extract : Nat → Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : PSig) (φ : MFOTL) : m (Except String (Fragment.Out × Core.Compiled)) := do
  match ← compileOnceWith (extract 0) py fs sg φ with
  | .ok r => pure (.ok r)
  | .error e =>
    let can := sg.events.map fun d => (d.event, d.causable, d.suppressable)
    let φs := if fits sg φ then candidates can (types sg.text) (EF.startAt (sg.events.map (·.event) ++ names φ)) φ else []
    match ← tryAll (fun k => extract (k + 1)) py fs sg φs with
    | some r => pure (.ok r)
    | none => pure (.error ((if φs.isEmpty then e ++ whyNot can φ else e) ++ whyAll (builtins ++ can.map (·.1)) φ))

/-- **The program and the tables** that `compileFullWith` gives, in the order of the theorem's `Program`. -/
def compileToWith {m : Type → Type} [Monad m] (extract : Nat → Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : PSig) (φ : MFOTL) : m (Except String (List UInt8 × List UInt8)) := do
  match ← compileFullWith extract py fs sg φ with
  | .error e => pure (.error e)
  | .ok (_, c) => pure (.ok (c.program, c.tables))

/-- **The compiler can give `P` for the policy `φ`**: with some result `t k` of the
    extraction for each attempt `k`, which is not verified. -/
def CompilesTo (py : Option String) (fs : Bool) (sg : PSig) (φ : MFOTL) (P : List UInt8 × List UInt8) : Prop :=
  ∃ t : Nat → Except String Enf.TNFormula, compileToWith (m := Id) (fun k _ => t k) py fs sg φ = .ok P

end Efc.Pol
