import Efc.Export
import trusted.Spec.Policy

/-!
  **The way from the compiler's formulas to the theorem's (`MFOTL`), and back.**

  - `MFOTL` is in `../trusted/Spec/Policy.lean` (the text to read), which imports nothing.
  - `desugar` makes a `MFOTL` from a formula of the parser: each operator is written with the definitions of the
    theorem (`or`, `once`, …), and a `note` tells how it was written. With today's parser, it is the parser of policies.
  - `resugar` reads the notes back: the formula that `desugar` was given. It refuses a part without its note, or not
    written as its note says, so that the formula it gives means what the `MFOTL` means.
  - `ok`: the facts of a policy that the proof needs and the compiler does not check before (functions with their
    numbers of arguments, aggregations over free variables, fewer than 2³² parameters of a `LET`).
-/

namespace Efc.Pol
open EnfflashVerified (MFOTL EventDecl)

/-- The theorem's terms, intervals and signatures (`Efc` has its own of these names). -/
abbrev PConst := EnfflashVerified.Const
abbrev PTerm := EnfflashVerified.Term
abbrev PInterval := EnfflashVerified.Interval
abbrev PSig := EnfflashVerified.Sig

deriving instance BEq for EnfflashVerified.Const
deriving instance BEq for EnfflashVerified.Term
deriving instance BEq for EnfflashVerified.Interval
deriving instance BEq for MFOTL
deriving instance BEq for EventDecl

/-! ## Names and values -/

def i64Min : Int := -9223372036854775808
def i64Max : Int := 9223372036854775807

/-- A constant of a policy as a value of the tool: the compiler refuses integers beyond 64 bits. -/
def val : Dom → Except String PConst
  | .int i => if i64Min ≤ i ∧ i ≤ i64Max then .ok (.Int (Int64.ofInt i)) else
      .error s!"the integer {i} is beyond 64 bits"
  | .str s => .ok (.Str s)
  | .float f => .ok (.Float f.toBits)

/-- The constant of the compiler for a value: there is none for truth values; a float must come back to its bits. -/
def dom : PConst → Except String Dom
  | .Int i => .ok (.int i.toInt)
  | .Str s => .ok (.str s)
  | .Float b => if (Float.ofBits b).toBits == b then .ok (.float (Float.ofBits b)) else
      .error s!"the float with the bits {b} does not keep them in Lean"
  | .Bool _ => .error "a truth value is no constant of a policy"

mutual
def term : Efc.Term String → Except String PTerm
  | .var x => .ok (.var x)
  | .const d => do .ok (.const (← val d))
  | .app f ts => do .ok (.app f (← terms ts))
def terms : List (Efc.Term String) → Except String (List PTerm)
  | [] => .ok []
  | t :: ts => do .ok ((← term t) :: (← terms ts))
end

mutual
def unterm : PTerm → Except String (Efc.Term String)
  | .var x => .ok (.var x)
  | .const c => do .ok (.const (← dom c))
  | .app f ts => do .ok (.app f (← unterms ts))
def unterms : List PTerm → Except String (List (Efc.Term String))
  | [] => .ok []
  | t :: ts => do .ok ((← unterm t) :: (← unterms ts))
end

/-! ## Intervals: in seconds, as `../trusted/Spec/Policy.lean` counts them (`days`, `months`, …) -/

def seconds : Efc.Span → Option Nat
  | .second u => if 0 ≤ u then some u.toNat else none
  | .minute u o => if 0 ≤ u * 60 + o then some (u * 60 + o).toNat else none
  | .hour u o => if 0 ≤ u * 3600 + o then some (u * 3600 + o).toNat else none
  | .day u o => if 0 < u * 86400 - 3600 + o then some (u * 86400 - 3600 + o).toNat else none
  | .month u o => if 0 < u * 86400 * 28 - 3600 + o then some (u * 86400 * 28 - 3600 + o).toNat else none
  | .year u o => if 0 < u * 86400 * 365 - 3600 + o then some (u * 86400 * 365 - 3600 + o).toNat else none

def ival : Efc.Interval → Except String PInterval
  | .B a b => match seconds a, seconds b with
    | some a, some b => if a ≤ b then .ok ⟨a, some b⟩ else .error "an empty interval"
    | _, _ => .error "a bound of an interval has no length in seconds"
  | .U a => match seconds a with
    | some a => .ok ⟨a, none⟩
    | none => .error "a bound of an interval has no length in seconds"

/-! ## Notes: a list of words, each after its length -/

def words (ws : List String) : String := String.join (ws.map fun w => toString w.length ++ ":" ++ w)

/-- The words of `s`, if it is written as `words` writes them. -/
partial def unwords (s : String) : Except String (List String) :=
  go s.toList []
where
  go : List Char → List String → Except String (List String)
  | [], acc => .ok acc.reverse
  | cs, acc =>
    let ds := cs.takeWhile Char.isDigit
    match (String.ofList ds).toNat?, cs.drop ds.length with
    | some n, ':' :: rest => if rest.length < n then .error "a note is cut short" else
        go (rest.drop n) (String.ofList (rest.take n) :: acc)
    | _, _ => .error "a note is not one of the compiler's"

def spanWords : Efc.Span → List String
  | .second u => ["s", toString u]
  | .minute u o => ["m", toString u, toString o]
  | .hour u o => ["h", toString u, toString o]
  | .day u o => ["d", toString u, toString o]
  | .month u o => ["M", toString u, toString o]
  | .year u o => ["y", toString u, toString o]

def intervalWords : Efc.Interval → List String
  | .B a b => "B" :: spanWords a ++ spanWords b
  | .U a => "U" :: spanWords a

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

def sideWord : Efc.Side → String | .N => "N" | .L => "L" | .R => "R" | .LR => "LR"
def unside : String → Except String Efc.Side
  | "N" => .ok .N | "L" => .ok .L | "R" => .ok .R | "LR" => .ok .LR
  | _ => .error "a note is not one of the compiler's"

def supWord : Efc.Sup → String
  | .Abs => "Abs" | .Itl => "Itl" | .TSup => "TSup" | .Sup => "Sup" | .Obs => "Obs" | .NonObs => "NonObs"
def unsup : String → Except String Efc.Sup
  | "Abs" => .ok .Abs | "Itl" => .ok .Itl | "TSup" => .ok .TSup | "Sup" => .ok .Sup | "Obs" => .ok .Obs
  | "NonObs" => .ok .NonObs | _ => .error "a note is not one of the compiler's"
def cauWord : Efc.Cau → String | .Itl => "Itl" | .TCau => "TCau" | .Cau => "Cau" | .NonCau => "NonCau"
def uncau : String → Except String Efc.Cau
  | "Itl" => .ok .Itl | "TCau" => .ok .TCau | "Cau" => .ok .Cau | "NonCau" => .ok .NonCau
  | _ => .error "a note is not one of the compiler's"

def tyWord : Option Efc.Ty → String
  | none => "-" | some .int => "int" | some .str => "string" | some .float => "float"
def unty : String → Except String (Option Efc.Ty)
  | "-" => .ok none | "int" => .ok (some .int) | "string" => .ok (some .str) | "float" => .ok (some .float)
  | _ => .error "a note is not one of the compiler's"

def aggWord : Efc.AggOp → String
  | .sum => "sum" | .avg => "avg" | .med => "med" | .cnt => "cnt" | .min => "min" | .max => "max" | .std => "std"
  | .assign => "assign"
def unagg : String → Except String Efc.AggOp
  | "sum" => .ok .sum | "avg" => .ok .avg | "med" => .ok .med | "cnt" => .ok .cnt | "min" => .ok .min
  | "max" => .ok .max | "std" => .ok .std | "assign" => .ok .assign
  | _ => .error "a note is not one of the compiler's"

/-- The name of a built-in aggregation for the functions of the tool (`assign` is the minimum of one value). -/
def aggName : Efc.AggOp → String
  | .sum => "SUM" | .avg => "AVG" | .med => "MED" | .cnt => "CNT" | .min => "MIN"
  | .max => "MAX" | .std => "STD" | .assign => "MIN"

/-! ## From the parser's formulas -/

/-- `φ₁ ∧ … ∧ φₙ` and `φ₁ ∨ … ∨ φₙ` as the theorem's `formula` reads them: `⊤` and `⊥` for none, `φ₁` for one. -/
def conj : List MFOTL → MFOTL
  | [] => .top
  | [φ] => φ
  | φ :: φs => .and φ (conj φs)

def disj : List MFOTL → MFOTL
  | [] => MFOTL.bot
  | [φ] => φ
  | φ :: φs => MFOTL.or φ (disj φs)

mutual
/-- **The formula `f` in the words of the theorem**, each part with a note of how it was written. -/
def desugar : Efc.F String Unit → Except String MFOTL
  | .mk f _ => form f

def form : Efc.Form String Unit → Except String MFOTL
  | .TT => .ok (.note (words ["TT"]) .top)
  | .FF => .ok (.note (words ["FF"]) MFOTL.bot)
  | .eqConst t d => do .ok (.note (words ["eq"]) (.eq (← term t) (← val d)))
  | .pred e ts => do .ok (.note (words ["pred"]) (.pred e (← terms ts)))
  | .flet e (s, c) ps φ ψ => do
    .ok (.note (words (["let", supWord s, cauWord c] ++ ps.map (tyWord ·.2)))
      (.letin e (ps.map (·.1)) (← desugar φ) (← desugar ψ)))
  | .agg y op t gs φ => do
    .ok (.note (words ["agg", aggWord op]) (.agg [y] (aggName op) [← term t] gs (← desugar φ)))
  | .top ys op ts gs φ => do .ok (.note (words ["table"]) (.agg ys op (← terms ts) gs (← desugar φ)))
  | .neg φ => do .ok (.note (words ["neg"]) (.neg (← desugar φ)))
  | .and s φs => do .ok (.note (words ["and", sideWord s, toString φs.length]) (conj (← desugars φs)))
  | .or s φs => do .ok (.note (words ["or", sideWord s, toString φs.length]) (disj (← desugars φs)))
  | .imp s φ ψ => do .ok (.note (words ["imp", sideWord s]) (MFOTL.imp (← desugar φ) (← desugar ψ)))
  | .exists x φ => do .ok (.note (words ["ex"]) (.ex x (← desugar φ)))
  | .forall x φ => do .ok (.note (words ["all"]) (MFOTL.all x (← desugar φ)))
  | .prev i φ => do .ok (.note (words ("prev" :: intervalWords i)) (.prev (← ival i) (← desugar φ)))
  | .next i φ => do .ok (.note (words ("next" :: intervalWords i)) (.next (← ival i) (← desugar φ)))
  | .once i φ => do .ok (.note (words ("once" :: intervalWords i)) (MFOTL.once (← ival i) (← desugar φ)))
  | .eventually i φ => do .ok (.note (words ("eventually" :: intervalWords i)) (MFOTL.eventually (← ival i) (← desugar φ)))
  | .historically i φ => do
    .ok (.note (words ("historically" :: intervalWords i)) (MFOTL.historically (← ival i) (← desugar φ)))
  | .always i φ => do .ok (.note (words ("always" :: intervalWords i)) (MFOTL.always (← ival i) (← desugar φ)))
  | .since s i φ ψ => do
    .ok (.note (words (["since", sideWord s] ++ intervalWords i)) (.since (← ival i) (← desugar φ) (← desugar ψ)))
  | .until s i φ ψ => do
    .ok (.note (words (["until", sideWord s] ++ intervalWords i)) (.«until» (← ival i) (← desugar φ) (← desugar ψ)))
  | .type φ (s, c) => do .ok (.note (words ["type", supWord s, cauWord c]) (← desugar φ))
  | .label l φ => do .ok (.note (words ["label", l]) (← desugar φ))
  | .pred' .. | .flet' .. => .error "a formula of the compiler, not of the parser"

def desugars : List (Efc.F String Unit) → Except String (List MFOTL)
  | [] => .ok []
  | φ :: φs => do .ok ((← desugar φ) :: (← desugars φs))
end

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
def Term.varsL : PTerm → List String
  | .var x => [x]
  | .const _ => []
  | .app _ ts => Term.varsLs ts
def Term.varsLs : List PTerm → List String
  | [] => []
  | t :: ts => Term.varsL t ++ Term.varsLs ts
end

mutual
def Term.arOk (ar : String → Option Nat) : PTerm → Bool
  | .var _ | .const _ => true
  | .app f ts => ar f == some ts.length && Term.arOks ar ts
def Term.arOks (ar : String → Option Nat) : List PTerm → Bool
  | [] => true
  | t :: ts => Term.arOk ar t && Term.arOks ar ts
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

/-- The events that the signature declares, as the theorem has them, in the order of `EF.eventDecls`. -/
def sigEvents (sg : Efc.Sig) : List EventDecl :=
  let es := (EF.sigEntries sg).filterMap fun (k, e) => match e with
    | .pred p => if p.kind == .Trace && k != "~tp" && k != "tick" then
        some ({ event := k, arity := p.arity, causable := p.enftype.isCausable,
                suppressable := p.enftype.isSuppressable } : EventDecl) else none
    | _ => none
  es.mergeSort fun a b => decide (a.event ≤ b.event)

/-- The number of arguments of each function of the signature, built-in ones included. -/
def arities (sg : Efc.Sig) (f : String) : Option Nat :=
  match sg.find? f with
  | some (.func fn) => some fn.arity
  | _ => none


/-- What `parseSig` gives (its functions are `partial`, so it is checked). -/
def sigOk (sg : Efc.Sig) : Bool := sg.all fun (k, e) => match e with
  | .pred p => p.arity == p.argTtts.length &&
      (!(p.enftype.isCausable || p.enftype.isSuppressable) || (p.kind == .Trace && k != "tick"))
  | _ => true

/-! ## The compiler, on the theorem's policies -/

/-- **What the binary runs** (`compileWith`, on `MFOTL`), with `extract` for the extraction (which is in `IO`): the
    signature's text must declare the events of `sg`; names and strings must be `small`; `φ` must pass `ok`, and be one that the parser writes (`resugar`).
    The result is all of `compileWith`'s: what the program needs besides (`Fragment.Out`: declarations, labels, Python) and
    the compiled program. The binary calls this once; the theorem is about its program and tables (`compileToWith`). -/
def compileFullWith {m : Type → Type} [Monad m] (extract : Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : PSig) (φ : MFOTL) : m (Except String (Fragment.Out × Core.Compiled)) :=
  match (do
      let s ← parseSig sg.text
      if !sigOk s then
        throw "the signature is not as its parser should make it"
      if sigEvents s != sg.events then
        throw "the signature's text does not declare the events of the signature"
      if !(sg.events.all (small ·.event) && sized φ) then
        throw "a name or a string of 2³² bytes or more"
      if !ok (arities s) φ then
        throw "a function without its number of arguments, an aggregation over a variable that is not free, \
          or a LET with 2³² parameters or more"
      pure (s, ← resugar φ) : Except String (Efc.Sig × Efc.Formula)) with
  | .error e => pure (.error e)
  | .ok (s, f) => do
    match ← compileWith extract py fs s f with
    | .error e => pure (.error e)
    | .ok (o, c) =>
      if c.names.contains "~tp" then pure (.error "the program has a relation named ~tp")
      else pure (.ok (o, c))

/-- **The program and the tables** that `compileFullWith` gives, in the order of the theorem's `Program`. -/
def compileToWith {m : Type → Type} [Monad m] (extract : Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : PSig) (φ : MFOTL) : m (Except String (List UInt8 × List UInt8)) := do
  match ← compileFullWith extract py fs sg φ with
  | .error e => pure (.error e)
  | .ok (_, c) => pure (.ok (c.program, c.tables))

/-- **The compiler can give `P` for the policy `φ`**: with some result `t` of the extraction, which is not verified. -/
def CompilesTo (py : Option String) (fs : Bool) (sg : PSig) (φ : MFOTL) (P : List UInt8 × List UInt8) : Prop :=
  ∃ t : Except String Enf.TNFormula, compileToWith (m := Id) (fun _ => t) py fs sg φ = .ok P

end Efc.Pol
