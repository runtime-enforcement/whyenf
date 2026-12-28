import Proof.New.Example.Eq
import Proof.New.Example.Policy
/-! # What the `partial` functions of the compiler give in the example

The kernel knows nothing about a `partial` function, so what they give is an assumption here (`Computed`): one equation for
each call that the run of the compiler on `policy` makes, with the result written out. `../../../CheckExample.lean`
runs the real functions and compares them with all these equations. That is a test, not a proof. -/
namespace EnfflashVerified.New.Example
open Efc Efc.Enf
set_option linter.unusedVariables false

/-! ## The data -/

def tokens : Array SigParse.Tok := #[.STR "A", .LPA, .STR "x", .COL, .STR "int", .RPA, .STR "B", .LPA, .STR "x", .COL, .STR "int",
  .RPA, .ADD, .EOF]

/-- The signature: the built-ins, `A` and `B`. -/
def sg : Efc.Sig := Efc.Sig.initial ++
  [("A", .pred ⟨1, [("x", .const .int)], (.Obs, .NonCau), 0, .Trace⟩), ("B", .pred ⟨1, [("x", .const .int)], (.Obs, .Cau), 0, .Trace⟩)]

/-- What the compiler takes of it. -/
def rsg : Efc.Sig := Pol.readable sg

/-- `A(x)`, with the type of `x` -/
def fA : TF := F.mk (Form.pred "A" [Efc.Term.var ("x", Ty.int)]) ()
def fB : TF := F.mk (Form.pred "B" [Efc.Term.var ("x", Ty.int)]) ()
def fT : TF := F.mk Form.TT ()
/-- The let `Exists0` stands for `∃ x. A(x) ∧ ¬ B(x)`. -/
def fE : TF := F.mk (Form.pred "Exists0" []) ()
def fS : TF := F.mk (Form.pred "Sup_Exists0" []) ()
/-- The policy, with types. -/
def fAll : TF := F.mk (Form.always (Efc.Interval.U (Span.second 0)) (F.mk (Form.forall ("x", Ty.int) (F.mk (Form.imp
  Side.N fA fB) ())) ())) ()
/-- `∃ x. ¬ (A(x) → B(x))` -/
def fEx : TF := F.mk (Form.exists ("x", Ty.int) (F.mk (Form.neg (F.mk (Form.imp Side.N fA fB) ())) ())) ()
def replays : List NowReplay := [("Exists0", (Span.second 0, false, []), [], some [("x", Ty.int)], fEx)]
def cons : List Constr := [Constr.leq "B" (Sup.Obs, Cau.Cau), Constr.geq "B" (Sup.NonObs, Cau.Cau), Constr.geq "Exists0"
  (Sup.Sup, Cau.NonCau), Constr.leq "Exists0" (Sup.Sup, Cau.NonCau)]
def supRecipe : LetRecipe := LetRecipe.mk "Exists0" [] [LetPart.mk (Span.second 0) false [] [] (Sup.Sup, Cau.NonCau)
  fEx] none
def cauRecipe : LetRecipe := LetRecipe.mk "Exists0" [] [LetPart.mk (Span.second 0) false [] [] (Sup.Obs, Cau.Cau) fEx]
  none
def noCau : Err := Err.disj [Err.cast "A" (Sup.Obs, Cau.Cau) (Sup.Obs, Cau.NonCau), Err.cast "B" (Sup.Obs, Cau.Cau)
  (Sup.Sup, Cau.NonCau)]
/-- `Sup_Exists0() ∧ A(x)` causes `B(x)`. -/
def causeB : Enf.Clause := Clause.mk (Trigger.mk [[fS, fA]] fT) [Effect.cau "B" [Efc.Term.var ("x", Ty.int)]] []
/-- `Exists0()` causes `Sup_Exists0()`. -/
def supE : Enf.Clause := Clause.mk (Trigger.mk [] fE) [Effect.cau "Sup_Exists0" []] []
def deriv : Deriv := Deriv.one (Deriv.one (Deriv.pick 1 Deriv.leaf))
def sw : Switch := Switch.now (Trigger.mk [[fA]] (F.mk (Form.neg fB) ()))
def letD : LetD := LetD.mk "Exists0" none [] fEx fEx (Verdict.impossible noCau) (Verdict.possible [([causeB],
  Constr.conj cons, deriv)]) (some sw) none none
/-- The let of the extraction. -/
def letMap : AMap TLet := [("Exists0", TLet.mk "Exists0" (some (Sup.Sup, Cau.NonCau)) [] (F.mk (Form.exists ("x",
  Ty.int) (F.mk (Form.and Side.N [F.mk (Form.or Side.N [F.mk (Form.and Side.N [fA]) ()]) (), F.mk (Form.neg fB) ()])
  ())) ()) none (some sw) none [causeB] none false true false false [(supRecipe, deriv)])]
def tnf : TNFormula := TNFormula.mk ["Exists0"] letMap [supE, causeB] 1 (some ((Span.second 0, false, []),
  [("Exists0", letD)], F.mk (Form.neg fE) (), Deriv.one Deriv.leaf)) [(supRecipe, deriv)] replays [] []
/-- The events that `Exists0` stands for. -/
def smap : SMap := (({} : SMap).insert "Exists0" ["A", "B"]).insert "Exists0_pos" ["A", "B"]

/-- `A` and `B` as the compiler declares them, and the function that `EF.syntheticDecls` gives to `EF.scanSynth`. -/
def decls : List EF.EventDecl := [⟨"A", [.int]⟩, ⟨"B", [.int]⟩]
def register (seen : List (String × List Ty)) (name : String) (args : List TT) : List (String × List Ty) :=
  let s := EF.san name
  if !(decls.any (·.name == s)) && !seen.any (·.1 == s) then seen ++ [(s, args.map EF.termTy)] else seen
def seen : List (String × List Ty) := [("Sup_Exists0", [])]

def sX : Sexp := Sexp.list [Sexp.list [Sexp.atom "trm", Sexp.list [Sexp.atom "Var", Sexp.list [Sexp.atom "x",
  Sexp.atom "TInt"]]], Sexp.list [Sexp.atom "info", Sexp.list []]]
def sA : Sexp := Sexp.list [Sexp.list [Sexp.atom "form", Sexp.list [Sexp.atom "Predicate", Sexp.atom "A", Sexp.list
  [sX]]], Sexp.list [Sexp.atom "info", Sexp.list []]]
def sT : Sexp := Sexp.list [Sexp.list [Sexp.atom "form", Sexp.atom "TT"], Sexp.list [Sexp.atom "info", Sexp.list []]]
def sE : Sexp := Sexp.list [Sexp.list [Sexp.atom "form", Sexp.list [Sexp.atom "Predicate", Sexp.atom "Exists0",
  Sexp.list []]], Sexp.list [Sexp.atom "info", Sexp.list []]]

/-! ## The equations -/

/-- What the `partial` functions give, for the arguments of the run. -/
structure Computed : Prop where
  tokens_eq : SigParse.tokens sigText.toUTF8 0 #[] = .ok tokens
  predSigs_eq : SigParse.predSigs Efc.Sig.initial 0 (tokens, 0) = .ok (sg, tokens, 13)
  unwords1_eq : Pol.unwords.go "6:always1:U1:s1:0".toList [] = .ok ["always", "U", "s", "0"]
  unwords2_eq : Pol.unwords.go "3:all".toList [] = .ok ["all"]
  unwords3_eq : Pol.unwords.go "3:imp1:N".toList [] = .ok ["imp", "N"]
  unwords4_eq : Pol.unwords.go "4:pred".toList [] = .ok ["pred"]
  convertVars_eq : Convert.aux tree (Convert.St.mk ["x", "x", "x"] [] [] false) = Except.ok (tree, Convert.St.mk ["x", "x", "x"]
    [("x", 0)] [] false)
  ofFormula_eq : Typing.ofFormula rsg [] (Ctxt.mk [] default 0 0 false) tree = Except.ok (Ctxt.mk [("x", TTT.const Ty.int)]
    default 0 0 false, fAll)
  convertVars2_eq : Convert.aux fAll (Convert.St.mk ["x", "x", "x"] [] [] false) = Except.ok (fAll, Convert.St.mk ["x", "x", "x"]
    [(("x", Ty.int), 0)] [] false)
  convertLets_eq : convertLets [] fAll [] = (fAll, [])
  dropDead_eq : dropDeadRen [] fAll = fAll
  unrollLet_eq : unrollLet true [] fAll false = .ok fAll
  height_eq : height fAll = 4
  notMonitorable_eq : notMonitorable fAll = false
  /-- No way to cause `Exists0`. -/
  aux1_eq : aux ⟨rsg, Span.second 0, false, []⟩ [] (Sup.Obs, Cau.Cau) fEx (St.mk [] [] [] replays [] []) = Except.ok
    (Verdict.impossible noCau, St.mk [] [] [] replays [] [])
  /-- `Exists0` is suppressed by causing `B(x)`. -/
  aux2_eq : aux ⟨rsg, Span.second 0, false, []⟩ [] (Sup.Sup, Cau.NonCau) fEx (St.mk [] [] [] replays [] []) = Except.ok
    (Verdict.possible [([Clause.mk (Trigger.mk [[fA]] fT) [Effect.cau "B" [Efc.Term.var ("x", Ty.int)]] []], Constr.conj
    [Constr.leq "B" (Sup.Obs, Cau.Cau), Constr.geq "B" (Sup.NonObs, Cau.Cau)], deriv)], St.mk [] [] [] replays [] [])
  /-- The policy is `¬ Exists0()`: suppress it. -/
  aux3_eq : aux ⟨rsg, Span.second 0, false, []⟩ [("Exists0", letD)] (Sup.Obs, Cau.Cau) (F.mk (Form.neg fE) ()) (St.mk []
    [] [("Exists0#sup", supRecipe), ("Exists0#cau", cauRecipe)] replays [] []) = Except.ok (Verdict.possible [([supE],
    Constr.conj cons, Deriv.one Deriv.leaf)], St.mk [] [] [("Exists0#sup", supRecipe), ("Exists0#cau", cauRecipe)] replays
    [] [])
  acSimplify_eq : Constr.acSimplify (Constr.conj [Constr.conj [Constr.leq "B" (Sup.Obs, Cau.Cau), Constr.geq "B"
    (Sup.NonObs, Cau.Cau)], Constr.geq "Exists0" (Sup.Sup, Cau.NonCau), Constr.leq "Exists0" (Sup.Sup, Cau.NonCau)]) =
    Constr.conj cons
  toSexpX_eq : Efc.Term.toSexp (Efc.Term.var ("x", Ty.int)) = sX
  toSexpA_eq : F.toSexp fA = sA
  toSexpT_eq : F.toSexp fT = sT
  toSexpE_eq : F.toSexp fE = sE
  render1_eq : Sexp.render (Sexp.list [Sexp.list [Sexp.list [Sexp.list [Sexp.list [Sexp.list [Sexp.list [Sexp.atom
    "form", Sexp.list [Sexp.atom "Predicate", Sexp.atom "A", Sexp.list [sX]]], Sexp.list [Sexp.atom "info", Sexp.list
    []]]]], sT], Sexp.list [Sexp.list [Sexp.atom "Cau", Sexp.atom "B", Sexp.list [sX]]], Sexp.list []]]) =
    "(((((((form(Predicate A(((trm(Var(x TInt)))(info())))))(info()))))((form TT)(info())))((Cau B(((trm(Var(x TInt)))(info())))))()))"
  render2_eq : Sexp.render (Sexp.list [Sexp.list [Sexp.list [Sexp.list [], sE], Sexp.list [Sexp.list [Sexp.atom "Cau",
    Sexp.atom "Sup_Exists0", Sexp.list []]], Sexp.list []]]) =
    "(((()((form(Predicate Exists0()))(info())))((Cau Sup_Exists0()))()))"
  predMap_eq : predMap letMap = .ok smap
  predicatesE_eq : predicates smap fE = ["A", "B"]
  predicatesT_eq : predicates smap fT = []
  predicatesS_eq : predicates smap fS = ["Sup_Exists0"]
  predicatesA_eq : predicates smap fA = ["A"]
  scanE_eq : EF.scanSynth register seen fE = seen
  scanS_eq : EF.scanSynth register seen fS = seen
  scanA_eq : EF.scanSynth register seen fA = seen
  scanT_eq : EF.scanSynth register seen fT = seen

/-- The compiled policy: the program and its tables. -/
def program : List UInt8 × List UInt8 := ([0, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 2, 1, 12, 0, 0, 0, 0, 1, 1, 1, 1, 0,
  0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1,
  1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0,
  0, 1, 2, 1, 0, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 2, 1, 2, 0, 0, 0, 1, 2, 1, 3, 0, 0, 0, 1, 2, 1, 4, 0, 0, 0, 1, 2, 1,
  5, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0,
  0, 0, 0], [1, 1, 65, 0, 1, 1, 66, 0, 1, 1, 83, 1, 117, 1, 112, 1, 95, 1, 69, 1, 120, 1, 105, 1, 115, 1, 116, 1, 115,
  1, 48, 0, 1, 1, 116, 1, 112, 0, 1, 1, 116, 1, 115, 0, 1, 1, 95, 1, 116, 1, 112, 0, 1, 1, 61, 1, 61, 0, 1, 1, 33, 1,
  61, 0, 1, 1, 60, 0, 1, 1, 60, 1, 61, 0, 1, 1, 62, 0, 1, 1, 62, 1, 61, 0, 1, 1, 69, 1, 120, 1, 105, 1, 115, 1, 116, 1,
  115, 1, 48, 0, 0, 0, 1, 0, 1, 1, 1, 2, 1, 3, 1, 4, 1, 5, 0, 0, 0, 0, 0, 1, 1, 65, 0, 1, 1, 0, 0, 0, 1, 1, 66, 0, 1, 1,
  0, 0, 0, 0])

end EnfflashVerified.New.Example
