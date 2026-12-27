/-
  # The assumptions of `Enforces` and `KeepsRunning` can hold together, if the compiler computes what it does in a run

  The policy is `ALWAYS (∀ x. A(x) IMPLIES B(x))`, where the tool may cause `B`. In each entry of the log, `A(x)` occurs and
  `B(x)` does not (`log_uses`).

  **Proved** (`setting`): from the 33 equations of `Computed`, all assumptions of the theorems (`Setting`) hold for this
  policy, the program that the compiler writes for it, functions and log. The kernel evaluates the compiler for this.

  **Only run, not proved**: the equations. The compiler calls `partial` functions, about which Lean's kernel knows
  nothing. Each equation says what one of them gives for the arguments of this example (for `predMap`: what the small
  function around the `partial` one gives). `lean/check-example.sh` runs the real functions and fails if an equation is
  wrong. So this is not a proof that `Setting` holds.

  Files: `Policy` (the policy, the call of the compiler), `Eq` (equality of the compiler's data), `Copy` and `Ops` (the
  compiler with its `partial` functions as a parameter), `Tables` (tables for them, and versions of other functions that
  the kernel can evaluate, proved equal), `Computed` (the equations, the program), `Facts` (what follows from them).
  `../ExampleGen/make.sh` makes the equations again when the compiler has changed.
-/
import Proof.New.Example.Facts
import Proof.New.Bridge.Example
namespace EnfflashVerified.New.Example
open Efc Efc.Enf

/-- `real`, with the results of `Computed` in tables. -/
noncomputable def tables : Ops where
  tokens := tab3 sigText.toUTF8 0 #[] (.ok tokens) real.tokens
  predSigs := tab3 Efc.Sig.initial 0 (tokens, 0) (.ok (sg, tokens, 13)) real.predSigs
  unwords := tab2 "6:always1:U1:s1:0".toList [] (.ok ["always", "U", "s", "0"]) <|
    tab2 "3:all".toList [] (.ok ["all"]) <| tab2 "3:imp1:N".toList [] (.ok ["imp", "N"]) <|
    tab2 "4:pred".toList [] (.ok ["pred"]) real.unwords
  convS := tab2 tree ⟨[], []⟩ (.ok (tree, ⟨[("x", 0)], [("x", .var "x")]⟩)) real.convS
  ofFormula := tab4 sg tree [] ⟨[], [], 0, 0⟩ (.ok (⟨[("x", .const .int)], [], 0, 0⟩, fAll)) real.ofFormula
  conv := tab2 fAll ⟨[], []⟩ (.ok (fAll, ⟨[(("x", .int), 0)], [(("x", .int), .var ("x", .int))]⟩)) real.conv
  convertLets := tab3 [] fAll [] (fAll, []) real.convertLets
  dropParams := real.dropParams
  dropRen := tab2 [] fAll fAll real.dropRen
  unrollLet := tab4 (δ := Bool) true [] fAll false (.ok fAll) (@real.unrollLet)
  simplify := real.simplify
  height := tab1 fAll 4 real.height
  aux := tab5 ⟨sg, Span.second 0, false, []⟩ [] (Sup.Obs, Cau.Cau) fEx (St.mk [] [] [] replays [] []) (Except.ok
    (Verdict.impossible noCau, St.mk [] [] [] replays [] [])) <| tab5 ⟨sg, Span.second 0, false, []⟩ [] (Sup.Sup,
    Cau.NonCau) fEx (St.mk [] [] [] replays [] []) (Except.ok (Verdict.possible [([Clause.mk (Trigger.mk [[fA]] fT)
    [Effect.cau "B" [Efc.Term.var ("x", Ty.int)]] []], Constr.conj [Constr.leq "B" (Sup.Obs, Cau.Cau), Constr.geq "B"
    (Sup.Obs, Cau.Cau)], deriv)], St.mk [] [] [] replays [] [])) <| tab5 ⟨sg, Span.second 0, false, []⟩ [("Exists0",
    letD)] (Sup.Obs, Cau.Cau) (F.mk (Form.neg fE) ()) (St.mk [] [] [("Exists0#sup", supRecipe), ("Exists0#cau",
    cauRecipe)] replays [] []) (Except.ok (Verdict.possible [([supE], Constr.conj cons, Deriv.one Deriv.leaf)], St.mk []
    [] [("Exists0#sup", supRecipe), ("Exists0#cau", cauRecipe)] replays [] [])) real.aux
  render := tab1 (Sexp.list [Sexp.list [Sexp.list [Sexp.list [Sexp.list [Sexp.list [Sexp.list [Sexp.atom "form", Sexp.list
    [Sexp.atom "Predicate", Sexp.atom "A", Sexp.list [sX]]], Sexp.list [Sexp.atom "info", Sexp.list []]]]], sT], Sexp.list
    [Sexp.list [Sexp.atom "Cau", Sexp.atom "B", Sexp.list [sX]]], Sexp.list []]])
    "(((((((form(Predicate A(((trm(Var(x TInt)))(info())))))(info()))))((form TT)(info())))((Cau B(((trm(Var(x TInt)))(info())))))()))"
    <| tab1 (Sexp.list [Sexp.list [Sexp.list [Sexp.list [], sE], Sexp.list [Sexp.list [Sexp.atom "Cau", Sexp.atom
    "Sup_Exists0", Sexp.list []]], Sexp.list []]]) "(((()((form(Predicate Exists0()))(info())))((Cau Sup_Exists0()))()))"
    real.render
  fSexp := tab1 fA sA <| tab1 fT sT <| tab1 fE sE real.fSexp
  tSexp := tab1 (.var ("x", .int)) sX real.tSexp
  acConstr := tab1 (Constr.conj [Constr.conj [Constr.leq "B" (Sup.Obs, Cau.Cau), Constr.geq "B" (Sup.Obs, Cau.Cau)], Constr.geq
    "Exists0" (Sup.Sup, Cau.NonCau), Constr.leq "Exists0" (Sup.Sup, Cau.NonCau)]) (Constr.conj cons) real.acConstr
  acErr := real.acErr
  notMon := tab1 fAll false real.notMon
  synthetic := tab2 decls [supE, causeB] [⟨"Sup_Exists0", []⟩] real.synthetic
  toInt := tab1 "0" (some 0) real.toInt
  loop := loopS
  fix := @fixS
  nodup := fun l => decide l.Nodup
  compress := compressL
  cdgEdges := tab2 false tnf [(0, 1), (1, 0)] real.cdgEdges

theorem tables_eq (h : Computed) : tables = real := by
  unfold tables
  rw [tab3_eq (f := real.tokens) h.tokens_eq, tab3_eq (f := real.predSigs) h.predSigs_eq,
    tab2_eq (f := real.unwords) h.unwords4_eq, tab2_eq (f := real.unwords) h.unwords3_eq,
    tab2_eq (f := real.unwords) h.unwords2_eq, tab2_eq (f := real.unwords) h.unwords1_eq,
    tab2_eq (f := real.convS) h.convertVars_eq, tab4_eq (f := real.ofFormula) h.ofFormula_eq,
    tab2_eq (f := real.conv) h.convertVars2_eq, tab3_eq (f := real.convertLets) h.convertLets_eq,
    tab2_eq (f := real.dropRen) h.dropDead_eq, tab4_eq (δ := Bool) (f := @real.unrollLet) h.unrollLet_eq,
    tab1_eq (f := real.height) h.height_eq,
    tab5_eq (f := real.aux) h.aux3_eq, tab5_eq (f := real.aux) h.aux2_eq, tab5_eq (f := real.aux) h.aux1_eq,
    tab1_eq (f := real.render) h.render2_eq, tab1_eq (f := real.render) h.render1_eq,
    tab1_eq (f := real.fSexp) h.toSexpE_eq, tab1_eq (f := real.fSexp) h.toSexpT_eq, tab1_eq (f := real.fSexp) h.toSexpA_eq,
    tab1_eq (f := real.tSexp) h.toSexpX_eq, tab1_eq (f := real.acConstr) h.acSimplify_eq,
    tab1_eq (f := real.notMon) h.notMonitorable_eq, tab2_eq (show real.synthetic decls [supE, causeB] = _ from synthetic_eq h),
    tab1_eq (show real.toInt "0" = some 0 from toInt_zero), tab2_eq (show real.cdgEdges false tnf = _ from cdg_eq h), ← loopS_eq,
    show @fixS = @Ops.fix real from fixS_eq.symm, show (fun l => decide l.Nodup) = real.nodup from funext fun l => (nodupStr_eq l).symm,
    show compressL = real.compress from funext fun k => funext fun p => (compressL_eq k p).symm]
  by_eval

theorem run_real : run = C.EnfflashVerified.New.Example.run_0 real := by by_eval
theorem run_tables : C.EnfflashVerified.New.Example.run_0 tables = .ok program := by by_eval

/-- For one policy, an extraction is one result. -/
theorem const_extract (ex : NFormula → Except String TNFormula) (py : Option String) (fs : Bool) (sg : EnfflashVerified.Sig)
    (φ : MFOTL) : ∃ t, Efc.Pol.compileToWith (m := Id) ex py fs sg φ = Efc.Pol.compileToWith (m := Id) (fun _ => t) py fs sg φ := by
  suffices h : ∃ t, Efc.Pol.compileFullWith (m := Id) ex py fs sg φ = Efc.Pol.compileFullWith (m := Id) (fun _ => t) py fs sg φ by
    obtain ⟨t, h⟩ := h
    exact ⟨t, by unfold Efc.Pol.compileToWith; rw [h]⟩
  unfold Efc.Pol.compileFullWith
  split
  · exact ⟨.error "", rfl⟩
  · next s f _ =>
    unfold compileWith
    cases verifiedFront fs s f with
    | error e => exact ⟨.error "", rfl⟩
    | ok p => exact ⟨ex p.2, rfl⟩

/-- **The compiler gives `program` for the policy.** -/
theorem compiles (h : Computed) : Efc.Pol.CompilesTo none false sig policy program := by
  have e : run = .ok program := by rw [run_real, ← tables_eq h, run_tables]
  obtain ⟨t, ht⟩ := const_extract pick none false sig policy
  exact ⟨t, ht.symm.trans e⟩

open Aeneas.Std in
/-- The program and its tables, for the tool. -/
def compiled : Program :=
  (alloc.vec.Vec.from (Named.bytes program.1) (Bridge.small (by decide +kernel)),
    alloc.vec.Vec.from (Named.bytes program.2) (Bridge.small (by decide +kernel)))

/-! ## The log -/

/-- `n mod 2`, as a value. -/
def bit (n : ℕ) : Aeneas.Std.I64 := if n % 2 = 0 then 0#i64 else 1#i64

/-- The event `A(n mod 2)` at each time `n`. -/
def log (n : ℕ) : Entry :=
  ⟨n, .from [(str "A", .from [.Int (bit n)] (Bridge.small (by simp)))] (Bridge.small (by simp))⟩

theorem ne_name {s s' : String} (h : (Named.utf8 s).length ≤ 4294967295 := by decide +kernel)
    (h' : (Named.utf8 s').length ≤ 4294967295 := by decide +kernel) (hn : s ≠ s' := by decide) : str s ≠ str s' :=
  Bridge.str_ne h h' hn

/-- In each entry `A(x)` occurs, as the signature declares it, and `B` does not occur. -/
theorem log_uses (n : ℕ) : (∃ e ∈ (log n).events.val, e.1 = str "A" ∧ e.2.val = [.Int (bit n)] ∧
    ∃ d ∈ sig.events, str d.event = e.1 ∧ d.arity = e.2.val.length) ∧ ∀ e ∈ (log n).events.val, e.1 ≠ str "B" := by
  simp [log, sig, ne_name (s := "A") (s' := "B")]

/-- Time passes every bound. -/
theorem progress (t : ℕ) : ∃ n, ¬ (log n).isTick ∧ t < timeAt log n := by
  have hn : str "A" ≠ str "tick" := ne_name
  refine ⟨t + 1, fun h => hn ?_, (Nat.lt_succ_self t).trans_le (ts_le_timeAt log (t + 1))⟩
  simp only [Entry.isTick, log, Aeneas.Std.alloc.vec.Vec.from_val, List.cons.injEq, Prod.mk.injEq] at h
  exact h.1.1

/-- **All assumptions of the theorems hold together for `ALWAYS (∀ x. A(x) IMPLIES B(x))`, if the compiler computes what
`Computed` says.** -/
theorem setting (h : Computed) :
    Setting none false sig policy compiled Bridge.exM Bridge.exI () log where
  compiles := ⟨program, compiles h, Aeneas.Std.alloc.vec.Vec.from_val .., Aeneas.Std.alloc.vec.Vec.from_val ..⟩
  meaning := Bridge.example_ok.1
  functions := Bridge.example_ok.2.1
  progress := progress
end EnfflashVerified.New.Example
