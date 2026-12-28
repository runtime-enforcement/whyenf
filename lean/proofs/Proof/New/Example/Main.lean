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

/-- `real`, with the results of `Computed` in tables, and `e` for the filtered dependencies (`cdg_true`). -/
noncomputable def tables (e : List (Nat × Nat)) : Ops where
  tokens := tab3 sigText.toUTF8 0 #[] (.ok tokens) real.tokens
  predSigs := tab3 Efc.Sig.initial 0 (tokens, 0) (.ok (sg, tokens, 13)) real.predSigs
  unwords := tab2 "6:always1:U1:s1:0".toList [] (.ok ["always", "U", "s", "0"]) <|
    tab2 "3:all".toList [] (.ok ["all"]) <| tab2 "3:imp1:N".toList [] (.ok ["imp", "N"]) <|
    tab2 "4:pred".toList [] (.ok ["pred"]) real.unwords
  convS := tab2 tree ⟨["x", "x", "x"], [], [], false⟩ (.ok (tree, ⟨["x", "x", "x"], [("x", 0)], [], false⟩)) real.convS
  ofFormula := tab4 rsg [] ⟨[], default, 0, 0, false⟩ tree (.ok (⟨[("x", .const .int)], default, 0, 0, false⟩, fAll)) real.ofFormula
  conv := tab2 fAll ⟨["x", "x", "x"], [], [], false⟩ (.ok (fAll, ⟨["x", "x", "x"], [(("x", .int), 0)], [], false⟩)) real.conv
  convertLets := tab3 [] fAll [] (fAll, []) real.convertLets
  dropParams := real.dropParams
  dropRen := tab2 [] fAll fAll real.dropRen
  unrollLet := tab4 (δ := Bool) true [] fAll false (.ok fAll) (@real.unrollLet)
  simplify := real.simplify
  height := tab1 fAll 4 real.height
  aux := tab5 ⟨rsg, Span.second 0, false, []⟩ [] (Sup.Obs, Cau.Cau) fEx (St.mk [] [] [] replays [] []) (Except.ok
    (Verdict.impossible noCau, St.mk [] [] [] replays [] [])) <| tab5 ⟨rsg, Span.second 0, false, []⟩ [] (Sup.Sup,
    Cau.NonCau) fEx (St.mk [] [] [] replays [] []) (Except.ok (Verdict.possible [([Clause.mk (Trigger.mk [[fA]] fT)
    [Effect.cau "B" [Efc.Term.var ("x", Ty.int)]] []], Constr.conj [Constr.leq "B" (Sup.Obs, Cau.Cau), Constr.geq "B"
    (Sup.NonObs, Cau.Cau)], deriv)], St.mk [] [] [] replays [] [])) <| tab5 ⟨rsg, Span.second 0, false, []⟩ [("Exists0",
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
  acConstr := tab1 (Constr.conj [Constr.conj [Constr.leq "B" (Sup.Obs, Cau.Cau), Constr.geq "B" (Sup.NonObs, Cau.Cau)], Constr.geq
    "Exists0" (Sup.Sup, Cau.NonCau), Constr.leq "Exists0" (Sup.Sup, Cau.NonCau)]) (Constr.conj cons) real.acConstr
  acErr := real.acErr
  notMon := tab1 fAll false real.notMon
  synthetic := tab2 decls [supE, causeB] [⟨"Sup_Exists0", []⟩] real.synthetic
  toInt := tab1 "0" (some 0) real.toInt
  loop := loopS
  fix := @fixS
  nodup := fun l => decide l.Nodup
  compress := compressL
  cdgEdges := tab2 false tnf (.ok [(0, 1), (1, 0)]) <| tab2 true tnf (.ok e) real.cdgEdges

/-- `tab1_eq` for `f` under another name. -/
theorem tab1_eq' {α β : Type} [DecidableEq α] {x : α} {y : β} {f g : α → β} (e : g = f) (h : g x = y) : tab1 x y f = f :=
  tab1_eq (e ▸ h)

theorem tables_eq (h : Computed) {e : List (Nat × Nat)} (he : EF.cdgEdges true tnf = .ok e) : tables e = real := by
  unfold tables
  rw [tab3_eq (f := real.tokens) h.tokens_eq, tab3_eq (f := real.predSigs) h.predSigs_eq,
    tab2_eq (f := real.unwords) h.unwords4_eq, tab2_eq (f := real.unwords) h.unwords3_eq,
    tab2_eq (f := real.unwords) h.unwords2_eq, tab2_eq (f := real.unwords) h.unwords1_eq,
    tab2_eq (show real.convS tree ⟨["x", "x", "x"], [], [], false⟩ = _ from h.convertVars_eq), tab4_eq (show real.ofFormula rsg [] ⟨[], default, 0, 0, false⟩ tree = _ from h.ofFormula_eq),
    tab2_eq (show real.conv fAll ⟨["x", "x", "x"], [], [], false⟩ = _ from h.convertVars2_eq), tab3_eq (show real.convertLets [] fAll [] = _ from h.convertLets_eq),
    tab2_eq (show real.dropRen [] fAll = _ from h.dropDead_eq), tab4_eq (δ := Bool) (show real.unrollLet true [] fAll false = _ from h.unrollLet_eq),
    tab1_eq (show real.height fAll = _ from h.height_eq),
    tab5_eq (f := real.aux) h.aux3_eq, tab5_eq (f := real.aux) h.aux2_eq, tab5_eq (f := real.aux) h.aux1_eq,
    tab1_eq' (f := real.render) (g := Sexp.render) rfl h.render2_eq, tab1_eq' (f := real.render) (g := Sexp.render) rfl h.render1_eq,
    tab1_eq (show real.fSexp fE = _ from h.toSexpE_eq), tab1_eq (show real.fSexp fT = _ from h.toSexpT_eq), tab1_eq (show real.fSexp fA = _ from h.toSexpA_eq),
    tab1_eq (show real.tSexp (.var ("x", .int)) = _ from h.toSexpX_eq), tab1_eq' (f := real.acConstr) (g := Constr.acSimplify) rfl h.acSimplify_eq,
    tab1_eq (show real.notMon fAll = _ from h.notMonitorable_eq), tab2_eq (show real.synthetic decls [supE, causeB] = _ from synthetic_eq h),
    tab1_eq (show real.toInt "0" = some 0 from toInt_zero), tab2_eq (show real.cdgEdges true tnf = _ from he),
    tab2_eq (show real.cdgEdges false tnf = _ from cdg_eq h), ← loopS_eq,
    show @fixS = @Ops.fix real from fixS_eq.symm, show (fun l => decide l.Nodup) = real.nodup from funext fun l => (nodupStr_eq l).symm,
    show compressL = real.compress from funext fun k => funext fun p => (compressL_eq k p).symm]
  by_eval

theorem run_real : run = C.EnfflashVerified.New.Example.run_0 real := by by_eval
theorem run_tables (e : List (Nat × Nat)) : C.EnfflashVerified.New.Example.run_0 (tables e) = .ok program := by by_eval

/-- For one policy, an extraction is one result. -/
theorem const_once (ex : NFormula → Except String TNFormula) (py : Option String) (fs : Bool) (sg : EnfflashVerified.Sig)
    (φ : MFOTL) : ∃ t, Efc.Pol.compileOnceWith (m := Id) ex py fs sg φ = Efc.Pol.compileOnceWith (m := Id) (fun _ => t) py fs sg φ := by
  unfold Efc.Pol.compileOnceWith Efc.Pol.compileOnceBy
  split
  · exact ⟨.error "", rfl⟩
  · next s f _ =>
    unfold compileAny
    cases verifiedFront fs s f with
    | error e => exact ⟨.error "", rfl⟩
    | ok p => exact ⟨ex p.2, rfl⟩

theorem const_all (py : Option String) (fs : Bool) (sg : EnfflashVerified.Sig) (ex : NFormula → Except String TNFormula) :
    ∀ φs : List MFOTL, ∃ t : ℕ → Except String TNFormula, Efc.Pol.tryAll (m := Id) (fun _ => ex) py fs sg φs =
      Efc.Pol.tryAll (m := Id) (fun k _ => t k) py fs sg φs
  | [] => ⟨fun _ => .error "", rfl⟩
  | φ :: φs => by
      obtain ⟨t, h⟩ := const_once ex py fs sg φ
      obtain ⟨t', h'⟩ := const_all py fs sg ex φs
      refine ⟨fun k => k.casesOn t t', ?_⟩
      unfold Efc.Pol.tryAll
      simp only [h, h']
      rfl

theorem const_extract (ex : NFormula → Except String TNFormula) (py : Option String) (fs : Bool) (sg : EnfflashVerified.Sig)
    (φ : MFOTL) : ∃ t : ℕ → Except String TNFormula, Efc.Pol.compileToWith (m := Id) (fun _ => ex) py fs sg φ =
      Efc.Pol.compileToWith (m := Id) (fun k _ => t k) py fs sg φ := by
  obtain ⟨t, h⟩ := const_once ex py fs sg φ
  obtain ⟨t', h'⟩ := const_all py fs sg ex (if Efc.Pol.fits sg φ then Efc.Pol.candidates (sg.events.map fun d => (d.event,
    d.causable, d.suppressable)) (Efc.Pol.types sg.text) (Efc.EF.startAt (sg.events.map (·.event) ++ Efc.Pol.names φ)) φ else [])
  refine ⟨fun k => k.casesOn t t', ?_⟩
  unfold Efc.Pol.compileToWith Efc.Pol.compileFullWith
  simp only [h, h']
  rfl

/-- What `compileWith` gives, `compileAny` gives, if no relation is named `~tp`. -/
theorem any_of {ex : NFormula → Except String TNFormula} {py : Option String} {fs : Bool} {s : Efc.Sig} {f : Formula} {o c}
    (h : compileWith (m := Id) ex py fs s f = .ok (o, c)) (hn : ¬ c.names.contains "~tp") :
    compileAny (m := Id) ex py fs s f = .ok (o, c) := by
  unfold compileWith at h
  unfold compileAny
  cases hv : verifiedFront fs s f with
  | error e => rw [hv] at h; cases h
  | ok p =>
    rw [hv] at h
    dsimp only [bind, pure] at h ⊢
    cases ht : ex p.2 with
    | error e => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      dsimp only at h
      have : stages py fs s f p.1 t = .ok (o, c) := by
        unfold stages
        cases hb : verifiedBuild fs s f p.1 py t with
        | error e => rw [hb] at h; cases h
        | ok o' =>
          rw [hb] at h
          dsimp only [Except.bind] at h ⊢
          cases hc : Encode.checked s o'.l with
          | error e => rw [hc] at h; cases h
          | ok c' => rw [hc] at h; cases h; exact if_neg hn
      dsimp only [Except.bind]
      rw [this]

/-- What the first attempt gives, the compiler gives. -/
theorem first_attempt {r} (h : run = .ok r) : Efc.Pol.compileToWith (m := Id) (fun _ => pick) none false sig policy = .ok r := by
  unfold run Efc.Pol.compileOnceBy at h
  unfold Efc.Pol.compileToWith Efc.Pol.compileFullWith Efc.Pol.compileOnceWith Efc.Pol.compileOnceBy
  cases hf : Efc.Pol.front sig policy with
  | error e => rw [hf] at h; cases h
  | ok p =>
    rw [hf] at h
    dsimp only [bind, pure] at h ⊢
    cases hc : compileWith (m := Id) pick none false p.1 p.2 with
    | error e => rw [hc] at h; cases h
    | ok q =>
      obtain ⟨o, c⟩ := q
      rw [hc] at h
      dsimp only at h
      by_cases hn : c.names.contains "~tp" = true
      · rw [if_pos hn] at h
        cases h
      · rw [if_neg hn] at h
        rw [any_of hc hn]
        dsimp only
        rw [if_neg hn]
        exact h

/-- **The compiler gives `program` for the policy.** -/
theorem compiles (h : Computed) : Efc.Pol.CompilesTo none false sig policy program := by
  obtain ⟨_, he⟩ := cdg_true h
  have e : run = .ok program := by rw [run_real, ← tables_eq h he, run_tables]
  obtain ⟨t, ht⟩ := const_extract pick none false sig policy
  exact ⟨t, ht.symm.trans (first_attempt e)⟩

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
