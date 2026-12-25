/-
  **A concrete policy**: every `A(x)` at the time-point `t` causes `B(x, t)`, through a let.

      LET M(x, t)+ = B(x, t) IN ALWAYS (FORALL x, t. A(x) AND tp(t) IMPLIES M(x, t))

  `sg`, `f`, `f0` and `l` are the values that the compiler computes for the signature, the parsed
  formula, the typed formula and the loaded program (written here by running it; the kernel does not
  check that, the functions that compute them being `partial`).
-/
import Proof.Nonvacuous
import Proof.Front.QuantFv

namespace EnfflashVerified.Example
open Paper Efc Aeneas Aeneas.Std enfflash_core EnfflashCore Nonvacuous

def text : String := "LET M(x, t)+ = B(x, t) IN ALWAYS (FORALL x, t. A(x) AND tp(t) IMPLIES M(x, t))\n"
def sig : String := "A(x: int)\nB(x: int, t: int) +\n"

def sg : Sig := [("eq",
    .func
      { arity := 2, argTtts := [("x", .tvar "a"), ("y", .tvar "a")],
        retTtts := [.const .int], kind := .Builtin, strict := true }),
  ("neq",
    .func
      { arity := 2, argTtts := [("x", .tvar "a"), ("y", .tvar "a")],
        retTtts := [.const .int], kind := .Builtin, strict := true }),
  ("lt",
    .func
      { arity := 2, argTtts := [("x", .tvar "a"), ("y", .tvar "a")],
        retTtts := [.const .int], kind := .Builtin, strict := true }),
  ("leq",
    .func
      { arity := 2, argTtts := [("x", .tvar "a"), ("y", .tvar "a")],
        retTtts := [.const .int], kind := .Builtin, strict := true }),
  ("gt",
    .func
      { arity := 2, argTtts := [("x", .tvar "a"), ("y", .tvar "a")],
        retTtts := [.const .int], kind := .Builtin, strict := true }),
  ("geq",
    .func
      { arity := 2, argTtts := [("x", .tvar "a"), ("y", .tvar "a")],
        retTtts := [.const .int], kind := .Builtin, strict := true }),
  ("add",
    .func
      { arity := 2, argTtts := [("x", .const .int), ("y", .const .int)],
        retTtts := [.const .int], kind := .Builtin, strict := false }),
  ("sub",
    .func
      { arity := 2, argTtts := [("x", .const .int), ("y", .const .int)],
        retTtts := [.const .int], kind := .Builtin, strict := false }),
  ("usub",
    .func
      { arity := 1, argTtts := [("x", .const .int)], retTtts := [.const .int],
        kind := .Builtin, strict := true }),
  ("not",
    .func
      { arity := 1, argTtts := [("x", .const .int)], retTtts := [.const .int],
        kind := .Builtin, strict := true }),
  ("mul",
    .func
      { arity := 2, argTtts := [("x", .const .int), ("y", .const .int)],
        retTtts := [.const .int], kind := .Builtin, strict := false }),
  ("div",
    .func
      { arity := 2, argTtts := [("x", .const .int), ("y", .const .int)],
        retTtts := [.const .int], kind := .Builtin, strict := false }),
  ("pow",
    .func
      { arity := 2, argTtts := [("x", .const .int), ("y", .const .int)],
        retTtts := [.const .int], kind := .Builtin, strict := false }),
  ("fadd",
    .func
      { arity := 2, argTtts := [("x", .const .float), ("y", .const .float)],
        retTtts := [.const .float], kind := .Builtin, strict := false }),
  ("fsub",
    .func
      { arity := 2, argTtts := [("x", .const .float), ("y", .const .float)],
        retTtts := [.const .float], kind := .Builtin, strict := false }),
  ("ufsub",
    .func
      { arity := 1, argTtts := [("x", .const .float)], retTtts := [.const .float],
        kind := .Builtin, strict := true }),
  ("fmul",
    .func
      { arity := 2, argTtts := [("x", .const .float), ("y", .const .float)],
        retTtts := [.const .float], kind := .Builtin, strict := false }),
  ("fdiv",
    .func
      { arity := 2, argTtts := [("x", .const .float), ("y", .const .float)],
        retTtts := [.const .float], kind := .Builtin, strict := false }),
  ("fpow",
    .func
      { arity := 2, argTtts := [("x", .const .float), ("y", .const .float)],
        retTtts := [.const .float], kind := .Builtin, strict := false }),
  ("conc",
    .func
      { arity := 2, argTtts := [("x", .const .str), ("y", .const .str)],
        retTtts := [.const .str], kind := .Builtin, strict := false }),
  ("substr",
    .func
      { arity := 3,
        argTtts :=
          [("x", .const .str), ("start", .const .int), ("end", .const .int)],
        retTtts := [.const .str], kind := .Builtin, strict := false }),
  ("match",
    .func
      { arity := 2, argTtts := [("x", .const .str), ("r", .const .str)],
        retTtts := [.const .int], kind := .Builtin, strict := false }),
  ("string_of_int",
    .func
      { arity := 1, argTtts := [("x", .const .int)], retTtts := [.const .str],
        kind := .Builtin, strict := false }),
  ("string_of_float",
    .func
      { arity := 1, argTtts := [("x", .const .float)], retTtts := [.const .str],
        kind := .Builtin, strict := false }),
  ("string_of_string",
    .func
      { arity := 1, argTtts := [("x", .const .str)], retTtts := [.const .str],
        kind := .Builtin, strict := false }),
  ("int_of_float",
    .func
      { arity := 1, argTtts := [("x", .const .float)], retTtts := [.const .int],
        kind := .Builtin, strict := false }),
  ("float_of_int",
    .func
      { arity := 1, argTtts := [("x", .const .int)], retTtts := [.const .float],
        kind := .Builtin, strict := false }),
  ("~tp",
    .pred
      { arity := 0, argTtts := [], enftype := (.Obs, .Cau), rank := 0, kind := .Trace }),
  ("tick",
    .pred
      { arity := 0, argTtts := [], enftype := (.Obs, .NonCau), rank := 0, kind := .Trace }),
  ("tp",
    .pred
      { arity := 1, argTtts := [("i", .const .int)], enftype := (.Obs, .NonCau), rank := 0,
        kind := .Builtin }),
  ("ts",
    .pred
      { arity := 1, argTtts := [("t", .const .int)], enftype := (.Obs, .NonCau), rank := 0,
        kind := .Builtin }),
  ("A",
    .pred
      { arity := 1, argTtts := [("x", .const .int)], enftype := (.Obs, .NonCau), rank := 0,
        kind := .Trace }),
  ("B",
    .pred
      { arity := 2, argTtts := [("x", .const .int), ("t", .const .int)],
        enftype := (.Obs, .Cau), rank := 0, kind := .Trace })]

def f : Efc.Formula := .mk
  (.flet "M" (.Obs, .Cau) [("x", none), ("t", none)]
    (.mk (.pred "B" [.var "x", .var "t"]) ())
    (.mk
      (.always (.U (.second 0))
        (.mk
          (.forall "x"
            (.mk
              (.forall "t"
                (.mk
                  (.imp .N
                    (.mk
                      (.and .N
                        [.mk (.pred "A" [.var "x"]) (),
                          .mk (.pred "tp" [.var "t"]) ()])
                      ())
                    (.mk (.pred "M" [.var "x", .var "t"]) ()))
                  ()))
              ()))
          ()))
      ()))
  ()

def f0 : TyFormula := .mk
  (.flet "M" (.Obs, .Cau) [(("x", .int), none), (("t", .int), none)]
    (.mk (.pred "B" [.var ("x", .int), .var ("t", .int)]) ())
    (.mk
      (.always (.U (.second 0))
        (.mk
          (.forall ("x.1", .int)
            (.mk
              (.forall ("t.1", .int)
                (.mk
                  (.imp .N
                    (.mk
                      (.and .N
                        [.mk (.pred "A" [.var ("x.1", .int)]) (),
                          .mk (.pred "tp" [.var ("t.1", .int)]) ()])
                      ())
                    (.mk (.pred "M" [.var ("x.1", .int), .var ("t.1", .int)])
                      ()))
                  ()))
              ()))
          ()))
      ()))
  ()

def l : Core.Loaded := {
  prog :=
    { defs := [],
      sections :=
        [{ fixpoint := true,
            rules :=
              [{ cause := true, event := 2, args := [], when := .now,
                  trigger := { guards := [], filter := .pred 12 [] } },
                { cause := true, event := 1, args := [.var 1, .var 0],
                  when := .now,
                  trigger :=
                    {
                      guards :=
                        [[.pred 2 [], .pred 3 [.var 0],
                            .pred 0 [.var 1]]],
                      filter := .tt } }] }],
      readers := [[], [], [], [], [], [], [], [], [], [], [], [], []], excuses := [[]] },
  rels :=
    [.rows 1 true, .rows 2 true, .rows 0 true,
      .rows 1 false, .rows 1 false, .rows 1 false,
      .check 0, .check 1, .check 2, .check 3, .check 4,
      .check 5,
      .test []
        { guards := [[.pred 3 [.var 0], .pred 0 [.var 1]]],
          filter := .not (.pred 1 [.var 1, .var 0]) }],
  windows := [], names := ["A", "B", "Sup_Exists0", "tp", "ts", "_tp", "==", "!=", "<", "<=", ">", ">=", "Exists0"],
  calls := [], tests := [.eq, .neq, .lt, .le, .gt, .ge],
  operators := [], builtins := (true, false, false) }

/-! ### Facts that the kernel checks -/

theorem not_mem_fv (x : String) : x ∉ fv f := by
  simp only [f, fv, fvForm, setUnion, Term.fvList, fvs, Front.mem_setOfList, List.mem_filter, List.mem_append]
  simp [VarLike.ident]; tauto

theorem closed_ok : (fv f).isEmpty = true :=
  List.isEmpty_iff.2 (List.eq_nil_iff_forall_not_mem.2 not_mem_fv)

theorem secs_ok : F.secsOk f = true := by decide +kernel

theorem count_ok : (F.allVars f).length + (F.allVars f0).length < 4294967296 := by decide +kernel

theorem let_fv : (fv (.mk (.pred "B" [.var "x", .var "t"]) () : Efc.Formula)).all (["x", "t"].contains ·) = true := by
  rw [List.all_eq_true]
  intro x hx
  simp only [fv, fvForm, Term.fvList, Front.mem_setOfList] at hx
  simpa using hx

/-- Typing has only renamed the bound variables. -/
theorem frontOk_ok : frontOk f f0 = true := by
  have h := let_fv
  simp only [frontOk, erase, f, f0, F.mapV, Form.mapV, F.mapVList, Term.mapV, Term.mapVList, F.alpha, Form.alpha,
    F.alphaList, Term.alphaList, Term.alpha]
  simp only [List.map_cons, List.map_nil] at h ⊢
  rw [h]
  decide +kernel

/-- The engine's checks on the program. -/
theorem check_ok : Check.run l (Check.stableOf sg l) = .ok () := by
  have h : (Check.ok l && Check.flowOk l (Check.stableOf sg l) && Check.meaningOk l && Check.ruleOk l) = true := by
    decide +kernel
  unfold Check.run
  rw [if_pos h]; rfl

theorem effects_ok : Arity.effectsOk sg l = true := by decide +kernel
theorem more_ok : (moreChecks sg l).all (·.2) = true := by decide +kernel

/-- The program has an obligation and reads `tp`. -/
theorem uses : (∃ n ∈ l.names, Arity.isInternal n = true) ∧ l.builtins.1 = true := by decide +kernel

/-! ### An input -/

/-- `A(3)` at every even time, `tick()` at every odd one. -/
def input : ℕ → TimePoint := fun i => ⟨i, if i % 2 = 1 then [("tick", [])] else [("A", [EF.domToEf (.int 3)])]⟩

theorem input_isTick (n : ℕ) : isTick (input n) = decide (n % 2 = 1) := by
  unfold isTick input
  by_cases h : n % 2 = 1 <;> simp [h]

theorem input_ok {o : Fragment.Out} (hl : o.l = l) :
    (∀ n, ∃ m ≥ n, isTick (input m) = false) ∧ (∀ t, ∃ i, t < (input i).ts) ∧
    (∀ n, isTick (input n) = false → ∀ x ∈ numbered o.l (input n), EventOk sg o x) := by
  refine ⟨fun n => ⟨2 * n, by omega, by rw [input_isTick]; simp⟩, fun t => ⟨t + 1, Nat.lt_succ_self t⟩, fun n hn x hx => ?_⟩
  rw [input_isTick, decide_eq_false_iff_not] at hn
  have h0 : l.names.idxOf "A" = 0 := by decide +kernel
  have hm : "A" ∈ l.names := by decide +kernel
  have hx' : x.1.val = 0 ∧ x.2.length = 1 := by
    rw [hl] at hx
    simp only [numbered, input, hn, if_false, number, List.mem_filterMap, List.mem_singleton, Option.map_eq_some_iff] at hx
    obtain ⟨_, rfl, p, hp, rfl⟩ := hx
    rw [if_pos hm, h0] at hp
    exact ⟨(u32_some hp).1, rfl⟩
  refine ⟨?_, "A", ?_, by decide +kernel⟩ <;> rw [hl, hx'.1]
  · rw [hx'.2]; decide +kernel
  · decide +kernel

/-! ### The theorem for this policy -/

/-- **What the compiler computes for this policy**, observed by running it: the kernel cannot
    evaluate these functions. -/
structure Compiled (nf : Enf.NFormula) (t : Enf.TNFormula) (o : Fragment.Out) : Prop where
  sig : parseSig Example.sig = .ok sg
  text : (parseFormula Example.text >>= Formula.init) = .ok f
  front : verifiedFront false sg f = .ok (f0, nf)
  build : verifiedBuild false sg f f0 none t = .ok o
  loaded : o.l = l

/-- **The end-to-end theorem says something about this policy**: with the compiler's results as
    observed, and equality of floats with the same bits, some run of the engine on `input`
    satisfies all its hypotheses, and so its conclusion. -/
theorem policy_enforced (hV : Verified) (hfl : ∀ a b : Float, a.toBits = b.toBits → a = b)
    {nf : Enf.NFormula} {t : Enf.TNFormula} {o : Fragment.Out} (hc : Compiled nf t o) :
    ∃ I : Interp, let S := semOf sg f0 o I
    ∃ N : Names String V, NamesOk sg f0 o I N ∧
    ∃ φ : UFormula S.voc, formula N f = some φ ∧ φ.fv = ∅ ∧
    ∃ (R F : Type) (K : coll.Key V) (Tup : coll.Tuple R V) (J : coll.Functions F V) (cells : R → List V) (funs : F)
      (table : ℕ → table.Table V R) (prog : engine.Program V) (kinds : List (eval.Relation V R))
      (ws : List (U32 × U64 × Option U64)) (rels : alloc.vec.Vec (eval.Relation V R))
      (windows : alloc.vec.Vec (U32 × U64 × Option U64)) (ρ : Paper.Trace S.voc.toSignature),
      Rowlike Tup cells ∧ Lawful J funs S ∧ EngineOf table l prog kinds ws ∧ rels.val = kinds ∧ windows.val = ws ∧
      ρ.length = ⊤ ∧ Sees l input ρ ∧
      ∃ σ' : Paper.Trace S.voc.toSignature, σ'.length = ⊤ ∧ (∀ i, φ.satTr σ' Val.empty i) ∧
        ∀ k, Ret (driverRun K Tup J cells l prog funs rels windows input k) fun outs =>
          (List.range k).countP (fun n => !isTick (input n)) ≤ outs.length ∧ PrefixOf outs σ' := by
  obtain ⟨hinf, hp, ha⟩ := input_ok hc.loaded
  obtain ⟨I, R, F, K, Tup, J, cells, funs, hR, hJ, table, prog, kinds, ws, hE, hB, rels, windows, ⟨hr, hw⟩, Adm,
    hI, hA, ρ, hl, hρ, hs⟩ := hypotheses_hold hc.build (by rw [hc.loaded]; exact more_ok) hinf hp ha
  obtain ⟨N, hN, -, -, -, φ, hφ, hfv, H⟩ := hV _ _ none false sg f f0 nf t o hc.sig hc.text hc.front hc.build I
  have := H K Tup J cells funs hR hJ table prog kinds ws hE hB rels windows hr hw Adm hI hA hfl input ρ hl hρ hs
  rw [← hc.loaded]
  exact ⟨I, N, hN, φ, hφ, hfv, R, F, K, Tup, J, cells, funs, table, prog, kinds, ws, rels, windows, ρ, hR, hJ, hE,
    hr, hw, hl, hs, this⟩

end EnfflashVerified.Example
