/-
  **The end theorem with the names of the loader** (`readback_sound_c2`): `readback_sound_loaded`
  with the numbering of names `mkNames` of the loader's final state (`M`) and the names of the
  formulas numbered through it (`N = strNames M`). `Compat`, `DomOk` (given that floats with the
  same bits are equal), `Agree` and `NamesInj` are discharged; per run, `c2_global` gives the
  structure `σA` (`runStr`: the engine's structure unordered and extended by the dropped lets) with
  `CmpOk`, `Reord`, `SameAt`, the rows of the dropped lets and the events of the loaded names.
-/
import Proof.EndLoad
import Proof.Compiler.C2
import Proof.Compiler.HexdOf
import Proof.Compiler.HeldProv
import Proof.Compiler.LetGlobal
import Proof.Future.LetMeans

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace
  Logic LoadProof Front
open EnfflashCore.Ext

variable {V : Type} [Vals V]

/-- An event of a relation without an order is in `unord` iff it is in the structure. -/
theorem unord_mem_none {S : Sem V} {oE : S.voc.ℰ → Option (List Nat)} {σ : Draft.Str S.voc}
    {ev : Draft.REv S.voc} (ho : oE ev.1 = none) (i : ℕ) :
    ev ∈ (unord (S := S) oE σ).D i ↔ ev ∈ σ.D i := by
  show (ev.1, ordFn (oE ev.1) ev.2) ∈ σ.D i ↔ _
  rw [ho]; rfl

/-- The structure `c2_global` gives for a run: the engine's structure `σC` unordered and extended
    with the rows of the lets that compression drops. -/
def runStr {S : Sem V} (M : EFNames V) (sf : Load.St) (kept : List String) (items : List EF.Item)
    (σC : Draft.Str S.voc) : Draft.Str S.voc :=
  extItems M kept (unord (ordE sf) σC) items

/-- The obligation names of two lets are equal only for the same let and kind. -/
theorem oblNamesOk_cs {tnf : Enf.TNFormula} (h : EF.oblNamesOk tnf = true) {x y : String}
    (hx : x ∈ tnf.letNames) (hy : y ∈ tnf.letNames) {bx bb : Bool}
    (e : EF.san ((if bx then "Cau_" else "Sup_") ++ x) = EF.san ((if bb then "Cau_" else "Sup_") ++ y)) :
    x = y ∧ bx = bb := by
  have hnd := of_decide_eq_true h
  rw [List.nodup_flatMap] at hnd
  obtain ⟨h1, h2⟩ := hnd
  by_cases hxy : x = y
  · subst hxy
    have := h1 x hx
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at this
    refine ⟨rfl, ?_⟩
    cases bx <;> cases bb <;> simp at e ⊢
    · exact this.2 e.symm
    · exact this.2 e
  · haveI : Std.Symm (Function.onFun List.Disjoint fun x : String =>
        [EF.san x, EF.san ("Cau_" ++ x), EF.san ("Sup_" ++ x)]) := ⟨fun a b hab => List.Disjoint.symm hab⟩
    have hd := h2.forall hx hy hxy
    exact absurd e fun e => hd (a := EF.san ((if bx then "Cau_" else "Sup_") ++ x))
      (by cases bx <;> simp) (by rw [e]; cases bb <;> simp)

theorem mem_letObls {S : Sem V} {N : Names String V} {xs : List String} {o : Obl S.voc}
    (h : o ∈ letObls (S := S) N xs) :
    ∃ x ∈ xs, ∃ b : Bool, o = (N.ev x, N.ev ((if b then "Cau_" else "Sup_") ++ x), if b then .plus else .minus) := by
  simp only [letObls, List.mem_flatMap, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  obtain ⟨x, hx, rfl | rfl⟩ := h
  · exact ⟨x, hx, true, rfl⟩
  · exact ⟨x, hx, false, rfl⟩

/-- The event of the rule of an effect has a number and no order: every such rule is in the
    program, and loaded. -/
theorem raised_num {S : Sem V} {l : Efc.Core.Loaded} {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula}
    {pg : EF.Program} (hcomp : EF.compile sg py tnf = .ok pg) (hL : Load.load pg = .ok l) {sf : Load.St}
    (hsf : (Load.loadGo pg).run {} = .ok (l, sf)) {items : List EF.Item} {pc : List (List EF.RuleDef)}
    {known : List String} (hst : EF.compileStages sg tnf = .ok (items, pc, known)) {M : EFNames V} {σ : Draft.Str S.voc}
    {N0 : List String} (h1 : ∀ it ∈ items, ∀ x ∈ itemNames it, x ∈ N0)
    (h2 : ∀ r ∈ pc.flatten.map (EF.guardObligation known), (∀ x ∈ ruleOut r, x ∈ N0) ∧ ∀ x ∈ hostVars r.trigger, x ∈ N0)
    (h3 : NamesInj M N0)
    (h4 : ∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ pg.items.map EF.Item.defName → ∀ i, RowsOut M σ i a0 ∧ RowsIn M σ i a0)
    {x : String} {b : Bool} (h : Raised tnf x b) :
    (sf.numbers.find (EF.san ((if b then "Cau_" else "Sup_") ++ x))).isSome ∧
      sf.orders.find (EF.san ((if b then "Cau_" else "Sup_") ++ x)) = none := by
  obtain ⟨cl, hcl, e, he, n, hn, hnx⟩ := h
  obtain ⟨_, _, _, items', -, pc', hpc, known', hst', hF⟩ := compile_rules_dropped (S := S) hcomp
  rw [hst] at hst'; cases hst'
  have hF' := hF h1 h2 h3 (fun a ha hk i => (h4 a ha hk i).1) (fun a ha hk i => (h4 a ha hk i).2)
  obtain ⟨s0, sf', -, -, -, -, hrun, -, hload⟩ := rule_loaded hL
  have hs : sf' = sf := by rw [hsf] at hrun; cases hrun; rfl
  subst hs
  obtain ⟨rs, -, hrs⟩ := rule_in_flatten.forall₂_mem_left'' (mapM_except_forall₂ hpc) cl hcl
  obtain ⟨trig, labelOf, -, hrsE⟩ := clauseRules_mem hrs
  obtain ⟨r, hr, hev⟩ : ∃ r, EF.effectRule labelOf trig e = some r ∧ r.event = EF.san n := by
    cases e <;> simp [EF.effectRule, EF.effRuleName?] at hn ⊢ <;> rw [hn]
  have hmem := rule_in_flatten hpc hcl (r := r)
    (fun rs' h' => by rw [hrs] at h'; cases h'; rw [hrsE]; exact List.mem_filterMap.2 ⟨e, he, hr⟩) known
  obtain ⟨i, rd, hi, hrd, href, -⟩ := rule_index hF' hmem
  obtain ⟨_, _, cr, _, ⟨-, ⟨hnum, hord⟩, -⟩, -⟩ := hload i rd hi hrd
  have hg : (EF.guardObligation known r).event = r.event := by
    unfold EF.guardObligation; dsimp only; split_ifs <;> rfl
  have hee : rd.event = EF.san ((if b then "Cau_" else "Sup_") ++ x) := by
    rw [href]; exact hg.trans (hev.trans hnx)
  rw [← hee]
  exact ⟨by rw [hnum]; rfl, hord⟩

section main
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

variable (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
  (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
  (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
  (hι : Typed S l) {Cau Sup : Set U32} (hcs : CauSup l Cau Sup)
include hok hA hp hk hflow hstab hι hcs

/-- **The program loaded is a sound enforcer of the formula given, its names numbered by the loader.** -/
theorem readback_sound_c2 {used : List String} (hr : Efc.Check.ruleOk l = true) (hm : Efc.Check.meaningOk l = true) (Adm : Trace S.voc.toSignature → Prop)
    {N : Names String V} {fs mo : Bool} {f0 : Efc.TyFormula} {tnf : Efc.Enf.TNFormula}
    (hvar : Front.VarInj N {x | x ∈ (Efc.frontNamesAt fs mo f0 used).1})
    (hev : EvInj N {e | e ∈ (Efc.frontNamesAt fs mo f0 used).2 ∨ e ∈ (Efc.EF.letPols tnf).map (·.1)})
    {lf : Efc.LFormula Efc.TVar} (hlf : Efc.lformulaChecked fs mo f0 used = .ok lf)
    {sg : Efc.Sig} {py : Option String} {tnf' : Efc.Enf.TNFormula} {pg : Efc.EF.Program}
    (hcf : Efc.EF.compileFront sg py lf tnf = .ok pg) (hrv : EF.revalidate sg tnf true = .ok tnf')
    {b : Span} {allowTable : Bool} {held : List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, allowTable, held), m, f, d))
    {φ : UFormula S.voc} (hφ : formula (liftN N) f0 = some φ)
    (harl : ∀ d ∈ lf.lets, S.voc.ι (N.ev d.name) = d.args.length)
    (hn : ∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → (∀ p ∈ Efc.frontLetsAt fs mo f0 used, N.ev p.1 ≠ e) → e ∈ plainEvents (readback S l prog kinds ws tpv))
    (hLN : ∀ d ∈ lf.lets, N.ev d.name ∉ Cau)
    (hAdm : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ d ∈ lf.lets, ev.e ≠ N.ev d.name)
    (hpi : ∀ p ∈ Efc.frontLetsAt fs mo f0 used, p.1 ∈ lf.lets.map (·.name) ∨ p.1 ∉ (Efc.EF.letPols tnf).map (·.1))
    (hLNi : ∀ p ∈ Efc.frontLetsAt fs mo f0 used, N.ev p.1 ∉ Cau)
    (hAdmi : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ p ∈ Efc.frontLetsAt fs mo f0 used, ev.e ≠ N.ev p.1)
    {M : EFNames V} (hfloat : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b)
    (hNM : N = strNames M l.operators)
    (hops : ∀ k k' : U32, l.operators[k.val]? = l.operators[k'.val]? → (l.operators[k.val]?).isSome →
      S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k'))
    (har : ∀ x ∈ tnf'.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (har' : ∀ x ∈ tnf'.letNames, S.voc.ι (N.ev ("Sup_" ++ x)) = S.voc.ι (N.ev x))
    (hextra : EF.extraOk lf tnf' = true)
    (hL : Load.load pg = .ok l) {sf : Load.St} (hsf : (Load.loadGo pg).run {} = .ok (l, sf))
    {off : String → ℕ} {Ys : List String} {fnOff : String → ℕ} (hM : M = mkNames (V := V) sf off Ys fnOff)
    (horders : ∀ n o, sf.orders.find n = some o → (sf.numbers.find n).isSome ∧ EF.isIdent n = true)
    (hcalls : sf.calls.size < 2 ^ 32) (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    (hvs : sf.nvars + Ys.length < sf.fresh)
    (hstart : (sf.vars.find "_start").isSome ∨ "_start" ∈ Ys)
    (htpn : (sf.numbers.find "_tp").isSome) (htpo : sf.orders.find "_tp" = none)
    (hevn : ∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → (∀ p ∈ Efc.frontLetsAt fs mo f0 used, N.ev p.1 ≠ e) →
      ∃ n, (sf.numbers.find n).isSome ∧ sf.orders.find n = none ∧ e = M.rel n)
    (hw : l.windows.mapM liftWindow = some ws)
    {DO : List String} (hDO : ∀ s ∈ DO, ∀ s', s' ≠ s → off s' ≠ off s)
    (hnumCS : ∀ x ∈ tnf'.letNames,
      ((sf.numbers.find (EF.san ("Cau_" ++ x))).isSome ∨ EF.san ("Cau_" ++ x) ∈ DO) ∧
      ((sf.numbers.find (EF.san ("Sup_" ++ x))).isSome ∨ EF.san ("Sup_" ++ x) ∈ DO))
    (hstage : ∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
      (∀ s ∈ (itemRelNames items ++ itemRelNames pg.items).filter (fun n => (sf.numbers.find n).isNone),
        ∀ s', s' ≠ s → off s' ≠ off s) ∧
      (∀ a, Dropped (pg.items.map EF.Item.defName) items a → sf.numbers.find a.name = none) ∧
      (∀ it ∈ items, ∀ x ∈ itemNames it, (sf.vars.find x).isSome ∨ x ∈ Ys) ∧
      ∀ r ∈ perClause.flatten.map (EF.guardObligation known),
        ∀ x ∈ ruleOut r ++ hostVars r.trigger, (sf.vars.find x).isSome ∨ x ∈ Ys)
    (T : EF.Cmp → V → V → Prop) (heq : ∀ x y, T .eq x y ↔ x = y)
    (hfn : ∀ op x y (v : S.voc.𝕍 → S.voc.𝔻), T op x y ↔
      Term.eval S.voc v (.app (M.fn (opFn op)) [.const x, .const y]) = M.val (EF.domToEf (.int 1)))
    (hrun : ∀ {ρ : Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hadm : Adm ρ)
      (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)),
      (∀ i, ∀ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.1.val < sf.names.size) ∧
      (∀ i p r, (p, r) ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i → r.length = S.voc.ι p) ∧
      (∀ op i ds, (M.cmp op, ds) ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ∃ x y, ds = [x, y] ∧ T op x y) ∧
      (∀ k r, r ∈ Mean.rowsAt (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) k (M.rel "_tp") →
        r = [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)]) ∧
      (TpUsed tnf' → ∀ k, [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)] ∈ Mean.rowsAt (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) k (M.rel "_tp")) ∧
      (∀ n t a' b', τI (readback S l prog kinds ws tpv) Cau Sup hρ hall a' = τI (readback S l prog kinds ws tpv) Cau Sup hρ hall b' → [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall a'), tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall b')] ∈ Ext.tablesAt (readback S l prog kinds ws tpv)
        (TI _ Cau Sup hρ hall n) t (M.cmp .ge) → b' ≤ a') ∧
      ∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
        ∀ x ∈ tnf'.letNames, ∀ b : Bool, ¬ Raised tnf' x b →
          NeverAsked (runStr M sf (pg.items.map EF.Item.defName) items
            (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
            (if b then cauObl (S := S) N x else supObl N x))
    -- the names of the fresh variables of the lets' clauses and of the lets' parameters are
    -- numbered; the obligations are those of lets
    (hapart : EF.evsApart f0 tnf = true) (hposA : EF.posApart f0 tnf' = true)
    (hfresh : ∀ k < stagesMax sg tnf', (sf.vars.find (fname k)).isSome ∨ fname k ∈ Ys)
    (hargN : ∀ d ∈ lf.lets, ∀ a ∈ d.args, (sf.vars.find (EF.san a.1.1)).isSome ∨ EF.san a.1.1 ∈ Ys)
 :
    SoundExt (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  subst hNM hM
  obtain ⟨hlk, -, hlv, hcc⟩ := compileFront_spec hcf
  obtain ⟨tnf2, hrv2, hcomp, hchk⟩ := checked_main hcc
  rw [hrv] at hrv2; cases hrv2
  have hon : EF.oblNamesOk tnf' = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hon, -⟩ := hchk; exact hon
  obtain ⟨s0, sf', hok0, hstep, hoksf, hrels, -, hitems, hordl, haggl, htopl, -, -, -, hwl, hrun'⟩ := load_full hL
  have hsf' : sf' = sf := by rw [hsf] at hrun'; cases hrun'; rfl
  subst hsf'
  obtain ⟨-, -, -, items, -, hord, hnd, hkept, hid, hid2, -, hst0, hnonlet, hndp, hcore⟩ := compile_ref_dropped (S := S) hcomp
  obtain ⟨pc0, known0, hst0⟩ := hst0
  have hnb : sf'.names.size < 2 ^ 32 := lt_of_le_of_lt (hoff "") (hoffb "")
  refine readback_sound_loaded (M := mkNames (V := V) sf' off Ys fnOff) S table hok hA hp hk stable hflow O hstab hι hcs hr Adm hvar hfloat hev hlf hcf hrv hmr hφ
    harl hn hLN hAdm hpi hLNi hAdmi (by rw [liftN_strNames]; exact domOk_namesOf _ hfloat)
    (by rw [liftN_strNames]; exact namesOf_compat _) har har' hextra
    (fun o ho o' ho' e => by
      obtain ⟨x, hx, bx, rfl⟩ := mem_letObls ho
      obtain ⟨y, hy, bb, rfl⟩ := mem_letObls ho'
      have hne : EF.san x ≠ EF.san ((if bb then "Cau_" else "Sup_") ++ y) := by
        cases bb
        · exact (oblNamesOk_apart hon hx hy).2
        · exact (oblNamesOk_apart hon hx hy).1
      exact mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO
        (by cases bb; exact (hnumCS y hy).2; exact (hnumCS y hy).1) hne e)
    (fun o ho o' ho' e => by
      obtain ⟨x, hx, bx, rfl⟩ := mem_letObls ho
      obtain ⟨y, hy, bb, rfl⟩ := mem_letObls ho'
      by_cases hne : EF.san ((if bx then "Cau_" else "Sup_") ++ x) = EF.san ((if bb then "Cau_" else "Sup_") ++ y)
      · obtain ⟨rfl, rfl⟩ := oblNamesOk_cs hon hx hy hne; rfl
      · exact absurd e (mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO
          (by cases bb; exact (hnumCS y hy).2; exact (hnumCS y hy).1) hne))
    (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).1 hne)
    (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).2 hne)
    (Xs := {x | x ∈ tnf'.letNames}) (fun x hx => hx) hL hsf
    (mkNames_agree (V := V) hoksf hnb hvs hcalls fun op p h => by obtain ⟨q, hq⟩ := h; exact hoksf.cmpNum op q p hq)
    (fun items perClause known hst => ⟨_, fun it hit x hx => List.mem_append_left _ (List.mem_flatMap.2 ⟨it, hit, hx⟩),
      fun r hr => ⟨fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_left _ hx⟩),
        fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_right _ hx⟩)⟩,
      mkNames_namesInj (V := V) hoksf hvs fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨it, hit, hx⟩ := List.mem_flatMap.1 hx; exact ((hstage _ _ _ hst).2.2.1) it hit x hx
        · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx; exact ((hstage _ _ _ hst).2.2.2) r hr x hx⟩)
    (fun x hx => mkNames_var_unique (V := V) (off := off) hoksf hvs hstart hx) ?_
  intro ρ hρ hadm hall
  obtain ⟨hσC, hlen, hTC, htpk, htpk2, hge, hR⟩ := hrun hρ hadm hall
  have hst := hst0
  obtain ⟨hD, hdk, hXs, hXr⟩ := hstage _ _ _ hst
  have hlets := hR _ _ _ hst
  set Γ : Set (Obl S.voc) := {o | o ∈ letObls (S := S) (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators) tnf'.letNames} with hΓdef
  have hΓ : ∀ o ∈ Γ, ∃ x ∈ {x | x ∈ tnf'.letNames}, o.2.1 = (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators).ev ("Cau_" ++ x) ∨
      o.2.1 = (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators).ev ("Sup_" ++ x) := by
    intro o ho
    simp only [hΓdef, Set.mem_setOf_eq, letObls, cauObl, supObl, List.mem_flatMap, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at ho
    obtain ⟨x, hx, rfl | rfl⟩ := ho
    · exact ⟨x, hx, .inl rfl⟩
    · exact ⟨x, hx, .inr rfl⟩
  obtain ⟨-, hReord, hτ, hFr, hCmp, hiref, hSameI, hSame, -, hrows, hnum, hnumO⟩ :=
    c2_global (S := S) hord hnd hkept hid hid2 hcore hok0 hstep hoksf horders hcalls hoff hoffb hD hdk
      hvs hXs (B := stagesMax sg tnf') hfresh hσC T hTC hfn heq
  obtain ⟨hdpl, -, -, hhok0, ⟨lm0, hlmM, hlm0⟩, hmr0, hln, -, hlo, -, hrbo, hsr, hobr, hrbd, hnr, htr, -⟩ := hchk
  have hmr2 : tnf'.mainReplay = some ((b, allowTable, held), m, f, d) := hmr0.trans hmr
  -- the lets with a negative switch
  obtain ⟨hnMain, -, hnClean, hnInfo, -, -, -, -, hnNames⟩ := negOk_spec (compileFront_neg hcf hrv)
  obtain ⟨hnLets, hnNd, -⟩ := negNamesOk_spec hnNames
  have hitemD : ∀ n ∈ pg.items.map EF.Item.defName, ∀ a, a ≠ n →
      (mkNames (V := V) sf' off Ys fnOff).rel a ≠ (mkNames (V := V) sf' off Ys fnOff).rel n := by
    intro n hn a hne
    refine mkNames_rel_unique (V := V) (Xs := Ys) (D := (itemRelNames items ++ itemRelNames pg.items).filter
      (fun n => (sf'.numbers.find n).isNone)) hoksf hoff hoffb hD ?_ hne
    cases h : sf'.numbers.find n
    · exact .inr (List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_append_left _ hn), by simp [h]⟩)
    · exact .inl (by simp [h])
  have hkm : ∀ e df, AMap.find m e = some df → e ∈ tnf'.letNames := by
    intro e df h
    unfold EF.letsOrdered at hlo; rw [hmr2] at hlo; simp only [Bool.and_eq_true] at hlo
    have := List.all_eq_true.1 hlo.1 _ (amap_find_mem h)
    simpa using this
  have hEo : ∀ e ∈ φ.names, (∀ d ∈ lf.lets, (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators).ev d.name ≠ e) →
      ∀ o ∈ Γ, e ≠ o.2.1 := by
    intro e he _ o ho heq
    obtain ⟨n, hn, rfl⟩ := formula_names f0 hφ e he
    obtain ⟨x, hx, h1 | h1⟩ := hΓ o ho <;> rw [h1] at heq <;> have hc := List.all_eq_true.1 hapart n hn <;>
      simp only [Bool.or_eq_true, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    · have hne : EF.san n ≠ EF.san ("Cau_" ++ x) := by
        rcases hc with hc | hc
        · exact (oblNamesOk_apart hon (hln ▸ List.contains_iff_mem.1 hc) hx).1
        · exact (hc x (hln ▸ hx)).1
      exact mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).1 hne heq
    · have hne : EF.san n ≠ EF.san ("Sup_" ++ x) := by
        rcases hc with hc | hc
        · exact (oblNamesOk_apart hon (hln ▸ List.contains_iff_mem.1 hc) hx).2
        · exact (hc x (hln ▸ hx)).2
      exact mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).2 hne heq
  have H : Hyp (NegP (S := S) (liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)) (EF.negLets tnf')) Γ
      (liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)) m :=
    hyp_neg (by rw [liftN_strNames]; exact domOk_namesOf _ hfloat) (fun _ h => h) (hnMain _ _ _ _ hmr2) hnClean
      (fun e df h => List.mem_flatMap.2 ⟨e, hkm e df h, by simp [cauObl, supObl, liftN] <;> first | exact Or.inl rfl | exact Or.inr rfl | rfl | simp⟩)
      (fun e df h => List.mem_flatMap.2 ⟨e, hkm e df h, by simp [cauObl, supObl, liftN] <;> first | exact Or.inl rfl | exact Or.inr rfl | rfl | simp⟩)
  have hmemL : ∀ d ∈ lf.lets, d.name ∈ tnf'.letNames := by
    intro d hd
    obtain ⟨_, _, _, _, -, -, -, -, -, hl⟩ := linkOk_spec hlk
    obtain ⟨_, -, -, -, -, hm, -⟩ := hl d hd
    exact hln ▸ hm
  have hmean : ∀ d ∈ lf.lets, ∀ B, formula (liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)) d.body = some B →
      EF.letFuture tnf' d.name = false → ∀ sgn : Sign, (d.name, sgn == .minus) ∈ Efc.EF.letPols tnf →
      LetMeansFor (withObl (runStr (mkNames (V := V) sf' off Ys fnOff) sf' (pg.items.map EF.Item.defName) items
        (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall)) Γ) sgn ((strNames (mkNames (V := V) sf' off Ys fnOff) l.operators).ev d.name)
        (d.args.map ((liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)).var ·.1)) B := by
    intro d hd B hB hnf sgn hq
    exact let_means S table hok hA hp hk stable hflow hm
      (by rw [liftN_strNames]; exact domOk_namesOf _ hfloat) (by rw [liftN_strNames]; exact namesOf_compat _)
      (fun x => rfl) (by rw [liftN_strNames]; exact hCmp l.operators) hlk hlv hrv hdpl hhok0 hlmM hlm0 hmr0 hln hrbo hsr
      hnr htr hst hnd hnonlet hndp hFr hok0 hoksf
      (mkNames_agree (V := V) hoksf hnb hvs hcalls fun op p h => by obtain ⟨q, hq⟩ := h; exact hoksf.cmpNum op q p hq)
      hReord hrels hitems hwl hw hiref hSameI hrows hnum hτ (extItems_τ _ _ _) hordl hΓ
      (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).1 hne)
      (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).2 hne)
      (fun _ => rfl) (fun _ => rfl) hops (fun d hd tl htl => compileFront_agg hcf hrv hd htl) haggl htopl
      (fun n o hn ho i ds => (hnumO n o hn ho i ds).trans Iff.rfl)
      hd hB (fun x hx z hz e => hvar _ (((frontNames_lf hlf).2.1 d hd).1 x hx) _
        (((frontNames_lf hlf).2.1 d hd).1 z hz) e)
      (fun a ha y hy => mkNames_var_unique (V := V) (off := off) hoksf hvs (hargN d hd a ha) hy)
      (fun o ho e => by
        obtain ⟨x, hx, h1 | h1⟩ := hΓ o ho <;> rw [h1] at e
        · exact mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).1
            (oblNamesOk_apart hon (hmemL d hd) hx).1 e
        · exact mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).2
            (oblNamesOk_apart hon (hmemL d hd) hx).2 e) sgn hq
      (fun tl htl => by unfold EF.letFuture at hnf; rw [htl] at hnf; exact hnf)
  have hfutp : ∀ d ∈ lf.lets, ∀ B, formula (liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)) d.body = some B →
      EF.letFuture tnf' d.name = true →
      LetMeansFor (withObl (runStr (mkNames (V := V) sf' off Ys fnOff) sf' (pg.items.map EF.Item.defName) items
        (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall)) Γ) .plus ((strNames (mkNames (V := V) sf' off Ys fnOff) l.operators).ev d.name)
        (d.args.map ((liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)).var ·.1)) B ∧
      ∃ it ∈ items, it.defName = EF.san d.name := by
    intro d hd B hB hfx
    exact future_let_means S table hok hA hp hk stable hflow hm
      (by rw [liftN_strNames]; exact domOk_namesOf _ hfloat) (by rw [liftN_strNames]; exact namesOf_compat _)
      (fun x => rfl) (by rw [liftN_strNames]; exact hCmp l.operators) hlk hlv hrv hdpl hhok0 hlmM hlm0 hmr0 hln hrbo hsr
      hnr htr hst hnd hnonlet hndp hFr hok0 hoksf
      (mkNames_agree (V := V) hoksf hnb hvs hcalls fun op p h => by obtain ⟨q, hq⟩ := h; exact hoksf.cmpNum op q p hq)
      hReord hrels hitems hwl hw hiref hSameI hrows hnum hτ (extItems_τ _ _ _) hordl hΓ
      (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).1 hne)
      (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).2 hne)
      hd hB (fun a ha y hy => mkNames_var_unique (V := V) (off := off) hoksf hvs (hargN d hd a ha) hy) (.inl rfl)
      (fun o ho e => by
        obtain ⟨x, hx, h1 | h1⟩ := hΓ o ho <;> rw [h1] at e
        · exact mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).1
            (oblNamesOk_apart hon (hmemL d hd) hx).1 e
        · exact mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).2
            (oblNamesOk_apart hon (hmemL d hd) hx).2 e) hfx
  have hinjP : ∀ x ∈ EF.negLets tnf', ∀ a, a ≠ EF.san (x ++ "_pos") →
      (mkNames (V := V) sf' off Ys fnOff).rel a ≠ (mkNames (V := V) sf' off Ys fnOff).rel (EF.san (x ++ "_pos")) := fun x hx =>
    hitemD _ (by obtain ⟨-, -, -, -, h5, -⟩ := hnInfo x hx; exact h5)
  have hinjN : ∀ x ∈ EF.negLets tnf', ∀ a, a ≠ EF.san (x ++ "_neg") →
      (mkNames (V := V) sf' off Ys fnOff).rel a ≠ (mkNames (V := V) sf' off Ys fnOff).rel (EF.san (x ++ "_neg")) := fun x hx =>
    hitemD _ (by obtain ⟨-, -, -, -, -, h6⟩ := hnInfo x hx; exact h6)
  have hφP : ∀ e ∈ φ.names, ∀ x ∈ EF.negLets tnf', e ≠ (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators).ev (x ++ "_pos") := by
    intro e he x hx heq
    obtain ⟨n, hn, rfl⟩ := formula_names f0 hφ e he
    have hc := List.all_eq_true.1 (List.all_eq_true.1 hposA n hn) x hx
    simp only [bne_iff_ne, ne_eq] at hc
    exact hinjP x hx _ hc heq
  have hnegp : ∀ d ∈ lf.lets, ∀ B, formula (liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)) d.body = some B →
      d.name ∈ EF.negLets tnf' →
      LetMeansFor (withObl (runStr (mkNames (V := V) sf' off Ys fnOff) sf' (pg.items.map EF.Item.defName) items
        (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall)) Γ) .plus
        ((strNames (mkNames (V := V) sf' off Ys fnOff) l.operators).ev (d.name ++ "_neg"))
        (d.args.map ((liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)).var ·.1)) B := by
    intro d hd B hB hxn
    exact (future_let_means S table hok hA hp hk stable hflow hm
      (by rw [liftN_strNames]; exact domOk_namesOf _ hfloat) (by rw [liftN_strNames]; exact namesOf_compat _)
      (fun x => rfl) (by rw [liftN_strNames]; exact hCmp l.operators) hlk hlv hrv hdpl hhok0 hlmM hlm0 hmr0 hln hrbo hsr
      hnr htr hst hnd hnonlet hndp hFr hok0 hoksf
      (mkNames_agree (V := V) hoksf hnb hvs hcalls fun op p h => by obtain ⟨q, hq⟩ := h; exact hoksf.cmpNum op q p hq)
      hReord hrels hitems hwl hw hiref hSameI hrows hnum hτ (extItems_τ _ _ _) hordl hΓ
      (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).1 hne)
      (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).2 hne)
      hd hB (fun a ha y hy => mkNames_var_unique (V := V) (off := off) hoksf hvs (hargN d hd a ha) hy) (.inr ⟨rfl, fun tl htl => ⟨negLets_some hxn htl, by obtain ⟨tl', htl', -, hb, -⟩ := hnInfo _ hxn; rw [htl] at htl'; cases htl'; exact hb⟩⟩)
      (fun o ho => Future.ev_not_obl (by rw [liftN_strNames]; exact namesOf_compat _) (hinjN _ hxn)
        (hnLets _ hxn).2.2.2.1 (hnLets _ hxn).2.2.2.2 ho) (by
        obtain ⟨tl', htl', hft, -⟩ := hnInfo _ hxn; unfold EF.letFuture; rw [htl']; exact hft)).1
  have hinjF : ∀ d ∈ lf.lets, ∀ B : UFormula S.voc, formula (liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)) d.body = some B →
      EF.letFuture tnf' d.name = true → ∀ a, a ≠ EF.san d.name →
        (mkNames (V := V) sf' off Ys fnOff).rel a ≠ (mkNames (V := V) sf' off Ys fnOff).rel (EF.san d.name) := by
    intro d hd B hB hfx a hne
    obtain ⟨-, it, hit, hdn⟩ := hfutp d hd B hB hfx
    refine mkNames_rel_unique (V := V) (Xs := Ys) (D := (itemRelNames items ++ itemRelNames pg.items).filter
      (fun n => (sf'.numbers.find n).isNone)) hoksf hoff hoffb hD ?_ hne
    cases h : sf'.numbers.find (EF.san d.name)
    · refine .inr (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_left _ ?_), by simp [h]⟩)
      exact List.mem_map.2 ⟨it, hit, hdn⟩
    · exact .inl (by simp [h])
  refine ⟨runStr _ sf' (pg.items.map EF.Item.defName) _ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall),
    unord (ordE sf') (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall), Γ, NegP (S := S) (liftN (strNames (mkNames (V := V) sf' off Ys fnOff) l.operators)) (EF.negLets tnf'),
    fun items perClause known hst' => ?_, hCmp l.operators, fun _ => Iff.rfl, ?_, hΓ,
    (fun x hx => List.mem_flatMap.2 ⟨x, hx, by simp [cauObl, supObl] <;> first | exact Or.inl rfl | exact Or.inr rfl | rfl | simp⟩), ?_, ?_, hSame, fun hU i => by
      exact ⟨(_, _), (hnum "_tp" htpn htpo i (_, _) rfl).1 (htpk2 hU i), rfl, rfl⟩, fun n hs hno i ev he => (hnum n hs hno i ev he),
    H, ?_, fun i ev he hnl hnl' => by
      obtain ⟨n, hn1, hn2, hn3⟩ := hevn _ he hnl hnl'
      exact (hnum n hn1 hn2 i ev hn3).symm, fun e he hn _ => hEo e he hn, rfl, hlets, hinjP, hinjN, hφP, hnegp, hinjF, fun d hd B hB hfx => (hfutp d hd B hB hfx).1,
      fun d hd B hB hnf => ⟨fun hq => hmean d hd B hB hnf .minus hq, fun hq => hmean d hd B hB hnf .plus hq⟩⟩
  · rw [hst] at hst'; cases hst'
    exact fun a0 ha hn i => hrows a0 ha hn i
  · -- the excuses of held lets: `hexd_of`, with the held table of `held_prov`
    intro s0' ctx' m' e hh lfe rd cr hok0' hstep' hits hH he hc hro hER
    rcases ctx' with ⟨sg', b', at'', held'⟩
    simp only at hH
    subst held'
    have hER' := hER _ _ _ hst
    obtain ⟨cl, hcl, hecl, trig, labelOf, r, -, hr, hrr, hrd⟩ := hER'
    have hso : sf'.orders = s0'.orders := (hstep' hok0').2.2
    have horders' : ∀ n o, sf'.orders.find n = some o → (sf'.numbers.find n).isSome :=
      fun n o h => (horders n o h).1
    have hrel := ordE_rel (V := V) (fnOff := fnOff) (Xs := Ys) hoksf hoff hoffb horders'
    have hcmp := ordE_cmp (V := V) (fnOff := fnOff) (Xs := Ys) hoksf hoff hoffb horders' fun op => by
      cases h : sf'.orders.find (Load.cmpName op) with
      | none => rfl
      | some o => exact absurd (horders _ _ h).2 (by cases op <;> decide)
    have htpE : ∀ i (ev : Draft.REv S.voc), ev.1 = (mkNames (V := V) sf' off Ys fnOff).rel "_tp" →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔
          ev ∈ (unord (ordE sf') (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall)).D i) :=
      fun i ev he => (unord_mem_none (by rw [he, hrel, htpo]) i).symm
    have hhok := hhok0; have hlm := hlm0; have hmr' := hmr0
    have hmr2 : tnf'.mainReplay = some ((b, allowTable, held), m, f, d) := hmr' ▸ hmr
    rw [hmr] at hlm
    obtain ⟨hndh, -⟩ := heldNamesOk_spec hhok hmr2
    intro er
    exact hexd_of S table hok hA hp hk hm (by rw [liftN_strNames]; exact domOk_namesOf _ hfloat) identVar_liftN
      (by rw [liftN_strNames]; exact namesOf_compat _) (hCmp l.operators)
      ((extItems_τ _ _ _).trans hτ.symm) hok0' hoksf
      (mkNames_agree (V := V) hoksf hnb hvs hcalls fun op p h => by obtain ⟨q, hq⟩ := h; exact hoksf.cmpNum op q p hq)
      hso hrel hcmp (by rw [← hso, (hstep hok0).2.2]; exact hReord)
      (fun i ev he => (hnum "_tp" htpn htpo i ev he).symm.trans (htpE i ev he))
      (fun i r hr => (htpE i (_, r) rfl).2 hr) (fun k r hr => htpk k r hr) hge hΓ
      (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).1 hne)
      (fun a x hx hne => mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO (hnumCS x hx).2 hne)
      he hc (fun x hx => (heldArgs_mem (compile_reserved hcomp).2.2.1 hcl hecl he x hx).1) hr hrr hro
      (hSame rd hrd) hndh
      (held_prov S table hok hA hp hk hst hhok hmr2 hlm hnd hiref hnonlet hndp hits hSameI hoksf hwl hw
        (mkNames_agree (V := V) hoksf hnb hvs hcalls fun op p h => by obtain ⟨q, hq⟩ := h; exact hoksf.cmpNum op q p hq)
        hcl hecl he)
  · -- a request's rows: none if no effect raises it; else its name is numbered, and they are the engine's
    intro o ho i ds hds
    obtain ⟨x, hx, bx, rfl⟩ := mem_letObls (S := S) ho
    by_cases hrs : Raised tnf' x bx
    · obtain ⟨h1, h2⟩ := raised_num (S := S) hcomp hL hsf hst
        (N0 := (items.flatMap itemNames) ++ (pc0.flatten.map (EF.guardObligation known0)).flatMap fun r => ruleOut r ++ hostVars r.trigger)
        (fun it hit x hx => List.mem_append_left _ (List.mem_flatMap.2 ⟨it, hit, hx⟩))
        (fun r hr => ⟨fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_left _ hx⟩),
          fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_right _ hx⟩)⟩)
        (mkNames_namesInj (V := V) (off := off) (fnOff := fnOff) hoksf hvs fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨it, hit, hx⟩ := List.mem_flatMap.1 hx; exact hXs it hit x hx
          · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx; exact hXr r hr x hx) hrows hrs
      exact hlen i _ _ ((hnum _ h1 h2 i _ rfl).2 hds)
    · refine absurd hds ?_
      have := hlets x hx bx hrs i ds
      cases bx <;> exact this
  · rw [(hstep hok0).2.2]; exact hReord
  · rw [runStr, extItems_τ]; exact hτ.symm

end main

end EnfflashVerified
