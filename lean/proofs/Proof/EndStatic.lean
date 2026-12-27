/-
  **The end theorem with the static facts of the loader checked** (`readback_sound_static`):
  `readback_sound_c2` with the numbering of the extra names (`staticOff`, `staticYs`) given
  explicitly and its static hypotheses discharged by `StaticCheck.staticOk` (`static_facts`).
  What remains of the loader is the arity under `S` of the lets compression drops (`hιD`).
-/
import Proof.EndC2
import Proof.Static.Facts
import Proof.Never.Never
import Proof.Run.Bound
import Proof.Run.Tp
import Proof.Run.Cmp
import Proof.Run.TabRB
import Proof.Names.Names
import Proof.Run.Arity

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace
  Logic LoadProof Front StaticFacts
open EnfflashCore.Ext

variable {V : Type} [Vals V]

theorem raisedB_raised {tnf : Efc.Enf.TNFormula} {x : String} {b : Bool} (h : Never.raisedB tnf x b = true) :
    Raised tnf x b := by
  unfold Never.raisedB at h
  obtain ⟨c, hc, h⟩ := List.any_eq_true.1 h
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  revert h
  cases hn : EF.effRuleName? e with
  | none => simp
  | some n => intro h; exact ⟨c, hc, e, he, n, hn, by simpa [Never.oblName] using h⟩

section main
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

variable (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
  (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
  (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
  (hι : Typed S l) {Cau Sup : Set U32} (hcs : CauSup l Cau Sup)
include hok hA hp hk hflow hstab hι hcs

/-- **The program loaded is a sound enforcer of the formula given**, its static loader facts checked. -/
theorem readback_sound_static (hr : Efc.Check.ruleOk l = true) (hm : Efc.Check.meaningOk l = true) (Adm : Paper.Trace S.voc.toSignature → Prop)
    {N : Names String V} {fs : Bool} {f0 : Efc.TyFormula} {tnf : Efc.Enf.TNFormula}
    {sg : Efc.Sig} {lf : Efc.LFormula Efc.TVar} (hlf : Efc.lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf)
    {py : Option String} {tnf' : Efc.Enf.TNFormula} {pg : Efc.EF.Program}
    (hcf : Efc.EF.compileFront sg py lf tnf = .ok pg) (hrv : EF.revalidate sg tnf true = .ok tnf')
    {b : Span} {allowTable : Bool} {held : List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, allowTable, held), m, f, d))
    {φ : UFormula S.voc} (hφ : formula (liftN N) f0 = some φ)
    (harl : ∀ d ∈ lf.lets, S.voc.ι (N.ev d.name) = d.args.length)
    (hLN : ∀ d ∈ lf.lets, N.ev d.name ∉ Cau)
    (hAdm : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ d ∈ lf.lets, ev.e ≠ N.ev d.name)
    (hinl : ∀ p ∈ Efc.frontLets false f0 (sg.usedNames f0), S.voc.ι (N.ev p.1) = p.2)
    (hfun : ∀ p ∈ Efc.frontFuns false f0 (sg.usedNames f0), S.voc.ιF (N.fn p.1) = p.2)
    (hLNi : ∀ p ∈ Efc.frontLets false f0 (sg.usedNames f0), N.ev p.1 ∉ Cau)
    (hAdmi : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ p ∈ Efc.frontLets false f0 (sg.usedNames f0), ev.e ≠ N.ev p.1)
    {M : EFNames V} (hF : FunTyped S l) (hfloat : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b)
    (hNM : N = strNames M l.operators)
    (hops : ∀ k k' : U32, l.operators[k.val]? = l.operators[k'.val]? → (l.operators[k.val]?).isSome →
      S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k'))
    (har : ∀ x ∈ tnf'.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (har' : ∀ x ∈ tnf'.letNames, S.voc.ι (N.ev ("Sup_" ++ x)) = S.voc.ι (N.ev x))
    (hextra : EF.extraOk lf tnf' = true)
    (hL : Load.load pg = .ok l) {sf : Load.St} (hsf : (Load.loadGo pg).run {} = .ok (l, sf))
    (hstatic : StaticCheck.staticOk sf l pg sg tnf' lf f0 fs = true)
    (hnameOk : NameCheck.nameOk sf l sg pg lf f0 tnf tnf' (Efc.frontNames false f0 (sg.usedNames f0)) fs = true)
    (hιD : ∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
      ∀ a, Dropped (pg.items.map EF.Item.defName) items a →
        S.voc.ι (toU32 (StaticCheck.staticOff sf sg tnf' pg f0 a.name)) = a.params.length)
    {fnOff : String → ℕ} (hM : M = mkNames (V := V) sf (StaticCheck.staticOff sf sg tnf' pg f0) (StaticCheck.staticYs sf sg tnf' lf f0) fnOff)
    
    
    
    
    
    
    (hw : l.windows.mapM liftWindow = some ws)
    
    
    
    (T : EF.Cmp → V → V → Prop) (heq : ∀ x y, T .eq x y ↔ x = y)
    (hfn : ∀ op x y (v : Val S.voc), T op x y ↔
      Term.eval v (.app (M.fn (opFn op)) [.const x, .const y]) = some (M.val (EF.domToEf (.int 1))))
    (hnever : Never.neverOk sf l sg tnf' = true) (hnamesOk : RunCheck.namesOk l = true)
    (hAdmN : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ev.e.val < l.rels.length)
    (hcmps : RunCheck.cmpsOk sf l = true) (hchecks : RunCheck.checksOk l = true)
    (hTest : ∀ (f' : U32) op, l.tests[f'.val]? = some op → ∀ ds, ds ∈ S.test f' ↔ ∃ x y, ds = [x, y] ∧ T op x y)
    (hιC : ∀ (p : U32) f, l.rels[p.val]? = some (.check f) → S.voc.ι p = 2)
    (hιT : ∀ (p : U32) args c, l.rels[p.val]? = some (.test args c) → S.voc.ι p = args.length)
    (htpA : RunCheck.tpArOk l = true)
    (hAdmC : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ f, l.rels[ev.e.val]? ≠ some (.check f))
    (hTpv : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤), Adm ρ →
      ∀ (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)) a b,
      τI (readback S l prog kinds ws tpv) Cau Sup hρ hall a = τI (readback S l prog kinds ws tpv) Cau Sup hρ hall b → T .ge (tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall a)) (tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall b)) → b ≤ a)
    (htpOk : RunCheck.tpOk sf l tnf' = true) (hAdmT : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ev.e ≠ M.rel "_tp")
    (hAdmO : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ x ∈ tnf'.letNames, ∀ b : Bool,
      ev.e ≠ M.rel (Never.oblName x b))
    -- the names of the fresh variables of the lets' clauses and of the lets' parameters are
    -- numbered; the obligations are those of lets
    (hapart : EF.evsApart f0 tnf = true) (hposA : EF.posApart f0 tnf' = true)
    
    
 :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11, -, h13, h14⟩ := static_facts hstatic
  have hev' : StaticCheck.eventsOk sf sg lf f0 fs = true := by
    unfold StaticCheck.staticOk at hstatic; simp only [Bool.and_eq_true] at hstatic; exact hstatic.1.1.1.2
  obtain ⟨s0, sf', -, -, hoksf, hrels, -, -, -, -, -, -, -, -, -, hrun'⟩ := load_full hL
  have hsf' : sf' = sf := by rw [hsf] at hrun'; cases hrun'; rfl
  subst hsf'
  simp only [NameCheck.nameOk, Bool.and_eq_true] at hnameOk
  obtain ⟨⟨⟨⟨hsan1, hsan2⟩, hnum⟩, hplain⟩, hipols⟩ := hnameOk
  have hpi : ∀ p ∈ Efc.frontLetsAt fs false f0 (sg.usedNames f0), p.1 ∈ lf.lets.map (·.name) ∨
      p.1 ∉ (Efc.EF.letPols tnf).map (·.1) := by
    intro p hp
    have := List.all_eq_true.1 hipols p (Front.frontLetsAt_sub p hp)
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at this
    rcases this with ⟨d, hd, hde⟩ | h
    · exact .inl (List.mem_map.2 ⟨d, hd, hde⟩)
    · refine .inr fun hm => ?_
      simp only [Bool.not_eq_true'] at h
      rw [List.contains_iff_mem.2 hm] at h; cases h
  have hvar0 : Front.VarInj N {x | x ∈ (Efc.frontNames false f0 (sg.usedNames f0)).1} := by
    subst hNM hM
    exact names_var hoksf h5 (fun x hx => mem_ys (mem_cand_front hx)) hsan1
  have hvar : Front.VarInj N {x | x ∈ (Efc.frontNamesAt fs false f0 (sg.usedNames f0)).1} := fun x hx y hy e =>
    hvar0 x (Front.frontNamesAt_sub.1 x hx) y (Front.frontNamesAt_sub.1 y hy) e
  have hev : EvInj N {e | e ∈ (Efc.frontNamesAt fs false f0 (sg.usedNames f0)).2 ∨ e ∈ (Efc.EF.letPols tnf).map (·.1)} := by
    subst hNM hM
    refine EvInj.mono (names_ev hoksf h3 h4 h10 (fun e he => ?_) hsan2)
      (fun e he => List.mem_append.2 (he.imp_left (Front.frontNamesAt_sub.2 e)))
    have := List.all_eq_true.1 hnum e he
    simp only [Bool.or_eq_true, List.contains_iff_mem] at this
    exact this
  have hn : ∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → (∀ p ∈ Efc.frontLetsAt fs false f0 (sg.usedNames f0), N.ev p.1 ≠ e) →
      e ∈ plainEvents (readback S l prog kinds ws tpv) := by
    intro e he hne hne'
    obtain ⟨n0, hn0, rfl⟩ := formula_names f0 hφ e he
    have h := List.all_eq_true.1 hplain n0 hn0
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
    rcases h with (⟨d, hd, hdn⟩ | ⟨p, hp, hpn⟩) | h
    · exact absurd (by rw [hdn]; rfl) (hne d hd)
    · exact absurd (by rw [hpn]; rfl) (hne' p hp)
    · cases hq : sf'.numbers.find (EF.san n0) with
      | none => rw [hq] at h; cases h
      | some q =>
      rw [hq] at h
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨hdefs, hkind⟩, htp⟩ := h
      have hval : (N.ev n0).val = q := by
        rw [hNM, hM]; show (toU32 (numOfF _ _ _)).val = q
        simp only [numOfF, hq]; exact toU32_val (by have := num_lt hoksf hq; have := h3 ""; have := h4 ""; omega)
      exact plain_num S table hok hA hp hk hval (fun d hd e => hdefs d hd e) hkind htp
  refine readback_sound_c2 S table hok hA hp hk stable hflow O hstab hι hcs hr hm Adm hvar hev hlf hcf hrv hmr hφ
    harl hn hLN hAdm (fun p hp => hinl p (Front.frontLetsAt_sub p hp)) (fun p hp => hfun p (Front.frontFunsAt_sub p hp)) hpi
    (fun p hp => hLNi p (Front.frontLetsAt_sub p hp)) (fun ρ hρ k ev hev p hp => hAdmi ρ hρ k ev hev p (Front.frontLetsAt_sub p hp))
    (fun hρ _ hall => readback_arity S table hok hA hp hk hι hchecks htpA hTest hιC hιT hρ hall) hF hfloat hNM hops har har' hextra hL hsf hM h1 h2 h3 h4 h5 h6 h7 h8
    (by subst hNM hM; exact static_events (Ys := StaticCheck.staticYs sf' sg tnf' lf f0) hev' (fun x => rfl) hφ) hw h10 h11 (static_stage hstatic hιD)
    T heq hfn ?_ hapart hposA h13 h14
  intro ρ hρ hadm hall
  have harT := readback_tables_ar S table hok hA hp hk hι hchecks hTest hιC hρ hall
  have hσC : ∀ i, ∀ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e.val < sf'.names.size := by
    intro i ev hev
    have := os_lt S table hok hA hp hk hnamesOk hρ hall (hAdmN ρ hadm) i ev hev
    rw [hrels, Array.length_toList, ← hoksf.names] at this
    exact this
  have hsz : sf'.names.size < 2 ^ 32 := lt_of_le_of_lt (h3 "") (h4 "")
  have hcmpP : ∀ op, ∃ f, l.rels[(M.cmp op).val]? = some (.check f) ∧ l.tests[f]? = some op ∧
      l.names[(M.cmp op).val]? = some (Load.cmpName op) := by
    intro op
    have hc : RunCheck.cmpOk sf' l op = true := by
      unfold RunCheck.cmpsOk at hcmps
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hcmps
      cases op
      · exact hcmps.1
      · exact hcmps.2.1
      · exact hcmps.2.2.1
      · exact hcmps.2.2.2.1
      · exact hcmps.2.2.2.2.1
      · exact hcmps.2.2.2.2.2
    unfold RunCheck.cmpOk at hc
    cases hp0 : sf'.numbers.find (Load.cmpName op) with
    | none => rw [hp0] at hc; cases hc
    | some p0 =>
    rw [hp0] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hrel, hnm⟩ := hc
    have hpk : (M.cmp op).val = p0 := by
      rw [hM]; simp only [mkNames, numOfF, hp0]; exact toU32_val (by have := num_lt hoksf hp0; omega)
    cases hr0 : l.rels[p0]? with
    | none => rw [hr0] at hrel; cases hrel
    | some r0 =>
    rw [hr0] at hrel
    cases r0 with
    | rows _ _ => cases hrel
    | test _ _ => cases hrel
    | check f =>
    simp only at hrel
    exact ⟨f, by rw [hpk]; exact hr0, opt_cmp_beq hrel, by rw [hpk]; exact beq_iff_eq.1 hnm⟩
  have hTC : ∀ op i ds, (∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i,
      ev.e = M.cmp op ∧ ev.args = ds) ↔ ∃ x y, ds = [x, y] ∧ T op x y := by
    intro op i ds
    obtain ⟨f, hr0, htf, hnm⟩ := hcmpP op
    exact cmp_rows S table hok hA hp hk hρ hall (p := M.cmp op) (f := f) hr0
      (fun f' hf' ds => hTest f' op (by rw [hf']; exact htf) ds)
      (fun ds ⟨x, y, hds, _⟩ => by rw [hds, hιC _ f hr0]; rfl)
      (fun n hn => by rw [hnm] at hn; cases hn; cases op <;> decide)
      (fun m ev hm he => hAdmC ρ hadm m ev hm f (by rw [he]; exact hr0)) i ds
  have hge : ∀ n t a' b', τI (readback S l prog kinds ws tpv) Cau Sup hρ hall a' = τI (readback S l prog kinds ws tpv) Cau Sup hρ hall b' → [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall a'), tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall b')] ∈ Ext.tablesAt (readback S l prog kinds ws tpv)
      (TI _ Cau Sup hρ hall n) t (M.cmp .ge) → b' ≤ a' := by
    intro n t a' b' hτ hr
    obtain ⟨f, hr0, htf, -⟩ := hcmpP .ge
    obtain ⟨x, y, hxy, hT⟩ := cmp_tables S table hok hA hp hk (p := M.cmp .ge) hr0
      (fun f' hf' ds => hTest f' .ge (by rw [hf']; exact htf) ds) _ t _ hr
    simp only [List.cons.injEq, and_true] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    exact hTpv hρ hadm hall a' b' hτ hT
  have htp' := htpOk
  unfold RunCheck.tpOk at htp'
  cases hk0 : sf'.numbers.find "_tp" with
  | none => rw [hk0] at htp'; cases htp'
  | some k0 =>
  rw [hk0] at htp'
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at htp'
  obtain ⟨⟨hfree, hname⟩, hbu⟩ := htp'
  have hpk : (M.rel "_tp").val = k0 := by
    rw [hM]; simp only [mkNames, numOfF, hk0]; exact toU32_val (by have := num_lt hoksf hk0; omega)
  have htr := tp_rows S table hok hA hp hk hι hρ hall hpk hfree hname (hAdmT ρ hadm)
  refine ⟨hσC, hTC, harT, htr.1, fun hU => htr.2 (by
      rcases hbu with h | h
      · rw [tpUsed_b hU] at h; cases h
      · exact h), hge, fun items perClause known hst x hx b hnr => ?_⟩
  have hnv := List.all_eq_true.1 hnever x hx
  have hb := List.all_eq_true.1 hnv b (by cases b <;> simp)
  have hrb : Never.raisedB tnf' x b = false := by
    cases h : Never.raisedB tnf' x b
    · rfl
    · exact absurd (raisedB_raised h) hnr
  rw [hrb, Bool.false_or] at hb
  rintro i ds ⟨ev, hev, he, -⟩
  have hn' : (if b then cauObl (S := S) N x else supObl N x).2.1 = M.rel (Never.oblName x b) := by
    subst hNM; cases b <;> rfl
  rw [hn'] at he
  exact never_asked S table hok hA hp hk hoksf hM h3 h4 h10
    (by cases b <;> simp only [Never.oblName, if_true, if_false, Bool.false_eq_true] <;>
      first | exact (h11 x hx).1 | exact (h11 x hx).2)
    hb hst _ _ hρ hall hσC (fun m ev hm => hAdmO ρ hadm m ev hm x hx b) i ev hev he

end main

end EnfflashVerified
