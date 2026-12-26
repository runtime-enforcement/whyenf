/-
  **`prev` tables mean their bodies**, as `once` tables do: the kept table means its switch
  (`kept_prev_means`, from `KeptPrev.lean`), the switch means the body (`prev_let_body_means`,
  from `PrevTable.lean`), and the compiler's facts give both (`prev_let_compiled`).
-/
import Proof.Compiler.LetAssembly
import Proof.Compiler.KeptPrev

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace Front

variable {V : Type} [Vals V]

/-- **A lagged table of the program is loaded as a lagged definition**. -/
theorem lagged_loaded {s0 sf : Load.St} {pg : EF.Program} {l : Efc.Core.Loaded}
    (hitems : ∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, LoadProof.DefOf s0 sf it d) ∨ LoadProof.FilterOf s0 sf it)
    {d' : EF.TableDef} (hd : EF.Item.table d' ∈ pg.items) (hlag : d'.lagged = true) :
    ∃ p cols a b add, Efc.Core.Def.lagged p cols a b add ∈ l.prog.defs ∧
      LoadProof.DefOf s0 sf (.table d') (.lagged p cols a b add) := by
  rcases hitems _ hd with ⟨d, hdm, hdef⟩ | hf
  · cases d with
    | lagged p cols a b add => exact ⟨p, cols, a, b, add, hdm, hdef⟩
    | table => simp [LoadProof.DefOf, hlag] at hdef
    | _ => simp [LoadProof.DefOf] at hdef
  · simp [LoadProof.FilterOf] at hf


section
variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **A kept `prev` table means its switch**, in the direction of its obligation. -/
theorem kept_prev_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {iv : Efc.Interval} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) ((Enf.Switch.prev iv t).toFormula true)) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ zs.map N.var)
    (hzs : ∀ z ∈ zs, z ∈ (Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x))
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    {d0 d' : EF.TableDef} (hkind : KindOf sg letMap args false false false (.prev iv t) (.table d0))
    (hname : d0.name = EF.san x)
    (sgn : Sign) (hsupp : sgn = .minus → EF.tableExact (.prev iv t) = true ∧ EF.tableBinds args (.prev iv t) = true)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {a : ℕ} {b : Option ℕ} {add : Efc.Core.Clause}
    (hd : Efc.Core.Def.lagged p cols a b add ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.lagged p cols a b add))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) body := by
  obtain ⟨-, -, hw0, hcolsd, hta⟩ := hkind
  cases sgn with
  | plus =>
    exact kept_prev_switch_plus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hb hdisj hta
      hw0 hcolsd hname href hok0 hoksf hAg hR hd hdef hS hτ hτA hΓ hinj hinj' hev
  | minus =>
    obtain ⟨hx, hbinds⟩ := hsupp rfl
    simp only [EF.tableExact, Bool.and_eq_true] at hx
    exact kept_prev_switch_minus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hb hzs hta
      hx.1 hx.2 hbinds hφf hw0 hcolsd hname href hok0 hoksf hAg hR hd hdef hS hτ hτA hΓ hinj hinj' hev hxo


/-- **A `prev` table means its body** (`kept_prev_means`, then `prev_switch_body_*`), where its
    switch is replayed from the body `fb` (`rebuildTable_prev`). -/
theorem prev_let_body_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {x : String} {iv : Efc.Interval}
    {args : List (Efc.TVar × Option Efc.Ty)}
    {fb : Enf.TF} {Bd : UFormula S.voc} (hf : formula N fb = some Bd)
    (hfvb : Bd.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists fb).1.map N.var)
    (dd : S.voc.𝔻) {ctx : Enf.Ctx} {mm : Enf.LetMap}
    {i0 : Efc.Interval} {f : Enf.TF} (hst : (Enf.stripExists fb).form = .prev i0 f) (hokf : Ok (S := S) N f)
    {t : Efc.Enf.Trigger} (hn : Enf.normalizeTrigger ctx mm none (Enf.Trigger.make f) true = .possible [t])
    (hiv : iv = i0)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    {d0 d' : EF.TableDef} (hkind : KindOf sg letMap args false false false (.prev iv t) (.table d0))
    (hname : d0.name = EF.san x)
    (sgn : Sign) (hsupp : sgn = .minus → EF.tableExact (.prev iv t) = true ∧ EF.tableBinds args (.prev iv t) = true)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {a : ℕ} {b : Option ℕ} {add : Efc.Core.Clause}
    (hd : Efc.Core.Def.lagged p cols a b add ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.lagged p cols a b add))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) Bd := by
  subst hiv
  have hok0' : TOk (S := S) N (Enf.Trigger.make f) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, -⟩ := normalize_iff hN hok0' hn
  obtain ⟨φf, hφf⟩ := htok.2.2
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨φ0, hφ0, -⟩ := strip_sat_total (S := S) (N := N) fb hf
  obtain ⟨I, -, hI, -, -⟩ := strip_prev hst hφ0
  have hβ2 : formula (S := S) N ((Enf.Switch.prev iv t).toFormula true) = some (UFormula.prev I β) := by
    simp [Enf.Switch.toFormula, Efc.Enf.mkF, formula, form, hI, hβ]
  obtain ⟨bsw, hb, -⟩ := existsFold_sat (S := S) (N := N)
    ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)) _ hβ2
  have hsw := kept_prev_means S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hb hdisj
    (fun z hz => hz) hφf hkind hname sgn hsupp href hok0 hoksf hAg hR hd hdef hS hτ hτA hΓ hinj hinj' hev hxo
  cases sgn with
  | plus => exact prev_switch_body_plus hN hf hst hokf hn hb hfvb hdisjb dd hsw
  | minus =>
    have hbinds := (hsupp rfl).2
    simp only [EF.tableBinds] at hbinds
    exact prev_switch_body_minus hN hf hst hokf hn hb hdisj hbinds hid dd hsw


end

/-- A `prev` table after `rebuildTable` with an obligation: its switch is the past-only
    normalized trigger of the `prev` of its replayed body. -/
theorem rebuildTable_prev_obl {sg : Efc.Sig} {reps : List Enf.NowReplay} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps true tl = .ok tl') {iv : Efc.Interval} {t : Enf.Trigger}
    (hs : tl'.switchPos = some (.prev iv t)) :
    ∃ b allowTable held m vs body f, AMap.find reps tl.name = some ((b, allowTable, held), m, vs, body) ∧
      (Enf.stripExists body).form = .prev iv f ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) true = .possible [t] ∧
      tl'.name = tl.name ∧ tl'.args = tl.args := by
  cases hs0 : tl.switchPos with
  | none => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0])] at hs; rw [hs0] at hs; cases hs
  | some sw =>
    cases sw with
    | prev i0 t0 =>
      rcases rebuildTable_prev h hs0 with ⟨b, a, hd, m, vs, body, i, f, tr, f', hf, hst, hn, hp, hmp, rfl⟩ |
        ⟨-, h', -⟩
      · simp only [Option.some.injEq, Enf.Switch.prev.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [makePastOnly_past _ (hp rfl)] at hmp
        cases hmp
        exact ⟨b, a, hd, m, vs, body, f, hf, hst, hn, rfl, rfl⟩
      · cases h'
    | since i0 l0 r0 =>
      rcases rebuildTable_since h hs0 with hx | ⟨-, h', -⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2.2.2] at hs; simp at hs
      · cases h'
    | once i0 t0 =>
      rcases rebuildTable_once h hs0 with hx | ⟨-, h', -⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2] at hs; simp at hs
      · cases h'
    | _ => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0]), hs0] at hs; cases hs


section
variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names String V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **A `prev` table of the formula means its body**, from the compiler's facts about it. -/
theorem prev_let_compiled (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk (liftN N)) (hC : Compat M (liftN N)) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M (liftN N) σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {d : Efc.LetDef TVar} {B : UFormula S.voc} (hBd : formula (liftN N) d.body = some B) (hdp : d.body.plain = true ∨ d.body.aggPlain = true)
    (hun : ∀ a ∈ d.args, ∀ y : String, EF.san y ≠ EF.san a.1.1 → N.var y ≠ N.var a.1.1)
    {treps reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool} {tl0 tl1 tl : Enf.TLet}
    (hrt : EF.rebuildTable sg treps true tl0 = .ok tl1)
    (hrb : EF.rebuildNow sg reps caused suppressed tl1 true need needMinus needPlus = .ok tl)
    (hrep : ∀ r, AMap.find treps tl0.name = some r → ∃ g : Enf.TF, F.beq d.body g = true ∧ g.plain = true ∧
      F.beq g r.2.2.2 = true ∧ (Enf.stripExists r.2.2.2).plain = true ∧ EF.letVarsOne d.args r.2.2.2 tl = true)
    (hargs : tl0.args = d.args)
    {label : Option String} {n n' : ℕ} {d0 : EF.TableDef}
    {iv : Efc.Interval} {t : Enf.Trigger} (hsw : tl.switchPos = some (.prev iv t))
    (hres : EF.trigNamesOk true t = true)
    (hrun : (EF.compileLet sg letMap d.name label tl.args tl.forceFilter tl.probeFilter (.prev iv t) false
      tl.exactClause).run n = .ok (.table d0, n'))
    (sgn : Sign) (hsm : sgn = .minus → needMinus tl1.name = true)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {d' : EF.TableDef} (href : ItemRef M σA (.table d0) (.table d'))
    {p : ℕ} {cols : List ℕ} {a : ℕ} {b : Option ℕ} {add : Efc.Core.Clause}
    (hd : Efc.Core.Def.lagged p cols a b add ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.lagged p cols a b add))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev d.name →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev d.name ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev d.name) (d.args.map fun a => (liftN N).var a.1) B := by
  obtain ⟨hnm1, hag1, hs1, hex1, -⟩ := rebuildNow_table hrb hsw (fun _ h => by cases h)
  obtain ⟨b, a, held, m, vs, fb, f, hf, hst, hn, hnm0, hag0⟩ := rebuildTable_prev_obl hrt hs1
  obtain ⟨g, hg1, hgp, hg2, hsp0, hlv⟩ := hrep _ hf
  simp only at hg2 hsp0 hlv
  have hfb : formula (S := S) (liftN N) fb = some B := by
    rw [← formula_beq hN g fb hg2 hgp, ← formula_beq_body hN hg1 hdp, hBd]
  obtain ⟨φ0, hφ0, -⟩ := strip_sat_total (S := S) (N := liftN N) fb hfb
  obtain ⟨I, φf, -, hφf, -⟩ := strip_prev hst hφ0
  have hokf : Ok (S := S) (liftN N) f := ⟨by
    have h := hsp0
    rcases hs : Enf.stripExists fb with ⟨fm, u⟩
    rw [hs] at h hst
    change fm = _ at hst; subst hst; simpa [Efc.F.plain, Efc.Form.plain] using h,
    φf, hφf⟩
  obtain ⟨hv1, hv2, hv3, -⟩ := letVarsOne_spec hlv
  have htargs : tl.args = d.args := hag1.trans (hag0.trans hargs)
  rw [htargs] at hrun
  have hkind := compileLet_kind hrun
  have hname := compileLet_name hrun
  simp only [EF.Item.defName] at hname
  exact prev_let_body_means S table hok hA hp hk stable hflow hm hAr hN (fun x y e => by
      show N.var x.1 = N.var y.1; rw [e]) hC hσ hfb (fv_args hfb hv1) (args_disj hun hv2)
    (Classical.arbitrary _) hst hokf hn rfl (fun n hn => trigNamesOk_spec hres n hn)
    (closed_disj hun (hv3 _ (.inr (.inr ⟨iv, hsw⟩)))) (sg := sg) (letMap := letMap)
    (by unfold KindOf at hkind ⊢; exact hkind) hname sgn
    (fun hs => by have := hex1 (.inr (hsm hs)); rwa [hag0, hargs] at this)
    href hok0 hoksf hAg hR hd hdef hS hτ hτA hΓ hinj hinj' hev hxo


end

end EnfflashVerified
