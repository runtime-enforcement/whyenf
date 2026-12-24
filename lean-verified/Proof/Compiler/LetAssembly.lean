/-
  **A let of the user's formula means its body, from the compiler's facts**: the side
  conditions of `now_let_body_means` (and of the table versions) discharged from what
  `rebuildNow`/`rebuildTable`, `compileLet`, `replayBodiesOk`, `letVarsOk` and
  `switchReservedOk` give.
-/
import Proof.Compiler.LetMeaning
import Proof.Compiler.PrevTable
import Proof.Compiler.LetVars
import Proof.Compiler.Counter

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace Front

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names String V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

section
variable {N' : Names Efc.TVar V}

/-- `simplifyNeg` of a formula that translates translates. -/
theorem simplifyNeg_tr : ∀ (f : Efc.Enf.TF) {φ : UFormula S.voc}, formula N' f = some φ →
    ∃ ψ : UFormula S.voc, formula N' (EF.simplifyNeg f) = some ψ
  | .mk (.neg g) u, φ, hf => by
    simp only [EF.simplifyNeg]
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨a, ha, -⟩ := hf
    exact ⟨a, ha⟩
  | .mk .TT u, φ, hf => ⟨_, rfl⟩
  | .mk .FF u, φ, hf => ⟨_, rfl⟩
  | .mk (.and s fs) u, φ, hf => by
    simp only [EF.simplifyNeg, Enf.mkF, formula, form]
    simp only [formula, form] at hf
    have h1 := (conj_iff fs hf).1
    refine disj_some _ fun f' hf' => ?_
    obtain ⟨f, hfm, rfl⟩ := simplifyNegList_mem hf'
    obtain ⟨φ', hφ'⟩ := h1 f hfm
    have := List.sizeOf_lt_of_mem hfm
    exact simplifyNeg_tr f hφ'
  | .mk (.or s fs) u, φ, hf => by
    simp only [EF.simplifyNeg, Enf.mkF, formula, form]
    simp only [formula, form] at hf
    have h1 := (disj_iff fs hf).1
    refine conj_some _ fun f' hf' => ?_
    obtain ⟨f, hfm, rfl⟩ := simplifyNegList_mem hf'
    obtain ⟨φ', hφ'⟩ := h1 f hfm
    have := List.sizeOf_lt_of_mem hfm
    exact simplifyNeg_tr f hφ'
  | .mk (.eqConst ..) u, φ, hf | .mk (.pred ..) u, φ, hf
  | .mk (.pred' ..) u, φ, hf | .mk (.flet ..) u, φ, hf
  | .mk (.flet' ..) u, φ, hf | .mk (.agg ..) u, φ, hf
  | .mk (.top ..) u, φ, hf | .mk (.imp ..) u, φ, hf
  | .mk (.exists ..) u, φ, hf | .mk (.forall ..) u, φ, hf
  | .mk (.prev ..) u, φ, hf | .mk (.next ..) u, φ, hf
  | .mk (.once ..) u, φ, hf | .mk (.eventually ..) u, φ, hf
  | .mk (.historically ..) u, φ, hf | .mk (.always ..) u, φ, hf
  | .mk (.since ..) u, φ, hf | .mk (.until ..) u, φ, hf
  | .mk (.type ..) u, φ, hf | .mk (.label ..) u, φ, hf => by
    simp only [EF.simplifyNeg, Enf.mkF]
    rw [formula_neg, hf]
    exact ⟨_, rfl⟩
termination_by f => sizeOf f
decreasing_by all_goals (simp_wf; omega)

end

/-- **A `.now` let of the formula means its body**, from the compiler's facts about it. -/
theorem now_let_compiled (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk (liftN N)) (hC : Compat M (liftN N)) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M (liftN N) σA)
    {Bf : ℕ} (hF : FreshOk M Bf) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {d : Efc.LetDef TVar} {B : UFormula S.voc} (hBd : formula (liftN N) d.body = some B) (hdp : d.body.plain = true ∨ d.body.aggPlain = true)
    (hun : ∀ a ∈ d.args, ∀ y : String, EF.san y ≠ EF.san a.1.1 → N.var y ≠ N.var a.1.1)
    {reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool} {tl1 tl : Enf.TLet}
    (hrb : EF.rebuildNow sg reps caused suppressed tl1 true need needMinus needPlus = .ok tl)
    (hneed : need tl1.name = true) {pos : Enf.Trigger} (hsw : tl.switchPos = some (.now pos))
    (hfut : tl.future = false)
    (hrep : ∀ r, AMap.find reps tl1.name = some r → ∃ g : Enf.TF, F.beq d.body g = true ∧ g.plain = true ∧
      F.beq g r.2.2.2 = true ∧ (Enf.stripExists r.2.2.2).plain = true ∧ EF.letVarsOne d.args r.2.2.2 tl = true)
    (hargs : tl1.args = d.args) (hres : EF.trigNamesOk true pos = true)
    {label : Option String} {held : Bool} {n n' : ℕ} {it0 : EF.Item}
    (hrun : (EF.compileLet sg letMap d.name label tl.args tl.forceFilter tl.probeFilter (.now pos) held
      tl.exactClause).run n = .ok (it0, n')) (hn' : n' ≤ Bf)
    (sgn : Sign) (hsm : sgn = .minus → needMinus tl1.name = true) (hsp : sgn = .plus → needPlus tl1.name = true)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    (hplace : ∀ d0, it0 = .let_ d0 → (∃ d', ItemRef M σA (.let_ d0) (.let_ d') ∧
        ((∃ cd ∈ l.prog.defs, DefOf s0 sf (.let_ d') cd) ∨ FilterOf s0 sf (.let_ d')) ∧
        (∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) ∧
        ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev d.name →
          (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) ∨
      (d0.isFilter = false ∧ ∀ i, RowsOut M σA i d0 ∧ RowsIn M σA i d0))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hxo : ∀ o ∈ Γ, N.ev d.name ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev d.name) (d.args.map fun a => (liftN N).var a.1) B := by
  obtain ⟨hnm, hag, hcase⟩ := rebuildNow_now hrb hsw
  obtain ⟨hff, hpf⟩ := rebuildNow_flags hrb
  obtain ⟨b, a, hd, m, vars, fb, tr, f', hf, hn, hpast, hmp, hpos⟩ :=
    caused_now_switch hrb hsw (.inr (.inr hneed)) hfut
  rw [makePastOnly_past _ hpast] at hmp
  cases hmp
  have hpt : pos = tr := by rw [hpos]
  subst hpt
  obtain ⟨g, hg1, hgp, hg2, hsp0, hlv⟩ := hrep _ hf
  simp only at hg2 hsp0 hlv
  have hfb : formula (S := S) (liftN N) fb = some B := by
    rw [← formula_beq hN g fb hg2 hgp, ← formula_beq_body hN hg1 hdp, hBd]
  obtain ⟨φ0, hφ0, -⟩ := strip_sat_total (S := S) (N := liftN N) fb hfb
  have hokf : Ok (S := S) (liftN N) (Enf.stripExists fb) := ⟨hsp0, φ0, hφ0⟩
  obtain ⟨hv1, hv2, hv3, -⟩ := letVarsOne_spec hlv
  have htargs : tl.args = d.args := hag.trans hargs
  rw [htargs] at hrun
  obtain ⟨d0, rfl, hname⟩ := compileLet_now_name hrun
  have hkind := compileLet_kind hrun
  rcases hcase with ⟨b', a', hd', m', vars', body', tr', hf', hn'', -, f'', -, -, hA1, hA2, hA3, hD, -⟩ |
      ⟨-, -, hnn, -⟩ | ⟨-, -, hf3, -⟩
  rotate_left
  · rw [hneed] at hnn; cases hnn
  · rw [hfut] at hf3; cases hf3
  refine now_let_body_means S table hok hA hp hk stable hflow hm hAr hN (fun x y e => by
      show N.var x.1 = N.var y.1; rw [e]) hC hσ hF
    (fun n hn => trigNamesOk_spec hres n hn) (closed_disj hun (hv3 _ (.inl hsw))) hfb hokf hn
    (fv_args hfb hv1) (args_disj hun hv2) (Classical.arbitrary _) hkind hname ?_ sgn ?_ ?_ hok0 hoksf hAg hR hrels
    (hplace _ rfl) hΓ hinj hinj' hxo
  · intro h1 h2
    rw [h1, h2] at hrun
    obtain ⟨d1, n0, he, hsn⟩ := compileLet_now_snow hrun
    cases he
    exact ⟨n0, n', hsn, hn'⟩
  · intro hs
    have hmi := hsm hs
    rw [hargs] at hA3
    rw [← hff] at hA1 hA2
    exact ⟨hA3 (.inr hmi), hA1 (.inr hmi), hA2 (.inr hmi)⟩
  · intro hex
    cases sgn with
    | minus => rfl
    | plus => have := (hD hex).2.2.2.2.2.2; rw [hsp rfl] at this; cases this

/-- `rebuildTable` keeps a let that is not a `once` or `since` table as it is. -/
theorem rebuildTable_other {sg : Efc.Sig} {reps : List Enf.NowReplay} {obl : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps obl tl = .ok tl') (h1 : ∀ i t, tl.switchPos ≠ some (.once i t))
    (h2 : ∀ i l r, tl.switchPos ≠ some (.since i l r)) (h3 : ∀ i t, tl.switchPos ≠ some (.prev i t)) :
    tl' = tl := by
  cases hs0 : tl.switchPos with
  | none => unfold EF.rebuildTable at h; rw [hs0] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  | some sw =>
    cases sw with
    | once i t => exact absurd hs0 (h1 i t)
    | since i l r => exact absurd hs0 (h2 i l r)
    | prev i t => exact absurd hs0 (h3 i t)
    | _ => unfold EF.rebuildTable at h; rw [hs0] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm

/-- A `once` table after `rebuildTable` with an obligation: its switch is the past-only
    normalized trigger of the `once` of its replayed body. -/
theorem rebuildTable_once_obl {sg : Efc.Sig} {reps : List Enf.NowReplay} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps true tl = .ok tl') {iv : Efc.Interval} {t : Enf.Trigger}
    (hs : tl'.switchPos = some (.once iv t)) :
    ∃ b allowTable held m vs body f, AMap.find reps tl.name = some ((b, allowTable, held), m, vs, body) ∧
      (Enf.stripExists body).form = .once iv f ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) true = .possible [t] ∧
      tl'.name = tl.name ∧ tl'.args = tl.args := by
  cases hs0 : tl.switchPos with
  | none => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0])] at hs; rw [hs0] at hs; cases hs
  | some sw =>
    cases sw with
    | once i0 t0 =>
      rcases rebuildTable_once h hs0 with ⟨b, a, hd, m, vs, body, i, f, tr, f', hf, hst, hn, hp, hmp, rfl⟩ |
        ⟨-, h', -⟩
      · simp only [Option.some.injEq, Enf.Switch.once.injEq] at hs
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
    | prev i0 t0 =>
      rcases rebuildTable_prev h hs0 with hx | ⟨-, h', -⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2] at hs; simp at hs
      · cases h'
    | _ => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0]), hs0] at hs; cases hs

/-- A `since` table after `rebuildTable` with an obligation. -/
theorem rebuildTable_since_obl {sg : Efc.Sig} {reps : List Enf.NowReplay} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps true tl = .ok tl') {iv : Efc.Interval} {lt rt : Enf.Trigger}
    (hs : tl'.switchPos = some (.since iv lt rt)) :
    ∃ b allowTable held m vs body sd f g, AMap.find reps tl.name = some ((b, allowTable, held), m, vs, body) ∧
      (Enf.stripExists body).form = .since sd iv f g ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) false = .possible [lt] ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make g) true = .possible [rt] ∧
      tl'.name = tl.name ∧ tl'.args = tl.args := by
  cases hs0 : tl.switchPos with
  | none => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0])] at hs; rw [hs0] at hs; cases hs
  | some sw =>
    cases sw with
    | since i0 l0 r0 =>
      rcases rebuildTable_since h hs0 with ⟨b, a, hd, m, vs, body, sd, i, f, g, tf, tg, a', c', hf, hst, hnl, hnr, hp,
          hma, hmc, rfl⟩ | ⟨-, h', -⟩
      · simp only [Option.some.injEq, Enf.Switch.since.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        rw [makePastOnly_past _ (hp rfl).1] at hma
        rw [makePastOnly_past _ (hp rfl).2] at hmc
        cases hma; cases hmc
        exact ⟨b, a, hd, m, vs, body, sd, f, g, hf, hst, hnl, hnr, rfl, rfl⟩
      · cases h'
    | once i0 t0 =>
      rcases rebuildTable_once h hs0 with hx | ⟨-, h', -⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2] at hs; simp at hs
      · cases h'
    | prev i0 t0 =>
      rcases rebuildTable_prev h hs0 with hx | ⟨-, h', -⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2] at hs; simp at hs
      · cases h'
    | _ => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0]), hs0] at hs; cases hs

/-- **A `once` table of the formula means its body**, from the compiler's facts about it. -/
theorem once_let_compiled (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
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
    {iv : Efc.Interval} {t : Enf.Trigger} (hsw : tl.switchPos = some (.once iv t))
    (hres : EF.trigNamesOk true t = true)
    (hrun : (EF.compileLet sg letMap d.name label tl.args tl.forceFilter tl.probeFilter (.once iv t) false
      tl.exactClause).run n = .ok (.table d0, n'))
    (sgn : Sign) (hsm : sgn = .minus → needMinus tl1.name = true)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {d' : EF.TableDef} (href : ItemRef M σA (.table d0) (.table d'))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.table p cols add rm))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hwin : ∀ p', u32 p = some p' → winOf ws p' = winNat d'.window)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev d.name →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev d.name ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev d.name) (d.args.map fun a => (liftN N).var a.1) B := by
  obtain ⟨hnm1, hag1, hs1, hex1, -⟩ := rebuildNow_table hrb hsw (fun _ h => by cases h)
  obtain ⟨b, a, held, m, vs, fb, f, hf, hst, hn, hnm0, hag0⟩ := rebuildTable_once_obl hrt hs1
  obtain ⟨g, hg1, hgp, hg2, hsp0, hlv⟩ := hrep _ hf
  simp only at hg2 hsp0 hlv
  have hfb : formula (S := S) (liftN N) fb = some B := by
    rw [← formula_beq hN g fb hg2 hgp, ← formula_beq_body hN hg1 hdp, hBd]
  obtain ⟨φ0, hφ0, -⟩ := strip_sat_total (S := S) (N := liftN N) fb hfb
  obtain ⟨I, φf, -, hφf, -⟩ := strip_once hst hφ0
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
  exact once_let_body_means S table hok hA hp hk stable hflow hm hAr hN (fun x y e => by
      show N.var x.1 = N.var y.1; rw [e]) hC hσ hfb (fv_args hfb hv1) (args_disj hun hv2)
    (Classical.arbitrary _) hst hokf hn rfl (fun n hn => trigNamesOk_spec hres n hn)
    (closed_disj hun (hv3 _ (.inr (.inl ⟨iv, hsw⟩)))) (sg := sg) (letMap := letMap)
    (by unfold KindOf at hkind ⊢; exact hkind) hname sgn
    (fun hs => by have := hex1 (.inr (hsm hs)); rwa [hag0, hargs] at this)
    href hok0 hoksf hAg hR hd hdef hS hτ hτA hwin hΓ hinj hinj' hev hxo

/-- **A `since` table of the formula means its body**, from the compiler's facts about it. -/
theorem since_let_compiled (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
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
    {iv : Efc.Interval} {lt rt : Enf.Trigger} (hsw : tl.switchPos = some (.since iv lt rt))
    (hres : EF.trigNamesOk false lt = true ∧ EF.trigNamesOk true rt = true) {held : Bool}
    (hrun : (EF.compileLet sg letMap d.name label tl.args tl.forceFilter tl.probeFilter (.since iv lt rt) held
      tl.exactClause).run n = .ok (.table d0, n'))
    (sgn : Sign) (hsm : sgn = .minus → needMinus tl1.name = true)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {d' : EF.TableDef} (href : ItemRef M σA (.table d0) (.table d'))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.table p cols add rm))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hSr : ∀ rm', d'.remove = some rm' → ∀ i, SameAt M σA σP i (EF.clauseNames rm'))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hwin : ∀ p', u32 p = some p' → winOf ws p' = winNat d'.window)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev d.name →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev d.name ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev d.name) (d.args.map fun a => (liftN N).var a.1) B := by
  obtain ⟨hnm1, hag1, hs1, hex1, -⟩ := rebuildNow_table hrb hsw (fun _ h => by cases h)
  obtain ⟨b, a, hh, m, vs, fb, sd, f, g, hf, hst, hnl, hnr, hnm0, hag0⟩ := rebuildTable_since_obl hrt hs1
  obtain ⟨g', hg1, hgp, hg2, hsp0, hlv⟩ := hrep _ hf
  simp only at hg2 hsp0 hlv
  have hfb : formula (S := S) (liftN N) fb = some B := by
    rw [← formula_beq hN g' fb hg2 hgp, ← formula_beq_body hN hg1 hdp, hBd]
  obtain ⟨φ0, hφ0, -⟩ := strip_sat_total (S := S) (N := liftN N) fb hfb
  obtain ⟨I, φf, φg, -, hφf, hφg, -⟩ := strip_since hst hφ0
  have hpl : f.plain = true ∧ g.plain = true := by
    have h := hsp0
    rcases hs : Enf.stripExists fb with ⟨fm, u⟩
    rw [hs] at h hst
    change fm = _ at hst; subst hst; simpa [Efc.F.plain, Efc.Form.plain] using h
  obtain ⟨hv1, hv2, -, hv4⟩ := letVarsOne_spec hlv
  obtain ⟨hzr, hzl⟩ := hv4 _ _ _ hsw
  have htargs : tl.args = d.args := hag1.trans (hag0.trans hargs)
  rw [htargs] at hrun
  have hkind := compileLet_kind hrun
  have hname := compileLet_name hrun
  simp only [EF.Item.defName] at hname
  have hokl : TOk (S := S) (liftN N) (Enf.Trigger.make f) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hpl.1, φf, hφf⟩
  obtain ⟨hltok, -⟩ := normalize_iff_false hN hokl hnl
  obtain ⟨φn, hφn⟩ : ∃ φn, formula (S := S) (liftN N) (EF.simplifyNeg lt.filter) = some φn := by
    obtain ⟨φl, hφl⟩ := hltok.2.2
    exact simplifyNeg_tr S _ hφl
  exact since_let_body_means S table hok hA hp hk stable hflow hm hAr hN (fun x y e => by
      show N.var x.1 = N.var y.1; rw [e]) hC hσ hfb (fv_args hfb hv1) (args_disj hun hv2)
    (Classical.arbitrary _) hst ⟨hpl.1, φf, hφf⟩ ⟨hpl.2, φg, hφg⟩ hnl hnr rfl (fun n hn => trigNamesOk_spec hres.1 n hn)
    (fun n hn => trigNamesOk_spec hres.2 n hn) (closed_disj hun hzr)
    (fun α hα y hy => by
      obtain ⟨z, hz, rfl⟩ := formula_fvc (fun x y e => by show N.var x.1 = N.var y.1; rw [e]) _ hα y hy
      obtain ⟨a, ha, rfl⟩ := hzl z hz
      exact List.mem_map.2 ⟨a, ha, rfl⟩) hφn (sg := sg) (letMap := letMap) (held := held)
    (by unfold KindOf at hkind ⊢; exact hkind) hname sgn
    (fun hs => by have := hex1 (.inr (hsm hs)); rwa [hag0, hargs] at this)
    href hok0 hoksf hAg hR hd hdef hS hSr hτ hτA hwin hΓ hinj hinj' hev hxo

end EnfflashVerified
