/-
  **A let of the user's formula means its body, from the compiler's facts**: the side
  conditions of `now_let_body_means` (and of the table versions) discharged from what
  `rebuildNow`/`rebuildTable`, `compileLet`, `replayBodiesOk`, `letVarsOk` and
  `switchReservedOk` give.
-/
import Proof.Compiler.LetMeaning
import Proof.Compiler.LetVars
import Proof.Compiler.Counter

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace Front

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names String V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **A `.now` let of the formula means its body**, from the compiler's facts about it. -/
theorem now_let_compiled (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk (liftN N)) (hC : Compat M (liftN N)) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M (liftN N) σA)
    {Bf : ℕ} (hF : FreshOk M Bf) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {d : Efc.LetDef TVar} {B : UFormula S.voc} (hBd : formula (liftN N) d.body = some B) (hdp : d.body.plain = true)
    (hun : ∀ a ∈ d.args, ∀ y : String, y ≠ a.1.1 → N.var y ≠ N.var a.1.1)
    {reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool} {tl1 tl : Enf.TLet}
    (hrb : EF.rebuildNow sg reps caused suppressed tl1 true need needMinus needPlus = .ok tl)
    (hneed : need tl1.name = true) {pos : Enf.Trigger} (hsw : tl.switchPos = some (.now pos))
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
    caused_now_switch hrb hsw (.inr (.inr hneed))
  rw [makePastOnly_past _ hpast] at hmp
  cases hmp
  have hpt : pos = tr := by rw [hpos]
  subst hpt
  obtain ⟨g, hg1, hgp, hg2, hsp0, hlv⟩ := hrep _ hf
  simp only at hg2 hsp0 hlv
  have hfb : formula (S := S) (liftN N) fb = some B := by
    rw [← formula_beq hN g fb hg2 hgp, ← formula_beq hN d.body g hg1 hdp, hBd]
  obtain ⟨φ0, hφ0, -⟩ := strip_sat_total (S := S) (N := liftN N) fb hfb
  have hokf : Ok (S := S) (liftN N) (Enf.stripExists fb) := ⟨hsp0, φ0, hφ0⟩
  obtain ⟨hv1, hv2, hv3, -⟩ := letVarsOne_spec hlv
  have htargs : tl.args = d.args := hag.trans hargs
  rw [htargs] at hrun
  obtain ⟨d0, rfl, hname⟩ := compileLet_now_name hrun
  have hkind := compileLet_kind hrun
  rcases hcase with ⟨b', a', hd', m', vars', body', tr', hf', hn'', -, f'', -, -, hA1, hA2, hA3, hD⟩ |
      ⟨-, -, hnn, -⟩
  swap
  · rw [hneed] at hnn; cases hnn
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

end EnfflashVerified
