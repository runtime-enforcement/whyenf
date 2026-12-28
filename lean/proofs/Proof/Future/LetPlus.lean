/-
  **A let that reads the future has the rows of its body's models** (`future_let_compiled`):
  the `plus` direction of its meaning, through its over-approximated switch (`Future.Switch`).
-/
import Proof.Compiler.LetAssembly
import Proof.Future.Switch

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace Front

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names String V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}


/-- **A `.now` let that reads the future holds where its body does**, from the compiler's facts
    about it (`rebuildNow`'s `future` case). -/
theorem future_let_compiled (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hN : DomOk (liftN N)) (hC : Compat M (liftN N)) {σA σP : Draft.Str S.voc} (hσ : CmpOk M (liftN N) σA)
    {Bf : ℕ} (hF : FreshOk M Bf) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {d : Efc.LetDef TVar} {B : UFormula S.voc} (hBd : formula (liftN N) d.body = some B) (hdp : d.body.plain = true ∨ d.body.aggPlain = true)
    (hun : ∀ a ∈ d.args, ∀ y : String, EF.san y ≠ EF.san a.1.1 → N.var y ≠ N.var a.1.1)
    {reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool} {tl1 tl : Enf.TLet}
    (hrb : EF.rebuildNow sg reps caused suppressed tl1 true need needMinus needPlus = .ok tl)
    {pos : Enf.Trigger} (hsw : tl.switchPos = some (.now pos))
    (hfut : tl.future = true)
    {vn : String} {sw : Enf.Trigger}
    (hvar : (vn = d.name ∧ sw = pos) ∨
      (tl1.switchNeg.isSome = true ∧ vn = d.name ++ "_neg" ∧ tl.switchNeg = some (.now sw)))
    (hrep : ∀ r, AMap.find reps tl1.name = some r → ∃ g : Enf.TF, F.beq d.body g = true ∧ g.plain = true ∧
      F.beq g r.2.2.2 = true ∧ (Enf.stripExists r.2.2.2).plain = true ∧ EF.letVarsOne d.args r.2.2.2 tl = true)
    (hargs : tl1.args = d.args) (hres : EF.trigNamesOk true sw = true)
    {label : Option String} {held : Bool} {n n' : ℕ} {it0 : EF.Item}
    (hrun : (EF.compileLet sg letMap vn label tl.args tl.forceFilter tl.probeFilter (.now sw) held
      tl.exactClause).run n = .ok (it0, n')) (hn' : n' ≤ Bf)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    (hplace : ∀ d0, it0 = .let_ d0 → (∃ d', ItemRef M σA (.let_ d0) (.let_ d') ∧
        ((∃ cd ∈ l.prog.defs, DefOf s0 sf (.let_ d') cd) ∨ FilterOf s0 sf (.let_ d')) ∧
        (∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) ∧
        ∀ i (ev : Draft.REv S.voc), ev.1 = N.ev vn →
          (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) ∨
      (d0.isFilter = false ∧ ∀ i, RowsOut M σA i d0 ∧ RowsIn M σA i d0))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hxo : ∀ o ∈ Γ, N.ev vn ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .plus (N.ev vn) (d.args.map fun a => (liftN N).var a.1) B := by
  obtain ⟨-, hag, hcase⟩ := rebuildNow_now hrb hsw
  rcases hcase with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf0⟩ | ⟨-, -, -, htl'⟩ |
      ⟨-, -, -, hex0, b, a, hd, m, vars, fb, tr, f', fbo, hf, hn, hpu, hbeq, hpl, hpos0⟩
  · rw [hfut] at hf0; cases hf0
  · rw [htl'] at hfut; cases hfut
  obtain ⟨g, hg1, hgp, hg2, hsp0, hlv⟩ := hrep _ hf
  simp only at hg2 hsp0 hlv
  have hfb : formula (S := S) (liftN N) fb = some B := by
    rw [← formula_beq hN g fb hg2 hgp, ← formula_beq_body hN hg1 hdp, hBd]
  obtain ⟨φ0, hφ0, -⟩ := strip_sat (S := S) (N := liftN N) fb hfb
  have hokf : Ok (S := S) (liftN N) (Enf.stripExists fb) := ⟨hsp0, φ0, hφ0⟩
  obtain ⟨hv1, hv2, hv3, -⟩ := letVarsOne_spec hlv
  have hpos : sw = { tr with filter := f' } := by
    obtain ⟨hp, hn⟩ := hpos0
    rcases hvar with ⟨-, rfl⟩ | ⟨-, -, hsn'⟩
    · exact hp
    · rcases hn with ⟨-, h⟩ | ⟨-, h⟩
      · rw [hsn'] at h; cases h
      · rw [hsn'] at h; simpa using h
  have hcl : ∀ z ∈ fv (sw.toFormula true), (∃ a ∈ d.args, a.1 = z) ∨ ∀ a ∈ d.args, EF.san z.1 ≠ EF.san a.1.1 := by
    rw [hpos, ← hpos0.1]; exact hv3 _ (.inl hsw)
  have htargs : tl.args = d.args := hag.trans hargs
  rw [htargs] at hrun
  obtain ⟨d0, rfl, hname⟩ := compileLet_now_name hrun
  have hkind := compileLet_kind hrun
  have hok0' : TOk (S := S) (liftN N) (Enf.Trigger.make (Enf.stripExists fb)) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htokr, -⟩ := normalize_iff hN hok0' hn
  obtain ⟨htok, hTT⟩ := over_ts hN htokr hpu hbeq hpl
  rw [← hpos] at htok hTT
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨bsw, hb, -⟩ := existsFold_sat (S := S) (N := liftN N)
    ((Efc.fv (sw.toFormula true)).filter (fun x => !(d.args.map (·.1)).contains x)) _ hβ
  obtain ⟨φf, hφf⟩ := htok.2.2
  obtain ⟨φ, hφ⟩ : ∃ φ, formula (S := S) (liftN N) (EF.triggerFormula sw) = some φ := (trig_ok htok).1.2
  have hsw' := now_let_switch_means S table hok hA hp hk stable hflow hm hN hC hσ hF htok
    (fun n hn => trigNamesOk_spec hres n hn) hb (closed_disj hun hcl) hφf hφ hkind hname ?_ .plus
    (fun h => by cases h) hok0 hoksf hAg hR hrels (hplace _ rfl) hΓ hinj hinj' hxo
  · exact now_switch_body_plus_over hN hfb hokf hn htok hTT hb (fv_args hfb hv1) (args_disj hun hv2) hsw'
  · intro h1
    rw [h1] at hrun
    obtain ⟨d1, n0, he, hsn⟩ := compileLet_now_snow hrun
    cases he
    exact ⟨n0, n', hsn, hn'⟩

end EnfflashVerified
