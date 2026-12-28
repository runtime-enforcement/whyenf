/-
  **A let of the user's formula that reads the future has the rows of its body's models on
  the run** (`future_let_means`): `let_means`'s `.now` case, through `future_let_compiled`.
-/
import Proof.Compiler.LetGlobal
import Proof.Future.LetPlus

namespace EnfflashVerified
open Efc

variable {V : Type} [Vals V]

section glue
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace Front

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names String V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}

/-- **A let of the user's formula that reads the future holds where its body does**, and is
    compiled to an item of its name. -/
theorem future_let_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hN : DomOk (liftN N)) (hC : Compat M (liftN N)) (hNev : ∀ x, N.ev x = M.rel (EF.san x))
    {σA σP : Draft.Str S.voc} (hσ : CmpOk M (liftN N) σA)
    -- the compiler
    {sg : Efc.Sig} {lf : LFormula TVar} {tnf tnf' : Enf.TNFormula} {pg : EF.Program}
    (hlk : EF.linkOk lf tnf = true) (hlv : EF.letVarsOk sg lf tnf = true)
    (hrv : EF.revalidate sg tnf true = .ok tnf') (hdpl : EF.droppedPlain sg tnf' pg = true)
    (hhok : EF.heldNamesOk tnf' = true) {lm : Efc.AMap Enf.TLet}
    (hlm : tnf.letMap.mapM (fun (k, tl) => do
        let tl ← EF.rebuildAgg sg tnf.aggReplays (true && (EF.letPols tnf).any (·.1 == tl.name)) tl
        let tl ← EF.rebuildTable sg tnf.tableReplays (EF.letCaused tnf tl.name || true &&
          (EF.letSuppressed tnf tl.name || true && (EF.letPols tnf).any (·.1 == tl.name))) tl
        pure (k, ← EF.rebuildNow sg tnf.nowReplays (EF.letCaused tnf)
        (EF.letSuppressed tnf) tl true (fun x => true && (EF.letPols tnf).any (·.1 == x))
        (fun x => true && (EF.letPols tnf).contains (x, true))
        (fun x => true && (EF.letPols tnf).contains (x, false)))) = .ok lm)
    (hlm' : tnf'.letMap = (match tnf.mainReplay with
          | some ((_, _, held), _) => lm.map fun (k, tl) => (k, EF.heldFix held k tl)
          | none => lm))
    (hmr' : tnf'.mainReplay = tnf.mainReplay) (hln : tnf'.letNames = tnf.letNames)
    (hrbo : EF.replayBodiesOk tnf' = true) (hsr : EF.switchReservedOk tnf' = true)
    (hnr : tnf'.nowReplays = tnf.nowReplays) (htr : tnf'.tableReplays = tnf.tableReplays)
    {items : List EF.Item} {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf' = .ok (items, pc, known)) (hnd : (items.map EF.Item.defName).Nodup)
    (hkeep : ∀ it ∈ items, (∀ d, it ≠ .let_ d) → it.defName ∈ pg.items.map EF.Item.defName)
    (hndp : (pg.items.map EF.Item.defName).Nodup)
    -- the run
    (hF : FreshOk M (stagesMax sg tnf')) {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf)
    (hAg : Agree M sf) (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    (hitems : ∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, DefOf s0 sf it d) ∨ FilterOf s0 sf it)
    (hwl : l.windows = pg.items.flatMap (winEntries sf)) (hw : l.windows.mapM liftWindow = some ws)
    (hiref : ∀ it' ∈ pg.items, ∃ it ∈ items, ItemRef M σA it it')
    (hSame : ∀ it' ∈ pg.items, ∀ c ∈ it'.clauses, ∀ i, SameAt M σA σP i (EF.clauseNames c))
    (hrows : ∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ pg.items.map EF.Item.defName →
        ∀ i, RowsOut M σA i a0 ∧ RowsIn M σA i a0)
    (hnum : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
        ∀ i (ev : Draft.REv S.voc), ev.1 = M.rel n →
          (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hord : ∀ n o, sf.orders.find n = some o → ∃ it ∈ pg.items, LoadProof.aggName it = some n)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    -- the let
    {d : Efc.LetDef TVar} (hd : d ∈ lf.lets) {B : UFormula S.voc} (hBd : formula (liftN N) d.body = some B)
    (hun : ∀ a ∈ d.args, ∀ y : String, EF.san y ≠ EF.san a.1.1 → N.var y ≠ N.var a.1.1)
    {vn : String}
    (hvn : vn = d.name ∨ (vn = d.name ++ "_neg" ∧ ∀ tl, AMap.find tnf'.letMap d.name = some tl →
      tl.switchNeg.isSome = true ∧ tl.bodyNeg.isSome = true))
    (hxo : ∀ o ∈ Γ, N.ev vn ≠ o.2.1)
    (hfx : EF.letFuture tnf' d.name = true) :
    Logic.LetMeansFor (Logic.withObl σA Γ) .plus (N.ev vn) (d.args.map fun a => (liftN N).var a.1) B ∧
      ∃ it ∈ items, it.defName = EF.san vn := by
  obtain ⟨⟨b, at', held⟩, m, f, dv, hmr, -, -, -, -, hlets⟩ := linkOk_spec hlk
  obtain ⟨ld, hld, hbeq, hdp, -, hmemN, hnh, tlA, htlA, htlAn, htlAa⟩ := hlets d hd
  have hmem' : d.name ∈ tnf'.letNames := hln ▸ hmemN
  obtain ⟨tl, htl⟩ := stages_find hst hmem'
  have hft : tl.future = true := by unfold EF.letFuture at hfx; rw [htl] at hfx; exact hfx
  have hmr2 : tnf'.mainReplay = some ((b, at', held), m, f, dv) := hmr'.trans hmr
  have hlm2 : tnf'.letMap = lm.map fun (k, tl) => (k, EF.heldFix held k tl) := by rw [hlm', hmr]
  obtain ⟨tlo, tl0, tl1, htlo, hra, hrt, hrb⟩ := rebuilt_let hlm hlm2 (fun ld hl => hnh ld hl) htl
  rw [htlA] at htlo; cases htlo
  have htl0n : tl0.name = d.name := (rebuildAgg_name hra).1.trans htlAn
  have htl0a : tl0.args = d.args := (rebuildAgg_name hra).2.trans htlAa
  obtain ⟨hn1, ha1⟩ := rebuildTable_name hrt
  have hrep : ∀ (reps : List Enf.NowReplay), (reps = tnf.nowReplays ∨ reps = tnf.tableReplays) →
      ∀ r, AMap.find reps tl0.name = some r → ∃ g : Enf.TF, F.beq d.body g = true ∧ g.plain = true ∧
        F.beq g r.2.2.2 = true ∧ (Enf.stripExists r.2.2.2).plain = true ∧
        EF.letVarsOne d.args r.2.2.2 tl = true := by
    intro reps hreps r hr
    rw [htl0n] at hr
    obtain ⟨ld', hld', hb', hp', -, hsp'⟩ := replayBodiesOk_spec hrbo hmr2
      (by rw [hnr, htr]; exact hreps) hr
    rw [hld] at hld'; cases hld'
    have hmemr : (d.name, r) ∈ tnf.nowReplays ++ tnf.tableReplays := by
      rcases hreps with rfl | rfl
      · exact List.mem_append_left _ (amap_find_mem hr)
      · exact List.mem_append_right _ (amap_find_mem hr)
    exact ⟨ld.body, hbeq, hp', hb', hsp', letVarsOk_spec hlv hrv hd htl hmemr rfl⟩
  obtain ⟨pos, hsw⟩ := rebuildNow_future hrb hft
  have hrep' : ∀ (reps : List Enf.NowReplay), (reps = tnf.nowReplays ∨ reps = tnf.tableReplays) →
      ∀ r, AMap.find reps tl1.name = some r → ∃ g : Enf.TF, F.beq d.body g = true ∧ g.plain = true ∧
        F.beq g r.2.2.2 = true ∧ (Enf.stripExists r.2.2.2).plain = true ∧
        EF.letVarsOne d.args r.2.2.2 tl = true := fun reps h r hr => hrep reps h r (by rw [← hn1]; exact hr)
  have hev : ∀ it' ∈ pg.items, LoadProof.aggName it' = none → it'.defName = EF.san vn →
      (sf.numbers.find it'.defName).isSome →
      ∀ i (ev : Draft.REv S.voc), ev.1 = N.ev vn →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i) := by
    intro it' hit' hna hn hs i ev he
    rw [hn] at hs
    have ho := order_none_of_item hord hndp hit' hna
    rw [hn] at ho
    exact hnum _ hs ho i ev (by rw [he, hNev])
  obtain ⟨hres1, -, -⟩ := switchReservedOk_spec hsr htl
  have htn : tl.name = d.name := by rw [(rebuildNow_now hrb hsw).1, hn1, htl0n]
  -- the variant: the let itself, or its `_neg` version if it has a negative switch
  obtain ⟨-, -, hcase⟩ := rebuildNow_now hrb hsw
  have hfc := hcase
  rcases hfc with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf0⟩ | ⟨-, -, -, htl'⟩ |
      ⟨-, -, -, -, -, -, -, -, -, -, tr, f', -, -, -, -, -, -, hpos0⟩
  · rw [hft] at hf0; cases hf0
  · rw [htl'] at hft; cases hft
  have key : ∃ sw label n n' it0, ((vn = d.name ∧ sw = pos) ∨
      (tl1.switchNeg.isSome = true ∧ vn = d.name ++ "_neg" ∧ tl.switchNeg = some (.now sw))) ∧
      (EF.compileLet sg tnf'.letMap vn label tl.args tl.forceFilter tl.probeFilter (.now sw)
        ((stagesExcuses tnf').contains vn) tl.exactClause).run n = .ok (it0, n') ∧ n' ≤ stagesMax sg tnf' ∧
      (match it0 with
        | .table td => if (stagesMarked tnf').contains vn then EF.Item.table (EF.markHeld td) else .table td
        | it0 => it0) ∈ items ∧ EF.trigNamesOk true sw = true := by
    rcases hvn with hv | ⟨hv, hneg⟩
    · obtain ⟨label, n, n', it0, hrun, hn', hit⟩ := stages_let_run hst hmem' htl htn hsw
      exact ⟨pos, label, n, n', it0, .inl ⟨hv, rfl⟩, hv ▸ hrun, hn', hv ▸ hit, hres1 _ hsw⟩
    · obtain ⟨hsn', hbn⟩ := hneg tl htl
      rcases hpos0.2 with ⟨-, hsn⟩ | ⟨hsn1, hsn⟩
      · rw [hsn] at hsn'; cases hsn'
      · obtain ⟨bn, hbn'⟩ := Option.isSome_iff_exists.1 hbn
        obtain ⟨label, n, n', it0, hrun, hn', hit⟩ := stages_neg_run hst hmem' htl htn hbn' hsn
        exact ⟨_, label, n, n', it0, .inr ⟨hsn1, hv, hsn⟩, hv ▸ hrun, hn', hv ▸ hit, switchReservedOk_neg hsr htl hsn⟩
  obtain ⟨sw, label, n, n', it0, hvar, hrun, hn', hit⟩ := key
  obtain ⟨hit, hresw⟩ := hit
  obtain ⟨d0, rfl, hd0n⟩ := compileLet_now_name hrun
  simp only at hit
  refine ⟨future_let_compiled S table hok hA hp hk stable hflow hm hN hC hσ hF hBd hdp hun hrb hsw hft
    hvar (hrep' _ (.inl rfl)) (ha1.trans htl0a) hresw hrun hn' hok0 hoksf hAg hR hrels ?_
    hΓ hinj hinj' hxo, _, hit, by simp [EF.Item.defName, hd0n]⟩
  intro d1 hd1
  cases hd1
  by_cases hkd : d0.name ∈ pg.items.map EF.Item.defName
  · obtain ⟨d', hd', hir⟩ := kept_let_ref hnd hiref hit hkd
    have hname' : d'.name = d0.name := by
      have := congrArg EF.LetDef.name (hir.1 d0.clause); simpa using this
    have hload := hitems _ hd'
    refine .inl ⟨d', hir, hload, fun i => hSame _ hd' _ (by simp [EF.Item.clauses]) i,
      hev _ hd' rfl (by simp [EF.Item.defName, hname', hd0n])
        (by simpa [EF.Item.defName] using let_numbered hload)⟩
  · refine .inr ⟨?_, hrows d0 hit hkd⟩
    cases hf : d0.isFilter
    · rfl
    · exact absurd (droppedPlain_spec hdpl hst hit hf) hkd

end glue

end EnfflashVerified
