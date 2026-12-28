import Proof.Compiler.LetGlobal
import Proof.New.Checks.Widths
import Proof.New.Checks.NameLets
import Proof.New.Checks.FrontArs

/-! # The compiler's items have the numbers of columns that the front end's lets give their names (`items_front`) -/
namespace EnfflashVerified.Checks
open Efc EnfflashVerified.NoCircle EnfflashVerified.FrontNames EnfflashVerified.FreshNames EnfflashVerified.LetMapOrder EnfNames
open Efc.EF (startAt)
open Efc.Enf (except_bind_ok)

theorem now_args {sg : Efc.Sig} {reps : List Enf.NowReplay} {c s : String → Bool} {tl t : Enf.TLet} {st : Bool} {n nm np : String → Bool}
    (h : EF.rebuildNow sg reps c s tl st n nm np = .ok t) : t.args = tl.args := by
  unfold EF.rebuildNow at h
  dsimp only at h
  repeat' first
    | (cases h; done)
    | (cases h; exact rfl)
    | split at h
    | (obtain ⟨_, -, h1⟩ := except_bind_ok h; clear h; rename _ => h)

/-- A let that the front end gives keeps its parameters in the typed policy. -/
theorem kept_args {sg : Efc.Sig} {py : Option String} {lf : LFormula TVar} {t t' : Enf.TNFormula} {pg : EF.Program}
    (h : EF.compileFront sg py lf t = .ok pg) (hv : EF.revalidate sg t true = .ok t') {d : LetDef TVar} (hd : d ∈ lf.lets) {tl : Enf.TLet}
    (htl : AMap.find t'.letMap d.name = some tl) : tl.args = d.args ∧ (stagesMarked t').contains d.name = false := by
  have hall := Front.compileFront_all h
  obtain ⟨t1, h1, -, -, -, -, hhok, ⟨lm, hlm, hlm'⟩, hmr', -⟩ := checked_main hall.2.2.2.2.2.2.1
  rw [hv] at h1; cases h1
  obtain ⟨⟨b, at', held⟩, m, f, dv, hmr, -, -, -, -, hlets⟩ := Front.linkOk_spec hall.1
  obtain ⟨ld, hld, -, -, -, -, hnh, tlA, htlA, -, htlAa⟩ := hlets d hd
  have hlm2 : t'.letMap = lm.map fun (k, tl) => (k, EF.heldFix held k tl) := by rw [hlm', hmr]
  obtain ⟨tlo, tl0, tl1, htlo, hra, hrt, hrb⟩ := rebuilt_let hlm hlm2 (fun ld hl => hnh ld hl) htl
  rw [htlA] at htlo; cases htlo
  exact ⟨(now_args hrb).trans ((rebuildTable_name hrt).2.trans ((rebuildAgg_name hra).2.trans htlAa)),
    (not_excused hhok (hmr'.trans hmr) fun ld hl => hnh ld hl).2⟩

/-- A name of `frontLets` is no deadline table. -/
theorem table_new {n0 : ℕ} {f0 : TyFormula} (hA : NamesApart n0 f0) {r x : String} (hr : r ∈ lNames f0) (hx : Of r x) {i : ℕ} (hi : n0 ≤ i)
    {e : String} (he : e ∈ ["", "_pos", "_neg"]) : x ≠ heldName i ++ e := fun h => by
  let g : TyFormula := dummy (.pred x [])
  refine hA.table (g := g) (fun z hz => ?_) hi he (by rw [← h]; simp [g, dummy, fNames, formNames])
  have : z = x := by simpa [g, dummy, fNames, formNames] using hz
  subst this; exact .inr ⟨r, hr, hx⟩

/-- It is no part of a let either. -/
theorem part_new {n0 : ℕ} {fs : Bool} {sg : Efc.Sig} {f0 : TyFormula} {lf : LFormula TVar} (hA : NamesApart n0 f0)
    (h : lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf) {r x : String} (hr : r ∈ lNames f0) (hx : Of r x)
    {d : LetDef TVar} (hd : d ∈ lf.lets) {e : String} (he : e = "_pos" ∨ e = "_neg") : x ≠ d.name ++ e := fun hn => by
  rcases of_last hx with h' | h' | ⟨-, c, h', hc⟩
  · exact front_part hA h hd he (by rw [← hn, h']; exact lNames_sub f0 _ hr)
  · rw [hn] at h'
    rcases part_last (a := d.name) he with h'' | h'' <;> · rw [h''] at h'; cases h'
  · rw [hn] at h'
    rcases part_last (a := d.name) he with h'' | h'' <;> · rw [h''] at h'; cases h'; revert hc; decide

/-- What `compileStages` does, with its lists of marked tables. -/
theorem stages_lets {sg : Efc.Sig} {t : Enf.TNFormula} {items : List EF.Item} {pc : List (List EF.RuleDef)} {known : List String}
    (h : EF.compileStages sg t = .ok (items, pc, known)) :
    ∃ lets, t.letNames.mapM (EF.findLet t.letMap) = .ok lets ∧ EF.compileLets sg t.letMap (stagesMarked t) (stagesExcuses t) lets 0 = .ok items := by
  unfold EF.compileStages at h
  obtain ⟨lets, h1, h⟩ := except_bind_ok h
  obtain ⟨its, h2, h⟩ := except_bind_ok h
  obtain ⟨p, -, h⟩ := except_bind_ok h
  cases h
  exact ⟨lets, h1, h2⟩

section
variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool}
  {t t' : Enf.TNFormula} {py : Option String} {pg : EF.Program} {lf : LFormula TVar}

/-- **An item with the name of a let of the front end has as many columns as this let has parameters.** -/
theorem items_front (hr : Efc.Pol.renameLets evs φ = some φ') (hs : Efc.Pol.resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (hl : lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf) (hc : EF.compileFront sg py lf t = .ok pg)
    (hv : EF.revalidate sg t true = .ok t') {items : List EF.Item} {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg t' = .ok (items, pc, known)) :
    ∀ c ∈ lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0),
      ∀ it ∈ items, it.defName = c.1 → itemAr it = c.2 := by
  obtain ⟨m, lf1, h1, h3, h4⟩ := front_of hf
  rw [hl] at h3; cases h3
  have hA := policy_apart hr hs h1
  obtain ⟨ctx, rfl, hty⟩ := types_of h4
  obtain ⟨hchk, hlf, -, -⟩ := Front.lformulaChecked_eq hl
  obtain ⟨-, f2, f5, h2, -⟩ := Front.frontChecks_spec hchk
  have hN : NamesOk (startAt ctx.sg.eventNames) lf := (front_ok hchk hlf hA).2
  obtain ⟨lets, hlets, hits⟩ := stages_lets hst
  intro c hcm it hit hn
  obtain ⟨cl, hcl, ⟨v, hv1, hv2⟩, hw⟩ := compileLets_width hits it hit
  -- the let of the item
  obtain ⟨x, hx, hfl⟩ : ∃ x, x ∈ t'.letNames ∧ EF.findLet t'.letMap x = .ok cl := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
    have hF := mapM_forall (R := fun x tl => EF.findLet t'.letMap x = .ok tl) (fun _ _ h => h) hlets
    exact ⟨_, List.getElem_mem (hF.length_eq ▸ hj), (List.forall₂_iff_get.1 hF).2 j (hF.length_eq ▸ hj) hj⟩
  obtain ⟨q, hq, hq1, hq2⟩ := findLet_mem hfl
  have hqn : x = cl.name := by rw [← hq1, ← hq2]; exact revalidate_named (result_named hty ht) hv q hq
  have hfind : AMap.find t'.letMap x = some cl := by
    unfold EF.findLet at hfl
    split at hfl
    · rename_i h; cases hfl; exact h
    · cases hfl
  have he : ∃ e ∈ (["", "_pos", "_neg"] : List String), it.defName = x ++ e := by
    rw [hv2, hqn]
    unfold EF.letVariants at hv1
    split at hv1 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
    · rcases hv1 with rfl | rfl | rfl
      exacts [⟨"", by simp, by simp⟩, ⟨"_pos", by simp, rfl⟩, ⟨"_neg", by simp, rfl⟩]
    · subst hv1; exact ⟨"", by simp, by simp⟩
  obtain ⟨e, he, hname⟩ := he
  rw [hn] at hname
  -- where the let comes from
  obtain ⟨p, hp, hpq⟩ := revalidate_keys hv q hq
  rcases result_names hty ht hp with ⟨d, hd, e'⟩ | ⟨i, hi, e'⟩
  · have hxd : x = d.name := by rw [← hq1, ← hpq, e']
    subst hxd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | he
    · rw [String.append_empty] at hname
      obtain ⟨ka, km⟩ := kept_args hc hv hd hfind
      have hone := front_one hA hl c hcm (d.name, d.args.length) (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)) hname
      rw [hone]
      rcases hw with hw | ⟨hw, -⟩
      · rw [hw, ka]
      · rw [hn, hname] at hw
        have : (stagesMarked t').contains d.name = true := by simpa using hw
        rw [km] at this; cases this
    · exfalso
      rcases List.mem_append.1 hcm with hcm | hcm
      · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hcm
        exact (hN.parts d hd e he).1 s hs' hname
      · obtain ⟨r, hr', ho⟩ := frontLets_of hA h2 (frontLets_sub h2 hcm)
        exact part_new hA hl hr' ho hd he hname
  · exfalso
    have hxh : x = heldName i := by rw [← hq1, ← hpq, e']
    rw [hxh] at hname
    rcases List.mem_append.1 hcm with hcm | hcm
    · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hcm
      exact (hN.held i hi e he).1 s hs' hname
    · obtain ⟨r, hr', ho⟩ := frontLets_of hA h2 (frontLets_sub h2 hcm)
      exact table_new hA hr' ho hi he hname
end

#print axioms items_front
#print axioms kept_args
#print axioms part_new
end EnfflashVerified.Checks
