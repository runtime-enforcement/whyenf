/-
  What the compiler's checks on the lets' obligations say: an obligation that an effect raises
  has a recipe of its sign with one part (`oblRecipesOk_spec`), whose body is its let's or under
  `once [0, b]` of it (`recipeBodiesOk_spec`); the lets' clauses have no held excuse
  (`letsHeldFree_spec`); each recipe's clauses are among the rebuilt ones (`rebuild_mem`).
-/
import Proof.Compiler.Top
import Proof.Logic.OblList

namespace EnfflashVerified
open Efc


theorem oblRecipesOk_spec {tnf : Enf.TNFormula} (h : EF.oblRecipesOk tnf = true) {c : Enf.Clause}
    (hc : c ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ c.effects) {n : String}
    (hn : EF.effRuleName? e = some n) {x : String} (hx : x ∈ tnf.letNames) (b : Bool)
    (hs : EF.san n = EF.san ((if b then "Cau_" else "Sup_") ++ x)) :
    (x, !b) ∈ EF.letPols tnf ∧ ∃ r dr p, (r, dr) ∈ tnf.letChecks ∧ r.name = x ∧ r.parts = [p] ∧
      r.extra = none ∧ Enftype.isCausable p.t = b := by
  unfold EF.oblRecipesOk at h
  simp only [List.all_eq_true] at h
  have h1 := h c hc e he
  rw [hn] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 x hx b (by cases b <;> simp)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, List.any_eq_true,
    List.contains_iff_mem] at h2
  rcases h2 with h2 | ⟨hp, ⟨⟨r, dr⟩, hrd, hm⟩⟩
  · exact absurd hs h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hname, hm⟩ := hm
    refine ⟨hp, r, dr, ?_⟩
    split at hm
    · rename_i p hpp hex
      exact ⟨p, hrd, hname, hpp, hex, by simpa using hm⟩
    · cases hm

theorem recipeBodiesOk_spec {tnf : Enf.TNFormula} (h : EF.recipeBodiesOk tnf = true)
    {c : Span × Bool × List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some (c, m, f, d)) {r : Enf.LetRecipe} {dr : Enf.Deriv}
    (hrd : (r, dr) ∈ tnf.letChecks) {p : Enf.LetPart} (hp : r.parts = [p]) :
    ∃ ld, AMap.find m r.name = some ld ∧ r.args = ld.args ∧ p.body.plain = true ∧
      (F.beq p.body ld.body = true ∨ ∃ i g, ld.body.form = .once i g ∧ F.beq p.body g = true ∧
        Enftype.isCausable p.t = true ∧ Enf.Interval.left i = .second 0) := by
  unfold EF.recipeBodiesOk at h
  rw [hmr] at h
  simp only [List.all_eq_true] at h
  have h1 := h (r, dr) hrd
  simp only [hp] at h1
  cases hf : AMap.find m r.name with
  | none => rw [hf] at h1; cases h1
  | some ld =>
    rw [hf] at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨ha, hpl⟩, hb⟩ := h1
    refine ⟨ld, rfl, ha, hpl, ?_⟩
    rcases hb with hb | hb
    · exact .inl hb
    · right
      split at hb
      · rename_i i g hform
        simp only [Bool.and_eq_true] at hb
        obtain ⟨⟨hg, hcz⟩, hi⟩ := hb
        refine ⟨i, g, hform, hg, hcz, ?_⟩
        split at hi
        · rename_i hl; exact hl
        · cases hi
      · cases hb

/-- The clauses `rebuildLet` makes for a recipe of `checks` are among those of all recipes. -/
theorem rebuild_mem {sg : Sig} : ∀ {checks : List (Enf.LetRecipe × Enf.Deriv)} {lcs : List (List Enf.Clause)},
    checks.mapM (fun (r, d) => Enf.rebuildLet sg r d) = some lcs →
    ∀ {r : Enf.LetRecipe} {d : Enf.Deriv}, (r, d) ∈ checks →
      ∃ cs, Enf.rebuildLet sg r d = some cs ∧ ∀ cl ∈ cs, cl ∈ lcs.flatten.reverse
  | [], _, _, _, _, h => by cases h
  | (r0, d0) :: xs, lcs, h, r, d, hm => by
    simp only [List.mapM_cons] at h
    cases h0 : Enf.rebuildLet sg r0 d0 with
    | none => simp [h0] at h
    | some c0 =>
    cases hrest : List.mapM (fun x => Enf.rebuildLet sg x.1 x.2) xs with
    | none => simp [h0, hrest] at h
    | some rest =>
    simp only [h0, hrest, Option.bind_some, Option.pure_def, Option.some.injEq, bind, pure] at h
    subst h
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      exact ⟨c0, h0, fun cl hcl => by simp [hcl]⟩
    · obtain ⟨cs, hcs, hin⟩ := rebuild_mem hrest hm
      exact ⟨cs, hcs, fun cl hcl => by
        have := hin cl hcl
        simp only [List.mem_reverse, List.mem_flatten] at this ⊢
        obtain ⟨l, hl, hcl'⟩ := this
        exact ⟨l, List.mem_cons_of_mem _ hl, hcl'⟩⟩

/-- An obligation an effect of `tnf` raises has its polarity in `oblPols tnf`. -/
theorem oblPols_mem {tnf : Enf.TNFormula} {c : Enf.Clause} (hc : c ∈ tnf.clauses) {e : Enf.Effect}
    (he : e ∈ c.effects) {n : String} (hn : EF.effRuleName? e = some n) {x : String} (hx : x ∈ tnf.letNames)
    (b : Bool) (hs : EF.san n = EF.san ((if b then "Cau_" else "Sup_") ++ x)) : (x, !b) ∈ EF.oblPols tnf := by
  unfold EF.oblPols
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨x, hx, b, by cases b <;> simp, ?_⟩
  rw [if_pos]
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_filterMap, beq_iff_eq]
  exact ⟨n, ⟨c, hc, e, he, hn⟩, hs⟩

theorem recipesFrontOk_spec {lf : LFormula TVar} {tnf t' : Enf.TNFormula} (h : EF.recipesFrontOk lf tnf t' = true) :
    (∀ xb ∈ EF.oblPols t', xb ∈ EF.letPols tnf ∧ ∃ d ∈ lf.lets, d.name = xb.1) ∧
    (∀ d ∈ lf.lets, (d.args.map (·.1.1)).Nodup) ∧
    ∀ r dr, (r, dr) ∈ t'.letChecks → ∀ p ∈ r.parts, oneTypeEach p.body = true ∧ ∃ d ∈ lf.lets, d.name = r.name ∧
      ∀ v ∈ F.allVars p.body, v ∈ F.allVars d.body ∨ ∃ a ∈ d.args, a.1 = v := by
  unfold EF.recipesFrontOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun xb hxb => ⟨(h1 xb hxb).1, (h1 xb hxb).2⟩, h2, fun r dr hrd p hp => ?_⟩
  obtain ⟨ho, d, hd, hn, hv⟩ := h3 (r, dr) hrd p hp
  exact ⟨ho, d, hd, hn, hv⟩

section raised
open Paper Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace
open EnfflashCore.Ext

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **The obligation of a let that an effect raises**, from its one-part recipe, whose body is
    the let's or under `once [0, b]` of it (`recipeBodiesOk`). -/
theorem let_obl_raised (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hAg : AggArity S l) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} (hP : P (withObl σA Γ))
    {ctx : Enf.Ctx} {m : Enf.LetMap} {tnf : Enf.TNFormula} {pg : EF.Program} {known : List String}
    (hlr : EF.letTriggersReservedOk tnf = true) (hobk : EF.oblEffectsOk tnf = true)
    (hsfr : EF.startFree tnf = true) (hha : EF.heldArgsOk tnf = true) (hsup : EF.supEffectsOk tnf = true)
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hΓl : ∀ x ∈ tnf.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (har : ∀ x ∈ tnf.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hA : Agree M sf)
    (hR : Reord M sf.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (h0 : l.prog.excuses[0]? = some [])
    (hrule : ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ {lf : LEff S.voc}, EffCorr N ctx m e lf →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none))
    (hS : ∀ r ∈ pg.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger))
    (htpIn : ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpv i])
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hev : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
      ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hlhf : EF.letsHeldFree tnf = true)
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {sg : Efc.Sig} {lcs : List (List Enf.Clause)}
    (hlcs : tnf.letChecks.mapM (fun (r, d) => Enf.rebuildLet sg r d) = some lcs)
    (hdrop : tnf.clauses.drop tnf.mainCount = lcs.flatten.reverse)
    {c0 : Span × Bool × List Enf.LetD} {m0 : Enf.LetMap} {f0 : Enf.TF} {d0 : Enf.Deriv}
    (hmr : tnf.mainReplay = some (c0, m0, f0, d0)) (hrbd : EF.recipeBodiesOk tnf = true)
    {r : Enf.LetRecipe} {d : Enf.Deriv} {p : Enf.LetPart} (hrd : (r, d) ∈ tnf.letChecks)
    (hpp : r.parts = [p]) (hx : r.extra = none)
    (hctx : ctx = { sg, b := p.b, allowTable := p.allowTable, held := p.held }) (hm : m = p.m)
    {Γ₀ : Set (Obl S.voc)} (H : Hyp P Γ₀ N p.m) (hinjV : Set.InjOn N.var (Vs p.body))
    {ob : Obl S.voc} (hob : ob ∈ Γ)
    (hn : ob.2.1 = N.ev (if Enftype.isCausable p.t then s!"Cau_{r.name}" else s!"Sup_{r.name}"))
    (hsg : ob.2.2 = if Enftype.isCausable p.t then .plus else .minus)
    (hL : ∀ ld, AMap.find m0 r.name = some ld → ∃ body : UFormula S.voc, formula N ld.body = some body ∧
      (ld.args.map fun a => N.var a.1).Nodup ∧ S.voc.ι ob.2.1 = (ld.args.map fun a => N.var a.1).length ∧
      body.fv ⊆ {x | x ∈ ld.args.map fun a => N.var a.1} ∧ Clean body {x | x ∈ ld.args.map fun a => N.var a.1} ∧
      LetMeansFor (withObl σA Γ) ob.2.2 ob.1 (ld.args.map fun a => N.var a.1) body) :
    LetObl (withObl σA Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  obtain ⟨ld, hld, hargs, hpl, hbeq⟩ := recipeBodiesOk_spec hrbd hmr hrd hpp
  obtain ⟨body, hbody, hnd, hlen, hfv, hcl, hmean⟩ := hL ld hld
  rw [← hargs] at hnd hlen hfv hcl hmean
  obtain ⟨cs, hreb, hin⟩ := rebuild_mem hlcs hrd
  have hcs : ∀ cl ∈ cs, cl ∈ tnf.clauses.drop tnf.mainCount := fun cl h => hdrop ▸ hin cl h
  rcases hbeq with hb | ⟨i, g, hform, hg, hcz, hi⟩
  · have hφ : formula N p.body = some body := (formula_beq hN _ _ hb hpl).trans hbody
    have hmo : modeOf p.t = Mode.ofSign ob.2.2 := by
      rw [hsg]; unfold modeOf; split <;> rfl
    exact let_obl_recipe S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har
      hinj hinj' hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hlhf hτ hdis hfun hpp hx hreb hcs hctx hm H hpl hφ
      hinjV hob hn (fun 𝒞 h => hmo ▸ h) hnd hlen hfv hcl hmean
  · have hfb : formula (S := S) N ld.body = form (S := S) N ld.body.form := by
      obtain ⟨fb, ι⟩ := ld.body; rfl
    rw [hfb, hform] at hbody
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbody
    obtain ⟨I, hI, φg, hg', hbe⟩ := hbody
    cases hbe
    have hφ : formula N p.body = some φg := (formula_beq hN _ _ hg hpl).trans hg'
    have hI0 : 0 ∈ I := by
      cases i with
      | B a b' =>
        simp only [Enf.Interval.left] at hi; subst hi
        simp only [interval, seconds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
        obtain ⟨a', ha, b'', hb', hI⟩ := hI
        simp at ha; subst ha
        split at hI
        · cases hI; exact ⟨le_rfl, bot_le⟩
        · cases hI
      | U a =>
        simp only [Enf.Interval.left] at hi; subst hi
        simp only [interval, seconds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
        obtain ⟨a', ha, hI⟩ := hI
        simp at ha; subst ha
        cases hI; exact ⟨le_rfl, bot_le⟩
    have hsp : ob.2.2 = .plus := by rw [hsg, hcz]; rfl
    exact let_obl_recipe S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hlr hobk hsfr hha hsup hΓ hΓl har
      hinj hinj' hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hlhf hτ hdis hfun hpp hx hreb hcs hctx hm H hpl hφ
      hinjV hob hn (fun 𝒞 h => by
        rw [hsp]; unfold modeOf at h; rw [hcz] at h; exact once_lift S hI0 h) hnd hlen hfv hcl hmean
end raised

end EnfflashVerified
