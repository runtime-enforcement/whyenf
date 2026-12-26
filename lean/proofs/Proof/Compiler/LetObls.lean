/-
  What the compiler's checks on the lets' obligations say: an obligation that an effect raises
  has a recipe of its sign with one part (`oblRecipesOk_spec`), whose body is its let's or under
  `once [0, b]` of it (`recipeBodiesOk_spec`); the lets' clauses have no held excuse
  (`letsHeldFree_spec`); each recipe's clauses are among the rebuilt ones (`rebuild_mem`).
-/
import Proof.Compiler.Top
import Proof.Compiler.SinceRecipe
import Proof.Logic.OblList
import Proof.Compiler.NoNeg
import Proof.Compiler.NegOk
import Proof.Front.Erase
import Proof.Front.PullSem
import Efc.Extra

namespace EnfflashVerified
open Efc


theorem oblRecipesOk_spec {tnf : Enf.TNFormula} (h : EF.oblRecipesOk tnf = true) {c : Enf.Clause}
    (hc : c ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ c.effects) {n : String}
    (hn : EF.effRuleName? e = some n) {x : String} (hx : x ∈ tnf.letNames) (b : Bool)
    (hs : EF.san n = EF.san ((if b then "Cau_" else "Sup_") ++ x)) :
    (x, !b) ∈ EF.letPols tnf ∧ ∃ r dr, (r, dr) ∈ tnf.letChecks ∧ r.name = x ∧
      ((∃ p, r.parts = [p] ∧ r.extra = none ∧ Enftype.isCausable p.t = b) ∨
       ∃ c m f d, tnf.mainReplay = some (c, m, f, d) ∧ EF.sinceRecipeOk m r b = true) := by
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
    refine ⟨hp, r, dr, hrd, hname, ?_⟩
    rcases hm with hm | hm
    · left
      split at hm
      · rename_i p hpp hex
        exact ⟨p, hpp, hex, by simpa using hm⟩
      · cases hm
    · right
      split at hm
      · rename_i c m f d hmr
        exact ⟨c, m, f, d, hmr, hm⟩
      · cases hm

theorem recipeBodiesOk_spec {tnf : Enf.TNFormula} (h : EF.recipeBodiesOk tnf = true)
    {c : Span × Bool × List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some (c, m, f, d)) {r : Enf.LetRecipe} {dr : Enf.Deriv}
    (hrd : (r, dr) ∈ tnf.letChecks) {p : Enf.LetPart} (hp : r.parts = [p]) (hx : r.extra = none) :
    ∃ ld, AMap.find m r.name = some ld ∧ r.args = ld.args ∧ p.body.plain = true ∧
      (F.beq p.body ld.body = true ∨ ∃ i g, ld.body.form = .once i g ∧ F.beq p.body g = true ∧
        Enftype.isCausable p.t = true ∧ Enf.Interval.left i = .second 0) := by
  unfold EF.recipeBodiesOk at h
  rw [hmr] at h
  simp only [List.all_eq_true] at h
  have h1 := h (r, dr) hrd
  simp only [hp, hx, Option.isSome_none, Bool.false_or] at h1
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
theorem rebuild_mem {sg : Sig} {Hd : List Enf.LetD} : ∀ {checks : List (Enf.LetRecipe × Enf.Deriv)} {lcs : List (List Enf.Clause)},
    checks.mapM (fun (r, d) => Enf.rebuildLet sg Hd r d) = some lcs →
    ∀ {r : Enf.LetRecipe} {d : Enf.Deriv}, (r, d) ∈ checks →
      ∃ cs, Enf.rebuildLet sg Hd r d = some cs ∧ ∀ cl ∈ cs, cl ∈ lcs.flatten.reverse
  | [], _, _, _, _, h => by cases h
  | (r0, d0) :: xs, lcs, h, r, d, hm => by
    simp only [List.mapM_cons] at h
    cases h0 : Enf.rebuildLet sg Hd r0 d0 with
    | none => simp [h0] at h
    | some c0 =>
    cases hrest : List.mapM (fun x => Enf.rebuildLet sg Hd x.1 x.2) xs with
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
  rw [List.contains_iff_mem, List.mem_map]
  exact ⟨n, List.mem_flatMap.2 ⟨c, hc, List.mem_filterMap.2 ⟨e, he, hn⟩⟩, hs⟩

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

/-- An obligation of `x` that an effect of `tnf` raises (`b`: causing). -/
def Raised (tnf : Enf.TNFormula) (x : String) (b : Bool) : Prop :=
  ∃ c ∈ tnf.clauses, ∃ e ∈ c.effects, ∃ n, EF.effRuleName? e = some n ∧
    EF.san n = EF.san ((if b then "Cau_" else "Sup_") ++ x)

theorem letNames_nodup {tnf : Enf.TNFormula} (h : EF.oblNamesOk tnf = true) : tnf.letNames.Nodup := by
  have hnd := of_decide_eq_true h
  rw [List.nodup_flatMap] at hnd
  exact hnd.2.imp fun {a b} hd heq => by
    subst heq; exact hd List.mem_cons_self List.mem_cons_self

theorem idx_self {xs : List String} (hnd : xs.Nodup) {j : ℕ} (hj : j < xs.length) : xs.idxOf? xs[j] = some j := by
  rw [List.idxOf?_eq_some_iff]
  exact ⟨hj, rfl, fun k hk e => by
    have := (List.Nodup.getElem_inj_iff hnd).1 e
    omega⟩

theorem idx_take {xs : List String} {e : String} {i j : ℕ} (hi : xs.idxOf? e = some i) (hij : i < j) :
    e ∈ xs.take j := by
  obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.1 hi
  rw [← he, List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp⟩

theorem part_noNeg {tnf : Enf.TNFormula} (h : EF.noNegSwitch tnf = true) {r : Enf.LetRecipe} {dr : Enf.Deriv}
    (hrd : (r, dr) ∈ tnf.letChecks) {p : Enf.LetPart} (hp : p ∈ r.parts) :
    p.m.all (fun x => x.2.switchNeg.isNone) = true := by
  unfold EF.noNegSwitch at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact List.all_eq_true.2 (h.2 (r, dr) hrd p hp)

theorem part_before {tnf : Enf.TNFormula} (h : EF.letsOrdered tnf = true) {r : Enf.LetRecipe} {dr : Enf.Deriv}
    (hrd : (r, dr) ∈ tnf.letChecks) {p : Enf.LetPart} (hp : p ∈ r.parts) {e : String} {df : Enf.LetD}
    (hf : AMap.find p.m e = some df) :
    ∃ i j, tnf.letNames.idxOf? e = some i ∧ tnf.letNames.idxOf? r.name = some j ∧ i < j := by
  unfold EF.letsOrdered at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := (h.2 (r, dr) hrd).2 p hp (e, df) (amap_find_mem hf)
  revert h1
  cases h1 : tnf.letNames.idxOf? e <;> cases h2 : tnf.letNames.idxOf? r.name <;> intro hh <;>
    simp [h1, h2] at hh
  exact ⟨_, _, rfl, rfl, hh⟩


theorem extraOk_spec {lf : LFormula TVar} {tnf' : Enf.TNFormula} (h : EF.extraOk lf tnf' = true)
    {xb : String × Bool} (hx : xb ∈ EF.oblPols tnf') {d : LetDef TVar} (hd : d ∈ lf.lets) (hn : d.name = xb.1) :
    ∀ z ∈ fv d.body, ∃ a ∈ d.args, a.1 = z := by
  unfold EF.extraOk at h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h xb hx) d hd
  simp only [hn, bne_self_eq_false, Bool.false_or,
    List.all_eq_true, List.any_eq_true, beq_iff_eq] at h1
  exact h1

theorem letsB_mem {V : Type} {S : EnfflashCore.Sem V} {N : Names TVar V} :
    ∀ {lets : List (LetDef TVar)} {L : List (Logic.LetB S.voc)}, Front.letsB N lets = some L →
    ∀ d ∈ lets, ∃ B, formula N d.body = some B ∧ (N.ev d.name, d.args.map (N.var ·.1), B) ∈ L
  | [], L, h, d, hd => by simp at hd
  | d0 :: ds, L, h, d, hd => by
    simp only [Front.letsB, List.mapM_cons, Front.letB, Option.bind_eq_bind] at h
    cases hb : formula (S := S) N d0.body with
    | none => simp [hb] at h
    | some B =>
      cases hr : Front.letsB (S := S) N ds with
      | none => simp [Front.letsB] at hr; simp [hb, hr] at h
      | some L' =>
        simp only [Front.letsB] at hr
        simp [hb, hr, pure] at h; subst h
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨B, hb, List.mem_cons_self⟩
        · obtain ⟨B', hB', hm⟩ := letsB_mem (by simpa [Front.letsB] using hr) d hd
          exact ⟨B', hB', List.mem_cons_of_mem _ hm⟩


section raised
open Paper Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace
open EnfflashCore.Ext

variable {V : Type} [Vals V] {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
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
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} {Fs : List (Future.FLet S.voc)}
    (hP : P (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ))
    (hRel : RelP (Future.futPol Γ Fs) (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) (withObl σA Γ))
    (hobF : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1)
    {ctx : Enf.Ctx} {m : Enf.LetMap} {tnf : Enf.TNFormula} {pg : EF.Program} {known : List String}
    (hsigT : Future.SigE S N σA Γ Fs tnf) (hoccL : Future.OccLet S N σA Γ Fs tnf)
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
    {tpw : ℕ → V} (htpIn : TpUsed tnf → ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpw i])
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hev : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
      ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hlhf : Future.HeldAll S M N hρ hall σA Γ Fs s0 sf known pg tnf (EF.mainHeld tnf))
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {sg : Efc.Sig} {lcs : List (List Enf.Clause)}
    (hlcs : tnf.letChecks.mapM (fun (r, d) => Enf.rebuildLet sg (EF.mainHeld tnf) r d) = some lcs)
    (hdrop : tnf.clauses.drop tnf.mainCount = lcs.flatten.reverse)
    {c0 : Span × Bool × List Enf.LetD} {m0 : Enf.LetMap} {f0 : Enf.TF} {d0 : Enf.Deriv}
    (hmr : tnf.mainReplay = some (c0, m0, f0, d0)) (hrbd : EF.recipeBodiesOk tnf = true)
    {r : Enf.LetRecipe} {d : Enf.Deriv} {p : Enf.LetPart} (hrd : (r, d) ∈ tnf.letChecks)
    (hpp : r.parts = [p]) (hx : r.extra = none)
    (hctx : ctx = { sg, b := p.b, allowTable := p.allowTable, held := EF.mainHeld tnf }) (hm : m = p.m)
    {Γ₀ : Set (Obl S.voc)} (H : Hyp P Γ₀ N p.m) (hinjV : Set.InjOn N.var (Vs p.body))
    {ob : Obl S.voc} (hob : ob ∈ Γ)
    (hn : ob.2.1 = N.ev (if Enftype.isCausable p.t then s!"Cau_{r.name}" else s!"Sup_{r.name}"))
    (hsg : ob.2.2 = if Enftype.isCausable p.t then .plus else .minus)
    (hL : ∀ ld, AMap.find m0 r.name = some ld → ∃ body : UFormula S.voc, formula N ld.body = some body ∧
      (ld.args.map fun a => N.var a.1).Nodup ∧ S.voc.ι ob.2.1 = (ld.args.map fun a => N.var a.1).length ∧
      body.fv ⊆ {x | x ∈ ld.args.map fun a => N.var a.1} ∧ Clean body {x | x ∈ ld.args.map fun a => N.var a.1} ∧
      LetMeansFor (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) ob.2.2 ob.1 (ld.args.map fun a => N.var a.1) body) :
    LetObl (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) σA (dlI _ Cau Sup hρ hall) Γ₀ P ob := by
  obtain ⟨ld, hld, hargs, hpl, hbeq⟩ := recipeBodiesOk_spec hrbd hmr hrd hpp hx
  obtain ⟨body, hbody, hnd, hlen, hfv, hcl, hmean⟩ := hL ld hld
  rw [← hargs] at hnd hlen hfv hcl hmean
  obtain ⟨cs, hreb, hin⟩ := rebuild_mem hlcs hrd
  have hcs : ∀ cl ∈ cs, cl ∈ tnf.clauses.drop tnf.mainCount := fun cl h => hdrop ▸ hin cl h
  rcases hbeq with hb | ⟨i, g, hform, hg, hcz, hi⟩
  · have hφ : formula N p.body = some body := (formula_beq hN _ _ hb hpl).trans hbody
    have hmo : modeOf p.t = Mode.ofSign ob.2.2 := by
      rw [hsg]; unfold modeOf; split <;> rfl
    exact let_obl_recipe S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hRel hobF (hsigT := hsigT) (hoccL := hoccL) hlr hobk hsfr hha hsup hΓ hΓl har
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
    exact let_obl_recipe S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hRel hobF (hsigT := hsigT) (hoccL := hoccL) hlr hobk hsfr hha hsup hΓ hΓl har
      hinj hinj' hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hlhf hτ hdis hfun hpp hx hreb hcs hctx hm H hpl hφ
      hinjV hob hn (fun 𝒞 h => by
        rw [hsp]; unfold modeOf at h; rw [hcz] at h; exact once_lift S hI0 h) hnd hlen hfv hcl hmean
/-- **The lets' obligations**: those an effect raises from their recipes (`let_obl_raised`), the
    others never asked (`let_obl_never`), in the order of the lets (`letObls_list`). -/
theorem lets_obl_all (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true)
    (hr : Efc.Check.ruleOk l = true) (hAg : AggArity S l) (hF : FunTyped S l) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) (hid : IdentVar N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {Γ : Set (Obl S.voc)} {P : Str S.voc.toSignature → Prop} {Fs : List (Future.FLet S.voc)}
    (hP : P (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ))
    (hRel : RelP (Future.futPol Γ Fs) (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) (withObl σA Γ))
    (hobF : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1)
    {tnf : Enf.TNFormula} {pg : EF.Program} {known : List String}
    (hsigT : Future.SigE S N σA Γ Fs tnf) (hoccL : Future.OccLet S N σA Γ Fs tnf)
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
    (hrule : ∀ {ctx : Enf.Ctx} {m : Enf.LetMap}, ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ {lf : LEff S.voc},
      EffCorr N ctx m e lf →
      ∃ trig labelOf r rd, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
        RuleRef M σA (EF.guardObligation known r) rd ∧ rd ∈ pg.rules ∧
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none))
    (hS : ∀ r ∈ pg.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger))
    {tpw : ℕ → V} (htpIn : TpUsed tnf → ∀ i, ∃ ev ∈ σA.D i, ev.e = M.rel "_tp" ∧ ev.args = [tpw i])
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hev : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
      ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hlhf : Future.HeldAll S M N hρ hall σA Γ Fs s0 sf known pg tnf (EF.mainHeld tnf))
    (hτ : σA.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o')
    {N0 : Names String V} (hNN : N = Front.liftN N0) (hΓeq : Γ = {o | o ∈ letObls (S := S) N0 tnf.letNames})
    {sg : Efc.Sig} {lcs : List (List Enf.Clause)}
    (hlcs : tnf.letChecks.mapM (fun (r, d) => Enf.rebuildLet sg (EF.mainHeld tnf) r d) = some lcs)
    (hdrop : tnf.clauses.drop tnf.mainCount = lcs.flatten.reverse)
    {c0 : Span × Bool × List Enf.LetD} {m0 : Enf.LetMap} {f0 : Enf.TF} {d0 : Enf.Deriv}
    (hmr : tnf.mainReplay = some (c0, m0, f0, d0)) (hrbd : EF.recipeBodiesOk tnf = true)
    (hobr : EF.oblRecipesOk tnf = true) {G : List String} (hPG : ∀ σ, P σ → NegP (S := S) N G σ)
    (hGp : ∀ r dr p, (r, dr) ∈ tnf.letChecks → p ∈ r.parts → NegIn p.m G) (hGc : NegClean G) (hlo : EF.letsOrdered tnf = true)
    (hon : EF.oblNamesOk tnf = true)
    (hinjR : ∀ r dr p, (r, dr) ∈ tnf.letChecks → p ∈ r.parts → Set.InjOn N.var (Vs p.body))
    (hL : ∀ r dr ld, (r, dr) ∈ tnf.letChecks → AMap.find m0 r.name = some ld →
      r.name ∈ tnf.letNames → ∀ b : Bool, Raised tnf r.name b →
      let ob : Obl S.voc := if b then cauObl N0 r.name else supObl N0 r.name
      ∃ body : UFormula S.voc, formula N ld.body = some body ∧
      (ld.args.map fun a => N.var a.1).Nodup ∧ S.voc.ι ob.2.1 = (ld.args.map fun a => N.var a.1).length ∧
      body.fv ⊆ {x | x ∈ ld.args.map fun a => N.var a.1} ∧ Clean body {x | x ∈ ld.args.map fun a => N.var a.1} ∧
      LetMeansFor (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) ob.2.2 ob.1 (ld.args.map fun a => N.var a.1) body)
    (hna : ∀ x ∈ tnf.letNames, ∀ b : Bool, ¬ Raised tnf x b →
      NeverAsked σA (if b then cauObl (S := S) N0 x else supObl N0 x)) :
    ∃ obs : List (Obl S.voc), Γ = {o | o ∈ obs} ∧ ∀ k (hk : k < obs.length),
      LetObl (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) σA (dlI _ Cau Sup hρ hall) {o | o ∈ obs.take k} P obs[k] := by
  subst hNN
  have hnd : tnf.letNames.Nodup := letNames_nodup hon
  refine ⟨letObls N0 tnf.letNames, hΓeq, fun k' hk' => ?_⟩
  have := letObls_list (S := S) (Str' := (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ)) (B := σA) (dl := dlI _ Cau Sup hρ hall) (P := P)
    tnf.letNames [] (fun j hj => ?_) k' hk'
  · simpa [letObls] using this
  -- the let `xs[j]` and its two obligations
  have hxj : tnf.letNames[j] ∈ tnf.letNames := List.getElem_mem hj
  have one : ∀ b : Bool, LetObl (withObl (Future.withFut σA (withObl σA Γ) Fs) Γ) σA (dlI _ Cau Sup hρ hall)
      {o | o ∈ letObls N0 ([] ++ tnf.letNames.take j)} P
      (if b then cauObl (S := S) N0 tnf.letNames[j] else supObl N0 tnf.letNames[j]) := by
    intro b
    have hob : (if b then cauObl (S := S) N0 tnf.letNames[j] else supObl N0 tnf.letNames[j]) ∈ Γ := by
      rw [hΓeq]; cases b <;> simp [letObls, List.mem_flatMap] <;> exact ⟨_, hxj, by simp⟩
    by_cases hR : Raised tnf tnf.letNames[j] b
    · obtain ⟨c, hc, e, he, n, hn, hs⟩ := hR
      obtain ⟨-, r, dr, hrd, hname, hcase⟩ := oblRecipesOk_spec hobr hc he hn hxj b hs
      have Hof : ∀ p ∈ r.parts, Hyp P {o | o ∈ letObls (S := S) N0 ([] ++ tnf.letNames.take j)} (Front.liftN N0) p.m := by
        intro p hpm
        have hbef : ∀ (e : String) df, AMap.find p.m e = some df → e ∈ tnf.letNames.take j := by
          intro e df hf
          obtain ⟨i, j', hi, hj', hij⟩ := part_before hlo hrd hpm hf
          rw [hname, idx_self hnd hj] at hj'
          cases hj'
          exact idx_take hi hij
        exact hyp_neg hN hPG (hGp r dr p hrd hpm) hGc
          (fun e df h => List.mem_flatMap.2 ⟨e, by simpa using hbef e df h, by simp [cauObl, Front.liftN]; exact Or.inl rfl⟩)
          (fun e df h => List.mem_flatMap.2 ⟨e, by simpa using hbef e df h, by simp [supObl, Front.liftN]; exact Or.inr rfl⟩)
      have hRr : Raised tnf r.name b := hname ▸ ⟨c, hc, e, he, n, hn, hs⟩
      have hob' : (if b then cauObl (S := S) N0 r.name else supObl N0 r.name) ∈ Γ := by
        rw [← hname] at hob; exact hob
      rcases hcase with ⟨p, hpp, hx, hcz⟩ | ⟨c1, m1, f1, d1, hmr1, hsr⟩
      · have hpm : p ∈ r.parts := by rw [hpp]; exact List.mem_cons_self
        have key := let_obl_raised S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hRel hobF hsigT hoccL hlr hobk hsfr hha hsup hΓ hΓl har
          hinj hinj' hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hlhf hτ hdis hfun hlcs hdrop hmr hrbd hrd hpp hx
          rfl rfl (Hof p hpm) (hinjR r dr p hrd hpm) (ob := if b then cauObl (S := S) N0 r.name else supObl N0 r.name)
          hob'
          (by rw [hcz]; cases b <;> simp [cauObl, supObl, Front.liftN] <;> rfl)
          (by rw [hcz]; cases b <;> rfl)
          (fun ld hld => hL r dr ld hrd hld (hname ▸ hxj) b hRr)
        rw [hname] at key
        exact key
      · rw [hmr] at hmr1
        simp only [Option.some.injEq, Prod.mk.injEq] at hmr1
        obtain ⟨-, rfl, -, -⟩ := hmr1
        obtain ⟨ld, sd, i, f, g, hld, hargs, hform, x, hx, hxp, hcau, hsup'⟩ := sinceRecipeOk_spec hsr
        obtain ⟨body, hbody, hnd', hlen, hfv, hcl, hmean⟩ := hL r dr ld hrd hld (hname ▸ hxj) b hRr
        rw [← hargs] at hnd' hlen hfv hcl hmean
        have hfb : formula (S := S) (Front.liftN N0) ld.body = form (S := S) (Front.liftN N0) ld.body.form := by
          obtain ⟨fb, ι⟩ := ld.body; rfl
        rw [hfb, hform] at hbody
        simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbody
        obtain ⟨I, hI, φf, hf', φg, hg', hbe⟩ := hbody
        cases hbe
        obtain ⟨cs, hreb, hin⟩ := rebuild_mem hlcs hrd
        have hcs : ∀ cl ∈ cs, cl ∈ tnf.clauses.drop tnf.mainCount := fun cl h => hdrop ▸ hin cl h
        rw [← hname]
        cases b with
        | true =>
          obtain ⟨hz, hxb, p, hpp, ht, hpl, hgb⟩ := hcau rfl
          have hpm : p ∈ r.parts := by rw [hpp]; exact List.mem_cons_self
          exact let_obl_since_cau S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hRel hobF (hsigT := hsigT) (hoccL := hoccL) hlr hobk hsfr hha hsup hΓ hΓl har
            hinj hinj' hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hlhf hτ hdis hfun hpp hx hxp hxb hreb hcs rfl rfl ht
            (Hof p hpm) hpl ((formula_beq hN _ _ hgb hpl).trans hg') (hinjR r dr p hrd hpm) (zero_mem hI hz)
            hob' (by simp [cauObl, Front.liftN]) (by simp [cauObl, Front.liftN]; rfl) rfl hnd' hlen hfv hcl hmean
        | false =>
          obtain ⟨hxb, hparts⟩ := hsup' rfl
          rcases hparts with ⟨p, k, hpp, hkk, hk0, ht, hpl, hfb'⟩ | ⟨p1, p2, hpp, hz, ht1, ht2, hpl1, hpl2, hf1, hg2⟩
          · have hpm : p ∈ r.parts := by rw [hpp]; exact List.mem_cons_self
            exact let_obl_since_sup S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hRel hobF (hsigT := hsigT) (hoccL := hoccL) hlr hobk hsfr hha hsup hΓ hΓl har
              hinj hinj' hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hlhf hτ hdis hfun hpp hx hxp hxb hreb hcs rfl rfl ht
              (Hof p hpm) hpl ((formula_beq hN _ _ hfb' hpl).trans hf') (hinjR r dr p hrd hpm) (pos_not_mem hI hkk hk0)
              hob' (by simp [supObl, Front.liftN]) (by simp [supObl, Front.liftN]; rfl) rfl hnd' hlen hfv hcl hmean
          · have hpm1 : p1 ∈ r.parts := by rw [hpp]; exact List.mem_cons_self
            have hpm2 : p2 ∈ r.parts := by rw [hpp]; simp
            exact let_obl_since_sup0 S table hok hr hAg hF hp hk hAr hN hC hid hσ hP hRel hobF (hsigT := hsigT) (hoccL := hoccL) hlr hobk hsfr hha hsup hΓ hΓl har
              hinj hinj' hok0 hoksf hA hR h0 hrule hS htpIn hsv hev hlhf hτ hdis hfun hpp hx hxp hxb hreb hcs ht1 ht2
              (Hof p1 hpm1) (Hof p2 hpm2) hpl1 hpl2 ((formula_beq hN _ _ hf1 hpl1).trans hf')
              ((formula_beq hN _ _ hg2 hpl2).trans hg') (hinjR r dr p1 hrd hpm1) (hinjR r dr p2 hrd hpm2)
              hob' (by simp [supObl, Front.liftN]) (by simp [supObl, Front.liftN]; rfl) rfl hnd' hlen hfv hcl hmean
    · exact let_obl_never S hobF hob hdis hfun (hna _ hxj b hR)
  exact ⟨one true, one false⟩

end raised

end EnfflashVerified
