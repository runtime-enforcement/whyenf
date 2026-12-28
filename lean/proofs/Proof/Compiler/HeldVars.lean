/-
  The free variables of the excuse `◇ψ` of a held effect are numbers of variables of the rule's
  validation filter (`held_xi_vars`): `ψ` means the held formula, whose free variables are the
  held let's arguments (`heldSpec_vars`), which the validation filter looks up.
-/
import Proof.Compiler.Trigger
import Proof.Compiler.HeldSem

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

private theorem varsList_cons (u : Draft.Term S.voc.toNames) (us : List (Draft.Term S.voc.toNames)) :
    Term.varsList (u :: us) = Term.vars S.voc u ∪ Term.varsList us := by
  ext y; simp [Term.varsList]

theorem fvl_terms : ∀ (ts : List (Efc.Term Efc.TVar)) (x : Efc.TVar), x ∈ Efc.Term.fvList ts →
    N.var x ∈ Term.varsList (terms (S := S) N ts)
  | [], x, h => by simp [Efc.Term.fvList] at h
  | .var y :: ts, x, h => by
    simp only [Efc.Term.fvList, List.cons_append, List.nil_append, List.mem_cons] at h
    simp only [terms, term, varsList_cons, Term.vars, Set.mem_union, Set.mem_singleton_iff]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (fvl_terms ts x h)
  | .const _ :: ts, x, h => by
    simp only [Efc.Term.fvList, List.nil_append] at h
    simp only [terms, varsList_cons, Set.mem_union]
    exact .inr (fvl_terms ts x h)
  | .app f us :: ts, x, h => by
    simp only [Efc.Term.fvList, List.mem_append] at h
    simp only [terms, term, varsList_cons, Term.vars_app, Set.mem_union]
    rcases h with h | h
    · exact .inl (fvl_terms us x h)
    · exact .inr (fvl_terms ts x h)

theorem tesVars_append : ∀ (a b : List EF.TE), EF.tesVars (a ++ b) = EF.tesVars a ++ EF.tesVars b
  | [], b => by simp [EF.tesVars]
  | e :: a, b => by simp [EF.tesVars, tesVars_append a b]


theorem validate_vars (h : Enf.Held) {x : String} (hx : x ∈ EF.tesVars (h.args.map EF.termToEf)) :
    x ∈ EF.feVars (EF.validateOfHeld h) := by
  unfold EF.validateOfHeld
  cases h.marker <;> simp [EF.feVars, tesVars_append, hx]

mutual
theorem teVars_eq : ∀ e : EF.TE, Load.teVars e = EF.teVars e
  | .var _ => rfl
  | .lit _ => rfl
  | .app _ es => by simp only [Load.teVars, EF.teVars]; exact tesVars_eq es
theorem tesVars_eq : ∀ es : List EF.TE, Load.tesVars es = EF.tesVars es
  | [] => rfl
  | e :: es => by simp only [Load.tesVars, EF.tesVars]; rw [teVars_eq e, tesVars_eq es]
end

theorem feVars_eq : ∀ f : EF.FE, Load.feVars f = EF.feVars f
  | .bool _ => rfl
  | .lookup _ args => by simp only [Load.feVars, EF.feVars]; exact tesVars_eq args
  | .cmp l _ r => by simp only [Load.feVars, EF.feVars]; rw [teVars_eq, teVars_eq]
  | .and f g => by simp only [Load.feVars, EF.feVars]; rw [feVars_eq f, feVars_eq g]
  | .or f g => by simp only [Load.feVars, EF.feVars]; rw [feVars_eq f, feVars_eq g]
  | .not f => by simp only [Load.feVars, EF.feVars]; exact feVars_eq f

/-- **The shape of the excuse of a held effect**: `◇_I ψ`, with `ψ` meaning a formula whose
    free variables are those of the held let's arguments. -/
theorem held_shape (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {e : Enf.Effect} {hh : Enf.Held} (hhe : EF.Effect.held e = some hh) {l : LEff S.voc}
    (hcorr : EffCorr N ctx m e l) :
    ∃ (I : Draft.Interval) (ψ φg : UFormula S.voc), l.xi = .«until» I .top ψ ∧
      (∀ σ v j, φg.sat σ v j ↔ ψ.sat σ v j) ∧
      ∀ y ∈ φg.fv, ∃ z ∈ EF.tesVars (hh.args.map EF.termToEf), y = M.var z := by
  obtain ⟨i, n, ts, he⟩ : ∃ i n ts, e = .evCau i n ts (some hh) ∨ e = .evSup i n ts (some hh) := by
    cases e with
    | evCau i n ts h' => simp only [EF.Effect.held] at hhe; subst hhe; exact ⟨i, n, ts, .inl rfl⟩
    | evSup i n ts h' => simp only [EF.Effect.held] at hhe; subst hhe; exact ⟨i, n, ts, .inr rfl⟩
    | _ => simp [EF.Effect.held] at hhe
  have hev : ∃ b ξ, l.xi = ξ ∧ EvOk N ctx m i (some hh) b ξ := by
    rcases he with rfl | rfl <;> (obtain ⟨b, ξ, rfl, hok⟩ := hcorr; exact ⟨b, ξ, rfl, hok⟩)
  obtain ⟨b, ξ, hxi, -, i0, I, g, ψ, φg, -, -, -, rfl, -, hφg, hsem, hheld⟩ := hev
  obtain ⟨hs, hspec, ha, -⟩ := heldOk_spec hheld
  refine ⟨I, ψ, φg, hxi, hsem, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := formula_fvc hid g hφg y hy
  have h1 := fvl_terms (S := S) (N := N) hs.args x (heldSpec_vars hspec x hx)
  rw [← terms_beq' hN ha, ← teTs_map hC] at h1
  obtain ⟨t', ht', hx'⟩ := h1
  exact teTs_vars _ t' ht' _ hx'

/-- `◇_I ψ` holds alike under valuations that agree on the free variables of a formula `φg`
    that `ψ` means. -/
theorem until_keep {I : Draft.Interval} {ψ φg : UFormula S.voc} (hsem : ∀ σ v j, φg.sat σ v j ↔ ψ.sat σ v j)
    {S' : Draft.Str S.voc} {w w' : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ} (hkeep : ∀ y ∈ φg.fv, w' y = w y)
    (hx : (Draft.Formula.«until» I .top ψ).sat S' w' j) : (Draft.Formula.«until» I .top ψ).sat S' w j := by
  obtain ⟨k, hk, hI, hψ, -⟩ := hx
  exact ⟨k, hk, hI, (hsem S' w k).1 ((Mean.sat_congr φg S' w' w k hkeep).1 ((hsem S' w' k).2 hψ)),
    fun _ _ _ => trivial⟩

theorem held_validate {e : Enf.Effect} {hh : Enf.Held} (hhe : EF.Effect.held e = some hh) {trig : EF.EClause}
    {labelOf : String → Option String} {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r)
    {known : List String} {σ : Draft.Str S.voc} {r' : EF.RuleDef}
    (href : RuleRef M σ (EF.guardObligation known r) r') :
    r.validate = some (EF.validateOfHeld hh) ∧ r'.validate = some (EF.validateOfHeld hh) := by
  have hval : r.validate = some (EF.validateOfHeld hh) := by rw [(effectRule_out hr).2, hhe]; rfl
  refine ⟨hval, ?_⟩
  have hshape : r' = { EF.guardObligation known r with trigger := r'.trigger } := href.1
  rw [hshape]; show (EF.guardObligation known r).validate = _
  rw [guardObligation_shape known r]; exact hval

/-- **The excuse of a held effect keeps under the engine's valuation**: valuations that agree
    on the variables of the rule's validation filter (below `fresh`) give it alike. -/
theorem held_xi_keep (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {e : Enf.Effect} {hh : Enf.Held} (hhe : EF.Effect.held e = some hh) {l : LEff S.voc}
    (hcorr : EffCorr N ctx m e l) {trig : EF.EClause} {labelOf : String → Option String} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) {known : List String} {σ : Draft.Str S.voc}
    {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r') {s0 sf : Load.St}
    {exs : List (List Core.Clause)} {cr : Core.Rule} (hof : RuleOf s0 sf exs r' cr) (hA : Agree M sf)
    (hoksf : LoadProof.Ok sf) (hha : ∀ x ∈ EF.tesVars (hh.args.map EF.termToEf), x ≠ "_start")
    (S' : Draft.Str S.voc) :
    ∀ (w w' : (S.voc.𝕍 → S.voc.𝔻)) j, (∀ x ∈ ruleOut (EF.guardObligation known r), x ≠ "_start" →
        (M.var x).val < sf.fresh → w' (M.var x) = w (M.var x)) → l.xi.sat S' w' j → l.xi.sat S' w j := by
  intro w w' j hag hx
  obtain ⟨I, ψ, φg, hxi, hsem, hvars⟩ := held_shape hN hid hC hhe hcorr
  obtain ⟨hval, hv'⟩ := held_validate hhe hr href
  obtain ⟨-, -, -, -, ee, -, hexc⟩ := hof
  unfold ExcuseIs at hexc
  rw [hv'] at hexc
  obtain ⟨-, -, -, -, -, hfound, -⟩ := hexc
  rw [hxi] at hx ⊢
  refine until_keep hsem (fun y hy => ?_) hx
  obtain ⟨z, hz, rfl⟩ := hvars y hy
  have hzv := validate_vars hh hz
  obtain ⟨k, hk⟩ := hfound z (by rw [feVars_eq]; exact hzv)
  have hlt : (M.var z).val < sf.fresh := by
    rw [(u32_some (hA.var z k hk)).1]; exact lt_trans (hoksf.vars z k hk) hoksf.apart
  refine hag z ?_ (hha z hz) hlt
  simp only [ruleOut, List.mem_append]
  right
  rw [guardObligation_shape known r]
  show z ∈ (r.validate.map EF.feVars).getD []
  rw [hval]; exact hzv

/-- **The excuse of a held effect depends only on the variables the loaded trigger binds**
    (`RuleOk.exfv`), if no argument of the held let is named `_held`. -/
theorem held_xi_exfv (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {e : Enf.Effect} {hh : Enf.Held} (hhe : EF.Effect.held e = some hh) {l : LEff S.voc}
    (hcorr : EffCorr N ctx m e l) (hha : ∀ x ∈ EF.tesVars (hh.args.map EF.termToEf), x ≠ "_held")
    {trig : EF.EClause} {labelOf : String → Option String} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) {known : List String} {σ : Draft.Str S.voc}
    {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r') {s0 sf : Load.St}
    {exs : List (List Core.Clause)} {cr : Core.Rule} (hof : RuleOf s0 sf exs r' cr) (hA : Agree M sf)
    {Vs : Set U32} (hVs : ∀ n ∈ Load.firstNums cr.trigger, ∀ x, u32 n = some x → x ∈ Vs)
    (S' : Draft.Str S.voc) :
    ∀ (v w : (S.voc.𝕍 → S.voc.𝔻)) j, (∀ y ∈ Vs, v y = w y) → l.xi.sat S' v j → l.xi.sat S' w j := by
  intro v w j hag hx
  obtain ⟨I, ψ, φg, hxi, hsem, hvars⟩ := held_shape hN hid hC hhe hcorr
  obtain ⟨-, hv'⟩ := held_validate hhe hr href
  obtain ⟨-, -, -, -, ee, -, hexc⟩ := hof
  unfold ExcuseIs at hexc
  rw [hv'] at hexc
  obtain ⟨-, -, -, -, -, -, hnum⟩ := hexc
  rw [hxi] at hx ⊢
  refine until_keep hsem (fun y hy => ?_) hx
  obtain ⟨z, hz, rfl⟩ := hvars y hy
  rcases hnum z (by rw [feVars_eq]; exact validate_vars hh hz) with hzh | ⟨k, hk, hkn⟩
  · exact absurd hzh (hha z hz)
  · exact hag _ (hVs k hkn _ (hA.var z k hk))

end EnfflashVerified
