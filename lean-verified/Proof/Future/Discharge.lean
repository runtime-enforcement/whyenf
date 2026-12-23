/-
  **The compiler's check of the lets that read the future discharges the transfers**
  (`occMain_fut`, `occLet_fut`, `sigE_fut`, `effAll_fut`): from `EF.futureOk`, the triggers read
  these lets and their causation only positively and their suppression only negatively, so they
  carry over from the logic's structure to the engine's (`sat_mono` with `rel_fut`); the effects
  act on none of these names but to cause a suppression, so their conditions carry over back;
  and the held excuses are those of the engine (`effAll_fut`, in `Off`).
-/
import Proof.Future.Names
import Proof.Future.Nil
import Proof.Compiler.OccTr
import Proof.Compiler.LetTrigger

namespace EnfflashVerified
open Paper Efc Logic Front EnfflashCore

namespace Future

variable {S : EnfflashCore.Sem V}
set_option linter.unusedSectionVars false

theorem futPol_ne_absent {Voc : Vocabulary} {Γ : Set (Obl Voc)} {Fs : List (FLet Voc)} {e : Voc.ℰ} :
    futPol Γ Fs e ≠ .absent := by
  unfold futPol; split_ifs <;> simp

/-- A predicate whose name is not positive (negative) carries its truth (falsity) from `σ'` to `σ`. -/
theorem signed_back {P : S.voc.ℰ → Logic.Pol} {σ σ' : Str S.voc.toSignature} (hR : RelP P σ σ') {α : Sign}
    {e : S.voc.ℰ} (hpos : α = .plus → P e ≠ .pos) (hneg : α = .minus → P e ≠ .neg)
    (habs : P e ≠ .absent) {ts : List (Term S.voc)} {w : Val S.voc} {k : ℕ}
    (h : Signed α e ts σ' w k) : Signed α e ts σ w k := by
  cases α
  · have ho : OccP P false (.pred e ts) := by
      simp only [OccP]; cases hp : P e <;> simp_all
    exact (sat_mono P hR _ false ho w k).2 rfl h
  · have ho : OccP P true (.pred e ts) := by
      simp only [OccP]; cases hp : P e <;> simp_all
    exact fun h' => h ((sat_mono P hR _ true ho w k).1 rfl h')

section
variable {M : EFNames V} {N : Names String V} (hC : Compat M (liftN N)) {lf : LFormula TVar}
  {tnf : Enf.TNFormula}
  (hinjF : ∀ d ∈ lf.lets, ∀ B, formula (S := S) (liftN N) d.body = some B → EF.letFuture tnf d.name = true →
    ∀ a, a ≠ EF.san d.name → M.rel a ≠ M.rel (EF.san d.name))
  {Xs : Set String} (hXs : ∀ x ∈ tnf.letNames, x ∈ Xs)
  (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
  (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
  (hln : ∀ d ∈ lf.lets, d.name ∈ tnf.letNames)
include hC hinjF hXs hinj hinj' hln

theorem mem_fs {d : LetDef TVar} (hd : d ∈ lf.lets) (hf : EF.letFuture tnf d.name = true) :
    d.name ∈ tnf.letNames.filter (EF.letFuture tnf) := List.mem_filter.2 ⟨hln d hd, hf⟩

/-- A trigger that `futOcc` accepts reads the names as `futPol` allows. -/
theorem occ_fut {t : Enf.Trigger} (ht : EF.futOcc (tnf.letNames.filter (EF.letFuture tnf)) t = true)
    {τ : UFormula S.voc} (hτ : formula (liftN N) (EF.triggerFormula t) = some τ) :
    OccP (futPol {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf)) true τ := by
  simp only [EF.futOcc, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨hpl, hall⟩ := ht
  refine formula_occ _ _ true hτ hpl (fun rq hr => ?_)
  have hq := hall rq hr
  show Allow (futPol (Voc := S.voc) _ _ (N.ev rq.1)) rq.2
  cases hp : futPol {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) (N.ev rq.1)
  · trivial
  · obtain ⟨d, hd, hf, hs⟩ := futPol_pos hC hinjF hXs hinj hinj' hp
    have h1 := hq d.name (mem_fs hC hinjF hXs hinj hinj' hln hd hf)
    cases hr2 : rq.2
    · rw [hr2] at h1
      simp only [Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
      rcases hs with hs | hs
      · exact absurd hs h1.1.1
      · exact absurd hs h1.1.2
    · rfl
  · obtain ⟨d, hd, hf, hs⟩ := futPol_neg hC hinjF hXs hinj hinj' hp
    have h1 := hq d.name (mem_fs hC hinjF hXs hinj hinj' hln hd hf)
    cases hr2 : rq.2
    · rfl
    · rw [hr2] at h1
      simp only [Bool.true_or, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h1
      exact absurd hs h1.2
  · exact absurd hp futPol_ne_absent

variable (hfo : EF.futureOk lf tnf = true) {σA : Str S.voc.toSignature}
  (hR : RelP (futPol {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf))
    (withObl (withFut σA (withObl σA {o | o ∈ letObls (S := S) N tnf.letNames}) (futLets (S := S) N lf tnf))
      {o | o ∈ letObls (S := S) N tnf.letNames})
    (withObl σA {o | o ∈ letObls (S := S) N tnf.letNames}))
include hfo hR

/-- No let reads the future: the lets that do are none. -/
theorem futLets_nil (he : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true) :
    futLets (S := S) N lf tnf = [] := by
  rcases hF : futLets (S := S) N lf tnf with _ | ⟨f, _⟩
  · rfl
  obtain ⟨d, hd, hf, -⟩ := mem_futLets (hF ▸ List.mem_cons_self : f ∈ futLets (S := S) N lf tnf)
  have := mem_fs hC hinjF hXs hinj hinj' hln hd hf
  simp only [List.isEmpty_iff] at he
  rw [he] at this; cases this

theorem occMain_fut : OccMain S (liftN N) σA {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) tnf := by
  intro cl hcl τ hτ w i h
  by_cases he : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
  · have h0 := futLets_nil hC hinjF hXs hinj hinj' hln hfo hR he
    rw [h0, withFut_nil] at h
    exact h
  simp only [EF.futureOk, he, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hfo
  exact (sat_mono _ hR τ true (occ_fut hC hinjF hXs hinj hinj' hln (hfo.1.1.1.1.1.1 cl hcl) hτ) w i).1 rfl h

theorem occLet_fut : OccLet S (liftN N) σA {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) tnf := by
  intro cl hcl g t0 htr τ hτ w i h
  by_cases he : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
  · have h0 := futLets_nil hC hinjF hXs hinj hinj' hln hfo hR he
    rw [h0, withFut_nil] at h
    exact h
  simp only [EF.futureOk, he, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hfo
  obtain ⟨h1, h2⟩ := hfo.1.1.1.1.1.2 cl hcl
  have ht : EF.futOcc (tnf.letNames.filter (EF.letFuture tnf)) t0 = true := by
    rw [htr] at h1 h2
    cases t0 with
    | mk gs f =>
      cases gs with
      | nil => simpa [addG] using h2
      | cons g0 gs => simpa [addG, Function.comp_def] using h1
  exact (sat_mono _ hR τ true (occ_fut hC hinjF hXs hinj hinj' hln ht hτ) w i).1 rfl h

theorem sigE_fut : SigE S (liftN N) σA {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) tnf := by
  intro cl hcl e he n c hn ts w k h
  by_cases hE : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
  · have h0 := futLets_nil hC hinjF hXs hinj hinj' hln hfo hR hE
    rw [h0, withFut_nil]
    exact h
  simp only [EF.futureOk, hE, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hfo
  have hq := hfo.1.1.1.1.2 cl hcl e he
  rw [hn] at hq
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hq
  refine signed_back hR (fun hc hp => ?_) (fun hc hp => ?_) futPol_ne_absent h
  · obtain ⟨d, hd, hf, hs⟩ := futPol_pos hC hinjF hXs hinj hinj' hp
    have := hq d.name (mem_fs hC hinjF hXs hinj hinj' hln hd hf)
    rcases hs with hs | hs
    · exact this.1.1 hs
    · exact this.1.2 hs
  · obtain ⟨d, hd, hf, hs⟩ := futPol_neg hC hinjF hXs hinj hinj' hp
    have := (hq d.name (mem_fs hC hinjF hXs hinj hinj' hln hd hf)).2
    cases c
    · exact this.elim (fun h => by cases h) (fun h => h hs)
    · simp [signOf] at hc

end

end Future
end EnfflashVerified
