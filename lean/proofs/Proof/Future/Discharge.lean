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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic Front EnfflashCore

variable {V : Type} [Vals V]

namespace Future

variable {S : EnfflashCore.Sem V}
set_option linter.unusedSectionVars false

theorem futPol_ne_absent {Voc : Vocabulary} {Γ : Set (Obl Voc)} {Fs : List (FLet Voc)} {e : Voc.ℰ} :
    futPol Γ Fs e ≠ .absent := by
  unfold futPol; split_ifs <;> simp

/-- A predicate whose name is not positive (negative) carries its truth (falsity) from `σ'` to `σ`. -/
theorem signed_back {P : S.voc.ℰ → Logic.Pol} {σ σ' : Draft.Str S.voc} (hR : RelP P σ σ') {α : Sign}
    {e : S.voc.ℰ} (hpos : α = .plus → P e ≠ .pos) (hneg : α = .minus → P e ≠ .neg)
    (habs : P e ≠ .absent) {ts : List (Term S.voc.toNames)} {w : (S.voc.𝕍 → S.voc.𝔻)} {k : ℕ}
    (h : Signed α e ts σ' w k) : Signed α e ts σ w k := by
  cases α
  · have ho : OccP P false (.pred e ts) := by
      simp only [OccP]; cases hp : P e <;> simp_all
    exact (sat_mono P hR _ false ho w k).2 rfl h
  · have ho : OccP P true (.pred e ts) := by
      simp only [OccP]; cases hp : P e <;> simp_all
    exact fun h' => h ((sat_mono P hR _ true ho w k).1 rfl h')

/-- No name that the trigger reads is the `_pos` version of a let with a negative switch. -/
def PosUnread (tnf : Enf.TNFormula) (t : Enf.Trigger) : Prop :=
  ∀ rq ∈ EF.F.occs true (EF.triggerFormula t), ∀ x ∈ EF.negLets tnf, EF.san rq.1 ≠ EF.san (x ++ "_pos")

theorem posUnread_spec {tnf : Enf.TNFormula} (h : EF.posUnread tnf = true) (cl : Enf.Clause) (hcl : cl ∈ tnf.clauses) :
    PosUnread tnf cl.trigger ∧ PosUnread tnf { cl.trigger with guards := cl.trigger.guards.map List.tail } ∧
    PosUnread tnf { cl.trigger with guards := [] } ∧
    ∀ e ∈ cl.effects, match EF.effTarget e with
      | some (n, _) => ∀ x ∈ EF.negLets tnf, EF.san n ≠ EF.san (x ++ "_pos")
      | none => True := by
  unfold EF.posUnread at h
  have := List.all_eq_true.1 h cl hcl
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.mem_map] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨fun rq hr x hx => h1 rq hr _ ⟨x, hx, rfl⟩, fun rq hr x hx => h2 rq hr _ ⟨x, hx, rfl⟩,
    fun rq hr x hx => h3 rq hr _ ⟨x, hx, rfl⟩, fun e he => ?_⟩
  have := h4 e he
  split at this
  · next n c hn =>
    simp only [hn]
    simp only [List.all_eq_true, List.mem_map, bne_iff_ne, ne_eq, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at this
    exact this
  · next hn => simp only [hn]

section
variable {M : EFNames V} {N : Names String V} (hC : Compat M (liftN N)) {lf : LFormula TVar}
  {tnf : Enf.TNFormula}
  (hinjF : ∀ d ∈ lf.lets, ∀ B, formula (S := S) (liftN N) d.body = some B → EF.letFuture tnf d.name = true →
    ∀ a, a ≠ EF.san d.name → M.rel a ≠ M.rel (EF.san d.name))
  {Xs : Set String} (hXs : ∀ x ∈ tnf.letNames, x ∈ Xs)
  (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
  (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
  (hln : ∀ d ∈ lf.lets, d.name ∈ tnf.letNames) (hDd : DeadOk M lf tnf)
include hC hinjF hXs hinj hinj' hln hDd

theorem mem_fs {d : LetDef TVar} (hd : d ∈ lf.lets) (hf : EF.letFuture tnf d.name = true) :
    d.name ∈ tnf.letNames.filter (EF.letFuture tnf) := List.mem_filter.2 ⟨hln d hd, hf⟩

/-- A trigger that `futOcc` accepts reads the names as `futPol` allows. -/
theorem occ_fut {t : Enf.Trigger} (ht : EF.futOcc (tnf.letNames.filter (EF.letFuture tnf)) t = true)
    (hu : PosUnread tnf t) {τ : UFormula S.voc} (hτ : formula (liftN N) (EF.triggerFormula t) = some τ) :
    OccP (futPol {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf)) true τ := by
  simp only [EF.futOcc, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨hpl, hall⟩ := ht
  refine formula_occ _ _ true hτ hpl (fun rq hr => ?_)
  have hq := hall rq hr
  show Allow (futPol (Voc := S.voc) _ _ (N.ev rq.1)) rq.2
  cases hp : futPol {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) (N.ev rq.1)
  · trivial
  · obtain ⟨d, hd, hf, hs⟩ | ⟨x, hx, hs⟩ := futPol_pos hC hinjF hXs hinj hinj' hDd hp
    swap
    · exact absurd hs (hu rq hr x hx)
    have h1 := hq d.name (mem_fs hC hinjF hXs hinj hinj' hln hDd hd hf)
    cases hr2 : rq.2
    · rw [hr2] at h1
      simp only [Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
      rcases hs with hs | hs
      · exact absurd hs h1.1.1
      · exact absurd hs h1.1.2
    · rfl
  · obtain ⟨d, hd, hf, hs⟩ := futPol_neg hC hinjF hXs hinj hinj' hDd hp
    have h1 := hq d.name (mem_fs hC hinjF hXs hinj hinj' hln hDd hd hf)
    cases hr2 : rq.2
    · rfl
    · rw [hr2] at h1
      simp only [Bool.true_or, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h1
      exact absurd hs h1.2
  · exact absurd hp futPol_ne_absent

variable (hfo : EF.futureOk lf tnf = true) {σA : Draft.Str S.voc}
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
  simp only [List.isEmpty_iff] at he
  rcases mem_futLets (hF ▸ List.mem_cons_self : f ∈ futLets (S := S) N lf tnf) with ⟨d, hd, hf, -⟩ | ⟨x, hx, -⟩
  · have := mem_fs hC hinjF hXs hinj hinj' hln hDd hd hf
    rw [he] at this; cases this
  · have := List.mem_filter.2 (hDd.fut x hx)
    rw [he] at this; cases this

theorem occMain_fut : OccMain S (liftN N) σA {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) tnf := by
  intro cl hcl τ hτ w i h
  by_cases he : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
  · have h0 := futLets_nil hC hinjF hXs hinj hinj' hln hDd hfo hR he
    rw [h0, withFut_nil] at h
    exact h
  simp only [EF.futureOk, he, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hfo
  have hcl' : cl ∈ tnf.clauses := List.mem_of_mem_take hcl
  exact (sat_mono _ hR τ true (occ_fut hC hinjF hXs hinj hinj' hln hDd (hfo.1.1.1.1.1.1 cl hcl)
    (posUnread_spec hDd.unread cl hcl').1 hτ) w i).1 rfl h

theorem occLet_fut : OccLet S (liftN N) σA {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) tnf := by
  intro cl hcl g t0 htr τ hτ w i h
  by_cases he : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
  · have h0 := futLets_nil hC hinjF hXs hinj hinj' hln hDd hfo hR he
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
  have hu : PosUnread tnf t0 := by
    obtain ⟨-, u1, u2, -⟩ := posUnread_spec hDd.unread cl (List.mem_of_mem_drop hcl)
    rw [htr] at u1 u2
    cases t0 with
    | mk gs f =>
      cases gs with
      | nil => simpa [addG] using u2
      | cons g0 gs => simpa [addG, Function.comp_def] using u1
  exact (sat_mono _ hR τ true (occ_fut hC hinjF hXs hinj hinj' hln hDd ht hu hτ) w i).1 rfl h

theorem sigE_fut : SigE S (liftN N) σA {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) tnf := by
  intro cl hcl e he n c hn ts w k h
  by_cases hE : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
  · have h0 := futLets_nil hC hinjF hXs hinj hinj' hln hDd hfo hR hE
    rw [h0, withFut_nil]
    exact h
  simp only [EF.futureOk, hE, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hfo
  have hq := hfo.1.1.1.1.2 cl hcl e he
  rw [hn] at hq
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hq
  refine signed_back hR (fun hc hp => ?_) (fun hc hp => ?_) futPol_ne_absent h
  · obtain ⟨d, hd, hf, hs⟩ | ⟨x, hx, hs⟩ := futPol_pos hC hinjF hXs hinj hinj' hDd hp
    swap
    · have := (posUnread_spec hDd.unread cl hcl).2.2.2 e he
      rw [hn] at this
      exact this x hx hs
    have := hq d.name (mem_fs hC hinjF hXs hinj hinj' hln hDd hd hf)
    rcases hs with hs | hs
    · exact this.1.1 hs
    · exact this.1.2 hs
  · obtain ⟨d, hd, hf, hs⟩ := futPol_neg hC hinjF hXs hinj hinj' hDd hp
    have := (hq d.name (mem_fs hC hinjF hXs hinj hinj' hln hDd hd hf)).2
    cases c
    · exact this.elim (fun h => by cases h) (fun h => h hs)
    · simp [signOf] at hc

end

end Future
end EnfflashVerified
