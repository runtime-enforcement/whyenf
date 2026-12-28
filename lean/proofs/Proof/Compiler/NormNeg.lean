/-
  **`normalizeTrigger` with `p = false`** (the left side of a `since` let) keeps the meaning of
  the trigger read negatively, `guards → filter` (`NF`, what `toFormula false` means):
  `normalize_iff_false`. From `pg_aux`/`pr_aux` at `p = false` and `dedup`.
-/
import Proof.Compiler.Normalize

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- The trigger read negatively: where its guards hold (or it has none), its filter holds. -/
def NF (N : Names Efc.TVar V) (t : Enf.Trigger) (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  (t.guards = [] ∨ GS N t.guards σ w i) → T N t.filter σ w i

variable (hN : DomOk N)
include hN

theorem guards_dedup {t : Enf.Trigger} (h : TOk (S := S) N t) (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    (t.guards = [] ∨ GS N t.guards σ w i) ↔ (t.dedup.guards = [] ∨ GS N t.dedup.guards σ w i) := by
  let t0 : Enf.Trigger := { t with filter := Enf.mkF .TT }
  have h0 : TOk (S := S) N t0 := ⟨h.1, ok_TT ()⟩
  have hd : t0.dedup.guards = t.dedup.guards := rfl
  have hT : T (S := S) N (Enf.mkF .TT) σ w i := T_TT ()
  constructor
  · intro hg
    have := ((dedup_ok hN h0).2.2 σ w i ⟨hg, hT⟩).1
    rwa [hd] at this
  · intro hg
    exact (dedup_rev hN h0 σ w i ⟨by rwa [hd], by simpa [Enf.Trigger.dedup] using hT⟩).1

theorem tryPull_false {m : Enf.LetMap} {x : Efc.TVar} {aT : Bool} {t t1 : Enf.Trigger} (h : TOk (S := S) N t)
    (hq : Enf.hasQuant t.filter = false) (hp : Enf.tryPullingGuard m x false t aT = some t1) :
    TOk (S := S) N t1 ∧ ∀ σ w i, NF (S := S) N t1 σ w i ↔ NF N t σ w i := by
  rw [Enf.tryPullingGuard] at hp
  dsimp only at hp
  split at hp
  · cases hp; exact ⟨h, fun _ _ _ => Iff.rfl⟩
  · have hb : GOk (S := S) N (if t.guards.isEmpty then [[]] else t.guards) := by
      split
      · intro l hl g hg; simp at hl; subst hl; cases hg
      · exact h.1
    have hbne : (if t.guards.isEmpty then [[]] else t.guards) ≠ [] := by
      split
      · simp
      · rename_i hne; simpa using hne
    obtain ⟨tok, -, tsem⟩ := pg_aux hN m x aT t h _ hb t.filter false t1 h.2 hq hp
    obtain ⟨gg, e, rv⟩ := pr_aux hN m x aT t h _ hb hbne t.filter false t1 h.2 hq hp
    -- the base guards hold where the trigger's do
    have hB : ∀ (σ : Draft.Str S.voc) w i, (t.guards = [] ∨ GS N t.guards σ w i) →
        GS N (if t.guards.isEmpty then [[]] else t.guards) σ w i := by
      intro σ w i hg
      by_cases h0 : t.guards = []
      · simp only [h0, List.isEmpty_nil, if_true]; exact ⟨[], by simp, fun g hg => by cases hg⟩
      · rcases hg with hg | hg
        · exact absurd hg h0
        · simpa [h0] using hg
    refine ⟨tok, fun σ w i => ⟨fun h1 hg => ?_, fun h0 hg1 => ?_⟩⟩
    · by_contra hF
      obtain ⟨hG, hF1⟩ := tsem σ w i trivial (hB σ w i hg) (by simpa using hF)
      exact (by simpa using hF1 : ¬ T N t1.filter σ w i) (h1 (.inr hG))
    · by_contra hF1
      have hF : ¬ T N t.filter σ w i := by simpa using rv σ w i hg1 (by simpa using hF1)
      by_cases h00 : t.guards = []
      · exact hF (h0 (.inl h00))
      · rcases hg1 with hg1 | ⟨l, hl, hall⟩
        · exact (e hg1 σ w i) (by simpa using hF)
        · obtain ⟨b, hb', hsub⟩ := gg l hl
          have : (if t.guards.isEmpty then [[]] else t.guards) = t.guards := by simp [h00]
          rw [this] at hb'
          exact hF (h0 (.inr ⟨b, hb', fun g hg => hall g (hsub g hg)⟩))

theorem pullGuard_false {ctx : Enf.Ctx} {m : Enf.LetMap} {x : Efc.TVar} {t t' : Enf.Trigger} (h : TOk (S := S) N t)
    (hq : Enf.hasQuant t.filter = false) (hp : Enf.pullGuard ctx m x false t = some t') :
    TOk (S := S) N t' ∧ ∀ σ w i, NF (S := S) N t' σ w i ↔ NF N t σ w i := by
  rw [Enf.pullGuard] at hp
  simp only [Option.map_eq_some_iff] at hp
  obtain ⟨t1, h1, rfl⟩ := hp
  have k1 : TOk (S := S) N t1 ∧ ∀ σ w i, NF (S := S) N t1 σ w i ↔ NF N t σ w i := by
    cases hr : Enf.tryPullingGuard m x false t false with
    | none =>
      rw [hr] at h1
      by_cases ha : ctx.allowTable = true
      · simp only [ha, if_true] at h1; exact tryPull_false hN h hq h1
      · simp [ha] at h1
    | some r =>
      rw [hr] at h1; cases h1; exact tryPull_false hN h hq hr
  obtain ⟨d1, -, -⟩ := dedup_ok hN k1.1
  refine ⟨d1, fun σ w i => Iff.trans ?_ (k1.2 σ w i)⟩
  unfold NF
  rw [← guards_dedup hN k1.1 σ w i]
  rfl

theorem normalize_iff_false {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {t t' : Enf.Trigger} (h : TOk (S := S) N t) (hn : Enf.normalizeTrigger ctx m vars t false = .possible [t']) :
    TOk (S := S) N t' ∧ ∀ (σ : Draft.Str S.voc) w i, NF (S := S) N t' σ w i ↔ NF N t σ w i := by
  unfold Enf.normalizeTrigger at hn
  generalize (vars.getD (Enf.triggerVars t)) = xs at hn
  induction xs generalizing t' with
  | nil =>
    simp only [List.foldr_nil, Enf.Verdict.possible.injEq, List.cons.injEq, and_true] at hn
    subst hn; exact ⟨h, fun _ _ _ => Iff.rfl⟩
  | cons x xs ih =>
    simp only [List.foldr_cons] at hn
    generalize hr : xs.foldr _ (Enf.Verdict.possible [t]) = r at hn
    match r, hn with
    | .possible [t1], hn =>
      obtain ⟨hok1, hiff1⟩ := ih hr
      simp only at hn
      by_cases hq : (Enf.hasQuant t1.filter || t1.guards.any (·.any Enf.hasQuant)) = true
      · rw [if_pos hq] at hn; cases hn
      · rw [if_neg hq] at hn
        cases hp : Enf.pullGuard ctx m x false t1 with
        | none => rw [hp] at hn; cases hn
        | some t2 =>
          rw [hp] at hn
          simp only [Enf.Verdict.possible.injEq, List.cons.injEq, and_true] at hn
          subst hn
          have hq1 : Enf.hasQuant t1.filter = false := by
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hq; exact hq.1
          obtain ⟨k1, k2⟩ := pullGuard_false hN hok1 hq1 hp
          exact ⟨k1, fun σ w i => (k2 σ w i).trans (hiff1 σ w i)⟩
    | .impossible _, hn => cases hn
    | .possible [], hn => cases hn
    | .possible (_ :: _ :: _), hn => cases hn

end EnfflashVerified
