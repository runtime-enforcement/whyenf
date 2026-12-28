/-
  How the logic's structure `withObl σF Γ` (`σF = withFut σ (withObl σ Γ) Fs`) differs from the
  engine's `withObl σ Γ` (`rel_fut`): the lets `Fs` and their causing obligations have fewer
  events (their rows over-approximate their bodies), their suppressing obligations more (the
  virtual requests where the let does not hold), and every other name the same events. So a
  formula where these names occur as `futPol` allows holds on the engine's structure where it
  holds on the logic's (`sat_fut_eng`, by `sat_mono`).
-/
import Proof.Future.Sem
import Proof.Logic.Polarity

namespace EnfflashVerified.Future
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashVerified.Logic Classical

variable {Voc : Vocabulary}

/-- How the names differ from the logic's structure to the engine's. -/
noncomputable def futPol (Γ : Set (Obl Voc)) (Fs : List (FLet Voc)) (e : Voc.ℰ) : Logic.Pol :=
  if ∃ f ∈ Fs, e = f.e then .pos
  else if ∃ o ∈ Γ, o.2.1 = e ∧ (∃ f ∈ Fs, o.1 = f.e) ∧ o.2.2 = .plus then .pos
  else if ∃ o ∈ Γ, o.2.1 = e ∧ (∃ f ∈ Fs, o.1 = f.e) ∧ o.2.2 = .minus then .neg
  else .eq

variable {σ : Draft.Str Voc} {Fs : List (FLet Voc)} {Γ : Set (Obl Voc)}

/-- **The logic's structure and the engine's**, given the plus direction of the engine's rows of
    the lets `Fs`, that no obligation's event is one of these lets, and that obligations are
    determined by their events. -/
theorem rel_fut (hplus : ∀ f ∈ Fs, ∀ i ds, (∃ v : (Voc.𝕍 → Voc.𝔻), f.xs.map v = ds ∧ f.body.sat (withObl σ Γ) v i) →
      (f.e, ds) ∈ σ.D i)
    (hob : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1) (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o') :
    RelP (futPol Γ Fs) (withObl (withFut σ (withObl σ Γ) Fs) Γ) (withObl σ Γ) := by
  refine ⟨rfl, fun i ev => ?_⟩
  by_cases h1 : ∃ f ∈ Fs, ev.1 = f.e
  · have hp : futPol Γ Fs ev.1 = .pos := by unfold futPol; rw [if_pos h1]
    refine ⟨fun h => absurd (hp.symm.trans h) (by simp), fun _ hev => ?_,
      fun h => absurd (hp.symm.trans h) (by simp)⟩
    obtain ⟨f, hf, he⟩ := h1
    rcases hev with hev | ⟨o, ho, he', -⟩
    · exact withObl_sub (withFut_sub hplus hev)
    · exact absurd (he.symm.trans he') (hob f hf o ho)
  have hnF : ∀ f ∈ Fs, ev.1 ≠ f.e := fun f hf he => h1 ⟨f, hf, he⟩
  by_cases h2 : ∃ o ∈ Γ, o.2.1 = ev.1 ∧ (∃ f ∈ Fs, o.1 = f.e) ∧ o.2.2 = .plus
  · have hp : futPol Γ Fs ev.1 = .pos := by unfold futPol; rw [if_neg h1, if_pos h2]
    refine ⟨fun h => absurd (hp.symm.trans h) (by simp), fun _ hev => ?_,
      fun h => absurd (hp.symm.trans h) (by simp)⟩
    obtain ⟨o, ho, he, -, hs⟩ := h2
    rcases hev with hev | ⟨o', ho', he', hv⟩
    · exact withObl_sub ((withFut_off hnF).1 hev)
    · have : o' = o := hfun o' ho' o ho (he'.symm.trans he.symm)
      subst this
      refine .inr ⟨o', ho', he', ?_⟩
      simp only [hs] at hv ⊢
      exact withFut_sub hplus hv
  by_cases h3 : ∃ o ∈ Γ, o.2.1 = ev.1 ∧ (∃ f ∈ Fs, o.1 = f.e) ∧ o.2.2 = .minus
  · have hp : futPol Γ Fs ev.1 = .neg := by unfold futPol; rw [if_neg h1, if_neg h2, if_pos h3]
    refine ⟨fun h => absurd (hp.symm.trans h) (by simp), fun h => absurd (hp.symm.trans h) (by simp),
      fun _ hev => ?_⟩
    obtain ⟨o, ho, he, -, hs⟩ := h3
    rcases hev with hev | ⟨o', ho', he', hv⟩
    · exact .inl ((withFut_off hnF).2 hev)
    · have : o' = o := hfun o' ho' o ho (he'.symm.trans he.symm)
      subst this
      refine .inr ⟨o', ho', he', ?_⟩
      simp only [hs] at hv ⊢
      exact fun h' => hv (withFut_sub hplus h')
  · have hp : futPol Γ Fs ev.1 = .eq := by unfold futPol; rw [if_neg h1, if_neg h2, if_neg h3]
    have hn : ev.1 ∉ futNames Γ Fs := by
      rintro (⟨f, hf, he⟩ | ⟨o, ho, he, hfo⟩)
      · exact h1 ⟨f, hf, he⟩
      · cases hs : o.2.2
        · exact h2 ⟨o, ho, he, hfo, hs⟩
        · exact h3 ⟨o, ho, he, hfo, hs⟩
    exact ⟨fun _ => withObl_fut_off hn, fun h => absurd (hp.symm.trans h) (by simp),
      fun h => absurd (hp.symm.trans h) (by simp)⟩

/-- **A formula where the lets `Fs` and their obligations occur as `futPol` allows positively
    holds on the engine's structure where it holds on the logic's.** -/
theorem sat_fut_eng (hR : RelP (futPol Γ Fs) (withObl (withFut σ (withObl σ Γ) Fs) Γ) (withObl σ Γ))
    {φ : UFormula Voc} (hφ : OccP (futPol Γ Fs) true φ) (v : (Voc.𝕍 → Voc.𝔻)) (i : ℕ)
    (h : φ.sat (withObl (withFut σ (withObl σ Γ) Fs) Γ) v i) : φ.sat (withObl σ Γ) v i :=
  (sat_mono _ hR φ true hφ v i).1 rfl h

end EnfflashVerified.Future
