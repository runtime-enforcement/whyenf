/- **The compiler finds a guard where the guard rules of the paper (Figure 6) give one**, for one variable and one formula.
   Not covered: rule Vac (`⊤` guards every variable negatively): on `⊤` alone `pullGuardAux` gives nothing; `acSimplify` removes `⊤`
   inside a formula. -/
import Proof.New.Typing.AllExact
set_option linter.unusedVariables false
open Efc Efc.Enf
namespace GuardPull
variable {m : LetMap} {x : TVar} {al : Bool}

/-- Figure 6 on the compiler's formulas, without Vac; also for OR and IMPLIES. An event or let guards if `guardQuality` says so. -/
inductive Grd (m : LetMap) (x : TVar) (al : Bool) : Bool → TF → Prop
  | ev {e ts i} : dummyVar x ∈ ts → (guardQuality m e).1 = false → ((guardQuality m e).2 = true → al = true) → Grd m x al true (.mk (.pred e ts) i)
  | eq {c i} : Grd m x al true (.mk (.eqConst (dummyVar x) c) i)
  | neg {p f i} : Grd m x al (!p) f → Grd m x al p (.mk (.neg f) i)
  | andP {s fs f i} : f ∈ fs → Grd m x al true f → Grd m x al true (.mk (.and s fs) i)
  | andN {s fs i} : (∀ f ∈ fs, Grd m x al false f) → Grd m x al false (.mk (.and s fs) i)
  | orP {s fs i} : (∀ f ∈ fs, Grd m x al true f) → Grd m x al true (.mk (.or s fs) i)
  | orN {s fs f i} : f ∈ fs → Grd m x al false f → Grd m x al false (.mk (.or s fs) i)
  | impP {s f g i} : Grd m x al false f → Grd m x al true g → Grd m x al true (.mk (.imp s f g) i)
  | impL {s f g i} : Grd m x al true f → Grd m x al false (.mk (.imp s f g) i)
  | impR {s f g i} : Grd m x al false g → Grd m x al false (.mk (.imp s f g) i)
  | label {p s f i} : Grd m x al p f → Grd m x al p (.mk (.label s f) i)

theorem tbeq_refl (y : TVar) : (dummyVar y == dummyVar y) = true := by
  show Efc.Term.beq _ _ = true
  simp only [dummyVar, Efc.Term.beq]
  obtain ⟨a, b⟩ := y
  show (a == a && b == b) = true
  simp

theorem find_some {tr base p} : ∀ {fs : List TF} {f}, f ∈ fs → (∃ t, pullGuardAux m x al tr base p f = some t) →
    ∀ i, ∃ r, pullGuardFind m x al tr base p fs i = some r
  | g :: fs, f, hf, h, i => by
    simp only [pullGuardFind]
    cases hg : pullGuardAux m x al tr base p g with
    | some t => exact ⟨_, rfl⟩
    | none =>
      rcases List.mem_cons.1 hf with rfl | hf
      · obtain ⟨t, h⟩ := h; rw [h] at hg; cases hg
      · exact find_some hf h (i + 1)

theorem all_some {tr base p} : ∀ {fs : List TF}, (∀ f ∈ fs, ∃ t, pullGuardAux m x al tr base p f = some t) →
    ∃ r, pullGuardAll m x al tr base p fs = some r
  | [], _ => ⟨[], by simp only [pullGuardAll]⟩
  | f :: fs, h => by
    obtain ⟨t, ht⟩ := h f (.head _)
    obtain ⟨ts, hs⟩ := all_some (fs := fs) fun g hg => h g (.tail _ hg)
    exact ⟨t :: ts, by simp only [pullGuardAll, ht, hs]; rfl⟩

/-- **A guarded variable gets a guard.** -/
theorem pull_some {tr base p f} (h : Grd m x al p f) : ∃ t, pullGuardAux m x al tr base p f = some t := by
  induction h with
  | @ev e ts i h1 h2 h3 =>
    simp only [pullGuardAux]
    have ha : (ts.any fun y => y == dummyVar x) = true := List.any_eq_true.2 ⟨_, h1, tbeq_refl x⟩
    rw [if_pos ha, if_neg]
    · exact ⟨_, rfl⟩
    · rw [h2]; cases h : (guardQuality m e).2 <;> simp_all
  | eq => simp only [pullGuardAux]; rw [if_pos (tbeq_refl x)]; exact ⟨_, rfl⟩
  | neg _ ih | label _ ih => obtain ⟨t, h⟩ := ih; simp only [pullGuardAux, h]; exact ⟨_, rfl⟩
  | andP hf _ ih | orN hf _ ih => obtain ⟨r, h⟩ := find_some hf ih 0; simp only [pullGuardAux, h]; exact ⟨_, rfl⟩
  | andN _ ih | orP _ ih => obtain ⟨r, h⟩ := all_some ih; simp only [pullGuardAux, h]; exact ⟨_, rfl⟩
  | impP _ _ ih ih' => obtain ⟨t, h⟩ := ih; obtain ⟨t', h'⟩ := ih'; simp only [pullGuardAux, h, h']; exact ⟨_, rfl⟩
  | impL _ ih => obtain ⟨t, h⟩ := ih; simp only [pullGuardAux, h]; exact ⟨_, rfl⟩
  | @impR s f g i _ ih =>
    obtain ⟨t, h⟩ := ih; simp only [pullGuardAux, h]
    cases pullGuardAux m x al tr base true f <;> exact ⟨_, rfl⟩

/-- **`pullGuard` gives a trigger with a guard for `x`** if the filter guards `x`. -/
theorem pullGuard_some {ctx : Ctx} {p t} (h : Grd m x false p t.filter ∨ ctx.allowTable = true ∧ Grd m x true p t.filter) :
    ∃ t', pullGuard ctx m x p t = some t' := by
  have one : ∀ {al}, Grd m x al p t.filter → ∃ t', tryPullingGuard m x p t al = some t' := by
    intro al h
    unfold tryPullingGuard; dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact pull_some h
  unfold pullGuard; dsimp only
  cases h0 : tryPullingGuard m x p t false with
  | some t' => exact ⟨_, rfl⟩
  | none =>
    rcases h with h | ⟨ha, h⟩
    · obtain ⟨t', h'⟩ := one h; rw [h'] at h0; cases h0
    · obtain ⟨t', h'⟩ := one h; simp only [ha, h', if_true]; exact ⟨_, rfl⟩
end GuardPull
