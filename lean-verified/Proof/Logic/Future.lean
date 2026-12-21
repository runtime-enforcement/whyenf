/-
  Local soundness of the rules that defer effects: `◇_I φ` (the effects of `φ` at the time
  `τᵢ + b`, with `b ∈ I`), `○_I φ` (at the next time-point, which comes at most one time unit
  later), `○…○ φ` with unbounded intervals, and `○…○ φ` made false. Each deferred effect is
  excused by the formula it serves.
-/
import Proof.Logic.Sound

namespace EnfflashVerified.Logic
open Paper

variable {Voc : Vocabulary} {S : Str Voc.toSignature} {dl : ℕ → ℕ}

def evSet (I : Interval) (b : ℕ) (φ : UFormula Voc) (𝒞 : CSet Voc) : CSet Voc :=
  {C' | ∃ C ∈ 𝒞, Uncond C ∧ (C ≠ ∅ ∨ 0 ∈ I) ∧ C' = deferEv b (.«until» I .top φ) '' C}

def nx1Set (I : Interval) (φ : UFormula Voc) (𝒞 : CSet Voc) : CSet Voc :=
  {C' | ∃ C ∈ 𝒞, Uncond C ∧ C ≠ ∅ ∧ C' = deferNx 1 (.next I φ) '' C}

def nxUSet (Is : List Interval) (φ : UFormula Voc) (𝒞 : CSet Voc) : CSet Voc :=
  {C' | ∃ C ∈ 𝒞, Uncond C ∧ C' = deferNx Is.length (nextsL Is φ) '' C}

def nxSSet (Is : List Interval) (φ : UFormula Voc) (𝒞 : CSet Voc) : CSet Voc :=
  {C' | ∃ C ∈ 𝒞, Uncond C ∧ C' = deferNx Is.length (.neg (nextsL Is φ)) '' C}

theorem covers_defer {c : LClause Voc} {α : Sign} {e : Voc.ℰ} {ts : List (Term Voc)}
    (htc : c.trig = .top) (hec : c.eff = .now α e ts) {w : Val Voc} (hw : w.Covers c.vars)
    (eff' : LEff Voc) (ha : eff'.args = ts) : w.Covers (⟨.top, eff'⟩ : LClause Voc).vars := by
  intro y hy
  apply hw
  simp only [LClause.vars, UFormula.fv, Set.empty_union, ha] at hy
  simp only [LClause.vars, htc, hec, UFormula.fv, LEff.args, Set.empty_union]
  exact hy

/-- **`◇_I φ`**: the effects of `φ` at the time `τᵢ + b`, excused if `◇_I φ` holds. -/
theorem sound_futEv {I : Interval} {b : ℕ} (hb : b ∈ I) (d₀ : Voc.𝔻) {φ : UFormula Voc}
    {𝒞 : CSet Voc} (ih : RwSoundP S dl .C φ 𝒞) :
    RwSoundP S dl .C (.«until» I .top φ) (evSet I b φ 𝒞) := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C₀, hC₀, hun, hne, rfl⟩ := hC
  refine ⟨fun _ => ?_, (fun h => by cases h)⟩
  by_cases hx : (UFormula.«until» I .top φ).sat S v i
  · exact hx
  have hfv : (UFormula.«until» I .top φ).fv = φ.fv := by simp [UFormula.fv]
  have hvφ : v.Covers (φ.fv ∪ G) := by rw [hfv] at hv; exact hv
  have hclφ : Clean φ (G ∪ φ.fv) :=
    hcl.2.mono φ (by intro y hy; rcases hy with hy | hy <;> simp_all)
  have hξ : ∀ w : Val Voc, (∀ y ∈ φ.fv, w y = v y) → ¬ (UFormula.«until» I .top φ).sat S w i :=
    fun w hw h => hx ((Mean.sat_congr _ S w v i (fun y hy => hw y (by rw [hfv] at hy; exact hy))).1 h)
  by_cases hC0 : C₀ = ∅
  · subst hC0
    have h0 : 0 ∈ I := hne.resolve_left (fun h => h rfl)
    have hφ := (ih ∅ hC₀ G Θ hdep (hclφ.mono φ Set.subset_union_left) i v hvφ hΘ
      (fun c hc => absurd hc (Set.notMem_empty c))).1 rfl
    exact absurd ⟨i, le_rfl, by rw [Nat.sub_self]; exact h0, hφ, fun k h1 h2 => absurd h2 (by omega)⟩ hx
  obtain ⟨c₀, hc₀⟩ := Set.nonempty_iff_ne_empty.2 hC0
  obtain ⟨_, α, e, ts, he₀⟩ := hun c₀ hc₀
  have hagree := extV_agree d₀ hvφ
  have h₀ := hsat (deferEv b (.«until» I .top φ) c₀) ⟨c₀, hc₀, rfl⟩ (extV v d₀) (extV_covers _ _ _)
    ((hdep _ _ fun y hy => hagree y (.inr hy)).2 hΘ) trivial
  simp only [deferEv, he₀, LEff.Holds] at h₀
  rcases h₀ with h₀ | ⟨hin, hτ, _⟩
  · exact absurd h₀ (hξ _ fun y hy => hagree y (.inl hy))
  refine ⟨dl (S.τ i + b), hin, by rw [hτ, Nat.add_sub_cancel_left]; exact hb, ?_, fun _ _ _ => trivial⟩
  refine (ih C₀ hC₀ (G ∪ φ.fv) _ (depOn_agree hdep v φ.fv) hclφ _ v
    (covers_mono hvφ (by intro y hy; rcases hy with hy | hy | hy <;> simp_all))
    ⟨hΘ, fun _ _ => rfl⟩ fun c hc w hw hΘw _ => ?_).1 rfl
  obtain ⟨htc, α', e', ts', hec⟩ := hun c hc
  have := hsat (deferEv b (.«until» I .top φ) c) ⟨c, hc, rfl⟩ w
    (by simp only [deferEv, hec]; exact covers_defer htc hec hw _ rfl) hΘw.1 trivial
  simp only [deferEv, hec, LEff.Holds] at this
  rcases this with h | ⟨_, _, hs⟩
  · exact absurd h (hξ w hΘw.2)
  · rw [hec]; exact hs

/-- **`○_I φ`** with `0, 1 ∈ I`: the effects of `φ` at the next time-point, which comes at most
    one time unit later. -/
theorem sound_futNext1 {I : Interval} (h0 : 0 ∈ I) (h1 : 1 ∈ I) (d₀ : Voc.𝔻) {φ : UFormula Voc}
    {𝒞 : CSet Voc} (ih : RwSoundP S dl .C φ 𝒞) : RwSoundP S dl .C (.next I φ) (nx1Set I φ 𝒞) := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C₀, hC₀, hun, hne, rfl⟩ := hC
  refine ⟨fun _ => ?_, (fun h => by cases h)⟩
  by_cases hx : (UFormula.next I φ).sat S v i
  · exact hx
  have hvφ : v.Covers (φ.fv ∪ G) := hv
  have hclφ : Clean φ (G ∪ φ.fv) := hcl
  have hξ : ∀ w : Val Voc, (∀ y ∈ φ.fv, w y = v y) → ¬ (UFormula.next I φ).sat S w i :=
    fun w hw h => hx ((Mean.sat_congr (UFormula.next I φ) S w v i hw).1 h)
  obtain ⟨c₀, hc₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨_, α, e, ts, he₀⟩ := hun c₀ hc₀
  have hagree := extV_agree d₀ hvφ
  have h₀ := hsat (deferNx 1 (.next I φ) c₀) ⟨c₀, hc₀, rfl⟩ (extV v d₀) (extV_covers _ _ _)
    ((hdep _ _ fun y hy => hagree y (.inr hy)).2 hΘ) trivial
  simp only [deferNx, he₀, LEff.Holds] at h₀
  have hgap : S.τ (i + 1) ≤ S.τ i + 1 := by simpa using h₀.1
  refine ⟨?_, by
    rcases (by omega : S.τ (i + 1) - S.τ i = 0 ∨ S.τ (i + 1) - S.τ i = 1) with h | h <;>
      rw [h] <;> assumption⟩
  refine (ih C₀ hC₀ (G ∪ φ.fv) _ (depOn_agree hdep v φ.fv) hclφ _ v
    (covers_mono hvφ (by intro y hy; rcases hy with hy | hy | hy <;> simp_all))
    ⟨hΘ, fun _ _ => rfl⟩ fun c hc w hw hΘw _ => ?_).1 rfl
  obtain ⟨htc, α', e', ts', hec⟩ := hun c hc
  have := hsat (deferNx 1 (.next I φ) c) ⟨c, hc, rfl⟩ w
    (by simp only [deferNx, hec]; exact covers_defer htc hec hw _ rfl) hΘw.1 trivial
  simp only [deferNx, hec, LEff.Holds] at this
  rcases this.2 with h | hs
  · exact absurd h (hξ w hΘw.2)
  · rw [hec]; exact hs

/-- **`○…○ φ` with unbounded intervals**: the effects of `φ` that many time-points later. -/
theorem sound_futNextU {Is : List Interval} (hne : Is ≠ []) (hU : ∀ I ∈ Is, ∀ k : ℕ, k ∈ I)
    {φ : UFormula Voc} {𝒞 : CSet Voc} (ih : RwSoundP S dl .C φ 𝒞) :
    RwSoundP S dl .C (nextsL Is φ) (nxUSet Is φ 𝒞) := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C₀, hC₀, hun, rfl⟩ := hC
  refine ⟨fun _ => ?_, (fun h => by cases h)⟩
  by_cases hx : (nextsL Is φ).sat S v i
  · exact hx
  have hvφ : v.Covers (φ.fv ∪ G) := by rw [fv_nextsL] at hv; exact hv
  have hξ : ∀ w : Val Voc, (∀ y ∈ φ.fv, w y = v y) → ¬ (nextsL Is φ).sat S w i :=
    fun w hw h => hx ((Mean.sat_congr _ S w v i (fun y hy => hw y (by rw [fv_nextsL] at hy; exact hy))).1 h)
  refine sat_nextsL_full S φ v Is hU i ?_
  refine (ih C₀ hC₀ (G ∪ φ.fv) _ (depOn_agree hdep v φ.fv) (clean_nextsL φ Is G hne hcl) _ v
    (covers_mono hvφ (by intro y hy; rcases hy with hy | hy | hy <;> simp_all))
    ⟨hΘ, fun _ _ => rfl⟩ fun c hc w hw hΘw _ => ?_).1 rfl
  obtain ⟨htc, α', e', ts', hec⟩ := hun c hc
  have := hsat (deferNx Is.length (nextsL Is φ) c) ⟨c, hc, rfl⟩ w
    (by simp only [deferNx, hec]; exact covers_defer htc hec hw _ rfl) hΘw.1 trivial
  simp only [deferNx, hec, LEff.Holds] at this
  rcases this.2 with h | hs
  · exact absurd h (hξ w hΘw.2)
  · rw [hec]; exact hs

/-- **`○…○ φ` made false**: `φ` made false that many time-points later. -/
theorem sound_futNextS {Is : List Interval} (hne : Is ≠ []) {φ : UFormula Voc} {𝒞 : CSet Voc}
    (ih : RwSoundP S dl .S φ 𝒞) : RwSoundP S dl .S (nextsL Is φ) (nxSSet Is φ 𝒞) := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C₀, hC₀, hun, rfl⟩ := hC
  refine ⟨(fun h => by cases h), fun _ hx => ?_⟩
  have hvφ : v.Covers (φ.fv ∪ G) := by rw [fv_nextsL] at hv; exact hv
  refine (ih C₀ hC₀ (G ∪ φ.fv) _ (depOn_agree hdep v φ.fv) (clean_nextsL φ Is G hne hcl) _ v
    (covers_mono hvφ (by intro y hy; rcases hy with hy | hy | hy <;> simp_all))
    ⟨hΘ, fun _ _ => rfl⟩ fun c hc w hw hΘw _ => ?_).2 rfl (sat_nextsL_imp S φ v Is i hx)
  obtain ⟨htc, α', e', ts', hec⟩ := hun c hc
  have := hsat (deferNx Is.length (.neg (nextsL Is φ)) c) ⟨c, hc, rfl⟩ w
    (by simp only [deferNx, hec]; exact covers_defer htc hec hw _ rfl) hΘw.1 trivial
  simp only [deferNx, hec, LEff.Holds] at this
  rcases this.2 with h | hs
  · exact absurd ((Mean.sat_congr (nextsL Is φ) S v w i
      (fun y hy => (hΘw.2 y (by rw [fv_nextsL] at hy; exact hy)).symm)).1 hx) h
  · rw [hec]; exact hs

end EnfflashVerified.Logic
