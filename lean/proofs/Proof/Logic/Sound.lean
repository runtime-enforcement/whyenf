/-
  Local soundness of each enforcement rule (`RwSoundP`).
-/
import Proof.Logic.Rw

namespace EnfflashVerified.Logic
open Paper

variable {Voc : Vocabulary} (S : Str Voc.toSignature) (dl : ℕ → ℕ)

/-- If every clause of an alternative is satisfied, `φ` holds (`C`) or fails (`S`). -/
def RwSoundP (α : Mode) (φ : UFormula Voc) (𝒞 : CSet Voc) : Prop :=
  ∀ C ∈ 𝒞, ∀ (G : Set Voc.𝕍) (Θ : Val Voc → Prop), DepOn Θ G → Clean φ G →
    ∀ i (v : Val Voc), v.Covers (φ.fv ∪ G) → Θ v → (∀ c ∈ C, SatRel S dl Θ c i) →
      (α = .C → φ.sat S v i) ∧ (α = .S → ¬ φ.sat S v i)

theorem sound_top : RwSoundP S dl .C .top {∅} :=
  fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ => trivial, (fun h => by cases h)⟩

theorem sound_predC (e : Voc.ℰ) (ts : List (Term Voc)) :
    RwSoundP S dl .C (.pred e ts) {{⟨.top, .now .plus e ts⟩}} := by
  intro C hC G Θ _ _ i v hv hΘ hsat
  rw [Set.mem_singleton_iff] at hC; subst hC
  refine ⟨fun _ => hsat _ (Set.mem_singleton _) v (covers_mono hv ?_) hΘ trivial, (fun h => by cases h)⟩
  intro y hy; simp only [LClause.vars, UFormula.fv, LEff.args, Set.empty_union] at hy; exact .inl hy

theorem sound_predS (e : Voc.ℰ) (ts : List (Term Voc)) :
    RwSoundP S dl .S (.pred e ts) {{⟨.pred e ts, .now .minus e ts⟩}} := by
  intro C hC G Θ _ _ i v hv hΘ hsat
  rw [Set.mem_singleton_iff] at hC; subst hC
  refine ⟨(fun h => by cases h), fun _ hp => hsat _ (Set.mem_singleton _) v (covers_mono hv ?_) hΘ hp hp⟩
  intro y hy; simp only [LClause.vars, UFormula.fv, LEff.args, Set.union_self] at hy; exact .inl hy

variable {S dl}

theorem sound_neg {α : Mode} {φ : UFormula Voc} {𝒞 : CSet Voc} (ih : RwSoundP S dl α.flip φ 𝒞) :
    RwSoundP S dl α (.neg φ) 𝒞 := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  have := ih C hC G Θ hdep (hcl.mono φ Set.subset_union_left) i v hv hΘ hsat
  cases α
  · exact ⟨fun _ => this.2 rfl, (fun h => by cases h)⟩
  · exact ⟨(fun h => by cases h), fun _ h => h (this.1 rfl)⟩

theorem sub3 {G A B : Set Voc.𝕍} : G ⊆ G ∪ A ∪ B := Set.subset_union_left.trans Set.subset_union_left

theorem sound_andC {φ ψ : UFormula Voc} {𝒞₁ 𝒞₂ : CSet Voc} (ih1 : RwSoundP S dl .C φ 𝒞₁)
    (ih2 : RwSoundP S dl .C ψ 𝒞₂) : RwSoundP S dl .C (.and φ ψ) (tensor 𝒞₁ 𝒞₂) := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C₁, h1, C₂, h2, rfl⟩ := hC
  refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by cases h)⟩
  · exact (ih1 C₁ h1 G Θ hdep (hcl.1.mono φ sub3) i v
      (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_left)) hΘ
      fun c hc => hsat c (.inl hc)).1 rfl
  · exact (ih2 C₂ h2 G Θ hdep (hcl.2.mono ψ sub3) i v
      (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_right)) hΘ
      fun c hc => hsat c (.inr hc)).1 rfl

/-- Making `φ` false where the filter `χ` holds makes `φ ∧ χ` false. -/
theorem sound_filt {φ φ' χ : UFormula Voc} {𝒞 : CSet Voc} (ih : RwSoundP S dl .S φ 𝒞)
    (hfv : φ.fv ∪ χ.fv ⊆ φ'.fv) (hcl : ∀ G, Clean φ' G → Clean φ (G ∪ χ.fv))
    (hsat' : ∀ v i, φ'.sat S v i → φ.sat S v i ∧ χ.sat S v i) :
    RwSoundP S dl .S φ' (filt χ 𝒞) := by
  intro C hC G Θ hdep hcl' i v hv hΘ hsat
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  refine ⟨(fun h => by cases h), fun _ hφ' => ?_⟩
  obtain ⟨hφ, hχ⟩ := hsat' v i hφ'
  let Θ' : Val Voc → Prop := fun w => Θ w ∧ w.Covers χ.fv ∧ χ.sat S w i
  have hdep' : DepOn Θ' (G ∪ χ.fv) := by
    intro w w' hw
    have h1 := hdep w w' fun y hy => hw y (.inl hy)
    have h2 : ∀ y ∈ χ.fv, w y = w' y := fun y hy => hw y (.inr hy)
    simp only [Θ', h1, Mean.sat_congr χ S w w' i h2]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, fun y hy => (h2 y hy) ▸ b y hy, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, fun y hy => (h2 y hy).symm ▸ b y hy, c⟩
  refine (ih C₀ hC₀ (G ∪ χ.fv) Θ' hdep' (hcl G hcl') i v ?_
    ⟨hΘ, covers_mono hv (fun y hy => .inl (hfv (.inr hy))), hχ⟩ ?_).2 rfl hφ
  · intro y hy
    rcases hy with hy | hy | hy
    · exact hv y (.inl (hfv (.inl hy)))
    · exact hv y (.inr hy)
    · exact hv y (.inl (hfv (.inr hy)))
  · intro c hc w hw hΘw htr
    refine hsat _ ⟨c, hc, rfl⟩ w ?_ hΘw.1 ⟨htr, hΘw.2.2⟩
    intro y hy
    simp only [LClause.vars, UFormula.fv] at hy
    rcases hy with (hy | hy) | hy
    · exact hw y (.inl hy)
    · exact hΘw.2.1 y hy
    · exact hw y (.inr hy)

theorem sound_andSL {φ ψ : UFormula Voc} {𝒞 : CSet Voc} (ih : RwSoundP S dl .S φ 𝒞) :
    RwSoundP S dl .S (.and φ ψ) (filt ψ 𝒞) :=
  sound_filt ih le_rfl (fun G h => h.1.mono φ (Set.union_subset_union_left _ Set.subset_union_left))
    fun _ _ h => h

theorem sound_andSR {φ ψ : UFormula Voc} {𝒞 : CSet Voc} (ih : RwSoundP S dl .S ψ 𝒞) :
    RwSoundP S dl .S (.and φ ψ) (filt φ 𝒞) :=
  sound_filt ih (by simp [UFormula.fv, Set.union_comm])
    (fun G h => h.2.mono ψ (by intro y hy; rcases hy with hy | hy <;> simp_all))
    fun _ _ h => ⟨h.2, h.1⟩

theorem sound_exC (x : Voc.𝕍) (d : Voc.𝔻) {φ : UFormula Voc} {𝒞 : CSet Voc}
    (hsub : ∀ C ∈ 𝒞, ∀ c ∈ C, (c.subst x d).isSome) (ih : RwSoundP S dl .C φ 𝒞) :
    RwSoundP S dl .C (.ex x φ) (substSet x d 𝒞) := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  refine ⟨fun _ => ⟨d, ?_⟩, (fun h => by cases h)⟩
  obtain ⟨hxG, hcl'⟩ := hcl
  let Θ' : Val Voc → Prop := fun w => Θ w ∧ w x = some d
  have hdep' : DepOn Θ' (G ∪ {x}) := by
    intro w w' hw
    simp only [Θ', hdep w w' fun y hy => hw y (.inl hy), hw x (.inr rfl)]
  refine (ih C₀ hC₀ (G ∪ {x}) Θ' hdep' (hcl'.mono φ Set.subset_union_left) i (v.upd x d) ?_
    ⟨depOn_upd hdep hxG v d hΘ, by simp [Val.upd]⟩ ?_).1 rfl
  · refine covers_upd x d (covers_mono hv ?_)
    rintro y ⟨hy | hy | hy, hyx⟩
    · exact .inl ⟨hy, hyx⟩
    · exact .inr hy
    · exact absurd hy hyx
  · intro c hc w hw hΘw htr
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (hsub C₀ hC₀ c hc)
    obtain ⟨hv', ht, he⟩ := LClause.subst_spec hc'
    have hw0 : w.upd x d = w := Val.upd_eq_self w hΘw.2
    have := hsat c' ⟨c, hc, by simp [hc']⟩ w (covers_mono hw hv') hΘw.1 (by rw [ht, hw0]; exact htr)
    rwa [he, hw0] at this

theorem sound_exS (x : Voc.𝕍) {φ : UFormula Voc} {𝒞 : CSet Voc} (ih : RwSoundP S dl .S φ 𝒞) :
    RwSoundP S dl .S (.ex x φ) 𝒞 := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  refine ⟨(fun h => by cases h), fun _ ⟨d, hd⟩ => ?_⟩
  obtain ⟨hxG, hcl'⟩ := hcl
  refine (ih C hC G Θ hdep (hcl'.mono φ sub3) i (v.upd x d) ?_ (depOn_upd hdep hxG v d hΘ) hsat).2
    rfl hd
  refine covers_upd x d (covers_mono hv ?_)
  rintro y ⟨hy | hy, hyx⟩
  · exact .inl ⟨hy, hyx⟩
  · exact .inr hy

theorem sound_untilC0 {I : Interval} {φ ψ : UFormula Voc} {𝒞 : CSet Voc} (h0 : 0 ∈ I)
    (ih : RwSoundP S dl .C ψ 𝒞) : RwSoundP S dl .C (.«until» I φ ψ) 𝒞 := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  refine ⟨fun _ => ⟨i, le_rfl, by rw [Nat.sub_self]; exact h0, ?_, fun k h1 h2 => absurd h2 (by omega)⟩,
    (fun h => by cases h)⟩
  exact (ih C hC G Θ hdep (hcl.2.mono ψ sub3) i v
    (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_right)) hΘ hsat).1 rfl

theorem sound_untilS {I : Interval} {φ ψ : UFormula Voc} {𝒞 : CSet Voc} (h0 : 0 ∉ I)
    (ih : RwSoundP S dl .S φ 𝒞) : RwSoundP S dl .S (.«until» I φ ψ) 𝒞 := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  refine ⟨(fun h => by cases h), fun _ ⟨j, hj, hI, _, hk⟩ => ?_⟩
  have hφ := (ih C hC G Θ hdep (hcl.1.mono φ sub3) i v
    (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_left)) hΘ hsat).2 rfl
  rcases Nat.lt_or_ge i j with hij | hij
  · exact hφ (hk i le_rfl hij)
  · have : j = i := by omega
    subst this; rw [Nat.sub_self] at hI; exact h0 hI

theorem sound_untilS0 {I : Interval} {φ ψ : UFormula Voc} {𝒞₁ 𝒞₂ : CSet Voc}
    (ih1 : RwSoundP S dl .S φ 𝒞₁) (ih2 : RwSoundP S dl .S ψ 𝒞₂) :
    RwSoundP S dl .S (.«until» I φ ψ) (tensor 𝒞₁ 𝒞₂) := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C₁, h1, C₂, h2, rfl⟩ := hC
  refine ⟨(fun h => by cases h), fun _ ⟨j, hj, _, hψ, hk⟩ => ?_⟩
  have hφ := (ih1 C₁ h1 G Θ hdep (hcl.1.mono φ sub3) i v
    (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_left)) hΘ
    fun c hc => hsat c (.inl hc)).2 rfl
  have hψ' := (ih2 C₂ h2 G Θ hdep (hcl.2.mono ψ sub3) i v
    (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_right)) hΘ
    fun c hc => hsat c (.inr hc)).2 rfl
  rcases Nat.lt_or_ge i j with hij | hij
  · exact hφ (hk i le_rfl hij)
  · have : j = i := by omega
    subst this; exact hψ' hψ

theorem sound_sinceC0 {I : Interval} {φ ψ : UFormula Voc} {𝒞 : CSet Voc} (h0 : 0 ∈ I)
    (ih : RwSoundP S dl .C ψ 𝒞) : RwSoundP S dl .C (.since I φ ψ) 𝒞 := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  refine ⟨fun _ => ⟨i, le_rfl, by rw [Nat.sub_self]; exact h0, ?_, fun k h1 h2 => absurd h2 (by omega)⟩,
    (fun h => by cases h)⟩
  exact (ih C hC G Θ hdep (hcl.2.mono ψ sub3) i v
    (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_right)) hΘ hsat).1 rfl

theorem sound_sinceS {I : Interval} {φ ψ : UFormula Voc} {𝒞 : CSet Voc} (h0 : 0 ∉ I)
    (ih : RwSoundP S dl .S φ 𝒞) : RwSoundP S dl .S (.since I φ ψ) 𝒞 := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  refine ⟨(fun h => by cases h), fun _ ⟨j, hj, hI, _, hk⟩ => ?_⟩
  have hφ := (ih C hC G Θ hdep (hcl.1.mono φ sub3) i v
    (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_left)) hΘ hsat).2 rfl
  rcases Nat.lt_or_ge j i with hij | hij
  · exact hφ (hk i hij le_rfl)
  · have : j = i := by omega
    subst this; rw [Nat.sub_self] at hI; exact h0 hI

theorem sound_sinceS0 {I : Interval} {φ ψ : UFormula Voc} {𝒞₁ 𝒞₂ : CSet Voc}
    (ih1 : RwSoundP S dl .S φ 𝒞₁) (ih2 : RwSoundP S dl .S ψ 𝒞₂) :
    RwSoundP S dl .S (.since I φ ψ) (tensor 𝒞₁ 𝒞₂) := by
  intro C hC G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C₁, h1, C₂, h2, rfl⟩ := hC
  refine ⟨(fun h => by cases h), fun _ ⟨j, hj, _, hψ, hk⟩ => ?_⟩
  have hφ := (ih1 C₁ h1 G Θ hdep (hcl.1.mono φ sub3) i v
    (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_left)) hΘ
    fun c hc => hsat c (.inl hc)).2 rfl
  have hψ' := (ih2 C₂ h2 G Θ hdep (hcl.2.mono ψ sub3) i v
    (covers_mono hv (Set.union_subset_union_left _ Set.subset_union_right)) hΘ
    fun c hc => hsat c (.inr hc)).2 rfl
  rcases Nat.lt_or_ge j i with hij | hij
  · exact hφ (hk i hij le_rfl)
  · have : j = i := by omega
    subst this; exact hψ' hψ

/-- A clause and its weaker-triggered version: whenever the first fires, so does the second. -/
def Weaker (c c' : LClause Voc) : Prop :=
  c'.eff = c.eff ∧ c'.vars ⊆ c.vars ∧ ∀ (S : Str Voc.toSignature) w i, c.trig.sat S w i → c'.trig.sat S w i

theorem sound_weaken {α : Mode} {φ : UFormula Voc} {𝒞 𝒞' : CSet Voc} (ih : RwSoundP S dl α φ 𝒞)
    (h : ∀ C' ∈ 𝒞', ∃ C ∈ 𝒞, ∀ c ∈ C, ∃ c' ∈ C', Weaker c c') : RwSoundP S dl α φ 𝒞' := by
  intro C' hC' G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C, hC, hw⟩ := h C' hC'
  refine ih C hC G Θ hdep hcl i v hv hΘ fun c hc w hcov hΘw htr => ?_
  obtain ⟨c', hc', he, hvars, ht⟩ := hw c hc
  have := hsat c' hc' w (covers_mono hcov hvars) hΘw (ht S w i htr)
  rwa [he] at this

/-- `Weaker` on the structures where `P` holds. -/
def WeakerOn (P : Str Voc.toSignature → Prop) (c c' : LClause Voc) : Prop :=
  c'.eff = c.eff ∧ c'.vars ⊆ c.vars ∧ ∀ (S : Str Voc.toSignature), P S → ∀ w i, c.trig.sat S w i → c'.trig.sat S w i

theorem sound_weakenOn {P : Str Voc.toSignature → Prop} (hP : P S) {α : Mode} {φ : UFormula Voc}
    {𝒞 𝒞' : CSet Voc} (ih : RwSoundP S dl α φ 𝒞)
    (h : ∀ C' ∈ 𝒞', ∃ C ∈ 𝒞, ∀ c ∈ C, ∃ c' ∈ C', WeakerOn P c c') : RwSoundP S dl α φ 𝒞' := by
  intro C' hC' G Θ hdep hcl i v hv hΘ hsat
  obtain ⟨C, hC, hw⟩ := h C' hC'
  refine ih C hC G Θ hdep hcl i v hv hΘ fun c hc w hcov hΘw htr => ?_
  obtain ⟨c', hc', he, hvars, ht⟩ := hw c hc
  have := hsat c' hc' w (covers_mono hcov hvars) hΘw (ht S hP w i htr)
  rwa [he] at this

end EnfflashVerified.Logic
