/-
  The enforcement rules (`Rw`) and their soundness (`rw_sound`): for a closed formula, if the
  clauses of one alternative are satisfied at every time-point, the formula holds at every
  time-point (`enforced_always`). Lets are enforced through their obligations (`Γ`), which
  must mean what they ask (`OblSem`).
-/
import Proof.Logic.Future

namespace EnfflashVerified.Logic
open Paper

variable {Voc : Vocabulary}

/-- An obligation `(e, o, α)`: an event `o(ā)` asks `e(ā)` to hold (`+`) or to fail (`−`). -/
abbrev Obl (Voc : Vocabulary) := Voc.ℰ × Voc.ℰ × Sign

/-- The obligations mean what they ask, in `S`. -/
def OblSem (S : Str Voc.toSignature) (Γ : Set (Obl Voc)) : Prop :=
  ∀ o ∈ Γ, ∀ i (ds : List Voc.𝔻), (∃ ev ∈ S.D i, ev.e = o.2.1 ∧ ev.args = ds) →
    (o.2.2 = .plus → ∃ ev ∈ S.D i, ev.e = o.1 ∧ ev.args = ds) ∧
    (o.2.2 = .minus → ¬ ∃ ev ∈ S.D i, ev.e = o.1 ∧ ev.args = ds)

variable (Γ : Set (Obl Voc)) (P : Str Voc.toSignature → Prop) in
/-- `φ ↪^α 𝒞`: enforcing any alternative `C ∈ 𝒞` makes `φ` true (`C`) or false (`S`), on the
    structures where `P` holds (which the weakening of triggers may assume). -/
inductive Rw : Mode → UFormula Voc → CSet Voc → Prop
  | top : Rw .C .top {∅}
  | predC (e : Voc.ℰ) (ts : List (Term Voc)) : Rw .C (.pred e ts) {{⟨.top, .now .plus e ts⟩}}
  | predS (e : Voc.ℰ) (ts : List (Term Voc)) : Rw .S (.pred e ts) {{⟨.pred e ts, .now .minus e ts⟩}}
  | neg {α : Mode} {φ : UFormula Voc} {𝒞 : CSet Voc} : Rw α.flip φ 𝒞 → Rw α (.neg φ) 𝒞
  | andC {φ ψ : UFormula Voc} {𝒞₁ 𝒞₂ : CSet Voc} :
      Rw .C φ 𝒞₁ → Rw .C ψ 𝒞₂ → Rw .C (.and φ ψ) (tensor 𝒞₁ 𝒞₂)
  | andSL {φ ψ : UFormula Voc} {𝒞 : CSet Voc} : Rw .S φ 𝒞 → Rw .S (.and φ ψ) (filt ψ 𝒞)
  | andSR {φ ψ : UFormula Voc} {𝒞 : CSet Voc} : Rw .S ψ 𝒞 → Rw .S (.and φ ψ) (filt φ 𝒞)
  | exC (x : Voc.𝕍) (d : Voc.𝔻) {φ : UFormula Voc} {𝒞 : CSet Voc} : Rw .C φ 𝒞 →
      (∀ C ∈ 𝒞, ∀ c ∈ C, (c.subst x d).isSome) → Rw .C (.ex x φ) (substSet x d 𝒞)
  | exS (x : Voc.𝕍) {φ : UFormula Voc} {𝒞 : CSet Voc} : Rw .S φ 𝒞 → Rw .S (.ex x φ) 𝒞
  | untilC0 {I : Interval} {φ ψ : UFormula Voc} {𝒞 : CSet Voc} :
      0 ∈ I → Rw .C ψ 𝒞 → Rw .C (.«until» I φ ψ) 𝒞
  | untilS {I : Interval} {φ ψ : UFormula Voc} {𝒞 : CSet Voc} :
      0 ∉ I → Rw .S φ 𝒞 → Rw .S (.«until» I φ ψ) 𝒞
  | untilS0 {I : Interval} {φ ψ : UFormula Voc} {𝒞₁ 𝒞₂ : CSet Voc} :
      Rw .S φ 𝒞₁ → Rw .S ψ 𝒞₂ → Rw .S (.«until» I φ ψ) (tensor 𝒞₁ 𝒞₂)
  /-- A `since` whose interval has `0` holds once its right side does now. -/
  | sinceC0 {I : Interval} {φ ψ : UFormula Voc} {𝒞 : CSet Voc} :
      0 ∈ I → Rw .C ψ 𝒞 → Rw .C (.since I φ ψ) 𝒞
  /-- A `since` whose interval lacks `0` fails once its left side does now. -/
  | sinceS {I : Interval} {φ ψ : UFormula Voc} {𝒞 : CSet Voc} :
      0 ∉ I → Rw .S φ 𝒞 → Rw .S (.since I φ ψ) 𝒞
  /-- A `since` fails once both its sides do now. -/
  | sinceS0 {I : Interval} {φ ψ : UFormula Voc} {𝒞₁ 𝒞₂ : CSet Voc} :
      Rw .S φ 𝒞₁ → Rw .S ψ 𝒞₂ → Rw .S (.since I φ ψ) (tensor 𝒞₁ 𝒞₂)
  | futEv {I : Interval} {b : ℕ} (d₀ : Voc.𝔻) {φ : UFormula Voc} {𝒞 : CSet Voc} :
      b ∈ I → Rw .C φ 𝒞 → Rw .C (.«until» I .top φ) (evSet I b φ 𝒞)
  | futNext1 {I : Interval} (d₀ : Voc.𝔻) {φ : UFormula Voc} {𝒞 : CSet Voc} :
      0 ∈ I → 1 ∈ I → Rw .C φ 𝒞 → Rw .C (.next I φ) (nx1Set I φ 𝒞)
  | futNextU {Is : List Interval} {φ : UFormula Voc} {𝒞 : CSet Voc} : Is ≠ [] →
      (∀ I ∈ Is, ∀ k : ℕ, k ∈ I) → Rw .C φ 𝒞 → Rw .C (nextsL Is φ) (nxUSet Is φ 𝒞)
  | futNextS {Is : List Interval} {φ : UFormula Voc} {𝒞 : CSet Voc} : Is ≠ [] →
      Rw .S φ 𝒞 → Rw .S (nextsL Is φ) (nxSSet Is φ 𝒞)
  | weaken {α : Mode} {φ : UFormula Voc} {𝒞 𝒞' : CSet Voc} : Rw α φ 𝒞 →
      (∀ C' ∈ 𝒞', ∃ C ∈ 𝒞, ∀ c ∈ C, ∃ c' ∈ C', WeakerOn P c c') → Rw α φ 𝒞'
  | union {α : Mode} {φ : UFormula Voc} {𝒞₁ 𝒞₂ : CSet Voc} :
      Rw α φ 𝒞₁ → Rw α φ 𝒞₂ → Rw α φ (𝒞₁ ∪ 𝒞₂)
  /-- Enforcing `φ'` enforces `φ` if `φ'` implies `φ` (causing) or `φ` implies `φ'`
      (suppressing), on the structures where `P` holds. -/
  | imply {α : Mode} {φ φ' : UFormula Voc} {𝒞 : CSet Voc} : Rw α φ' 𝒞 → φ'.fv ⊆ φ.fv →
      (∀ G, Clean φ G → Clean φ' G) →
      (∀ S, P S → ∀ v i, α = .C → φ'.sat S v i → φ.sat S v i) →
      (∀ S, P S → ∀ v i, α = .S → φ.sat S v i → φ'.sat S v i) → Rw α φ 𝒞
  /-- A let `e` made true by its obligation `o`. -/
  | letC (e o : Voc.ℰ) (ts : List (Term Voc)) : (e, o, .plus) ∈ Γ →
      Rw .C (.pred e ts) {{⟨.top, .now .plus o ts⟩}}
  /-- A let `e` made false by its obligation `o`. -/
  | letS (e o : Voc.ℰ) (ts : List (Term Voc)) : (e, o, .minus) ∈ Γ →
      Rw .S (.pred e ts) {{⟨.pred e ts, .now .plus o ts⟩}}

theorem sound_letC {S : Str Voc.toSignature} {dl : ℕ → ℕ} {Γ : Set (Obl Voc)} (hOS : OblSem S Γ)
    {e o : Voc.ℰ} {ts : List (Term Voc)} (h : (e, o, .plus) ∈ Γ) :
    RwSoundP S dl .C (.pred e ts) {{⟨.top, .now .plus o ts⟩}} := by
  intro C hC G Θ _ _ i v hv hΘ hsat
  rw [Set.mem_singleton_iff] at hC; subst hC
  refine ⟨fun _ => ?_, (fun h => by cases h)⟩
  have := hsat _ (Set.mem_singleton _) v (covers_mono hv ?_) hΘ trivial
  · obtain ⟨ds, hds, hev⟩ := this
    exact ⟨ds, hds, (hOS _ h i ds hev).1 rfl⟩
  · intro y hy; simp only [LClause.vars, UFormula.fv, LEff.args, Set.empty_union] at hy; exact .inl hy

theorem sound_letS {S : Str Voc.toSignature} {dl : ℕ → ℕ} {Γ : Set (Obl Voc)} (hOS : OblSem S Γ)
    {e o : Voc.ℰ} {ts : List (Term Voc)} (h : (e, o, .minus) ∈ Γ) :
    RwSoundP S dl .S (.pred e ts) {{⟨.pred e ts, .now .plus o ts⟩}} := by
  intro C hC G Θ _ _ i v hv hΘ hsat
  rw [Set.mem_singleton_iff] at hC; subst hC
  refine ⟨(fun h => by cases h), fun _ hp => ?_⟩
  have := hsat _ (Set.mem_singleton _) v (covers_mono hv ?_) hΘ hp
  · obtain ⟨ds, hds, hev⟩ := this
    obtain ⟨ds', hds', hev'⟩ := hp
    rw [hds] at hds'; cases hds'
    exact (hOS _ h i ds hev).2 rfl hev'
  · intro y hy; simp only [LClause.vars, UFormula.fv, LEff.args, Set.union_self] at hy; exact .inl hy

theorem sound_union {S : Str Voc.toSignature} {dl : ℕ → ℕ} {α : Mode} {φ : UFormula Voc}
    {𝒞₁ 𝒞₂ : CSet Voc} (h1 : RwSoundP S dl α φ 𝒞₁) (h2 : RwSoundP S dl α φ 𝒞₂) :
    RwSoundP S dl α φ (𝒞₁ ∪ 𝒞₂) := fun C hC => hC.elim (h1 C) (h2 C)

theorem sound_imply {S : Str Voc.toSignature} {dl : ℕ → ℕ} {α : Mode} {φ φ' : UFormula Voc}
    {𝒞 : CSet Voc} (ih : RwSoundP S dl α φ' 𝒞) (hfv : φ'.fv ⊆ φ.fv) (hcl : ∀ G, Clean φ G → Clean φ' G)
    (hC : ∀ v i, α = .C → φ'.sat S v i → φ.sat S v i) (hS : ∀ v i, α = .S → φ.sat S v i → φ'.sat S v i) :
    RwSoundP S dl α φ 𝒞 := by
  intro C hC' G Θ hdep hcl' i v hv hΘ hsat
  have := ih C hC' G Θ hdep (hcl G hcl') i v (covers_mono hv (Set.union_subset_union_left _ hfv)) hΘ hsat
  exact ⟨fun h => hC v i h (this.1 h), fun h hφ => this.2 h (hS v i h hφ)⟩

/-- **Local soundness of the enforcement rules.** -/
theorem rw_sound (S : Str Voc.toSignature) (dl : ℕ → ℕ) {Γ : Set (Obl Voc)} (hOS : OblSem S Γ)
    {P : Str Voc.toSignature → Prop} (hP : P S)
    {α : Mode} {φ : UFormula Voc} {𝒞 : CSet Voc} (h : Rw Γ P α φ 𝒞) : RwSoundP S dl α φ 𝒞 := by
  induction h with
  | top => exact sound_top S dl
  | predC e ts => exact sound_predC S dl e ts
  | predS e ts => exact sound_predS S dl e ts
  | neg _ ih => exact sound_neg ih
  | andC _ _ ih1 ih2 => exact sound_andC ih1 ih2
  | andSL _ ih => exact sound_andSL ih
  | andSR _ ih => exact sound_andSR ih
  | exC x d _ hs ih => exact sound_exC x d hs ih
  | exS x _ ih => exact sound_exS x ih
  | untilC0 h0 _ ih => exact sound_untilC0 h0 ih
  | untilS h0 _ ih => exact sound_untilS h0 ih
  | untilS0 _ _ ih1 ih2 => exact sound_untilS0 ih1 ih2
  | sinceC0 h0 _ ih => exact sound_sinceC0 h0 ih
  | sinceS h0 _ ih => exact sound_sinceS h0 ih
  | sinceS0 _ _ ih1 ih2 => exact sound_sinceS0 ih1 ih2
  | futEv d₀ hb _ ih => exact sound_futEv hb d₀ ih
  | futNext1 d₀ h0 h1 _ ih => exact sound_futNext1 h0 h1 d₀ ih
  | futNextU hne hU _ ih => exact sound_futNextU hne hU ih
  | futNextS hne _ ih => exact sound_futNextS hne ih
  | weaken _ hw ih => exact sound_weakenOn hP ih hw
  | union _ _ ih1 ih2 => exact sound_union ih1 ih2
  | letC e o ts h => exact sound_letC hOS h
  | letS e o ts h => exact sound_letS hOS h
  | imply _ hfv hcl hC hS ih => exact sound_imply ih hfv hcl (hC S hP) (hS S hP)

/-- **Enforcing a closed formula at every time-point**: if the clauses of an alternative are
    satisfied at every time-point, the formula holds at every time-point, so `□φ` holds. -/
theorem enforced_always (S : Str Voc.toSignature) (dl : ℕ → ℕ) {Γ : Set (Obl Voc)} (hOS : OblSem S Γ)
    {P : Str Voc.toSignature → Prop} (hP : P S)
    {φ : UFormula Voc} {𝒞 : CSet Voc} (h : Rw Γ P .C φ 𝒞) {C : Set (LClause Voc)} (hC : C ∈ 𝒞) (hfv : φ.fv = ∅) (hcl : Clean φ ∅)
    (hsat : ∀ i, ∀ c ∈ C, SatRel S dl (fun _ => True) c i) (v : Val Voc) :
    (UFormula.always φ).sat S v 0 := by
  have key : ∀ i, φ.sat S v i := fun i =>
    (rw_sound S dl hOS hP h C hC ∅ (fun _ => True) (fun _ _ _ => Iff.rfl) hcl i v
      (fun y hy => by simp [hfv] at hy) trivial (hsat i)).1 rfl
  rintro ⟨j, _, _, hj, _⟩
  exact hj (key j)

end EnfflashVerified.Logic
