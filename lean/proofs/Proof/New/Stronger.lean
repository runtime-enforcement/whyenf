import Proof.New.SharpenPol
import Proof.New.Pull
import Proof.New.Cover
import Proof.New.Flat
import Proof.New.Hoist
import Proof.New.Firm
import Proof.New.Reads
import Proof.New.Trim
import Efc.Pol

/-! # The policies of the further attempts (`candidates_hold`) -/
namespace EnfflashVerified.Sharpen
variable {M : Meaning}

/-- `φ'` can stand for `φ`: if it holds at every time-point of `σ`, `φ` does. -/
def For (M : Meaning) (σ : Trace) (φ φ' : MFOTL) : Prop :=
  (φ' = φ ∨ φ.fv = ∅) ∧ ((∀ v i, φ'.sat M σ v i) → ∀ v i, φ.sat M σ v i)

theorem For.trans {σ φ ψ ω} (h1 : For M σ φ ψ) (h2 : For M σ ψ ω) : For M σ φ ω :=
  ⟨h1.1.elim (fun e => e ▸ h2.1) .inr, fun g => h1.2 (h2.2 g)⟩

theorem For.of {can n σ ψ φ'} (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ)
    (h : φ' ∈ Efc.Pol.ofOne can n ψ) : For M σ ψ φ' := by
  simp only [Efc.Pol.ofOne, List.mem_append, Option.mem_toList, List.mem_singleton, Option.mem_def] at h
  rcases h with (h | h) | rfl
  · obtain ⟨h1, h2⟩ := sharpen_holds h hσ
    exact ⟨.inr h1, h2⟩
  · have := Pull.pull_sat h
    exact ⟨.inr this.1, fun g v i => this.2.1 (g v i)⟩
  · exact ⟨.inl rfl, id⟩

/-- `ofOne` of `ψ`, and of `ψ` with values. -/
theorem For.choose {can : List (String × Bool × Bool)} {T n} {σ : Trace} {ψ φ'}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) (h : φ' ∈ Efc.Pol.withChoose can T n ψ) : For M σ ψ φ' := by
  rcases List.mem_append.1 h with h | h
  · exact .of hσ h
  · rcases h2 : Efc.Pol.choose Efc.Pol.zero can T ψ with _ | ω
    · simp [h2] at h
    · rw [h2, Option.map_some, Option.getD_some] at h
      obtain ⟨hf, h3⟩ := Choose.choose_holds (M := M) h2
      exact For.trans ⟨.inr hf, fun g v i => h3 (g v i)⟩ (.of hσ h)

/-- `withChoose` of `ψ`, and of `ψ` with its quantifiers covered. -/
theorem For.cover {can : List (String × Bool × Bool)} {T n} {σ : Trace} {ψ φ'}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) (h : φ' ∈ Efc.Pol.withCover can T n ψ) : For M σ ψ φ' := by
  rcases List.mem_append.1 h with h | h
  · exact .choose hσ h
  · rcases h2 : Efc.Pol.cover (Efc.Pol.builtins ++ can.map (·.1)) ψ with _ | χ
    · simp [h2] at h
    · rw [h2, Option.map_some, Option.getD_some] at h
      have h1 := Cover.cover_holds (M := M) h2 hσ
      exact For.trans ⟨.inr h1.1, fun g v i => h1.2 (g v i)⟩ (.choose hσ h)

/-- A policy with the same meaning on `σ` as a stronger one is stronger. -/
theorem For.ofOn {σ : Trace} {φ ψ χ : MFOTL} (h1 : For M σ φ ψ) (hcl : φ.fv = ∅)
    (h : ∀ v i, χ.On M σ.toRead v i → ψ.On M σ.toRead v i) : For M σ φ χ :=
  ⟨.inr hcl, fun g v i => h1.2 (fun v i => h v i (g v i)) v i⟩

/-- `norm` keeps the meaning of a closed policy. -/
theorem For.norm (hM : M.Ok) {can : List (String × Bool × Bool)} {σ : Trace} {φ ψ : MFOTL}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) (hc : (Efc.Pol.fvL φ).isEmpty = true) (h1 : For M σ φ ψ) :
    For M σ φ (Efc.Pol.norm (Efc.Pol.builtins ++ can.map (·.1)) ψ) :=
  For.ofOn h1 (Set.eq_empty_iff_forall_notMem.2 fun x hx => by
    rw [List.isEmpty_iff] at hc; simpa [hc] using mem_fvL.2 hx) fun v i => (@LetMore.norm_sat M hM _ ψ σ hσ v i).1

/-- The one or two policies that the candidates start from. -/
theorem For.pair {σ : Trace} {φ ψ ν χ : MFOTL} (h1 : For M σ φ ψ) (h2 : For M σ φ ν)
    (h : χ ∈ (if ν == ψ then [ψ] else [ψ, ν])) : For M σ φ χ := by
  split at h
  · rw [List.mem_singleton] at h; exact h ▸ h1
  · rcases List.mem_pair.1 h with rfl | rfl; exacts [h1, h2]

/-- What the candidates make of the policies `ψs` they start from. -/
theorem For.starts (hM : M.Ok) {can T n φ φ'} {ψs : List MFOTL} {σ : Trace}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) (hs' : ∀ χ ∈ ψs, For M σ φ χ)
    (h : φ' ∈ ψs.flatMap (Efc.Pol.withCover can T n) ++ (ψs.flatMap (Efc.Pol.flattens can)).flatMap (Efc.Pol.withCover can T n)) :
    For M σ φ φ' := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨χ, hχ, h⟩ := List.mem_flatMap.1 h
    exact (hs' χ hχ).trans (.cover hσ h)
  · obtain ⟨χ', hχ', h⟩ := List.mem_flatMap.1 h
    obtain ⟨χ, hχ, hf⟩ := List.mem_flatMap.1 hχ'
    have h3 := Flat.flattens_holds (M := M) hM hf
    exact ((hs' χ hχ).trans ⟨.inr h3.1, fun g v i => h3.2.1 (g v i)⟩).trans (.cover hσ h)

/-- Each of `candidatesOf` is stronger than the policy. -/
theorem For.candidatesOf (hM : M.Ok) {can T n φ φ'} (h : φ' ∈ Efc.Pol.candidatesOf can T n φ) {σ : Trace}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) : For M σ φ φ' := by
  unfold Efc.Pol.candidatesOf at h
  generalize hψ : (Efc.Pol.prepare φ).getD φ = ψ at h
  have h1 : For M σ φ ψ := by
    subst hψ
    rcases h1 : Efc.Pol.prepare φ with _ | ψ
    · exact ⟨.inl rfl, id⟩
    · obtain ⟨hf, h2⟩ := Lift.prepare_sat h1
      exact ⟨.inr hf, fun g v i => h2.1 (g v i)⟩
  refine For.starts hM hσ (fun χ hχ => For.pair h1 ?_ hχ) h
  split
  · exact .norm hM hσ ‹_› h1
  · exact h1

theorem For.spreads (hM : M.Ok) {can T n φ φ'} (h : φ' ∈ Efc.Pol.spreads can T n φ) {σ : Trace}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) : For M σ φ φ' := by
  unfold Efc.Pol.spreads at h
  split at h
  swap
  · cases h
  rename_i hc
  have h1 : For M σ φ ((Efc.Pol.prepare φ).getD φ) := by
    rcases h1 : Efc.Pol.prepare φ with _ | ψ
    · exact ⟨.inl rfl, id⟩
    · obtain ⟨hf, h2⟩ := Lift.prepare_sat h1
      exact ⟨.inr hf, fun g v i => h2.1 (g v i)⟩
  have h3 := For.norm hM hσ hc h1
  generalize Efc.Pol.norm (Efc.Pol.builtins ++ can.map (·.1)) ((Efc.Pol.prepare φ).getD φ) = ν at h h3
  rcases h2 : Efc.Pol.spread ν with _ | χ
  · simp [h2] at h
  · rw [h2, Option.map_some, Option.getD_some] at h
    have hcl : φ.fv = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => by
      rw [List.isEmpty_iff] at hc; simpa [hc] using mem_fvL.2 hx
    have h4 : For M σ φ χ := h3.ofOn hcl fun v i => (Hoist.spread_sat hM h2).1
    exact h4.trans (.cover hσ h)

/-- **If one of the candidates holds at every time-point, the policy does**, on a trace with events of the signature, `tp`,
    `ts` and `tick`; `eq` is equality. -/
theorem candidates_hold (hM : M.Ok) {can T n φ φ'} (h : φ' ∈ Efc.Pol.candidates can T n φ) {σ : Trace}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) : φ.fv = ∅ ∧ ((∀ v i, φ'.sat M σ v i) → ∀ v i, φ.sat M σ v i) := by
  unfold Efc.Pol.candidates at h
  simp only [List.mem_eraseDups, List.mem_filter, bne_iff_ne, ne_eq, List.mem_map] at h
  obtain ⟨⟨ψ, h, rfl⟩, hne⟩ := h
  have hs : ∀ χ ∈ Efc.Pol.candidatesOf can T n φ ++ ((Efc.Pol.firm φ).map (Efc.Pol.candidatesOf can T n)).getD [],
      For M σ φ χ := by
    intro χ h
    rcases List.mem_append.1 h with h | h
    · exact .candidatesOf hM h hσ
    · rcases h2 : Efc.Pol.firm φ with _ | φ₁
      · simp [h2] at h
      · rw [h2, Option.map_some, Option.getD_some] at h
        obtain ⟨hf, h3⟩ := Firm.firm_holds (M := M) h2
        exact For.trans ⟨.inr hf, fun g v i => (h3 (σ := σ)).1 (g v i)⟩ (.candidatesOf hM h hσ)
  have h2 : For M σ φ ψ := by
    rcases List.mem_append.1 h with h | h
    swap
    · exact .spreads hM h hσ
    rcases List.mem_append.1 h with h | h
    · exact hs _ h
    · obtain ⟨χ, hχ, hr⟩ := List.mem_filterMap.1 h
      obtain ⟨hf, h3⟩ := Reads.reads_holds (M := M) hr
      have h4 : For M σ χ ψ := ⟨.inr hf, fun g v i => (h3 (σ := σ)).1 (g v i)⟩
      rcases List.mem_cons.1 hχ with rfl | hχ
      · exact h4
      · exact (hs χ hχ).trans h4
  have h5 : For M σ φ (Efc.Pol.trim (Efc.Pol.builtins ++ can.map (·.1)) ψ) := by
    refine h2.trans ⟨?_, fun g v i => (Trim.trim_sat (M := M) hσ).1 (g v i)⟩
    unfold Efc.Pol.trim; split
    · rename_i hc
      refine .inr ?_
      rw [fv_frees]; ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx; have := mem_fvL.2 hx; rw [List.isEmpty_iff.1 hc] at this; simp at this
    · exact .inl rfl
  exact ⟨h5.1.resolve_left hne, h5.2⟩
end EnfflashVerified.Sharpen
#print axioms EnfflashVerified.Sharpen.candidates_hold
