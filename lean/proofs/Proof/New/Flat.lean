import Proof.New.LetMore
import Efc.Flat

/-! # Plain arguments in the conditions keep the meaning (`flatten_holds`) -/
namespace EnfflashVerified.Flat
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen EnfflashVerified.LetMore
variable {M : Meaning}

theorem atom {ys : List String} {ts : List Term} (h : (ys.all (!(Efc.Pol.Term.varsLs ts).contains ·)) = true) :
    ∀ y ∈ ys, ∀ t ∈ ts, y ∉ t.frees := by
  intro y hy t ht hf
  have h1 := List.all_eq_true.1 h y hy
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h1
  exact h1 (mem_varsLs.2 ⟨t, ht, hf⟩)

theorem flats_frees {ys keep} (hn : ys.Nodup) : ∀ (c : Bool) (φ : MFOTL), (flats ys keep c φ).frees = φ.frees := by
  intro c φ
  fun_induction flats ys keep c φ with
  | case1 c h e ts hc =>
    simp only [Bool.and_eq_true] at hc
    rw [flatA_frees hn (atom hc.2)]; rfl
  | _ => simp_all [ops]

theorem flats_sat (hM : M.Ok) {ys keep} (hn : ys.Nodup) : ∀ (c : Bool) (φ : MFOTL) (σ : Read) (v j),
    (flats ys keep c φ).On M σ v j ↔ φ.On M σ v j := by
  intro c φ
  fun_induction flats ys keep c φ with
  | case1 c h e ts hc =>
    simp only [Bool.and_eq_true] at hc
    exact flatA_sat hM hn (atom hc.2)
  | case2 | case3 | case4 | case5 => intros; exact Iff.rfl
  | case6 c h φ _ ih => intro σ v j; simp only [ops]; exact ih σ v j
  | case7 c φ ih => intro σ v j; simp only [ops]; exact not_congr (ih σ v j)
  | case8 c x φ ih => intro σ v j; simp only [ops]; exact exists_congr fun _ => ih σ _ j
  | case9 c i φ ih => intro σ v j; simp only [ops, ih]
  | case10 c i φ ih => intro σ v j; simp only [ops, ih]
  | case11 c zs op ts gs φ ih => intro σ v j; simp only [ops, Group, ih, flats_frees hn]
  | case12 c φ ψ ih1 ih2 => intro σ v j; simp only [ops]; exact and_congr (ih1 σ v j) (ih2 σ v j)
  | case13 c i φ ψ ih1 ih2 => intro σ v j; simp only [ops, ih1, ih2]
  | case14 c i φ ψ ih1 ih2 => intro σ v j; simp only [ops, ih1, ih2]
  | case15 c f xs φ ψ ih1 ih2 =>
    intro σ v j
    simp only [ops]
    rw [ext_congr (ih1 σ)]
    exact ih2 _ v j

/-- **`flatten` keeps the meaning.** -/
theorem flatten_holds (hM : M.Ok) {keep φ φ'} (h : flatten keep φ = some φ') :
    φ.fv = ∅ ∧ ∀ {σ : Trace} {v i}, φ'.sat M σ v i ↔ φ.sat M σ v i := by
  unfold flatten at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
    cases h
    exact ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => by simpa [hc.1.1] using mem_fvL.2 hx,
      fun {σ v i} => flats_sat hM hc.1.2 false φ σ.toRead v i⟩
  · cases h

/-- The same for all that `flattens` gives. -/
theorem flattens_holds (hM : M.Ok) {can φ φ'} (h : φ' ∈ flattens can φ) :
    φ.fv = ∅ ∧ ∀ {σ : Trace} {v i}, φ'.sat M σ v i ↔ φ.sat M σ v i := by
  unfold flattens at h
  simp only [List.mem_append, Option.mem_toList, Option.mem_def] at h
  rcases h with h | h <;> exact flatten_holds hM h

end EnfflashVerified.Flat

