/-
  **From the conditions of the theorem to `Reads.PX`** (F2, F3): in a policy that fits the signature, the parameters of each LET are different and are
  exactly the free variables of its formula, and a use has as many arguments as the LET has parameters. And `Scope.first_ok` for such a policy.
-/
import Proof.New.Typing.Fits
import Proof.New.Typing.Scope
open Efc
open EnfflashVerified (MFOTL)
namespace Scope
open Reads (CF PX)
open EnfflashVerified.Passes (WL)

theorem tys_len {s : Efc.Sig} {Γ : String → Ty} : ∀ {ts : List EnfflashVerified.Term} {tys : List Ty}, Accepted.HasTys s Γ ts tys → ts.length = tys.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Accepted.HasTys] at h
  | _ :: ts, _ :: tys, h => by simp only [Accepted.HasTys] at h; simp [tys_len h.2]

theorem px_of_fits {s : Efc.Sig} : ∀ (φ : MFOTL) {Λ : String → Option (List Ty)} {Γ : String → Ty} {K : List (String × ℕ)},
    (∀ e, K.lookup e = (Λ e).map List.length) → Accepted.Fits s Λ Γ φ → PX K φ
  | .top, _, _, _, _, _ | .eq .., _, _, _, _, _ => by simp only [PX]
  | .pred e ts, Λ, _, _, hK, h => by
    simp only [PX]; intro n hn
    rw [hK] at hn
    simp only [Accepted.Fits] at h
    cases hl : Λ e with
    | none => rw [hl] at hn; cases hn
    | some tys => rw [hl] at hn h; cases hn; exact tys_len h
  | .neg φ, _, _, _, hK, h | .next _ φ, _, _, _, hK, h | .prev _ φ, _, _, _, hK, h | .note _ φ, _, _, _, hK, h => by
    simp only [Accepted.Fits] at h; simp only [PX]; exact px_of_fits φ hK h
  | .and φ ψ, _, _, _, hK, h | .since _ φ ψ, _, _, _, hK, h | .«until» _ φ ψ, _, _, _, hK, h => by
    simp only [Accepted.Fits] at h; simp only [PX]; exact ⟨px_of_fits φ hK h.1, px_of_fits ψ hK h.2⟩
  | .ex x φ, _, _, _, hK, h => by
    simp only [Accepted.Fits] at h; obtain ⟨_, h⟩ := h; simp only [PX]; exact px_of_fits φ hK h
  | .letin e xs φ ψ, Λ, _, K, hK, h => by
    simp only [Accepted.Fits] at h
    obtain ⟨-, -, hd, hx, Γ', h1, h2⟩ := h
    simp only [PX]
    refine ⟨fun x => (hx x).trans (by rw [EnfflashVerified.fv_frees]), hd, px_of_fits φ hK h1, px_of_fits ψ (fun e' => ?_) h2⟩
    rw [List.lookup_cons]
    by_cases h : e' = e
    · subst h; simp
    · rw [beq_false_of_ne h, Function.update_of_ne h]; exact hK e'
  | .agg _ _ _ _ φ, _, _, _, hK, h => by
    simp only [Accepted.Fits] at h; obtain ⟨-, -, _, -, h, -⟩ := h; simp only [PX]; exact px_of_fits φ hK h

/-- **F2, F3**, from the conditions of `typed_accepted`: after `front` and the first pass, the constants are canonical, the formula is closed, and its
    LETs are well-formed (`WL`): different parameters, exactly the free variables, and the right number of arguments at each use. -/
theorem first_of_fits {sg : EnfflashVerified.Sig} {φ : MFOTL} {s s' f} {Γ : String → Ty} (m : Bool)
    (h : Efc.Pol.front sg φ = .ok (s, f)) (hc : φ.fv = ∅) (hf : Accepted.Fits s' (fun _ => none) Γ φ) :
    CF (firstPass m f) ∧ fv (firstPass m f) = [] ∧ WL [] (firstPass m f) := first_ok m h hc (px_of_fits φ (fun _ => rfl) hf)
end Scope
