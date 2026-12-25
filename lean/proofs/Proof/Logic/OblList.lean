/-
  The lets' obligations as a list (`letObls`): `Rw` and `LetObl` only grow with the obligations
  they may use (`rw_monoΓ`, `letObl_monoΓ`), so it is enough that each let's two obligations are
  enforced with those of the lets before it (`letObls_list`).
-/
import Proof.Logic.Lets
import Spec.Formula

namespace EnfflashVerified
open Paper Logic

variable {Voc : Vocabulary}

theorem rw_monoΓ {Γ Γ' : Set (Obl Voc)} (hs : Γ ⊆ Γ') {P : Str Voc.toSignature → Prop} {α : Logic.Mode}
    {φ : UFormula Voc} {𝒞 : Logic.CSet Voc} (h : Rw Γ P α φ 𝒞) : Rw Γ' P α φ 𝒞 := by
  induction h with
  | top => exact .top
  | predC e ts => exact .predC e ts
  | predS e ts => exact .predS e ts
  | neg _ ih => exact .neg ih
  | andC _ _ ih1 ih2 => exact .andC ih1 ih2
  | andSL _ ih => exact .andSL ih
  | andSR _ ih => exact .andSR ih
  | exC x d _ hsub ih => exact .exC x d ih hsub
  | exS x _ ih => exact .exS x ih
  | untilC0 h0 _ ih => exact .untilC0 h0 ih
  | untilS h0 _ ih => exact .untilS h0 ih
  | untilS0 _ _ ih1 ih2 => exact .untilS0 ih1 ih2
  | sinceC0 h0 _ ih => exact .sinceC0 h0 ih
  | sinceS h0 _ ih => exact .sinceS h0 ih
  | sinceS0 _ _ ih1 ih2 => exact .sinceS0 ih1 ih2
  | futEv d₀ hb _ ih => exact .futEv d₀ hb ih
  | futNext1 d₀ h0 h1 _ ih => exact .futNext1 d₀ h0 h1 ih
  | futNextU hne hI _ ih => exact .futNextU hne hI ih
  | futNextS hne _ ih => exact .futNextS hne ih
  | weaken _ hw ih => exact .weaken ih hw
  | union _ _ ih1 ih2 => exact .union ih1 ih2
  | imply _ hfv hcl h1 h2 ih => exact .imply ih hfv hcl h1 h2
  | letC e o ts h => exact .letC e o ts (hs h)
  | letS e o ts h => exact .letS e o ts (hs h)

theorem letObl_monoΓ {S B : Str Voc.toSignature} {dl : ℕ → ℕ} {Γ Γ' : Set (Obl Voc)} (hs : Γ ⊆ Γ')
    {P : Str Voc.toSignature → Prop} {ob : Obl Voc} (h : LetObl S B dl Γ P ob) : LetObl S B dl Γ' P ob := by
  obtain ⟨hin, hna | ⟨xs, body, 𝒞, C, hnd, har, hfv, hcl, hmean, hrw, hC, hsat⟩⟩ := h
  · exact ⟨hin, .inl hna⟩
  · exact ⟨hin, .inr ⟨xs, body, 𝒞, C, hnd, har, hfv, hcl, hmean, rw_monoΓ hs hrw, hC, hsat⟩⟩

variable {V : Type} {S : EnfflashCore.Sem V}

/-- The causing obligation of the let `x`. -/
def cauObl (N : Names String V) (x : String) : Obl S.voc := (N.ev x, N.ev ("Cau_" ++ x), Sign.plus)
/-- The suppressing obligation of the let `x`. -/
def supObl (N : Names String V) (x : String) : Obl S.voc := (N.ev x, N.ev ("Sup_" ++ x), Sign.minus)

/-- The obligations of the lets `xs`: causing `Cau_x` and suppressing `Sup_x`. -/
def letObls (N : Names String V) (xs : List String) : List (Obl S.voc) :=
  xs.flatMap fun x => [cauObl N x, supObl N x]

theorem letObls_append (N : Names String V) (xs ys : List String) :
    letObls (S := S) N (xs ++ ys) = letObls N xs ++ letObls N ys := by
  simp [letObls, List.flatMap_append]

theorem letObls_list {Str' B : Str S.voc.toSignature} {dl : ℕ → ℕ} {P : Str S.voc.toSignature → Prop}
    {N : Names String V} : ∀ (xs pre : List String),
    (∀ j (hj : j < xs.length), LetObl Str' B dl {o | o ∈ letObls N (pre ++ xs.take j)} P (cauObl N xs[j]) ∧
      LetObl Str' B dl {o | o ∈ letObls N (pre ++ xs.take j)} P (supObl N xs[j])) →
    ∀ k (hk : k < (letObls (S := S) N xs).length),
      LetObl Str' B dl {o | o ∈ letObls N pre ++ (letObls N xs).take k} P (letObls N xs)[k]
  | [], _, _, k, hk => by simp [letObls] at hk
  | x :: xs, pre, h, k, hk => by
    have hx := h 0 (by simp)
    simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at hx
    have hcons : letObls (S := S) N (x :: xs) = cauObl N x :: supObl N x :: letObls N xs := by
      simp [letObls]
    match k with
    | 0 => simpa [hcons] using hx.1
    | 1 =>
      simp only [hcons, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons, List.take_zero]
      exact letObl_monoΓ (fun o ho => by simp only [Set.mem_setOf_eq, List.mem_append] at ho ⊢; exact .inl ho) hx.2
    | k + 2 =>
      simp only [hcons, List.getElem_cons_succ, List.take_succ_cons]
      have hk' : k < (letObls (S := S) N xs).length := by simp [hcons] at hk; omega
      have ih := letObls_list xs (pre ++ [x]) (fun j hj => by
        have := h (j + 1) (by simp; omega)
        simpa [List.take_succ_cons, List.append_assoc] using this) k hk'
      have he : letObls (S := S) N (pre ++ [x]) ++ (letObls N xs).take k =
          letObls N pre ++ cauObl N x :: supObl N x :: (letObls N xs).take k := by
        simp [letObls_append, letObls]
      rwa [he] at ih

end EnfflashVerified
