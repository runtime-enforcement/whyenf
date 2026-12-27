import Proof.New.LetNames
import Proof.New.FreshNames

/-! # After `renameLets`, no let `r` has `r_pos` or `r_neg` among the lets and events (`renameLets_ends`) -/
namespace EnfflashVerified.FreshNames
open Efc.Pol (lets names mapNames renameLets newNames clash)
open Efc.EF (san startAt stems)

theorem lets_names : ∀ {φ : MFOTL}, ∀ r ∈ lets φ, r ∈ names φ
  | .top, _, h | .pred .., _, h | .eq .., _, h => by cases h
  | .letin e _ φ ψ, r, h => by
    simp only [lets, names, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp_right (Or.imp (lets_names r) (lets_names r))
  | .neg φ, r, h | .ex _ φ, r, h | .prev _ φ, r, h | .next _ φ, r, h | .agg _ _ _ _ φ, r, h | .note _ φ, r, h =>
    lets_names (φ := φ) r h
  | .and φ ψ, r, h | .since _ φ ψ, r, h | .«until» _ φ ψ, r, h => by
    simp only [lets, names, List.mem_append] at h ⊢
    exact h.imp (lets_names r) (lets_names r)

theorem lets_map (g : String → String) : ∀ φ : MFOTL, lets (mapNames g φ) = (lets φ).map g
  | .top | .pred .. | .eq .. => rfl
  | .letin e _ φ ψ => by simp only [mapNames, lets, lets_map g φ, lets_map g ψ, List.map_cons, List.map_append]
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ | .note _ φ => lets_map g φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => by simp only [mapNames, lets, lets_map g φ, lets_map g ψ, List.map_append]

theorem san_let (k : ℕ) : san ("Let" ++ toString k) = "Let" ++ toString k := by
  unfold san
  refine if_pos (List.all_eq_true.2 fun c hc => ?_)
  rw [String.toList_append, show toString k = k.repr from rfl, Nat.toList_repr, List.mem_append] at hc
  rcases hc with hc | hc
  · rw [show "Let".toList = ['L', 'e', 't'] by simp] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  · have h := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    have h2 : c.toNat < 128 := by
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_le_of_lt (show c.toNat ≤ 57 from h.2) (by decide)
    simp only [Efc.EF.plainChar, Efc.EF.isAlnum, Char.isAlphanum, h, h2, decide_true, Bool.or_true, Bool.and_true, Bool.true_or]

/-- A made name does not end in `_pos` or `_neg`. -/
theorem let_ne (k : ℕ) (x : String) {e : String} (he : e = "_pos" ∨ e = "_neg") : "Let" ++ toString k ≠ x ++ e := fun h => by
  have h := congrArg (fun s => s.toList.getLast?) h
  have hk : ∃ c, (Nat.toDigits 10 k).getLast? = some c ∧ c.isDigit = true := by
    rcases hl : (Nat.toDigits 10 k).getLast? with _ | c
    · exact absurd (List.getLast?_eq_none_iff.1 hl) Nat.toDigits_ne_nil
    · exact ⟨c, rfl, Nat.isDigit_of_mem_toDigits (by decide) (by decide) (List.mem_of_getLast? hl)⟩
  obtain ⟨c, hc, hd⟩ := hk
  simp only [String.toList_append, show toString k = k.repr from rfl, Nat.toList_repr, List.getLast?_append, hc,
    Option.some_or] at h
  rcases he with rfl | rfl <;> simp at h <;> subst h <;> exact absurd hd (by decide)

/-- **No let `r` has `r_pos` or `r_neg` among the lets and events**, compared after `san`. -/
theorem renameLets_ends {evs : List String} {φ φ' : MFOTL} (h : renameLets evs φ = some φ') {r s e : String} (hr : r ∈ lets φ')
    (hs : s ∈ evs ++ lets φ') (he : e = "_pos" ∨ e = "_neg") : san s ≠ san r ++ e := by
  unfold renameLets at h
  dsimp only at h
  obtain ⟨bad, hb⟩ : ∃ bad, bad = ((lets φ).filter fun r => Efc.EF.reservedName r || clash ((evs ++ names φ).map san) r).eraseDups :=
    ⟨_, rfl⟩
  rw [← hb] at h
  -- the names that stay
  have stay : ∀ x ∈ lets φ, x ∉ bad → ∀ s ∈ evs ++ names φ, san s ≠ san x ++ e := fun x hx hn s hs hc => hn (by
    rw [hb, List.mem_eraseDups, List.mem_filter]
    have : san x ++ e ∈ (evs ++ names φ).map san := hc ▸ List.mem_map_of_mem hs
    refine ⟨hx, ?_⟩
    simp only [clash, Bool.or_eq_true, List.contains_iff_mem]
    rcases he with rfl | rfl
    · exact .inr (.inl this)
    · exact .inr (.inr this))
  have old : ∀ s ∈ evs ++ lets φ, s ∈ evs ++ names φ := fun s hs =>
    List.mem_append.2 ((List.mem_append.1 hs).imp_right (lets_names s))
  split at h
  · cases h
    exact stay r hr List.not_mem_nil s (old s hs)
  · unfold Efc.Pol.apart at h
    split at h
    swap
    · cases h
    rename_i hc
    cases h
    set ns := newNames (startAt (evs ++ names φ)) bad.length with hns
    have made : ∀ x ∈ ns, ∃ k, startAt (evs ++ names φ) ≤ k ∧ x = "Let" ++ toString k := fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (hns ▸ hx)
      exact ⟨_, Nat.le_add_right _ _, rfl⟩
    -- every let of the new policy is made, or an old one that stays
    have cases : ∀ x ∈ lets (mapNames (fun e => if bad.contains e then ns.getD (bad.idxOf e) e else e) φ),
        x ∈ ns ∨ x ∈ lets φ ∧ x ∉ bad := fun x hx => by
      rw [lets_map] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      split
      · rename_i hm
        have hl := (List.idxOf_lt_length_iff.2 (List.contains_iff_mem.1 hm)).trans_le hc.1
        rw [List.getD_eq_getElem _ _ hl]
        exact .inl (List.getElem_mem hl)
      · rename_i hm
        exact .inr ⟨hy, fun h => hm (List.contains_iff_mem.2 h)⟩
    have he' : e ∈ ends := by rcases he with rfl | rfl <;> simp [ends]
    have hs' : s ∈ ns ∨ s ∈ evs ++ names φ := by
      rcases List.mem_append.1 hs with h | h
      · exact .inr (List.mem_append_left _ h)
      · exact (cases s h).imp_right fun h => old s (List.mem_append_right _ h.1)
    rcases hs' with h | h
    · obtain ⟨k, -, rfl⟩ := made s h
      rw [san_let]; exact let_ne k _ he
    · rcases cases r hr with h1 | h1
      · obtain ⟨k, hk, rfl⟩ := made r h1
        rw [san_let]; exact startAt_fresh (by simp [stems]) hk he' h
      · exact stay r h1.1 h1.2 s h
end EnfflashVerified.FreshNames
#print axioms EnfflashVerified.FreshNames.renameLets_ends
