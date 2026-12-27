import Proof.New.LetNames
import Proof.New.FreshNames

/-! # After `renameLets`, no let `r` has `r_pos` or `r_neg` among the lets and events (`renameLets_ends`) -/
namespace EnfflashVerified.FreshNames
open Efc.Pol (lets names mapNames renameLets newNames clash)
open Efc.EF (san startAt stems isEnding)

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

/-- A made name has no ending. -/
theorem let_ne (k : ℕ) (x : String) {e : String} (he : isEnding e.toList = true) : "Let" ++ toString k ≠ x ++ e := fun h => by
  have h := congrArg String.toList h
  rw [String.toList_append, String.toList_append, show toString k = k.repr from rfl, Nat.toList_repr] at h
  obtain ⟨t, ht⟩ := ending_head he
  have hm : '_' ∈ "Let".toList ++ Nat.toDigits 10 k := by rw [h, ht]; simp
  rcases List.mem_append.1 hm with hm | hm
  · revert hm; decide
  · exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm) (by decide)

/-- A let of the policy after `renameLets` is a made one, or an old one that needed no new name. -/
theorem lets_renamed {evs : List String} {φ φ' : MFOTL} (h : renameLets evs φ = some φ') {r : String} (hr : r ∈ lets φ') :
    (∃ k, startAt (evs ++ names φ) ≤ k ∧ r = "Let" ++ toString k) ∨
      r ∈ lets φ ∧ Efc.Pol.rename ((evs ++ names φ).map san) r = false := by
  unfold renameLets at h
  dsimp only at h
  obtain ⟨bad, hb⟩ : ∃ bad, bad = ((lets φ).filter (Efc.Pol.rename ((evs ++ names φ).map san))).eraseDups := ⟨_, rfl⟩
  rw [← hb] at h
  have stay : ∀ x ∈ lets φ, x ∉ bad → Efc.Pol.rename ((evs ++ names φ).map san) x = false := fun x hx hn =>
    Bool.eq_false_iff.2 fun hc => hn (hb ▸ List.mem_eraseDups.2 (List.mem_filter.2 ⟨hx, hc⟩))
  split at h
  · cases h
    exact .inr ⟨hr, stay r hr List.not_mem_nil⟩
  unfold Efc.Pol.apart at h
  split at h
  swap
  · cases h
  rename_i hc
  cases h
  rw [lets_map] at hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  split
  · rename_i hm
    have hl := (List.idxOf_lt_length_iff.2 (List.contains_iff_mem.1 hm)).trans_le hc.1
    rw [List.getD_eq_getElem _ _ hl]
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.getElem_mem hl)
    exact .inl ⟨_, Nat.le_add_right _ _, hj.symm⟩
  · rename_i hm
    exact .inr ⟨hy, stay y hy fun h => hm (List.contains_iff_mem.2 h)⟩

theorem names_map (g : String → String) : ∀ φ : MFOTL, names (mapNames g φ) = (names φ).map g
  | .top | .pred .. | .eq .. => rfl
  | .letin e _ φ ψ => by simp only [mapNames, names, names_map g φ, names_map g ψ, List.map_cons, List.map_append]
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ | .note _ φ => names_map g φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => by simp only [mapNames, names, names_map g φ, names_map g ψ, List.map_append]

/-- A name of the policy after `renameLets` is a made one or an old one. -/
theorem names_renamed {evs : List String} {φ φ' : MFOTL} (h : renameLets evs φ = some φ') {s : String} (hs : s ∈ names φ') :
    (∃ k : ℕ, s = "Let" ++ toString k) ∨ s ∈ names φ := by
  unfold renameLets at h
  dsimp only at h
  split at h
  · cases h; exact .inr hs
  unfold Efc.Pol.apart at h
  split at h
  swap
  · cases h
  rename_i hc
  cases h
  rw [names_map] at hs
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
  split
  · rename_i hm
    have hl := (List.idxOf_lt_length_iff.2 (List.contains_iff_mem.1 hm)).trans_le hc.1
    rw [List.getD_eq_getElem _ _ hl]
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.getElem_mem hl)
    exact .inl ⟨_, hj.symm⟩
  · exact .inr hy

/-- **No let `r` with an ending is an event or a name of the policy**, compared after `san`. -/
theorem renameLets_apart {evs : List String} {φ φ' : MFOTL} (h : renameLets evs φ = some φ') {r s e : String} (hr : r ∈ lets φ')
    (hs : s ∈ evs ++ names φ') (he : isEnding e.toList = true) : san s ≠ san r ++ e := by
  have hs' : (∃ k : ℕ, s = "Let" ++ toString k) ∨ s ∈ evs ++ names φ := by
    rcases List.mem_append.1 hs with h' | h'
    · exact .inr (List.mem_append_left _ h')
    · exact (names_renamed h h').imp_right (List.mem_append_right _)
  rcases hs' with ⟨k, rfl⟩ | hs'
  · rw [san_let]; exact let_ne k _ he
  rcases lets_renamed h hr with ⟨k, hk, rfl⟩ | ⟨-, hn⟩
  · rw [san_let]; exact startAt_new (by simp [stems]) hk (.inr he) hs'
  · intro hc
    simp only [Efc.Pol.rename, clash, Bool.or_eq_false_iff] at hn
    refine Bool.eq_false_iff.1 hn.2 (List.any_eq_true.2 ⟨_, List.mem_map_of_mem hs', ?_⟩)
    rw [hc, String.toList_append, List.drop_left, he, Bool.and_true]
    exact List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩

/-- **No let `r` has `r_pos` or `r_neg` among the lets and events**, compared after `san`. -/
theorem renameLets_ends {evs : List String} {φ φ' : MFOTL} (h : renameLets evs φ = some φ') {r s e : String} (hr : r ∈ lets φ')
    (hs : s ∈ evs ++ lets φ') (he : e = "_pos" ∨ e = "_neg") : san s ≠ san r ++ e :=
  renameLets_apart h hr (List.mem_append.2 ((List.mem_append.1 hs).imp_right (lets_names s))) (by rcases he with rfl | rfl <;> decide)

/-- **No deadline table has the name of an event** of `evs`: the tables are `Held k`, for `k` from `startAt evs` on. -/
theorem held_event {evs : List String} {s e : String} {k : ℕ} (hk : startAt evs ≤ k) (he : e ∈ ends)
    (hs : s ∈ evs) : san s ≠ "Held" ++ toString k ++ e := startAt_fresh (by simp [stems]) hk he hs

/-- **No deadline table has the name of a let**, after `renameLets`. -/
theorem held_let {evs : List String} {φ φ' : MFOTL} (h : renameLets evs φ = some φ') {r e : String} (hr : r ∈ lets φ') (k : ℕ)
    (he : e ∈ ends) : san r ≠ "Held" ++ toString k ++ e := by
  rcases lets_renamed h hr with ⟨j, -, rfl⟩ | ⟨-, hn⟩
  · rw [san_let]
    intro hc
    have := congrArg (fun s => s.toList.head?) hc
    simp [String.toList_append] at this
  · intro hc
    simp only [Efc.Pol.rename, Efc.Pol.heldName, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    rcases hn.1.2 with h1 | h1
    · rw [hc, String.append_assoc] at h1
      simp [Efc.EF.isPrefix, String.toList_append] at h1
    · rw [madeNum_made (by simp [stems]) (ended he) hc] at h1; cases h1
end EnfflashVerified.FreshNames
#print axioms EnfflashVerified.FreshNames.renameLets_apart
#print axioms EnfflashVerified.FreshNames.held_event
#print axioms EnfflashVerified.FreshNames.held_let
