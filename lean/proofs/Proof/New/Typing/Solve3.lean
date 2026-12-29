/-
  **An answer entails only solutions whose tags the types allow** (for D4): if `m` (which `v` fits) entails an answer of the constraint `c`, then `v` meets
  each lower bound that is written in `c`. So `findLetClauses` can't take a solution of a LET whose tag `v` excludes.
-/
import Proof.New.Typing.D2
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
namespace Sat

/-! `simp_lv` without `Sat`: it is enough that the result isn't `FF`. -/
mutual
theorem simp_lvF (hb : EtEq) : ∀ c : Constr, Plain c → Constr.acSimplify c ≠ .FF → ∀ x, x ∈ lv (Constr.acSimplify c) ↔ x ∈ lv c
  | .TT, _, _ | .FF, _, _ | .geq _ _, _, _ | .leq _ _, _, _ => fun x => by unfold Constr.acSimplify; rfl
  | .disj _, h, _ => by simp only [Plain] at h
  | .conj cs, h, hs => fun x => by
    simp only [Plain] at h
    have h1 := simp_plainL cs h
    unfold Constr.acSimplify at hs ⊢
    dsimp only at hs ⊢
    split at hs
    · exact absurd rfl hs
    · rename_i e0
      have hx := simp_lvLF hb cs h (fun c hc e => e0 (List.any_eq_true.2 ⟨_, List.mem_map_of_mem hc, by rw [e]⟩)) x
      rw [if_neg e0]
      have hP : Plain (.conj (cs.map Constr.acSimplify)) := by simpa only [Plain] using h1
      have h2 := flat_plain _ hP
      have h3 := flat_lv _ hP
      split
      · rename_i e
        rw [e] at h2 h3
        simp only [Plain] at h2
        simp only [lv] at h3 ⊢
        change x ∈ lvL (Constr.dropWeaker dparts _) ↔ _
        obtain ⟨r, e1, h4, h5⟩ := drop_eq dparts _
        rw [e1, ← hx, ← h3, mem_lvL, mem_lvL]
        constructor
        · rintro ⟨c, hc, h⟩; exact ⟨c, h4 c hc, h⟩
        · rintro ⟨c, hc, h⟩
          obtain ⟨c', hc', h6⟩ := h5 c hc
          have p1 := plainL_iff.1 h2 c hc
          have p2 := plainL_iff.1 h2 c' (h4 c' hc')
          obtain ⟨y, hy, e⟩ := h6 c' (by rw [dparts_eq p2]; exact .head _)
          rw [dparts_eq p1, List.mem_singleton] at hy
          subst hy
          refine ⟨c', hc', ?_⟩
          rcases e with e | rfl
          · rw [beq_lv hb _ _ e]; exact h
          · exact h
      · rw [h3, lv]; exact hx
theorem simp_lvLF (hb : EtEq) : ∀ cs : List Constr, PlainL cs → (∀ c ∈ cs, Constr.acSimplify c ≠ .FF) → ∀ x, x ∈ lvL (cs.map Constr.acSimplify) ↔ x ∈ lvL cs
  | [], _, _ => fun x => Iff.rfl
  | c :: cs, h, hs => fun x => by
    simp only [PlainL] at h
    rw [List.map_cons, lvL, lvL, List.mem_append, List.mem_append, simp_lvF hb c h.1 (hs _ (.head _)) x, simp_lvLF hb cs h.2 (fun c hc => hs c (.tail _ hc)) x]
end

theorem map_eq (hb : EtEq) : ∀ {a b : BMap}, (a == b) = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p :: a, q :: b, h => by
    obtain ⟨k, x⟩ := p; obtain ⟨k', y⟩ := q
    have h : (((k == k') && (x == y)) && (a == b)) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, bnd_eq hb h.1.2, map_eq hb h.2]

theorem entails_lower (hb : EtEq) {v : String → Enftype} {m m' : BMap} {L L' : List Lv} (h : Ans m L) (h' : Ans m' L') (hf : Fits v m)
    (he : entails m m' = true) {k : String} {t : Enftype} (hk : (k, true, t) ∈ L') : Ge (v k) t := by
  unfold entails at he
  cases e : tryMerge m m' with
  | none => rw [e] at he; cases he
  | some r =>
    rw [e] at he
    have hr : r = m := map_eq hb he
    subst hr
    have ha := try_ans hb h h' e
    have hm : (k, true, t) ∈ L ++ L' := List.mem_append_right _ hk
    obtain ⟨p, hp, e2⟩ := List.mem_map.1 ((ha.names k).2 (List.mem_map.2 ⟨_, hm, rfl⟩))
    have hB := (ha.best p hp).1
    rw [e2] at hB
    cases hl : p.2.lower with
    | none => exact absurd hm (hB.1 hl t)
    | some l => exact e2 ▸ ge_trans ((hf p hp).1 l hl) ((hB.2 l hl).2.1 t hm)

/-- The solution `s` that is found meets its lower bounds. -/
theorem found_lower (hb : EtEq) {v : String → Enftype} {m : BMap} {L : List Lv} (h : Ans m L) (hf : Fits v m) {c : Constr} (hc : Plain c)
    (he : (Constr.solve (Constr.acSimplify c)).any (entails m) = true) {k : String} {t : Enftype} (hk : (k, true, t) ∈ lv c) : Ge (v k) t := by
  obtain ⟨m', hm, he⟩ := List.any_eq_true.1 he
  have hn : Constr.acSimplify c ≠ .FF := fun e => by rw [e] at hm; simp [Constr.solve] at hm
  exact entails_lower hb h (solve_ans hb _ (simp_plain c hc) m' hm) hf he ((simp_lvF hb c hc hn _).2 hk)
end Sat
