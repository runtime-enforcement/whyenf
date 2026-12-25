/-
  **The rows of the engine's tables have the arity of their relation** (`tabs_arity`), when
  every table item's columns do; and so do those of `tablesAt`, with fixed relations of that
  arity (`tablesAt_arity`).
-/
import Proof.RuleSat

namespace EnfflashVerified
open Paper EnfflashCore EnfflashCore.Ext
open Classical

variable {Voc : Vocabulary} (X : XProgram Voc)

/-- The rows of the tables have the arity of their names. -/
def TabAr (T : Tables Voc) : Prop := ∀ p, ∀ tr ∈ T p, tr.2.length = Voc.ι p

/-- The columns of every table item. -/
def ColsAr : Prop := ∀ ℓ lag p cols w a r, Item.table ℓ lag p cols w a r ∈ X.prog.items → cols.length = Voc.ι p

theorem mapM_len {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_len hbs]

theorem rows_length {R : Interpretation Voc} {c : Clause Voc} {xs : List Voc.𝕍} {r : List Voc.𝔻}
    (h : r ∈ rows R c xs) : r.length = xs.length := by
  obtain ⟨v, -, hv⟩ := h
  exact mapM_len hv

variable {X}

theorem updTable_ar (hc : ColsAr X) {τ : ℕ} {D C S : Set (REv Voc)} :
    ∀ (its : List (Item Voc)), (∀ it ∈ its, it ∈ X.prog.items) → ∀ T, TabAr T →
      TabAr (its.foldl (XupdTable X.prog τ D C S) T)
  | [], _, T, h => h
  | it :: its, hits, T, h => by
    rw [List.foldl_cons]
    refine updTable_ar hc its (fun i hi => hits i (List.mem_cons_of_mem _ hi)) _ ?_
    cases it with
    | table ℓ lag p cols w a r =>
      cases lag with
      | true => exact h
      | false =>
        intro q tr htr
        simp only [XupdTable] at htr
        by_cases hq : q = p
        · subst hq
          rw [Function.update_self] at htr
          rcases htr with ⟨htr, -⟩ | ⟨-, htr⟩
          · exact h q tr htr
          · rw [rows_length htr, List.length_map]
            exact hc ℓ false q cols w a r (hits _ List.mem_cons_self)
        · rw [Function.update_of_ne hq] at htr
          exact h q tr htr
    | _ => exact h

theorem updLagged_ar (hc : ColsAr X) {τ : ℕ} {D C S : Set (REv Voc)} {T : Tables Voc} :
    ∀ (its : List (Item Voc)), (∀ it ∈ its, it ∈ X.prog.items) → ∀ TT : Tables Voc × Tables Voc,
      TabAr TT.1 → TabAr TT.2 →
      TabAr (its.foldl (XupdLagged X.prog τ D C S T) TT).1 ∧ TabAr (its.foldl (XupdLagged X.prog τ D C S T) TT).2
  | [], _, TT, h1, h2 => ⟨h1, h2⟩
  | it :: its, hits, TT, h1, h2 => by
    rw [List.foldl_cons]
    have hits' : ∀ i ∈ its, i ∈ X.prog.items := fun i hi => hits i (List.mem_cons_of_mem _ hi)
    cases it with
    | table ℓ lag p cols w a r =>
      cases lag with
      | false => exact updLagged_ar hc its hits' TT h1 h2
      | true =>
        have hN : TabAr (Function.update TT.2 p {tr | tr.1 = τ ∧ tr.2 ∈ rows
            (XInterp X.prog ⟨T, τ, D, C, S⟩) a (cols.map Col.name)}) := by
          intro q tr htr
          by_cases hq : q = p
          · subst hq
            rw [Function.update_self] at htr
            rw [rows_length htr.2, List.length_map]
            exact hc ℓ true q cols w a r (hits _ List.mem_cons_self)
          · rw [Function.update_of_ne hq] at htr
            exact h2 q tr htr
        refine updLagged_ar hc its hits' _ ?_ hN
        intro q tr htr
        simp only [XupdLagged] at htr
        by_cases hq : q = p
        · subst hq
          rw [Function.update_self] at htr
          exact hN q tr htr
        · rw [Function.update_of_ne hq] at htr
          exact h1 q tr htr
    | _ => exact updLagged_ar hc its hits' TT h1 h2

theorem commit_ar (hc : ColsAr X) {T : Tables Voc} (h : TabAr T) (τ : ℕ) (D C S : Set (REv Voc)) :
    TabAr (commit X T τ D C S) := by
  unfold commit
  have h1 := updTable_ar (τ := τ) (D := D) (C := C) (S := S) hc X.prog.items (fun _ h => h) T h
  exact (updLagged_ar (T := X.prog.items.foldl (XupdTable X.prog τ D C S) T) hc X.prog.items
    (fun _ h => h) _ h1 h1).1

theorem tabs_ar (hc : ColsAr X) (τ : ℕ → ℕ) (D C S : ℕ → Set (REv Voc)) :
    ∀ n, TabAr (Mean.tabs X τ D C S n)
  | 0 => fun _ _ h => by simp [Mean.tabs] at h
  | n + 1 => commit_ar hc (tabs_ar hc τ D C S n) _ _ _ _

/-- **The rows of `tablesAt` have the arity of their names.** -/
theorem tablesAt_ar (hc : ColsAr X) (hfx : ∀ p r, r ∈ X.fixed p → r.length = Voc.ι p) {T : Tables Voc}
    (hT : TabAr T) (t : ℕ) (p : Voc.ℰ) (r : List Voc.𝔻) (hr : r ∈ tablesAt X T t p) : r.length = Voc.ι p := by
  rcases hr with ⟨ℓ, cols, w, a, r', -, τ', hm, -⟩ | hr
  · exact hT p (τ', r) hm
  · exact hfx p r hr

end EnfflashVerified
