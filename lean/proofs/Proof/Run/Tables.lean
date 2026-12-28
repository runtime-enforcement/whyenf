/-
  **The rows of the engine's tables have the arity of their relation** (`tabs_ar`), when every table item's columns do.
-/
import Proof.RuleSat

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext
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

theorem rows_length {R : Interpretation Voc} {c : Clause Voc.toNames} {xs : List Voc.𝕍} {B : Set Voc.𝕍} {r : List Voc.𝔻}
    (h : r ∈ rows R c xs B) : r.length = xs.length := by
  obtain ⟨v, -, hv⟩ := h
  exact mapM_len hv

variable {X}

theorem update_ar {T : Tables Voc} (h : TabAr T) {p : Voc.ℰ} {s : Set (ℕ × List Voc.𝔻)}
    (hs : ∀ tr ∈ s, tr.2.length = Voc.ι p) : TabAr (Function.update T p s) := by
  intro q tr htr
  by_cases hq : q = p
  · subst hq; rw [Function.update_self] at htr; exact hs tr htr
  · rw [Function.update_of_ne hq] at htr; exact h q tr htr

theorem updTable_ar (hc : ColsAr X) {τ : ℕ} {D C S : Set (REv Voc)} :
    ∀ (its : List (Item Voc.toNames)), (∀ it ∈ its, it ∈ X.prog.items) → ∀ T, TabAr T →
      TabAr (its.foldl (updTable X.prog τ D C S) T)
  | [], _, T, h => h
  | it :: its, hits, T, h => by
    rw [List.foldl_cons]
    refine updTable_ar hc its (fun i hi => hits i (List.mem_cons_of_mem _ hi)) _ ?_
    cases it with
    | table ℓ lag p cols w a r =>
      cases lag with
      | true => exact h
      | false =>
        refine update_ar h ?_
        rintro tr (⟨htr, -⟩ | ⟨-, htr⟩)
        · exact h p tr htr
        · rw [rows_length htr, List.length_map]
          exact hc ℓ false p cols w a r (hits _ List.mem_cons_self)
    | _ => exact h

theorem updNext_ar (hc : ColsAr X) {τ : ℕ} {D C S : Set (REv Voc)} {T : Tables Voc} :
    ∀ (its : List (Item Voc.toNames)), (∀ it ∈ its, it ∈ X.prog.items) → ∀ TN, TabAr TN →
      TabAr (its.foldl (updNext X.prog τ D C S T) TN)
  | [], _, TN, h => h
  | it :: its, hits, TN, h => by
    rw [List.foldl_cons]
    refine updNext_ar hc its (fun i hi => hits i (List.mem_cons_of_mem _ hi)) _ ?_
    cases it with
    | table ℓ lag p cols w a r =>
      cases lag with
      | false => exact h
      | true =>
        refine update_ar h ?_
        rintro tr ⟨-, htr⟩
        rw [rows_length htr, List.length_map]
        exact hc ℓ true p cols w a r (hits _ List.mem_cons_self)
    | _ => exact h

theorem putLagged_ar {TN : Tables Voc} (hN : TabAr TN) :
    ∀ (its : List (Item Voc.toNames)) (T : Tables Voc), TabAr T → TabAr (its.foldl (putLagged TN) T)
  | [], _, h => h
  | it :: its, T, h => by
    rw [List.foldl_cons]
    refine putLagged_ar hN its _ ?_
    cases it with
    | table ℓ lag p cols w a r =>
      cases lag with
      | false => exact h
      | true => exact update_ar h (hN p)
    | _ => exact h

theorem commit_ar (hc : ColsAr X) {T : Tables Voc} (h : TabAr T) (τ : ℕ) (D C S : Set (REv Voc)) :
    TabAr (commit X T τ D C S) :=
  putLagged_ar (updNext_ar hc _ (fun _ h => h) _ fun _ _ h => absurd h (Set.notMem_empty _)) _ _
    (updTable_ar hc _ (fun _ h => h) T h)

theorem tabs_ar (hc : ColsAr X) (τ : ℕ → ℕ) (D C S : ℕ → Set (REv Voc)) :
    ∀ n, TabAr (Mean.tabs X τ D C S n)
  | 0 => fun _ _ h => absurd h (Set.notMem_empty _)
  | n + 1 => commit_ar hc (tabs_ar hc τ D C S n) _ _ _ _

end EnfflashVerified
