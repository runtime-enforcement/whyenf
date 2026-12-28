/-
  **The input trace of a log** (`logTrace`): the entries that are not `tick()` alone, at their times. `cnt inp n` of
  them are among the first `n` entries.
-/
import Spec.Alg
import Proof.Named.Tool.Names

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

theorem timeAt_zero (inp : ℕ → (Entry V)) : timeAt inp 0 = (inp 0).ts := by simp [timeAt]

theorem timeAt_succ (inp : ℕ → (Entry V)) (n : ℕ) : timeAt inp (n + 1) = max (timeAt inp n) (inp (n + 1)).ts := by
  unfold timeAt
  rw [Finset.range_add_one (n := n + 1), Finset.sup_insert, sup_comm]

theorem timeAt_mono (inp : ℕ → (Entry V)) : Monotone (timeAt inp) :=
  monotone_nat_of_le_succ fun n => by rw [timeAt_succ]; exact le_max_left _ _

/-- The number of entries among the first `n` that are not `tick()` alone. -/
noncomputable def cnt (inp : ℕ → (Entry V)) (n : ℕ) : ℕ := Nat.count (fun n => ¬ (inp n).isTick) n
/-- The place of the `j`-th of them. -/
noncomputable def place (inp : ℕ → (Entry V)) (j : ℕ) : ℕ := Nat.nth (fun n => ¬ (inp n).isTick) j

variable {inp : ℕ → (Entry V)}

theorem cnt_zero : cnt inp 0 = 0 := Nat.count_zero _
theorem cnt_tick {n : ℕ} (h : (inp n).isTick) : cnt inp (n + 1) = cnt inp n := by
  unfold cnt; rw [Nat.count_succ, if_neg (not_not.2 h)]; rfl
theorem cnt_ev {n : ℕ} (h : ¬ (inp n).isTick) : cnt inp (n + 1) = cnt inp n + 1 := by
  unfold cnt; rw [Nat.count_succ, if_pos h]

section
variable (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n)
include hinp

theorem events_infinite : (setOf fun n => ¬ (inp n).isTick).Infinite := by
  intro hf
  obtain ⟨b, hb⟩ := hf.bddAbove
  obtain ⟨n, hn, hlt⟩ := hinp (timeAt inp b)
  exact absurd (timeAt_mono inp (hb hn)) (not_le.2 hlt)

theorem place_cnt {n : ℕ} (h : ¬ (inp n).isTick) : place inp (cnt inp n) = n := Nat.nth_count h
theorem le_place (n : ℕ) : n ≤ place inp (cnt inp n) := Nat.le_nth_count (events_infinite hinp) n
theorem place_mono : StrictMono (place inp) := Nat.nth_strictMono (events_infinite hinp)
theorem place_ev (j : ℕ) : ¬ (inp (place inp j)).isTick := Nat.nth_mem_of_infinite (events_infinite hinp) j
end

variable (M : Meaning V) (E : Finset (String × ℕ)) (sg : Efc.Sig)

theorem dbAt_finite (inp : ℕ → (Entry V)) (n : ℕ) : (dbAt M E sg inp n).Finite := by
  have hinj : Function.Injective fun ev : Draft.Event (voc M E).toSignature => (ev.e.1.1, ev.args) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    have h1 : a.args.length = a.e.1.2 := a.arity
    have h2 : b.args.length = b.e.1.2 := b.arity
    have ha := h.2
    exact Draft.Event.ext (Subtype.ext (Prod.ext h.1 (by rw [← h1, ← h2, ha]))) ha
  have h1 : {ev : Draft.Event (voc M E).toSignature | (utf8 ev.e.1.1, ev.args) ∈ (inp n).events}.Finite := by
    refine Set.Finite.preimage (f := fun ev : Draft.Event (voc M E).toSignature => (utf8 ev.e.1.1, ev.args)) ?_
      (List.finite_toSet (inp n).events)
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact hinj (Prod.ext (utf8_inj h.1) h.2)
  have h2 : {ev : Draft.Event (voc M E).toSignature | (ev.e.1.1, ev.args) ∈
      [("tp", [(Vals.of (.int n) : V)]), ("ts", [Vals.of (.int (timeAt inp n))])]}.Finite :=
    Set.Finite.preimage (hinj.injOn) (List.finite_toSet _)
  exact (h1.union h2).subset fun ev h => h.2

/-- The input trace of a log. -/
noncomputable def logTrace (inp : ℕ → (Entry V)) (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) :
    Trace (voc M E).toSignature where
  seq := .inf fun j => (timeAt inp (place inp j), dbAt M E sg inp (place inp j))
  finite := by
    intro i p hp
    simp only [Seq.get?, Option.some.injEq] at hp; subst hp
    exact dbAt_finite M E sg inp _
  mono := by
    intro i p q hp hq
    simp only [Seq.get?, Option.some.injEq] at hp hq; subst hp hq
    exact timeAt_mono inp (place_mono hinp (Nat.lt_succ_self i)).le
  progress := by
    intro _ t
    obtain ⟨n, hn, hlt⟩ := hinp t
    exact ⟨cnt inp n, _, rfl, by dsimp only; rw [place_cnt hinp hn]; exact hlt⟩

variable (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n)

theorem log_length : (logTrace M E sg inp hinp).length = ⊤ := rfl
theorem log_τ (j : ℕ) : (logTrace M E sg inp hinp).τ j = timeAt inp (place inp j) := rfl
theorem log_D (j : ℕ) : (logTrace M E sg inp hinp).D j = dbAt M E sg inp (place inp j) := rfl

end EnfflashVerified.Gen
