/-
  From today's traces to the new ones, and the times of the output: what parts 2 and 3 need that does not depend on `feed`.
-/
import Proof.New.Bridge.Logic

namespace EnfflashVerified
open Aeneas Aeneas.Std
open Named (utf8)

/-! ## Times -/

theorem timeAt_succ (log : ℕ → Entry) (n : ℕ) : timeAt log (n + 1) = max (timeAt log n) (log (n + 1)).ts := by
  unfold timeAt; rw [Finset.range_add_one (n := n + 1), Finset.sup_insert, sup_comm]

theorem timeAt_mono (log : ℕ → Entry) : Monotone (timeAt log) :=
  monotone_nat_of_le_succ fun n => by rw [timeAt_succ]; exact le_max_left _ _

theorem ts_le_timeAt (log : ℕ → Entry) (n : ℕ) : (log n).ts ≤ timeAt log n :=
  Finset.le_sup (f := fun m => (log m).ts) (Finset.self_mem_range_succ n)

theorem timeAt_congr {log log' : ℕ → Entry} {n : ℕ} (h : ∀ m ≤ n, log m = log' m) : timeAt log n = timeAt log' n :=
  Finset.sup_congr rfl fun m hm => by rw [h m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]

namespace Bridge

/-- The times of the proactive steps of entry `m`, if the entries have the times `T`. -/
def pro (T : ℕ → ℕ) (m : ℕ) : List ℕ := if m = 0 then [] else List.range' (T (m - 1)) (T m - T (m - 1))

/-- **The proactive steps have strictly increasing times.** -/
theorem pro_pairwise {T : ℕ → ℕ} (hT : Monotone T) (n : ℕ) :
    ((List.range n).flatMap (pro T)).Pairwise (· < ·) ∧ ∀ t ∈ (List.range n).flatMap (pro T), t < T (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [pro]
    have hle : T (n - 1) ≤ T n := hT (Nat.sub_le _ _)
    have hp : pro T n = List.range' (T (n - 1)) (T n - T (n - 1)) := if_neg hn.ne'
    have hm : ∀ t ∈ pro T n, T (n - 1) ≤ t ∧ t < T n := fun t ht => by
      rw [hp, List.mem_range'_1] at ht; omega
    refine ⟨List.pairwise_append.2 ⟨ih.1, hp ▸ List.pairwise_lt_range', fun a ha b hb => (ih.2 a ha).trans_le (hm b hb).1⟩, ?_⟩
    intro t ht
    rw [Nat.add_sub_cancel]
    rcases List.mem_append.1 ht with h | h
    · exact (ih.2 t h).trans_le hle
    · exact (hm t h).2

/-! ## Events -/

theorem _root_.EnfflashVerified.Point.events_eq (p : Point) :
    p.events = (p.log \ {e | e ∈ p.suppress}) ∪ {e | e ∈ p.cause} := by
  ext e; simp [Point.events]

variable {M : Meaning} {N : String → ℕ} {E : Finset (String × ℕ)}

/-- The event `ev` of today, as an event `e` of the new specification. -/
def IsEv (ev : Draft.Event (voc M N E).toSignature) (e : Event) : Prop := e.1.val = utf8 ev.e.1.1 ∧ e.2.val = ev.args

theorem IsEv.inj {ev ev' : Draft.Event (voc M N E).toSignature} {e} (h : IsEv ev e) (h' : IsEv ev' e) : ev = ev' := by
  have ha : ev.args = ev'.args := h.2.symm.trans h'.2
  exact Draft.Event.ext (Subtype.ext (Prod.ext (utf8_inj (h.1.symm.trans h'.1))
    (ev.arity.symm.trans ((congrArg _ ha).trans ev'.arity)))) ha

theorem IsEv.uniq {ev : Draft.Event (voc M N E).toSignature} {e e'} (h : IsEv ev e) (h' : IsEv ev e') : e = e' :=
  Prod.ext ((alloc.vec.Vec.eq_iff _ _).2 (h.1.trans h'.1.symm)) ((alloc.vec.Vec.eq_iff _ _).2 (h.2.trans h'.2.symm))

/-- The events of today's database, in the new specification. -/
def undb (D : Draft.DB (voc M N E).toSignature) : Set Event := {e | ∃ ev ∈ D, IsEv ev e}

/-- The event fits in memory. -/
def FitsEv (ev : Draft.Event (voc M N E).toSignature) : Prop := ∃ e, IsEv ev e

theorem dbs_undb {D : ℕ → Draft.DB (voc M N E).toSignature} (hD : ∀ i, ∀ ev ∈ D i, FitsEv ev) :
    dbs E (fun i => undb (D i)) = D := by
  funext i; ext ev
  constructor
  · rintro ⟨e, ⟨ev', h, h'⟩, h1, h2⟩; exact (IsEv.inj h' ⟨h1, h2⟩) ▸ h
  · intro h; obtain ⟨e, he⟩ := hD i ev h; exact ⟨e, ⟨ev, h, he⟩, he.1, he.2⟩

/-- Today's infinite trace, in the new specification. -/
noncomputable def ofTrace (σ : EfNew.Trace (voc M N E).toSignature) (h : σ.length = ⊤) : Trace where
  τ := σ.τ
  D i := undb (σ.D i)
  mono := monotone_nat_of_le_succ fun i => by
    obtain ⟨s | s, hf, hm, hp⟩ := σ
    · exact absurd h (by simp [EfNew.Trace.length, EfNew.Seq.length])
    · exact hm i _ _ rfl rfl
  progress t := by
    obtain ⟨i, p, h1, h2⟩ := σ.progress h t
    exact ⟨i, by simpa [EfNew.Trace.τ, h1] using h2⟩

/-- **A trace that satisfies the translated formula satisfies the policy.** -/
theorem sat_ofTrace {φ : MFOTL} {φ'} (h : Tr M N E φ φ') (hz : Efc.Pol.sized φ = true) {σ : EfNew.Trace (voc M N E).toSignature}
    (hσ : σ.length = ⊤) (hD : ∀ i, ∀ ev ∈ σ.D i, FitsEv ev) (hs : ∀ v i, φ'.satTr σ v i) (v : String → Value)
    (i : ℕ) : φ.sat M (ofTrace σ hσ) v i := by
  refine (sat_iff h hz (shows_dbs (σ := ofTrace σ hσ) (σ' := σ.toStr) rfl fun j => ?_) v i).1 (hs v i).2
  rw [show dbs E (ofTrace σ hσ).D = σ.D from dbs_undb hD]; rfl

end Bridge
end EnfflashVerified
#print axioms EnfflashVerified.Bridge.sat_ofTrace
#print axioms EnfflashVerified.Bridge.pro_pairwise
