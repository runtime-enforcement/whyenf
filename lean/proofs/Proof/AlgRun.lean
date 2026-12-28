/-
  **Algorithm 1 step by step**, and what the conversions into Rust's vectors and numbers return (`ret_vecOf`, `ret_u64Of`,
  `ret_rows`). `mu1` is the first half of an iteration, `mid` the state after it, and the inner loop goes over any part of
  its range (`proLoop_append`).
-/
import Proof.ExtEnforcer
import Proof.FinEvents
import Spec.Final
import Spec.Lift
import Spec.Engine
import Paper.Proof.Enforcer

namespace EnfflashVerified
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Draft.Enforcer (flen flen_of_fin snoc?_spec)
open Aeneas Aeneas.Std enfflash_core enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

theorem ret_vecOf {α : Type} (xs : List α) : Ret (vecOf xs) fun v => v.val = xs := by
  unfold vecOf
  split
  · exact ret_ok.2 (by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse])
  · exact ret_fail

theorem ret_u64Of (n : ℕ) : Ret (u64Of n) fun u => u.val = n := by
  unfold u64Of u64?
  split
  · simp only [Result.ofOption]; exact ret_ok.2 (by simp)
  · simp only [Result.ofOption]; exact ret_fail

/-- The rows of the events, made by `coll::Tuple::make`. -/
def rows {R : Type} (I : coll.Tuple R V) : List (U32 × List V) → Result (List (U32 × R))
  | [] => .ok []
  | x :: xs => do
    let v ← vecOf x.2
    let r ← I.make v
    let rs ← rows I xs
    .ok ((x.1, r) :: rs)

theorem ret_rows {R : Type} {I : coll.Tuple R V} {cells : R → List V} (hR : Rowlike I cells) :
    ∀ xs : List (U32 × List V), Ret (rows I xs) fun rs => rs.map (fun y => (y.1, cells y.2)) = xs
  | [] => ret_ok.2 rfl
  | x :: xs => by
    unfold rows
    refine (ret_vecOf x.2).bind fun v hv => ?_
    obtain ⟨r, hr, hc⟩ := hR.make v
    rw [hr]
    refine rgo rfl ?_
    refine (ret_rows hR xs).bind fun rs hrs => ret_ok.2 ?_
    simp [hc, hv, hrs]

/-! ### Algorithm 1's inner loop -/

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

theorem proLoop_append (xs ys : List ℕ) (st : E.𝒮 × Trace Sig) :
    proLoop E (xs ++ ys) st = (proLoop E xs st).bind (proLoop E ys) := by
  induction xs generalizing st with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨s, σ⟩ := st
    simp only [List.cons_append, proLoop]
    split
    · exact ih _
    · rw [Option.bind_assoc]; congr 1; funext σ'; exact ih _

theorem range'_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' a (c - a) = List.range' a (b - a) ++ List.range' b (c - b) := by
  have : c - a = (b - a) + (c - b) := by omega
  rw [this, ← List.range'_append_1, show a + (b - a) = b by omega]

end

/-! ### Its state -/

/-- Algorithm 1 has not failed. -/
def GoodS {α β : Type} (o : Option (Option α × β)) : Prop := ∃ st, o = some st ∧ st.1.isSome

theorem len_eq_flen {Sig : Signature} {σ : Trace Sig} {L} (h : σ.seq = .fin L) : σ.len = flen σ := by
  simp [Trace.len, Trace.length, h, Seq.length, flen]

theorem snoc_seq {Sig : Signature} {σ σ' : Trace Sig} {L} (hL : σ.seq = .fin L) {τ : ℕ} {D : DB Sig}
    (h : σ.snoc? τ D = some σ') : σ'.seq = .fin (L ++ [(τ, D)]) := by
  obtain ⟨hp, hl, hg, l', hl'⟩ := snoc?_spec h
  rw [hl']
  rw [flen_of_fin hl', flen_of_fin hL] at hl
  rw [flen_of_fin hL, hl'] at hg
  congr 1
  apply List.ext_getElem?
  intro j
  by_cases hj : j < L.length
  · have := hp j L[j] (by rw [hL]; simp [Seq.get?, hj])
    rw [hl'] at this
    simp only [Seq.get?] at this
    rw [this, List.getElem?_append_left hj]; simp [hj]
  · by_cases hj' : j = L.length
    · subst hj'; simp only [Seq.get?] at hg; rw [hg]; simp
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem raw_toDB {Voc : Vocabulary} {C : Set (REv Voc)} {E : Set Voc.ℰ} (h : InDB ∅ E C) :
    raw '' toDB C = C := by
  ext x
  constructor
  · rintro ⟨ev, hev, rfl⟩; exact hev
  · intro hx
    exact ⟨⟨x.1, x.2, (h x hx (Set.notMem_empty _)).2⟩, hx, rfl⟩

section
variable {R : Type} {G : Setup R V} {X : Ext.XProgram G.S.voc} (Cau Sup : Set U32)

theorem proLoop_none : ∀ (ts : List ℕ) (σ : Trace G.S.voc.toSignature) st,
    proLoop (enforcer X Cau Sup) ts (none, σ) = some st → st.1 = none
  | [], σ, st, h => by cases h; rfl
  | t :: ts, σ, st, h => by
    simp only [proLoop] at h
    exact proLoop_none ts σ st h

theorem goodS_none {ts : List ℕ} {σ : Trace G.S.voc.toSignature} :
    ¬ GoodS (proLoop (enforcer X Cau Sup) ts (none, σ)) := by
  rintro ⟨st, h, hs⟩
  rw [proLoop_none (X := X) (Cau := Cau) (Sup := Sup) ts σ st h] at hs; cases hs

end

/-! ### An iteration -/

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

/-- The first half of an iteration of Algorithm 1: `μ`, and the time-point it outputs. -/
noncomputable def mu1 (τ : ℕ) (D : DB Sig) : E.𝒮 × Trace Sig → Option (E.𝒮 × Trace Sig)
  | (s, σ) => match E.μ s σ.len τ D with
    | (s', C, S) => (σ.snoc? τ ((D \ S.1) ∪ C.1)).map fun σ' => (s', σ')

theorem iter_eq (ρ : Trace Sig) (i : ℕ) (st : E.𝒮 × Trace Sig) :
    iter E ρ i st = (mu1 E (ρ.τ i) (ρ.D i) st).bind (proLoop E (proRange ρ i)) := by
  obtain ⟨s, σ⟩ := st
  simp only [iter, mu1]
  cases σ.snoc? (ρ.τ i) _ <;> rfl

/-- Algorithm 1 after `j` iterations and the `μ` step of the next one. -/
noncomputable def mid (ρ : Trace Sig) (j : ℕ) : Option (E.𝒮 × Trace Sig) :=
  (runA E ρ j).bind (mu1 E (ρ.τ j) (ρ.D j))

theorem run_succ_eq (ρ : Trace Sig) (j : ℕ) : runA E ρ (j + 1) = (mid E ρ j).bind (proLoop E (proRange ρ j)) := by
  show (runA E ρ j).bind (iter E ρ j) = _
  unfold mid
  rw [Option.bind_assoc]
  congr 1; funext st; exact iter_eq E ρ j st

theorem bind_proLoop_append (o : Option (E.𝒮 × Trace Sig)) (xs ys : List ℕ) :
    o.bind (proLoop E (xs ++ ys)) = (o.bind (proLoop E xs)).bind (proLoop E ys) := by
  cases o with
  | none => rfl
  | some st => exact proLoop_append (E := E) xs ys st

theorem proRange_inf {ρ : Trace Sig} (hρ : ρ.length = ⊤) (j : ℕ) :
    proRange ρ j = List.range' (ρ.τ j) (ρ.τ (j + 1) - ρ.τ j) := by
  unfold proRange; rw [if_pos (by rw [hρ]; exact ENat.coe_lt_top _)]

end

end EnfflashVerified
