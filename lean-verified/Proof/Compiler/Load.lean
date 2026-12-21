/-
  C1, third step: `Efc.Load.clause`. Its numbers are read in the final state of `Load`,
  which extends every earlier one (`Le`): every operation of the clause translation only
  extends the state (`*_le`).
-/
import Efc.Load

namespace EnfflashVerified.LoadProof
open Efc Efc.Load

theorem find_set_ne {α : Type} (m : AMap α) (k n : String) (a : α) (h : n ≠ k) :
    (m.set k a).find n = m.find n := by
  simp only [AMap.set, AMap.find, List.find?_cons]
  have : (n == k) = false := by simp [h]
  have h' : ((k, a).1 == n) = false := by simp [Ne.symm h]
  rw [h']
  try simp only [Bool.false_eq_true, if_false]
  congr 1
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [List.filter_cons]
    by_cases hp : p.1 = k
    · have : (p.1 != k) = false := by simp [hp]
      rw [this]; simp only [Bool.false_eq_true, if_false, ih, List.find?_cons]
      have : (p.1 == n) = false := by simp [hp, Ne.symm h]
      rw [this]; try rfl
    · have : (p.1 != k) = true := by simp [hp]
      rw [this]; simp only [if_true, List.find?_cons, ih]

theorem find_set_self {α : Type} (m : AMap α) (k : String) (a : α) : (m.set k a).find k = some a := by
  simp [AMap.set, AMap.find]

/-- `t` extends `s`: every number found in `s` is found in `t`. -/
structure Le (s t : St) : Prop where
  numbers : ∀ n p, s.numbers.find n = some p → t.numbers.find n = some p
  vars : ∀ x k, s.vars.find x = some k → t.vars.find x = some k
  orders : ∀ n o, s.orders.find n = some o → t.orders.find n = some o
  calls : ∀ (i : Nat) (f : String), s.calls[i]? = some f → t.calls[i]? = some f
  testRels : ∃ l, t.testRels = s.testRels ++ l
  rels : ∀ (p : Nat) (r : Core.Rel), s.rels[p]? = some r → t.rels[p]? = some r
  fresh : t.fresh ≤ s.fresh

theorem Le.refl (s : St) : Le s s :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, ⟨[], by simp⟩, fun _ _ h => h, Nat.le_refl _⟩

theorem Le.trans {s t u : St} (h1 : Le s t) (h2 : Le t u) : Le s u := by
  obtain ⟨l1, h1t⟩ := h1.testRels
  obtain ⟨l2, h2t⟩ := h2.testRels
  exact ⟨fun n p h => h2.numbers n p (h1.numbers n p h), fun x k h => h2.vars x k (h1.vars x k h),
    fun n o h => h2.orders n o (h1.orders n o h), fun i f h => h2.calls i f (h1.calls i f h),
    ⟨l1 ++ l2, by rw [h2t, h1t, List.append_assoc]⟩, fun p r h => h2.rels p r (h1.rels p r h),
    Nat.le_trans h2.fresh h1.fresh⟩

/-- `m` run from `s` gives `a` and `t`. -/
def Runs {α : Type} (m : LM α) (s : St) (a : α) (t : St) : Prop := m.run s = .ok (a, t)

theorem var_le {x : String} {s t : St} {k : Nat} (h : Runs (var x) s k t) :
    Le s t ∧ t.vars.find x = some k := by
  simp only [Runs, var, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure, Except.ok.injEq] at h
  split at h
  · rename_i n hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨Le.refl _, hn⟩
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨⟨fun _ _ h => h, fun y k' hy => ?_, fun _ _ h => h, fun _ _ h => h, ⟨[], by simp⟩,
      fun _ _ h => h, Nat.le_refl _⟩, find_set_self _ _ _⟩
    have : y ≠ x := by rintro rfl; rw [hn] at hy; cases hy
    simp only; rw [find_set_ne _ _ _ _ this]; exact hy

theorem runs_bind {α β : Type} {m : LM α} {f : α → LM β} {s u : St} {b : β}
    (h : Runs (m >>= f) s b u) : ∃ a t, Runs m s a t ∧ Runs (f a) t b u := by
  simp only [Runs, StateT.run, bind, StateT.bind] at h ⊢
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok at' =>
    obtain ⟨a, t⟩ := at'
    rw [hm] at h
    exact ⟨a, t, rfl, h⟩

theorem runs_pure {α : Type} {a b : α} {s t : St} (h : Runs (pure a : LM α) s b t) : a = b ∧ s = t := by
  simp only [Runs, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h

theorem runs_get {s t u : St} (h : Runs (get : LM St) s t u) : t = s ∧ u = s := by
  simp only [Runs, StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem runs_set {s' s t : St} {x : PUnit} (h : Runs (set s' : LM PUnit) s x t) : t = s' := by
  simp only [Runs, StateT.run, set, MonadStateOf.set, StateT.set, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem runs_throw {α : Type} {e : String} {s t : St} {a : α} (h : Runs (throw e : LM α) s a t) : False := by
  simp only [Runs, StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind,
    Except.bind] at h
  cases h

theorem fresh_le {s t : St} {k : Nat} (h : Runs fresh s k t) : Le s t ∧ k = t.fresh := by
  simp only [Runs, fresh, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, ⟨[], by simp⟩,
    fun _ _ h => h, Nat.sub_le _ _⟩, rfl⟩

theorem number_le {n : String} {s t : St} {p : Nat} (h : Runs (number n) s p t) :
    t = s ∧ s.numbers.find n = some p := by
  unfold number at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · rename_i q hq
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    exact ⟨rfl, hq⟩
  · exact (runs_throw h2).elim

theorem call_le {f : String} {s t : St} {i : Nat} (h : Runs (call f) s i t) :
    Le s t ∧ t.calls[i]? = some f := by
  unfold call at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · rename_i j hj
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    refine ⟨Le.refl _, ?_⟩
    have := Array.findIdx?_eq_some_iff_getElem.1 hj
    obtain ⟨hlt, heq, _⟩ := this
    rw [Array.getElem?_eq_getElem hlt]; simp only [beq_iff_eq] at heq; rw [heq]
  · obtain ⟨u, t'', hs, h3⟩ := runs_bind h2
    have := runs_set hs; subst this
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    refine ⟨⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun j g hj => ?_, ⟨[], by simp⟩,
      fun _ _ h => h, Nat.le_refl _⟩, ?_⟩
    · rw [Array.getElem?_push]
      split
      · rename_i heq; subst heq; rw [Array.getElem?_eq_none (Nat.le_refl _)] at hj; cases hj
      · exact hj
    · simp [Array.getElem?_push]

theorem runs_modify {f : St → St} {s t : St} {x : PUnit} (h : Runs (modify f : LM PUnit) s x t) : t = f s := by
  simp only [Runs, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem read_le {p : Nat} {reads rs : List Nat} {s t : St} (h : Runs (Load.read p reads) s rs t) : Le s t := by
  unfold Load.read at h
  obtain ⟨x, t', hm, h2⟩ := runs_bind h
  have := runs_modify hm; subst this
  obtain ⟨_, rfl⟩ := runs_pure h2
  exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, ⟨[], by simp⟩,
    fun _ _ h => h, Nat.le_refl _⟩

theorem relation_le {n : String} {r : Core.Rel} {s t : St} {p : Nat} (h : Runs (relation n r) s p t)
    (hsz : s.names.size = s.rels.size) :
    Le s t ∧ t.numbers.find n = some p ∧ t.rels[p]? = some r ∧ t.names.size = t.rels.size := by
  unfold relation at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  dsimp only at h2
  split at h2
  · obtain ⟨y, t'', hy, _⟩ := runs_bind h2; exact (runs_throw hy).elim
  rename_i hn
  obtain ⟨y, t'', hy, h3⟩ := runs_bind h2
  obtain ⟨-, rfl⟩ := runs_pure hy
  simp only [Runs, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at hn
  refine ⟨⟨fun m q hm => ?_, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, ⟨[], by simp⟩,
    fun q r' hq => ?_, Nat.le_refl _⟩, find_set_self _ _ _, ?_, by simp [hsz]⟩
  · have : m ≠ n := by rintro rfl; rw [hn] at hm; cases hm
    simp only; rw [find_set_ne _ _ _ _ this]; exact hm
  · simp only
    rw [Array.getElem?_push]
    split
    · rename_i heq; subst heq; rw [Array.getElem?_eq_none (Nat.le_refl _)] at hq; cases hq
    · exact hq
  · simp only [hsz, Array.getElem?_push_size]

end EnfflashVerified.LoadProof
