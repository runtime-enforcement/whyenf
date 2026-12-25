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

/-- The names of `s` have their relations. -/
structure Ok (s : St) : Prop where
  names : s.names.size = s.rels.size
  /-- Variables are numbered below `nvars`, wildcards from `fresh` up, below `2³²`. -/
  vars : ∀ x k, s.vars.find x = some k → k < s.nvars
  apart : s.nvars < s.fresh
  bound : s.fresh < 2 ^ 32
  /-- Distinct variables have distinct numbers. -/
  varsInj : ∀ x y k, s.vars.find x = some k → s.vars.find y = some k → x = y
  /-- The number of a name is its place in `names`. -/
  numName : ∀ n p, s.numbers.find n = some p → s.names[p]? = some n
  /-- A comparison has the number of its name. -/
  cmpNum : ∀ op q p, s.testRels.find? (·.1 == op) = some (q, p) → s.numbers.find (Load.cmpName op) = some p

theorem var_le {x : String} {s t : St} {k : Nat} (h : Runs (var x) s k t) :
    Le s t ∧ t.vars.find x = some k ∧ (Ok s → Ok t) ∧ t.orders = s.orders := by
  unfold var at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · rename_i n hn
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    exact ⟨Le.refl _, hn, id, rfl⟩
  · rename_i hn
    split at h2
    · obtain ⟨u, t'', hs, h3⟩ := runs_bind h2
      have := runs_set hs; subst this
      obtain ⟨rfl, rfl⟩ := runs_pure h3
      rename_i hlt
      refine ⟨⟨fun _ _ h => h, fun y k' hy => ?_, fun _ _ h => h, fun _ _ h => h, ⟨[], by simp⟩,
        fun _ _ h => h, Nat.le_refl _⟩, find_set_self _ _ _, fun hs => ⟨hs.names, fun y k' hy => ?_,
        hlt, hs.bound, fun y z k' hy hz => ?_, hs.numName, hs.cmpNum⟩, rfl⟩
      · have : y ≠ x := by rintro rfl; rw [hn] at hy; cases hy
        simp only; rw [find_set_ne _ _ _ _ this]; exact hy
      · simp only at hy ⊢
        by_cases hyx : y = x
        · subst hyx; rw [find_set_self] at hy; cases hy; exact Nat.lt_succ_self _
        · rw [find_set_ne _ _ _ _ hyx] at hy; exact Nat.lt_succ_of_lt (hs.vars y k' hy)
      · simp only at hy hz
        by_cases hyx : y = x
        · by_cases hzx : z = x
          · rw [hyx, hzx]
          · rw [hyx, find_set_self] at hy; cases hy
            rw [find_set_ne _ _ _ _ hzx] at hz; exact absurd (hs.vars z _ hz) (Nat.lt_irrefl _)
        · by_cases hzx : z = x
          · rw [hzx, find_set_self] at hz; cases hz
            rw [find_set_ne _ _ _ _ hyx] at hy; exact absurd (hs.vars y _ hy) (Nat.lt_irrefl _)
          · rw [find_set_ne _ _ _ _ hyx] at hy; rw [find_set_ne _ _ _ _ hzx] at hz
            exact hs.varsInj y z k' hy hz
    · exact (runs_throw h2).elim

theorem fresh_le {s t : St} {k : Nat} (h : Runs fresh s k t) :
    Le s t ∧ k = t.fresh ∧ (Ok s → Ok t) ∧ t.orders = s.orders := by
  unfold fresh at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨u, t'', hs, h3⟩ := runs_bind h2
    have := runs_set hs; subst this
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    rename_i hlt
    exact ⟨⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, ⟨[], by simp⟩,
      fun _ _ h => h, Nat.sub_le _ _⟩, rfl, fun hs => ⟨hs.names, hs.vars, by simp only; omega,
      by simp only; have := hs.bound; omega, hs.varsInj, hs.numName, hs.cmpNum⟩, rfl⟩
  · exact (runs_throw h2).elim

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
    (hs : Ok s) :
    Le s t ∧ t.numbers.find n = some p ∧ t.rels[p]? = some r ∧ Ok t ∧
      t.testRels = s.testRels ∧ t.orders = s.orders := by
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
    fun q r' hq => ?_, Nat.le_refl _⟩, find_set_self _ _ _, ?_, ⟨by simp [hs.names], hs.vars, hs.apart, hs.bound, hs.varsInj, fun m q hm => ?_, fun op' q' p' hf => ?_⟩, rfl, rfl⟩
  · have : m ≠ n := by rintro rfl; rw [hn] at hm; cases hm
    simp only; rw [find_set_ne _ _ _ _ this]; exact hm
  · simp only
    rw [Array.getElem?_push]
    split
    · rename_i heq; subst heq; rw [Array.getElem?_eq_none (Nat.le_refl _)] at hq; cases hq
    · exact hq
  · simp only [hs.names, Array.getElem?_push_size]
  · simp only at hm ⊢
    by_cases hmn : m = n
    · rw [hmn, find_set_self] at hm; cases hm; rw [hmn, Array.getElem?_push_size]
    · rw [find_set_ne _ _ _ _ hmn] at hm
      have h1 := hs.numName m q hm
      rw [Array.getElem?_push]
      split
      · rename_i heq; subst heq; rw [Array.getElem?_eq_none (Nat.le_refl _)] at h1; cases h1
      · exact h1
  · simp only at hf ⊢
    have h1 := hs.cmpNum op' q' p' hf
    have hne : Load.cmpName op' ≠ n := by rintro he; rw [he, hn] at h1; cases h1
    rw [find_set_ne _ _ _ _ hne]; exact h1

/-- The arguments of a relation in the order of its columns `o`, if it has one: column `j`
    is the argument at the position of `j` in `o`, which must be a permutation. -/
def OrdList {α : Type} [Inhabited α] (o : Option (List Nat)) (args out : List α) : Prop :=
  match o with
  | none => out = args
  | some order => order.length = args.length ∧ (∀ j < args.length, j ∈ order) ∧
      out = (List.range args.length).map fun j => args[order.idxOf j]!

theorem ordered_eq {α : Type} [Inhabited α] {n : String} {args r : List α} {s t : St}
    (h : Runs (ordered n args) s r t) : t = s ∧ OrdList (s.orders.find n) args r := by
  unfold ordered at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    exact ⟨rfl, by rw [hn]; rfl⟩
  · rename_i o hn
    split at h2
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := runs_pure h2
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        List.contains_iff_mem] at hc
      exact ⟨rfl, by rw [hn]; exact ⟨hc.1, hc.2, rfl⟩⟩
    · exact (runs_throw h2).elim

theorem test_le {op : EF.Cmp} {s t : St} {p : Nat} (h : Runs (test op) s p t) (hs : Ok s) :
    Le s t ∧ Ok t ∧ (∃ q, t.testRels.find? (·.1 == op) = some (q, p)) ∧ t.orders = s.orders := by
  unfold test at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · rename_i q p' hf
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    exact ⟨Le.refl _, hs, ⟨q, hf⟩, rfl⟩
  · rename_i hf
    obtain ⟨s2, t2, hg2, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_get hg2
    obtain ⟨x, t3, hm, h4⟩ := runs_bind h3
    have := runs_modify hm; subst this
    obtain ⟨p', t4, hr, h5⟩ := runs_bind h4
    obtain ⟨hle, hnum, _, hok, htr, htrO⟩ := relation_le hr ⟨hs.names, hs.vars, hs.apart, hs.bound, hs.varsInj, hs.numName, hs.cmpNum⟩
    obtain ⟨x', t5, hm', h6⟩ := runs_bind h5
    have := runs_modify hm'; subst this
    obtain ⟨rfl, rfl⟩ := runs_pure h6
    obtain ⟨l, hl⟩ := hle.testRels
    refine ⟨⟨fun n q hq => hle.numbers n q hq, fun x k hx => hle.vars x k hx,
      fun n o ho => hle.orders n o ho, fun i f hi => hle.calls i f hi, ⟨l ++ [(op, p')], by simp [hl]⟩,
      fun q r hq => hle.rels q r hq, hle.fresh⟩, ⟨hok.names, hok.vars, hok.apart, hok.bound, hok.varsInj, hok.numName,
      fun op' q' p'' hf' => ?_⟩, ⟨op, ?_⟩, ?_⟩
    · simp only at hf' ⊢
      rw [List.find?_append] at hf'
      cases hf0 : List.find? (fun x => x.1 == op') t4.testRels with
      | some e => rw [hf0] at hf'; simp only [Option.some_or, Option.some.injEq] at hf'; subst hf'
                  exact hok.cmpNum op' _ _ hf0
      | none =>
        rw [hf0] at hf'
        simp only [Option.none_or, List.find?_cons, List.find?_nil] at hf'
        split at hf'
        · rename_i hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hf'
          obtain ⟨rfl, rfl⟩ := hf'
          have : op = op' := by
            cases op <;> cases op' <;> first | rfl | exact absurd hb (by decide)
          subst this; exact hnum
        · cases hf'
    show List.find? _ (_ ++ [(op, p')]) = _
    rw [List.find?_append]
    have : List.find? (fun x => x.1 == op) t4.testRels = none := by rw [htr]; exact hf
    rw [this]; simp only [List.find?_cons, List.find?_nil, Option.none_or]
    cases op <;> rfl
    simp only [htrO]

/-- From a state that is `Ok`, `t` extends `s` and is `Ok`. -/
def Step (s t : St) : Prop := Ok s → Le s t ∧ Ok t ∧ t.orders = s.orders

theorem Step.refl (s : St) : Step s s := fun h => ⟨Le.refl s, h, rfl⟩
theorem Step.trans {s t u : St} (h1 : Step s t) (h2 : Step t u) : Step s u := fun h =>
  let ⟨a, b, e1⟩ := h1 h
  let ⟨c, d, e2⟩ := h2 b
  ⟨a.trans c, d, e2.trans e1⟩

theorem var_step {x : String} {s t : St} {k : Nat} (h : Runs (var x) s k t) : Step s t :=
  fun hs => let ⟨a, _, c, d⟩ := var_le h; ⟨a, c hs, d⟩

theorem fresh_step {s t : St} {k : Nat} (h : Runs fresh s k t) : Step s t :=
  fun hs => let ⟨a, _, c, d⟩ := fresh_le h; ⟨a, c hs, d⟩

theorem call_step {f : String} {s t : St} {i : Nat} (h : Runs (call f) s i t) : Step s t := by
  intro hs
  refine ⟨(call_le h).1, ?_⟩
  unfold call at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨rfl, rfl⟩ := runs_pure h2; exact ⟨⟨hs.names, hs.vars, hs.apart, hs.bound, hs.varsInj, hs.numName, hs.cmpNum⟩, rfl⟩
  · obtain ⟨u, t'', hs', h3⟩ := runs_bind h2
    have := runs_set hs'; subst this
    obtain ⟨rfl, rfl⟩ := runs_pure h3; exact ⟨⟨hs.names, hs.vars, hs.apart, hs.bound, hs.varsInj, hs.numName, hs.cmpNum⟩, rfl⟩

theorem read_step {p : Nat} {reads rs : List Nat} {s t : St} (h : Runs (Load.read p reads) s rs t) :
    Step s t := by
  intro hs
  refine ⟨read_le h, ?_⟩
  unfold Load.read at h
  obtain ⟨x, t', hm, h2⟩ := runs_bind h
  have := runs_modify hm; subst this
  obtain ⟨_, rfl⟩ := runs_pure h2
  exact ⟨⟨hs.names, hs.vars, hs.apart, hs.bound, hs.varsInj, hs.numName, hs.cmpNum⟩, rfl⟩

theorem number_step {n : String} {s t : St} {p : Nat} (h : Runs (number n) s p t) : Step s t := by
  obtain ⟨rfl, _⟩ := number_le h; exact Step.refl _

theorem ordered_step {α : Type} [Inhabited α] {n : String} {args r : List α} {s t : St}
    (h : Runs (ordered n args) s r t) : Step s t := by
  obtain ⟨rfl, _⟩ := ordered_eq h; exact Step.refl _

theorem test_step {op : EF.Cmp} {s t : St} {p : Nat} (h : Runs (test op) s p t) : Step s t :=
  fun hs => ⟨(test_le h hs).1, (test_le h hs).2.1, (test_le h hs).2.2.2⟩

theorem runs_map {α β : Type} {f : α → β} {m : LM α} {s t : St} {b : β}
    (h : Runs (f <$> m) s b t) : ∃ a, Runs m s a t ∧ b = f a := by
  simp only [Runs, StateT.run, Functor.map, StateT.map] at h ⊢
  cases hm : m s with
  | error e => simp only [hm, bind, Except.bind] at h; cases h
  | ok at' =>
    obtain ⟨a, t'⟩ := at'
    simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, rfl, rfl⟩

theorem pure_step {α : Type} {a b : α} {s t : St} (h : Runs (pure a : LM α) s b t) : Step s t := by
  obtain ⟨_, rfl⟩ := runs_pure h; exact Step.refl _

open Efc.EF in
mutual
theorem term_step : ∀ {e : TE} {s t : St} {r : Core.Term}, Runs (term e) s r t → Step s t
  | .var x, s, t, r, h => by
    unfold term at h
    obtain ⟨k, hk, _⟩ := runs_map h
    exact var_step hk
  | .lit v, s, t, r, h => by unfold term at h; exact pure_step h
  | .app f args, s, t, r, h => by
    unfold term at h
    obtain ⟨i, t1, hc, h2⟩ := runs_bind h
    obtain ⟨ts, t2, hts, h3⟩ := runs_bind h2
    obtain ⟨_, rfl⟩ := runs_pure h3
    exact (call_step hc).trans (terms_step hts)

theorem terms_step : ∀ {es : List TE} {s t : St} {r : List Core.Term}, Runs (terms es) s r t → Step s t
  | [], s, t, r, h => by unfold terms at h; exact pure_step h
  | e :: es, s, t, r, h => by
    unfold terms at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    obtain ⟨b, t2, hb, h3⟩ := runs_bind h2
    obtain ⟨_, rfl⟩ := runs_pure h3
    exact (term_step ha).trans (terms_step hb)
end

theorem filter_step : ∀ {reads : List Nat} {e : EF.FE} {s t : St} {r : Core.Filter × List Nat},
    Runs (Load.filter reads e) s r t → Step s t
  | reads, .bool true, s, t, r, h => by unfold Load.filter at h; exact pure_step h
  | reads, .bool false, s, t, r, h => by unfold Load.filter at h; exact pure_step h
  | reads, .lookup n args, s, t, r, h => by
    unfold Load.filter at h
    obtain ⟨p, t1, hp, h2⟩ := runs_bind h
    obtain ⟨rs, t2, hr, h3⟩ := runs_bind h2
    obtain ⟨as, t3, ho, h4⟩ := runs_bind h3
    obtain ⟨ts, t4, hts, h5⟩ := runs_bind h4
    exact (number_step hp).trans ((read_step hr).trans ((ordered_step ho).trans
      ((terms_step hts).trans (pure_step h5))))
  | reads, .cmp l op r', s, t, r, h => by
    unfold Load.filter at h
    obtain ⟨p, t1, hp, h2⟩ := runs_bind h
    obtain ⟨a, t2, ha, h3⟩ := runs_bind h2
    obtain ⟨b, t3, hb, h4⟩ := runs_bind h3
    exact (test_step hp).trans ((term_step ha).trans ((term_step hb).trans (pure_step h4)))
  | reads, .and f g, s, t, r, h => by
    unfold Load.filter at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    obtain ⟨b, t2, hb, h3⟩ := runs_bind h2
    exact (filter_step ha).trans ((filter_step hb).trans (pure_step h3))
  | reads, .or f g, s, t, r, h => by
    unfold Load.filter at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    obtain ⟨b, t2, hb, h3⟩ := runs_bind h2
    exact (filter_step ha).trans ((filter_step hb).trans (pure_step h3))
  | reads, .not f, s, t, r, h => by
    unfold Load.filter at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    exact (filter_step ha).trans (pure_step h2)

theorem patArg_step {a : EF.PA} {s t : St} {r : Core.Arg} (h : Runs (patArg a) s r t) : Step s t := by
  cases a with
  | var x => unfold patArg at h; obtain ⟨k, hk, _⟩ := runs_map h; exact var_step hk
  | lit v => unfold patArg at h; exact pure_step h
  | wild => unfold patArg at h; obtain ⟨k, hk, _⟩ := runs_map h; exact fresh_step hk

theorem patArgs_step : ∀ {as : List EF.PA} {s t : St} {r : List Core.Arg}, Runs (patArgs as) s r t → Step s t
  | [], s, t, r, h => by unfold patArgs at h; exact pure_step h
  | a :: as, s, t, r, h => by
    unfold patArgs at h
    obtain ⟨x, t1, hx, h2⟩ := runs_bind h
    obtain ⟨y, t2, hy, h3⟩ := runs_bind h2
    exact (patArg_step hx).trans ((patArgs_step hy).trans (pure_step h3))

theorem atom_step {reads : List Nat} {g : EF.GP} {s t : St} {r : Core.Atom × List Nat}
    (h : Runs (atom reads g) s r t) : Step s t := by
  cases g with
  | eqConst x v =>
    unfold atom at h
    obtain ⟨k, t1, hk, h2⟩ := runs_bind h
    exact (var_step hk).trans (pure_step h2)
  | event ep =>
    unfold atom at h
    obtain ⟨p, t1, hp, h2⟩ := runs_bind h
    obtain ⟨s2, t2, hg, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_get hg
    dsimp only at h3
    split at h3
    · obtain ⟨u, t3, hu, h4⟩ := runs_bind h3
      have hu' := pure_step hu
      obtain ⟨rs, t4, hr, h5⟩ := runs_bind h4
      obtain ⟨as, t5, ho, h6⟩ := runs_bind h5
      obtain ⟨ps, t6, hps, h7⟩ := runs_bind h6
      exact (number_step hp).trans (hu'.trans ((read_step hr).trans ((ordered_step ho).trans
        ((patArgs_step hps).trans (pure_step h7)))))
    · obtain ⟨u, t3, hu, _⟩ := runs_bind h3; exact (runs_throw hu).elim

theorem conjunction_step : ∀ {reads : List Nat} {gs : List EF.GP} {s t : St} {r : List Core.Atom × List Nat},
    Runs (conjunction reads gs) s r t → Step s t
  | reads, [], s, t, r, h => by unfold conjunction at h; exact pure_step h
  | reads, g :: gs, s, t, r, h => by
    unfold conjunction at h
    obtain ⟨x, t1, hx, h2⟩ := runs_bind h
    obtain ⟨y, t2, hy, h3⟩ := runs_bind h2
    exact (atom_step hx).trans ((conjunction_step hy).trans (pure_step h3))

theorem conjunctions_step : ∀ {reads : List Nat} {gs : List (List EF.GP)} {s t : St}
    {r : List (List Core.Atom) × List Nat}, Runs (conjunctions reads gs) s r t → Step s t
  | reads, [], s, t, r, h => by unfold conjunctions at h; exact pure_step h
  | reads, g :: gs, s, t, r, h => by
    unfold conjunctions at h
    obtain ⟨x, t1, hx, h2⟩ := runs_bind h
    obtain ⟨y, t2, hy, h3⟩ := runs_bind h2
    exact (conjunction_step hx).trans ((conjunctions_step hy).trans (pure_step h3))

/-- **`Load.clause` only extends the state.** -/
theorem clause_step {c : EF.EClause} {params : List String} {reads : List Nat} {s t : St}
    {r : Core.Clause × List Nat} (h : Runs (Load.clause c params reads) s r t) : Step s t := by
  unfold Load.clause at h
  dsimp only at h
  split at h
  · obtain ⟨u, t1, hu, _⟩ := runs_bind h; exact (runs_throw hu).elim
  obtain ⟨u, t1, hu, h2⟩ := runs_bind h
  obtain ⟨-, rfl⟩ := runs_pure hu
  try dsimp only at h2
  split at h2
  · obtain ⟨u, t2, hu, _⟩ := runs_bind h2; exact (runs_throw hu).elim
  obtain ⟨u, t2, hu, h3⟩ := runs_bind h2
  obtain ⟨-, rfl⟩ := runs_pure hu
  obtain ⟨gr, t3, hg, h4⟩ := runs_bind h3
  obtain ⟨fr, t4, hf, h5⟩ := runs_bind h4
  exact (conjunctions_step hg).trans ((filter_step hf).trans (pure_step h5))

/-! ### What the translation gives, read in a later state -/

/-- `ct` is `e` with the numbers of `sf`. -/
def TermIs (sf : St) : EF.TE → Core.Term → Prop
  | .var x, .var k => sf.vars.find x = some k
  | .lit v, .const w => v = w
  | .app f es, .app i cts => sf.calls.findIdx? (· == f) = some i ∧ TermsIs sf es cts
  | _, _ => False
where
  TermsIs (sf : St) : List EF.TE → List Core.Term → Prop
    | [], [] => True
    | e :: es, ct :: cts => TermIs sf e ct ∧ TermsIs sf es cts
    | _, _ => False

theorem findIdx_le {s t : St} (h : Le s t) {f : String} {i : Nat}
    (hi : s.calls.findIdx? (· == f) = some i) : t.calls.findIdx? (· == f) = some i := by
  rw [Array.findIdx?_eq_some_iff_getElem] at hi ⊢
  obtain ⟨hlt, heq, hpre⟩ := hi
  have hget := h.calls i _ (Array.getElem?_eq_getElem hlt)
  have hlt' : i < t.calls.size := by
    rcases Nat.lt_or_ge i t.calls.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at hget; cases hget
  refine ⟨hlt', ?_, fun j hj => ?_⟩
  · rw [Array.getElem?_eq_getElem hlt'] at hget
    simp only [Option.some.injEq] at hget; rw [hget]; exact heq
  · have hj' : j < s.calls.size := Nat.lt_trans hj hlt
    have := h.calls j _ (Array.getElem?_eq_getElem hj')
    rw [Array.getElem?_eq_getElem (Nat.lt_trans hj hlt')] at this
    simp only [Option.some.injEq] at this
    rw [this]; exact hpre j hj

theorem call_is {f : String} {s t : St} {i : Nat} (h : Runs (call f) s i t) :
    t.calls.findIdx? (· == f) = some i := by
  unfold call at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · rename_i j hj
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    exact hj
  · rename_i hn
    obtain ⟨u, t'', hs', h3⟩ := runs_bind h2
    have := runs_set hs'; subst this
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp, by simp, fun j hj => ?_⟩
    rw [Array.findIdx?_eq_none_iff] at hn
    simp only [Array.getElem_push, hj, dite_true]
    rw [hn _ (Array.getElem_mem _)]; simp

mutual
theorem term_is : ∀ {e : EF.TE} {s t sf : St} {r : Core.Term}, Runs (term e) s r t → Ok s → Le t sf →
    TermIs sf e r
  | .var x, s, t, sf, r, h, _, hle => by
    unfold term at h
    obtain ⟨k, hk, rfl⟩ := runs_map h
    exact hle.vars x k (var_le hk).2.1
  | .lit v, s, t, sf, r, h, _, _ => by
    unfold term at h
    obtain ⟨rfl, rfl⟩ := runs_pure h
    exact rfl
  | .app f args, s, t, sf, r, h, hok, hle => by
    unfold term at h
    obtain ⟨i, t1, hc, h2⟩ := runs_bind h
    obtain ⟨ts, t2, hts, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    obtain ⟨_, hok1, _⟩ := call_step hc hok
    obtain ⟨hle12, _, _⟩ := terms_step hts hok1
    exact ⟨findIdx_le (hle12.trans hle) (call_is hc), terms_is hts hok1 hle⟩

theorem terms_is : ∀ {es : List EF.TE} {s t sf : St} {r : List Core.Term}, Runs (terms es) s r t → Ok s →
    Le t sf → TermIs.TermsIs sf es r
  | [], s, t, sf, r, h, _, _ => by
    unfold terms at h; obtain ⟨rfl, rfl⟩ := runs_pure h; trivial
  | e :: es, s, t, sf, r, h, hok, hle => by
    unfold terms at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    obtain ⟨b, t2, hb, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    obtain ⟨hle1, hok1, _⟩ := term_step ha hok
    obtain ⟨hle2, _, _⟩ := terms_step hb hok1
    exact ⟨term_is ha hok (hle2.trans hle), terms_is hb hok1 hle⟩
end

/-- The relation of the comparison `op` in `sf`. -/
def CmpIs (sf : St) (op : EF.Cmp) (p : Nat) : Prop := ∃ q, sf.testRels.find? (·.1 == op) = some (q, p)

theorem cmpIs_le {s t : St} (h : Le s t) {op : EF.Cmp} {p : Nat} (hc : CmpIs s op p) : CmpIs t op p := by
  obtain ⟨q, hq⟩ := hc
  obtain ⟨l, hl⟩ := h.testRels
  exact ⟨q, by rw [hl, List.find?_append, hq]; rfl⟩

/-- `cf` is `e` with the numbers of `sf` and the orders of columns `ord`. -/
def FilterIs (sf : St) (ord : AMap (List Nat)) : EF.FE → Core.Filter → Prop
  | .bool true, .tt => True
  | .bool false, .ff => True
  | .lookup n args, .pred p cts => sf.numbers.find n = some p ∧
      ∃ out, OrdList (ord.find n) args out ∧ TermIs.TermsIs sf out cts
  | .cmp l op r, .pred p [cl, cr] => CmpIs sf op p ∧ TermIs sf l cl ∧ TermIs sf r cr
  | .and a b, .and ca cb => FilterIs sf ord a ca ∧ FilterIs sf ord b cb
  | .or a b, .or ca cb => FilterIs sf ord a ca ∧ FilterIs sf ord b cb
  | .not a, .not ca => FilterIs sf ord a ca
  | _, _ => False

theorem filter_is : ∀ {reads : List Nat} {e : EF.FE} {s t sf : St} {r : Core.Filter × List Nat},
    Runs (Load.filter reads e) s r t → Ok s → Le t sf → FilterIs sf s.orders e r.1
  | reads, .bool true, s, t, sf, r, h, _, _ => by
    unfold Load.filter at h; obtain ⟨rfl, rfl⟩ := runs_pure h; trivial
  | reads, .bool false, s, t, sf, r, h, _, _ => by
    unfold Load.filter at h; obtain ⟨rfl, rfl⟩ := runs_pure h; trivial
  | reads, .lookup n args, s, t, sf, r, h, hok, hle => by
    unfold Load.filter at h
    obtain ⟨p, t1, hp, h2⟩ := runs_bind h
    obtain ⟨rs, t2, hr, h3⟩ := runs_bind h2
    obtain ⟨as, t3, ho, h4⟩ := runs_bind h3
    obtain ⟨ts, t4, hts, h5⟩ := runs_bind h4
    obtain ⟨rfl, rfl⟩ := runs_pure h5
    obtain ⟨rfl, hn⟩ := number_le hp
    obtain ⟨hle2, hok2, ho2⟩ := read_step hr hok
    obtain ⟨rfl, has⟩ := ordered_eq ho
    obtain ⟨hle4, _, _⟩ := terms_step hts hok2
    refine ⟨(hle2.trans (hle4.trans hle)).numbers n p hn, as, ?_, terms_is hts hok2 hle⟩
    rw [← ho2]; exact has
  | reads, .cmp l op r', s, t, sf, r, h, hok, hle => by
    unfold Load.filter at h
    obtain ⟨p, t1, hp, h2⟩ := runs_bind h
    obtain ⟨a, t2, ha, h3⟩ := runs_bind h2
    obtain ⟨b, t3, hb, h4⟩ := runs_bind h3
    obtain ⟨rfl, rfl⟩ := runs_pure h4
    obtain ⟨hle1, hok1, hc, _⟩ := test_le hp hok
    obtain ⟨hle2, hok2, _⟩ := term_step ha hok1
    obtain ⟨hle3, _, _⟩ := term_step hb hok2
    exact ⟨cmpIs_le (hle2.trans (hle3.trans hle)) hc, term_is ha hok1 (hle3.trans hle), term_is hb hok2 hle⟩
  | reads, .and f g, s, t, sf, r, h, hok, hle => by
    unfold Load.filter at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    obtain ⟨b, t2, hb, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    obtain ⟨hle1, hok1, ho1⟩ := filter_step ha hok
    obtain ⟨hle2, _, _⟩ := filter_step hb hok1
    refine ⟨filter_is ha hok (hle2.trans hle), ?_⟩
    rw [← ho1]; exact filter_is hb hok1 hle
  | reads, .or f g, s, t, sf, r, h, hok, hle => by
    unfold Load.filter at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    obtain ⟨b, t2, hb, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    obtain ⟨hle1, hok1, ho1⟩ := filter_step ha hok
    obtain ⟨hle2, _, _⟩ := filter_step hb hok1
    refine ⟨filter_is ha hok (hle2.trans hle), ?_⟩
    rw [← ho1]; exact filter_is hb hok1 hle
  | reads, .not f, s, t, sf, r, h, hok, hle => by
    unfold Load.filter at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    show FilterIs sf s.orders f a.1
    exact filter_is ha hok hle

/-! ### Patterns: each wildcard has a number of its own, from `lo` up to below `hi` -/

theorem read_fresh {p : Nat} {reads rs : List Nat} {s t : St} (h : Runs (Load.read p reads) s rs t) :
    t.fresh = s.fresh := by
  unfold Load.read at h
  obtain ⟨x, t', hm, h2⟩ := runs_bind h
  have := runs_modify hm; subst this
  obtain ⟨_, rfl⟩ := runs_pure h2
  rfl

def ArgIs (sf : St) (lo hi : Nat) : EF.PA → Core.Arg → Prop
  | .var x, .var k => sf.vars.find x = some k
  | .lit v, .val w => v = w
  | .wild, .var k => lo ≤ k ∧ k < hi
  | _, _ => False

def ArgsIs (sf : St) : Nat → Nat → List EF.PA → List Core.Arg → Prop
  | _, _, [], [] => True
  | lo, hi, a :: as, c :: cs => ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧ ArgIs sf mid hi a c ∧ ArgsIs sf lo mid as cs
  | _, _, _, _ => False

theorem patArg_is {a : EF.PA} {s t sf : St} {r : Core.Arg} (h : Runs (patArg a) s r t) (hle : Le t sf) :
    ArgIs sf t.fresh s.fresh a r ∧ t.fresh ≤ s.fresh := by
  cases a with
  | var x =>
    unfold patArg at h
    obtain ⟨k, hk, rfl⟩ := runs_map h
    obtain ⟨hl, hx, _⟩ := var_le hk
    exact ⟨hle.vars x k hx, hl.fresh⟩
  | lit v =>
    unfold patArg at h
    obtain ⟨rfl, rfl⟩ := runs_pure h
    exact ⟨rfl, Nat.le_refl _⟩
  | wild =>
    unfold patArg at h
    obtain ⟨k, hk, rfl⟩ := runs_map h
    obtain ⟨hl, rfl, _⟩ := fresh_le hk
    refine ⟨⟨Nat.le_refl _, ?_⟩, hl.fresh⟩
    unfold fresh at hk
    obtain ⟨s', t', hg, h2⟩ := runs_bind hk
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at h2
    · rename_i hlt
      obtain ⟨u, t'', hs, h3⟩ := runs_bind h2
      have := runs_set hs; subst this
      obtain ⟨-, rfl⟩ := runs_pure h3
      simp only; omega
    · exact (runs_throw h2).elim

theorem patArgs_is : ∀ {as : List EF.PA} {s t sf : St} {r : List Core.Arg}, Runs (patArgs as) s r t →
    Ok s → Le t sf → ArgsIs sf t.fresh s.fresh as r ∧ t.fresh ≤ s.fresh
  | [], s, t, sf, r, h, _, _ => by
    unfold patArgs at h; obtain ⟨rfl, rfl⟩ := runs_pure h; exact ⟨trivial, Nat.le_refl _⟩
  | a :: as, s, t, sf, r, h, hok, hle => by
    unfold patArgs at h
    obtain ⟨x, t1, hx, h2⟩ := runs_bind h
    obtain ⟨y, t2, hy, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    obtain ⟨hle1, hok1, _⟩ := patArg_step hx hok
    obtain ⟨hle2, _, _⟩ := patArgs_step hy hok1
    obtain ⟨ha, hf1⟩ := patArg_is hx (hle2.trans hle)
    obtain ⟨has, hf2⟩ := patArgs_is hy hok1 hle
    exact ⟨⟨t1.fresh, hf2, hf1, ha, has⟩, Nat.le_trans hf2 hf1⟩

def AtomIs (sf : St) (ord : AMap (List Nat)) (lo hi : Nat) : EF.GP → Core.Atom → Prop
  | .eqConst x v, .eq k w => sf.vars.find x = some k ∧ v = w
  | .event ep, .pred p cargs => sf.numbers.find ep.name = some p ∧
      ∃ out, OrdList (ord.find ep.name) ep.args out ∧ ArgsIs sf lo hi out cargs
  | _, _ => False

def ConjIs (sf : St) (ord : AMap (List Nat)) : Nat → Nat → List EF.GP → List Core.Atom → Prop
  | _, _, [], [] => True
  | lo, hi, g :: gs, a :: as => ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧ AtomIs sf ord mid hi g a ∧
      ConjIs sf ord lo mid gs as
  | _, _, _, _ => False

theorem atom_is {reads : List Nat} {g : EF.GP} {s t sf : St} {r : Core.Atom × List Nat}
    (h : Runs (atom reads g) s r t) (hok : Ok s) (hle : Le t sf) :
    AtomIs sf s.orders t.fresh s.fresh g r.1 ∧ t.fresh ≤ s.fresh := by
  cases g with
  | eqConst x v =>
    unfold atom at h
    obtain ⟨k, t1, hk, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    obtain ⟨hl, hx, _⟩ := var_le hk
    exact ⟨⟨hle.vars x k hx, rfl⟩, hl.fresh⟩
  | event ep =>
    unfold atom at h
    obtain ⟨p, t1, hp, h2⟩ := runs_bind h
    obtain ⟨rfl, hn⟩ := number_le hp
    obtain ⟨s2, t2, hg, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_get hg
    dsimp only at h3
    split at h3
    · obtain ⟨u, t3, hu, h4⟩ := runs_bind h3
      obtain ⟨-, rfl⟩ := runs_pure hu
      obtain ⟨rs, t4, hr, h5⟩ := runs_bind h4
      obtain ⟨as, t5, ho, h6⟩ := runs_bind h5
      obtain ⟨ps, t6, hps, h7⟩ := runs_bind h6
      obtain ⟨rfl, rfl⟩ := runs_pure h7
      obtain ⟨hle4, hok4, ho4⟩ := read_step hr hok
      obtain ⟨rfl, hord⟩ := ordered_eq ho
      obtain ⟨hargs, hf⟩ := patArgs_is hps hok4 hle
      obtain ⟨hle6, _, _⟩ := patArgs_step hps hok4
      refine ⟨⟨(hle4.trans (hle6.trans hle)).numbers _ _ hn, as, ?_, ?_⟩, ?_⟩
      · rw [← ho4]; exact hord
      · rw [← read_fresh hr]; exact hargs
      · rw [← read_fresh hr]; exact hf
    · obtain ⟨u, t3, hu, _⟩ := runs_bind h3; exact (runs_throw hu).elim

theorem conjunction_is : ∀ {reads : List Nat} {gs : List EF.GP} {s t sf : St} {r : List Core.Atom × List Nat},
    Runs (conjunction reads gs) s r t → Ok s → Le t sf →
      ConjIs sf s.orders t.fresh s.fresh gs r.1 ∧ t.fresh ≤ s.fresh
  | reads, [], s, t, sf, r, h, _, _ => by
    unfold conjunction at h; obtain ⟨rfl, rfl⟩ := runs_pure h; exact ⟨trivial, Nat.le_refl _⟩
  | reads, g :: gs, s, t, sf, r, h, hok, hle => by
    unfold conjunction at h
    obtain ⟨x, t1, hx, h2⟩ := runs_bind h
    obtain ⟨y, t2, hy, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    obtain ⟨hle1, hok1, ho1⟩ := atom_step hx hok
    obtain ⟨hle2, _, _⟩ := conjunction_step hy hok1
    obtain ⟨ha, hf1⟩ := atom_is hx hok (hle2.trans hle)
    obtain ⟨hc, hf2⟩ := conjunction_is hy hok1 hle
    rw [ho1] at hc
    exact ⟨⟨t1.fresh, hf2, hf1, ha, hc⟩, Nat.le_trans hf2 hf1⟩

/-- Each conjunction has numbers of its own for its wildcards. -/
def ConjsIs (sf : St) (ord : AMap (List Nat)) : List (List EF.GP) → List (List Core.Atom) → Prop
  | [], [] => True
  | g :: gs, a :: as => (∃ lo hi, ConjIs sf ord lo hi g a ∧ sf.fresh ≤ lo ∧ hi < 2 ^ 32) ∧
      ConjsIs sf ord gs as
  | _, _ => False

theorem conjunctions_is : ∀ {reads : List Nat} {gs : List (List EF.GP)} {s t sf : St}
    {r : List (List Core.Atom) × List Nat}, Runs (conjunctions reads gs) s r t → Ok s → Le t sf →
      ConjsIs sf s.orders gs r.1
  | reads, [], s, t, sf, r, h, _, _ => by
    unfold conjunctions at h; obtain ⟨rfl, rfl⟩ := runs_pure h; trivial
  | reads, g :: gs, s, t, sf, r, h, hok, hle => by
    unfold conjunctions at h
    obtain ⟨x, t1, hx, h2⟩ := runs_bind h
    obtain ⟨y, t2, hy, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    obtain ⟨hle1, hok1, ho1⟩ := conjunction_step hx hok
    obtain ⟨hle2, _, _⟩ := conjunctions_step hy hok1
    obtain ⟨hc, _⟩ := conjunction_is hx hok (hle2.trans hle)
    have hcs := conjunctions_is hy hok1 hle
    rw [ho1] at hcs
    exact ⟨⟨t1.fresh, s.fresh, hc, (hle2.trans hle).fresh, hok.bound⟩, hcs⟩

/-- **What `Load.clause` gives.** The clause `c'` that the loader takes the `.ef` clause to
    (lookups that bind moved into guards); its non-empty conjunctions become the guards and its
    filter the filter, with the numbers of any later state `sf` and the column orders of `s`. -/
theorem clause_is {c : EF.EClause} {params : List String} {reads : List Nat} {s t sf : St}
    {r : Core.Clause × List Nat} (h : Runs (Load.clause c params reads) s r t) (hok : Ok s)
    (hle : Le t sf) :
    let c' := guardFilterVariables c params
    let ks := c'.patterns.filter (!·.isEmpty)
    (ks = [] ∨ ks.length = c'.patterns.length) ∧ ConjsIs sf s.orders ks r.1.guards ∧
      FilterIs sf s.orders c'.filter r.1.filter := by
  intro c' ks
  unfold Load.clause at h
  dsimp only at h
  split at h
  · obtain ⟨u, t1, hu, _⟩ := runs_bind h; exact (runs_throw hu).elim
  rename_i hlen
  obtain ⟨u, t1, hu, h2⟩ := runs_bind h
  obtain ⟨-, rfl⟩ := runs_pure hu
  try dsimp only at h2
  split at h2
  · obtain ⟨u, t2, hu, _⟩ := runs_bind h2; exact (runs_throw hu).elim
  obtain ⟨u, t2, hu, h3⟩ := runs_bind h2
  obtain ⟨-, rfl⟩ := runs_pure hu
  obtain ⟨gr, t3, hg, h4⟩ := runs_bind h3
  obtain ⟨fr, t4, hf, h5⟩ := runs_bind h4
  obtain ⟨rfl, rfl⟩ := runs_pure h5
  obtain ⟨hle3, hok3, ho3⟩ := conjunctions_step hg hok
  obtain ⟨hle4, _, _⟩ := filter_step hf hok3
  refine ⟨?_, conjunctions_is hg hok (hle4.trans hle), ?_⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
      decide_eq_true_eq, not_and, Nat.not_lt] at hlen
    by_cases hk : ks = []
    · exact .inl hk
    · exact .inr (Nat.le_antisymm (List.length_filter_le _ _) (hlen hk))
  · have := filter_is hf hok3 hle
    rw [ho3] at this; exact this

end EnfflashVerified.LoadProof
