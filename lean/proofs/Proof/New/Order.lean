/-
  **Comparison, equality and copying of the values and the rows of the tool are right** (`value_key`, `row_key`), as the
  Rust code of `enfflash/core/src/value.rs` defines them: `cmp` is a total order that calls exactly equal values equal.
  The model of the collections (`trusted/Collections.lean`) does not use these functions but Lean's equality; this file says
  that for the comparison of the values and rows both are the same. It uses nothing but the translated code.
-/
import Mathlib
import EnfflashCore.Extracted.Funs

namespace EnfflashVerified.New.Order
open Aeneas Aeneas.Std Result ControlFlow enfflash_core

-- `pass` (below) does nothing as long as nothing is behind an `Rc`
set_option linter.unusedTactic false

/-- **What a map or a sort needs of its keys** (`K`: the functions `cmp`, `eq`, `partial_cmp`, `lt`, `gt`, `clone` of a type). -/
structure KeyOk {α : Type} (K : coll.Key α) : Prop where
  /-- `cmp` returns, … -/
  returns : ∀ a b, ∃ o, K.corecmpOrdInst.cmp a b = ok o
  /-- … says "equal" of equal values only, -/
  equal : ∀ a b, K.corecmpOrdInst.cmp a b = ok .eq ↔ a = b
  /-- the other way round it says the opposite, -/
  swap : ∀ a b o, K.corecmpOrdInst.cmp a b = ok o → K.corecmpOrdInst.cmp b a = ok o.swap
  /-- and it is transitive. -/
  trans : ∀ a b c, K.corecmpOrdInst.cmp a b = ok .lt → K.corecmpOrdInst.cmp b c = ok .lt → K.corecmpOrdInst.cmp a c = ok .lt
  /-- `==` is equality. -/
  eq : ∀ a b, ∃ r, K.corecmpOrdInst.eqInst.partialEqInst.eq a b = ok r ∧ (r = true ↔ a = b)
  /-- `partial_cmp`, `<` and `>` say the same as `cmp`. -/
  partial_cmp : ∀ a b o, K.corecmpOrdInst.cmp a b = ok o → K.corecmpOrdInst.partialOrdInst.partial_cmp a b = ok (some o)
  lt : ∀ a b o, K.corecmpOrdInst.cmp a b = ok o → K.corecmpOrdInst.partialOrdInst.lt a b = ok (decide (o = .lt))
  gt : ∀ a b o, K.corecmpOrdInst.cmp a b = ok o → K.corecmpOrdInst.partialOrdInst.gt a b = ok (decide (o = .gt))
  /-- A copy is the value itself. -/
  clone : ∀ a, K.corecloneCloneInst.clone a = ok a

/-! ## Linear orders -/

section
variable {γ : Type} [LinearOrder γ]

/-- The comparison of a linear order. -/
def ord (a b : γ) : Ordering := if a < b then .lt else if b < a then .gt else .eq

theorem ord_lt {a b : γ} : ord a b = .lt ↔ a < b := by unfold ord; split_ifs <;> simp_all
theorem ord_eq {a b : γ} : ord a b = .eq ↔ a = b := by
  unfold ord; split_ifs with h h'
  · simp [h.ne]
  · simp [h'.ne']
  · simp [le_antisymm (not_lt.1 h') (not_lt.1 h)]
theorem ord_self (a : γ) : ord a a = .eq := ord_eq.2 rfl
theorem ord_swap (a b : γ) : ord b a = (ord a b).swap := by
  unfold ord
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

theorem ord_cons (x y : γ) (l m : List γ) : ord (x :: l) (y :: m) = if x = y then ord l m else ord x y := by
  unfold ord
  by_cases h : x = y
  · subst h; simp only [List.cons_lt_cons_iff, lt_irrefl, true_and, false_or, if_true]
    split_ifs <;> rfl
  · simp [List.cons_lt_cons_iff, h, Ne.symm h]

theorem ord_nil (l m : List γ) (h : l = [] ∨ m = []) : ord l m = ord l.length m.length := by
  cases l <;> cases m <;> simp_all [ord]

/-- A loop that looks for the first difference of two lists. -/
theorem loop_ord {body : Usize → Result (ControlFlow Usize Ordering)} (l m : List γ)
    (hc : ∀ (i : Usize) (h1 : i.val < l.length) (h2 : i.val < m.length),
      if l[i.val] = m[i.val] then ∃ j : Usize, j.val = i.val + 1 ∧ body i = ok (cont j)
      else body i = ok (done (ord l[i.val] m[i.val])))
    (he : ∀ i : Usize, ¬ (i.val < l.length ∧ i.val < m.length) → body i = ok (done (ord l.length m.length))) :
    loop body 0#usize = ok (ord l m) := by
  suffices h : ∀ n (i : Usize), l.length - i.val = n → i.val ≤ l.length → i.val ≤ m.length →
      loop body i = ok (ord (l.drop i.val) (m.drop i.val)) by simpa using h _ 0#usize rfl (by simp) (by simp)
  have last : ∀ i : Usize, i.val ≤ l.length → i.val ≤ m.length → ¬ (i.val < l.length ∧ i.val < m.length) →
      loop body i = ok (ord (l.drop i.val) (m.drop i.val)) := by
    intro i h1 h2 h
    rw [loop.eq_1, he i h, ord_nil _ _ (by rw [List.drop_eq_nil_iff, List.drop_eq_nil_iff]; omega)]
    refine (bind_tc_ok _ _).trans ?_
    simp only [List.length_drop, ord]
    congr 1; split_ifs <;> first | rfl | omega
  intro n
  induction n with
  | zero => intro i hn h1 h2; exact last i h1 h2 (by omega)
  | succ n ih =>
    intro i hn h1 h2
    by_cases h : i.val < m.length
    · have hl : i.val < l.length := by omega
      have := hc i hl h
      rw [loop.eq_1, List.drop_eq_getElem_cons hl, List.drop_eq_getElem_cons h, ord_cons]
      split_ifs at this ⊢ with e
      · obtain ⟨j, hj, hb⟩ := this
        rw [hb]
        refine (bind_tc_ok _ _).trans ?_
        have := ih j (by omega) (by omega) (by omega)
        rw [hj] at this; exact this
      · rw [this]; exact bind_tc_ok _ _
    · exact last i h1 h2 (by omega)

end

/-- One step of a call. -/
theorem step {α β : Type} {m : Result α} {x : α} {k : α → Result β} {r : Result β} (hm : m = ok x) (h : k x = r) :
    (do let y ← m; k y) = r := by subst hm; exact (bind_tc_ok x k).trans h

/-- Steps that only pass a value on (reading what an `Rc` shares, if the values or the rows are behind one). -/
macro "pass" : tactic => `(tactic| repeat refine step (by exact rfl) ?_)

unseal Result in
theorem ex_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ x, m = ok x ∧ p x := by
  refine Aeneas.Data.Coinductive.DWP.induction (θ := WP.effectWP) (P := fun m _ => ∃ x, m = ok x ∧ p x) ?_ ?_ h
  · intro x _ hx; exact ⟨x, rfl, hx⟩
  · intro e k _ hk; cases e; exact hk.elim

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

theorem usucc (i : Usize) (h : i.val < Usize.max) : ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, h'⟩ := ex_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by simpa using h))
  exact ⟨j, hj, by simpa using h'⟩

theorem vindex {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]; unfold alloc.vec.Vec.index_usize; simp [h]

theorem clone_vec {α : Type} (C : core.clone.Clone α) (h : ∀ x, C.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone C v = ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s, hs, e⟩ := ex_of_spec (Slice.clone_spec (s := v.slice) (clone := C.clone) fun x _ => h x)
  exact step hs (by rw [← e])

/-! ## Numbers and strings -/

theorem num_eq {T : Type} (P : core.cmp.PartialOrd T T) (a b : T) (x y : ℤ) (hl : P.lt a b = ok (decide (x < y)))
    (hg : P.gt a b = ok (decide (y < x))) : value.num P a b = ok (ord x y) := by
  unfold value.num ord
  refine step hl ?_
  by_cases h : x < y
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    refine step hg ?_
    by_cases h' : y < x <;> simp [h']

theorem num_u8 (a b : U8) : value.num core.cmp.PartialOrdU8 a b = ok (ord (a.val : ℤ) b.val) :=
  num_eq _ _ _ _ _ (by simp [liftFun2, core.cmp.impls.PartialOrdU8.lt]) (by simp [liftFun2, core.cmp.impls.PartialOrdU8.gt])
theorem num_u64 (a b : U64) : value.num core.cmp.PartialOrdU64 a b = ok (ord (a.val : ℤ) b.val) :=
  num_eq _ _ _ _ _ (by simp [liftFun2, core.cmp.impls.PartialOrdU64.lt]) (by simp [liftFun2, core.cmp.impls.PartialOrdU64.gt])
theorem num_i64 (a b : I64) : value.num core.cmp.PartialOrdI64 a b = ok (ord a.val b.val) :=
  num_eq _ _ _ _ _ (by simp [liftFun2, core.cmp.impls.PartialOrdI64.lt]) (by simp [liftFun2, core.cmp.impls.PartialOrdI64.gt])
theorem num_usize (a b : Usize) : value.num core.cmp.PartialOrdUsize a b = ok (ord a.val b.val) := by
  refine (num_eq _ _ _ a.val b.val (by simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]) (by simp [liftFun2, core.cmp.impls.PartialOrdUsize.gt])).trans ?_
  simp only [ord, Nat.cast_lt]

/-- The bytes, as numbers. -/
def nums (l : List U8) : List ℤ := l.map fun x => (x.val : ℤ)

theorem nums_inj {a b : alloc.vec.Vec U8} (h : nums a.val = nums b.val) : a = b :=
  alloc.vec.Vec.ext _ _ ((List.map_injective_iff.2 fun x y h => UScalar.eq_of_val_eq (by exact_mod_cast h)) h)

theorem bytes_eq (a b : Slice U8) : value.bytes a b = ok (ord (nums a.val) (nums b.val)) := by
  have ha : a.val.length ≤ Usize.max := a.property
  have lt : ∀ (s : Slice U8) (i : Usize), i < Slice.len s ↔ i.val < s.val.length := by intro s i; constructor <;> intro h <;> scalar_tac
  have ll : Slice.len a < Slice.len b ↔ a.val.length < b.val.length := by constructor <;> intro h <;> scalar_tac
  have lg : Slice.len a > Slice.len b ↔ b.val.length < a.val.length := by constructor <;> intro h <;> scalar_tac
  have idx : ∀ (s : Slice U8) (i : Usize) (h : i.val < s.val.length), Slice.index_usize s i = ok s.val[i.val] := by
    intro s i h; unfold Slice.index_usize; simp [h]
  unfold value.bytes value.bytes_loop nums
  refine loop_ord _ _ (fun i h1 h2 => ?_) fun i h => ?_
  · rw [List.length_map] at h1 h2
    obtain ⟨j, hj, hj'⟩ := usucc i (by omega)
    rw [List.getElem_map, List.getElem_map]
    have hb : value.bytes_loop.body a b i = if a.val[i.val].val < b.val[i.val].val then ok (done .lt) else
        if b.val[i.val].val < a.val[i.val].val then ok (done .gt) else ok (cont j) := by
      unfold value.bytes_loop.body
      dsimp only
      rw [if_pos ((lt a i).2 h1), if_pos ((lt b i).2 h2)]
      refine step (idx a i h1) (step (idx b i h2) ?_)
      by_cases h : a.val[i.val].val < b.val[i.val].val
      · rw [if_pos (by scalar_tac), if_pos h]
      · rw [if_neg (by scalar_tac), if_neg h]
        by_cases h' : b.val[i.val].val < a.val[i.val].val
        · rw [if_pos (by scalar_tac), if_pos h']
        · rw [if_neg (by scalar_tac), if_neg h']; exact step hj rfl
    rw [hb]
    rcases Nat.lt_trichotomy a.val[i.val].val b.val[i.val].val with h | h | h
    · rw [if_neg (by exact_mod_cast h.ne), if_pos h, ord_lt.2 (by exact_mod_cast h)]
    · rw [if_pos (by exact_mod_cast h), if_neg (by omega), if_neg (by omega)]; exact ⟨j, hj', rfl⟩
    · rw [if_neg (by exact_mod_cast h.ne'), if_neg (by omega), if_pos h, ord_swap, ord_lt.2 (by exact_mod_cast h)]; rfl
  · simp only [List.length_map] at h ⊢
    have hn : (if Slice.len a < Slice.len b then ok (done Ordering.lt) else if Slice.len a > Slice.len b then ok (done .gt) else ok (done .eq) :
        Result (ControlFlow Usize Ordering)) = ok (done (ord a.val.length b.val.length)) := by
      unfold ord; simp only [ll, lg]; split_ifs <;> rfl
    unfold value.bytes_loop.body
    dsimp only
    by_cases h1 : i.val < a.val.length
    · rw [if_pos ((lt a i).2 h1), if_neg (mt (lt b i).1 fun h2 => h ⟨h1, h2⟩)]; exact hn
    · rw [if_neg (mt (lt a i).1 h1)]; exact hn

/-! ## Values -/

/-- A value as a list of numbers: first its kind. -/
def code : value.Value → List ℤ
  | .Int i => [0, i.val]
  | .Bool b => [1, if b then 1 else 0]
  | .Float u => [2, (u.val : ℤ)]
  | .Str s => 3 :: nums (alloc.vec.Vec.val s)

theorem code_inj {a b : value.Value} (h : code a = code b) : a = b := by
  cases a <;> cases b <;> simp only [code, List.cons.injEq, and_true, true_and] at h <;> try (exfalso; revert h; norm_num; done)
  · rw [IScalar.eq_of_val_eq h]
  · rename_i a b; cases a <;> cases b <;> simp_all
  · congr 1; exact UScalar.eq_of_val_eq (by exact_mod_cast h)
  · congr 1; exact nums_inj h

theorem value_cmp (a b : value.Value) : value.Value.Insts.CoreCmpOrd.cmp a b = ok (ord (code a) (code b)) := by
  have hk : ∀ (x y : ℤ) (l m : List ℤ), x ≠ y → ord (x :: l) (y :: m) = ord x y := fun x y l m h => by rw [ord_cons, if_neg h]
  have hs : ∀ (x : ℤ) (l m : List ℤ), ord (x :: l) (x :: m) = ord l m := fun x l m => by rw [ord_cons, if_pos rfl]
  have h1 : ∀ x y : ℤ, ord [x] [y] = ord x y := fun x y => by
    rw [ord_cons]; split_ifs with h
    · rw [h, ord_self, ord_self]
    · rfl
  cases a <;> cases b <;> unfold value.Value.Insts.CoreCmpOrd.cmp <;> dsimp only [code] <;>
    first
    | (rw [hk _ _ _ _ (by norm_num)]; refine step rfl (step rfl ?_); rw [num_u8]; rfl)
    | rw [hs]
  · rw [num_i64, h1]
  · rename_i a b; rw [h1]; cases a <;> cases b <;> (refine step rfl (step rfl ?_); rw [num_u8]; rfl)
  · rw [num_u64, h1]
  · pass; exact (bytes_eq _ _).trans (by rw [deref_val, deref_val])

/-! ## Rows -/

/-- A row as a list of such lists. -/
def codes (v : alloc.vec.Vec value.Value) : List (List ℤ) := v.val.map code

theorem codes_inj {a b : alloc.vec.Vec value.Value} (h : codes a = codes b) : a = b :=
  alloc.vec.Vec.ext _ _ ((List.map_injective_iff.2 fun _ _ => code_inj) h)

theorem row_cmp (a b : alloc.vec.Vec value.Value) : value.Row.Insts.CoreCmpOrd.cmp a b = ok (ord (codes a) (codes b)) := by
  have ha : a.val.length ≤ Usize.max := a.property
  have lt : ∀ (s : alloc.vec.Vec value.Value) (i : Usize), i < alloc.vec.Vec.len s ↔ i.val < s.val.length := by
    intro s i; constructor <;> intro h <;> scalar_tac
  have la : (alloc.vec.Vec.len a).val = a.val.length := by simp
  have lb : (alloc.vec.Vec.len b).val = b.val.length := by simp
  unfold value.Row.Insts.CoreCmpOrd.cmp value.Row.Insts.CoreCmpOrd.cmp_loop codes
  refine loop_ord _ _ (fun i h1 h2 => ?_) fun i h => ?_
  · rw [List.length_map] at h1 h2
    obtain ⟨j, hj, hj'⟩ := usucc i (by omega)
    have hv := value_cmp a.val[i.val] b.val[i.val]
    rw [List.getElem_map, List.getElem_map]
    unfold value.Row.Insts.CoreCmpOrd.cmp_loop.body
    split_ifs with e
    · refine ⟨j, hj', ?_⟩
      rw [e, ord_self] at hv
      pass; (try dsimp only); rw [if_pos ((lt a i).2 h1)]
      pass; (try dsimp only); rw [if_pos ((lt b i).2 h2)]
      refine step (vindex a i h1) ?_; refine step (vindex b i h2) ?_; refine step hv ?_; exact step hj rfl
    · pass; (try dsimp only); rw [if_pos ((lt a i).2 h1)]
      pass; (try dsimp only); rw [if_pos ((lt b i).2 h2)]
      refine step (vindex a i h1) ?_; refine step (vindex b i h2) ?_; refine step hv ?_
      have := mt ord_eq.1 e
      cases h : ord (code a.val[i.val]) (code b.val[i.val]) <;> first | rfl | exact absurd h this
  · simp only [List.length_map] at h ⊢
    unfold value.Row.Insts.CoreCmpOrd.cmp_loop.body
    have hn : (do let o ← value.num core.cmp.PartialOrdUsize (alloc.vec.Vec.len a) (alloc.vec.Vec.len b); ok (done o) :
        Result (ControlFlow Usize Ordering)) = ok (done (ord a.val.length b.val.length)) := step (num_usize _ _) (by rw [la, lb])
    pass; (try dsimp only)
    by_cases h1 : i.val < a.val.length
    · rw [if_pos ((lt a i).2 h1)]; pass; (try dsimp only)
      rw [if_neg (mt (lt b i).1 fun h2 => h ⟨h1, h2⟩)]; exact hn
    · rw [if_neg (mt (lt a i).1 h1)]; pass; exact hn

/-! ## The theorems -/

/-- `KeyOk` for a comparison by a linear order. -/
theorem keyOk {α γ : Type} [LinearOrder γ] {K : coll.Key α} (f : α → γ) (hf : ∀ a b, f a = f b → a = b)
    (hc : ∀ a b, K.corecmpOrdInst.cmp a b = ok (ord (f a) (f b)))
    (he : ∀ a b o, K.corecmpOrdInst.cmp a b = ok o → K.corecmpOrdInst.eqInst.partialEqInst.eq a b = ok (decide (o = .eq)))
    (hp : ∀ a b, K.corecmpOrdInst.partialOrdInst.partial_cmp a b = (do let o ← K.corecmpOrdInst.cmp a b; ok (some o)))
    (hl : ∀ a b, K.corecmpOrdInst.partialOrdInst.lt a b = core.cmp.PartialOrd.lt_body K.corecmpOrdInst.partialOrdInst.partial_cmp a b)
    (hg : ∀ a b, K.corecmpOrdInst.partialOrdInst.gt a b = core.cmp.PartialOrd.gt_body K.corecmpOrdInst.partialOrdInst.partial_cmp a b)
    (hd : ∀ a, K.corecloneCloneInst.clone a = ok a) : KeyOk K := by
  have inj : ∀ {o o' : Ordering}, (ok o : Result Ordering) = ok o' ↔ o = o' := fun {o o'} => ⟨fun h => ok_injective h, congrArg _⟩
  have part : ∀ a b o, K.corecmpOrdInst.cmp a b = ok o → K.corecmpOrdInst.partialOrdInst.partial_cmp a b = ok (some o) :=
    fun a b o h => by rw [hp]; exact step h rfl
  refine ⟨fun a b => ⟨_, hc a b⟩, fun a b => ?_, fun a b o h => ?_, fun a b c h h' => ?_, fun a b => ⟨_, he a b _ (hc a b), ?_⟩, part,
    fun a b o h => ?_, fun a b o h => ?_, hd⟩
  · rw [hc, inj, ord_eq]; exact ⟨hf a b, congrArg f⟩
  · rw [hc, inj] at h ⊢; rw [ord_swap, h]
  · rw [hc, inj, ord_lt] at h h' ⊢; exact h.trans h'
  · rw [decide_eq_true_iff, ord_eq]; exact ⟨hf a b, congrArg f⟩
  · rw [hl]; exact step (part a b o h) (by simp)
  · rw [hg]; exact step (part a b o h) (by simp)

theorem value_clone (a : value.Value) : value.Value.Insts.CoreCloneClone.clone a = ok a := by
  unfold value.Value.Insts.CoreCloneClone.clone
  cases a with
  | Str s => first | exact step rfl rfl | exact step (clone_vec _ (fun _ => rfl) s) rfl
  | _ => exact step rfl rfl

theorem row_clone (a : alloc.vec.Vec value.Value) : value.Row.Insts.CoreCloneClone.clone a = ok a := by
  unfold value.Row.Insts.CoreCloneClone.clone
  first | exact step rfl rfl | exact step (clone_vec _ value_clone a) rfl

/-- **The values**: the key functions that the tool gives its collections. -/
theorem value_key : KeyOk (coll.Key.Blanket value.Value.Insts.CoreCloneClone value.Value.Insts.CoreCmpOrd value.Value.Insts.CoreHashHash) :=
  keyOk code (fun _ _ => code_inj) value_cmp (fun a b o h => (step h (by cases o <;> rfl) : value.Value.Insts.CoreCmpPartialEqValue.eq a b = _))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) value_clone

/-- **The rows.** -/
theorem row_key : KeyOk value.Row.Insts.Enfflash_coreCollTupleValue.KeyInst :=
  keyOk (α := value.Row) codes (fun _ _ => codes_inj) row_cmp (fun a b o h => (step h (by cases o <;> rfl) : value.Row.Insts.CoreCmpPartialEqRow.eq a b = _))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) row_clone

end EnfflashVerified.New.Order
