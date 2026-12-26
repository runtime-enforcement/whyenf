/-
  Filters, lets and clauses (`enfflash/core/src/eval.rs`) with respect to the semantics
  of EF.
-/
import EnfflashCore.EvalJoin

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table
open Classical

variable {R V F : Type} {S : Sem V}

/-! ### Clauses in the semantics -/

def Filter.abs (S : Sem V) : eval.Filter V → Paper.Filter S.voc
  | .True => .tt
  | .False => .ff
  | .Pred p ts => .pred p (Terms.abs S ts)
  | .And f g => .and (Filter.abs S f) (Filter.abs S g)
  | .Or f g => .or (Filter.abs S f) (Filter.abs S g)
  | .Not f => .not (Filter.abs S f)

/-- The valuations that extend one of `A` by one of `⟦γ⟧_R`, for each `γ` in turn. -/
def joinAll (RI : Paper.Interpretation S.voc) (A : Set (Val V)) (atoms : List (eval.Atom V)) :
    Set (Val V) :=
  atoms.foldl (fun A γ => Paper.join (Voc := S.voc) A ((Atom.abs S γ).sem RI)) A

/-- `⟦κ₁ or … or κ_m if φ⟧_R`, or `⟦if φ⟧_R` without guards. -/
def clauseSem (RI : Paper.Interpretation S.voc) (c : eval.Clause V) : Set (Val V) :=
  if c.guards.val = [] then
    {v | Paper.Val.dom (Voc := S.voc) v = (Filter.abs S c.filter).fv ∧
      (Filter.abs S c.filter).holds RI v}
  else
    {v | (∃ κ ∈ c.guards.val, v ∈ joinAll RI {fun _ => none} κ.val) ∧
      (Filter.abs S c.filter).holds RI v}

/-- The clause of the paper that `c` is; each conjunction must have an atom. -/
theorem clauseSem_guarded (RI : Paper.Interpretation S.voc) (c : eval.Clause V)
    (π : Paper.EGuards S.voc)
    (h : π.toList.map Paper.NList.toList =
      c.guards.val.map fun κ => κ.val.map (Atom.abs S)) :
    clauseSem RI c = Paper.Clause.sem RI (.guarded π (some (Filter.abs S c.filter))) := by
  have key : ∀ (κ : Paper.EGuard S.voc) (bs : List (eval.Atom V)),
      κ.toList = bs.map (Atom.abs S) → κ.sem RI = joinAll RI {fun _ => none} bs := by
    intro κ bs hκ
    have he : ∀ A : Set (Paper.Val S.voc), Paper.join {Paper.Val.empty} A = A := by
      intro A; ext u
      constructor
      · rintro ⟨v, rfl, w, hw, _, rfl⟩
        have : Paper.Val.union (Voc := S.voc) Paper.Val.empty w = w := by
          funext x; simp [Paper.Val.union, Paper.Val.empty]
        rw [this]; exact hw
      · intro hu
        refine ⟨Paper.Val.empty, rfl, u, hu, ?_, ?_⟩
        · intro x a b ha; cases ha
        · funext x; simp [Paper.Val.union, Paper.Val.empty]
    cases bs with
    | nil => simp [Paper.NList.toList] at hκ
    | cons a bs =>
      simp only [Paper.NList.toList, List.map_cons, List.cons.injEq] at hκ
      unfold Paper.EGuard.sem joinAll
      rw [List.foldl_cons, hκ.1, hκ.2, List.foldl_map]
      congr 1
      exact (he _).symm
  have hne : c.guards.val ≠ [] := by
    intro h0; rw [h0] at h; simp [Paper.NList.toList] at h
  unfold clauseSem Paper.Clause.sem
  rw [if_neg hne]
  ext v
  simp only [Set.mem_setOf_eq, Option.mem_def, Option.some.injEq, forall_eq']
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨κ, hκ, hv⟩
    have : κ.val.map (Atom.abs S) ∈ π.toList.map Paper.NList.toList := by
      rw [h]; exact List.mem_map_of_mem hκ
    obtain ⟨κ', hκ', he⟩ := List.mem_map.1 this
    exact ⟨κ', hκ', by rw [key κ' κ.val he]; exact hv⟩
  · rintro ⟨κ', hκ', hv⟩
    have : κ'.toList ∈ c.guards.val.map fun κ => κ.val.map (Atom.abs S) := by
      rw [← h]; exact List.mem_map_of_mem hκ'
    obtain ⟨κ, hκ, he⟩ := List.mem_map.1 this
    exact ⟨κ, hκ, by rw [← key κ' κ.val he.symm]; exact hv⟩

theorem clauseSem_filter (RI : Paper.Interpretation S.voc) (c : eval.Clause V)
    (h : c.guards.val = []) :
    clauseSem RI c = Paper.Clause.sem RI (.filter (Filter.abs S c.filter)) := by
  unfold clauseSem; rw [if_pos h]; rfl

/-! ### What clauses read -/

def freads : eval.Filter V → Set U32
  | .True => ∅
  | .False => ∅
  | .Pred p _ => {p}
  | .And f g => freads f ∪ freads g
  | .Or f g => freads f ∪ freads g
  | .Not f => freads f

def creads (c : eval.Clause V) : Set U32 :=
  {p | (∃ κ ∈ c.guards.val, ∃ args, eval.Atom.Pred p args ∈ κ.val) ∨ p ∈ freads c.filter}

/-- The program may use the functions of the filter. -/
def FilterOk (S : Sem V) : eval.Filter V → Prop
  | .True => True
  | .False => True
  | .Pred _ ts => TermsOk S ts
  | .And f g => FilterOk S f ∧ FilterOk S g
  | .Or f g => FilterOk S f ∧ FilterOk S g
  | .Not f => FilterOk S f

/-- `p` is the number of a table. -/
def IsRows (rels : List (Relation V R)) (p : U32) : Prop := ∃ t, rels[p.val]? = some (.Rows t)

/-- The guards of `c` read tables, and its filter relations with numbers below `n`. -/
structure ReadsOk (S : Sem V) (rels : List (Relation V R)) (n : ℕ) (c : eval.Clause V) : Prop where
  guards : ∀ κ ∈ c.guards.val, ∀ p args, eval.Atom.Pred p args ∈ κ.val → IsRows rels p
  filter : ∀ p ∈ freads c.filter, p.val < n
  terms : FilterOk S c.filter

theorem IsRows.lt {rels : List (Relation V R)} {p : U32} (h : IsRows rels p) : p.val < rels.length :=
  (List.getElem?_eq_some_iff.1 h.choose_spec).1

/-! ### Relations -/

/-- The variables of the guards of `κ`. -/
def guardVars (κ : List (eval.Atom V)) : Set U32 :=
  {x | ∃ γ ∈ κ, match γ with
    | .Pred _ args => eval.Arg.Var x ∈ args.val
    | .Eq y _ => x = y}

/-- The parameters of a let must be distinct variables, which its guards bind; without
    guards, they must be the variables of the filter. -/
structure TestOk (S : Sem V) (params : List (eval.Arg V)) (c : eval.Clause V) : Prop where
  vars : ∀ a ∈ params, ∃ x, a = .Var x
  nofilter : c.guards.val = [] → ∀ x, eval.Arg.Var x ∈ params ↔ x ∈ (Filter.abs S c.filter).fv
  guards : ∀ κ ∈ c.guards.val, ∀ x, eval.Arg.Var x ∈ params → x ∈ guardVars κ.val

/-- `c` holds for some extension of `E`. -/
def Sat (RI : Paper.Interpretation S.voc) (E : Val V) (c : eval.Clause V) : Prop :=
  if c.guards.val = [] then (Filter.abs S c.filter).holds RI E
  else ∃ κ ∈ c.guards.val, ∃ u ∈ joinAll RI {E} κ.val, (Filter.abs S c.filter).holds RI u

/-- The rows of a filter let: the values of its parameters with which its clause holds. -/
def testRows (RI : Paper.Interpretation S.voc) (params : List (eval.Arg V)) (c : eval.Clause V) :
    Set (List V) := {row | ∃ E, Binds (fun _ => none) params row E ∧ Sat RI E c}

/-- `rels` represents the interpretation `RI`, and its filter lets read earlier relations. -/
def RelsOk (cells : R → List V) (rels : List (Relation V R)) (RI : Paper.Interpretation S.voc) :
    Prop :=
  ∀ (p : U32) r, rels[p.val]? = some r → match r with
    | .Rows t => ∃ (Sf : Finset R) (seen : List (Set R)), RowsOk cells t Sf seen ∧
        RI p = cells '' ↑Sf
    | .Test params c => RI p = testRows RI params.val c ∧ ReadsOk S rels p.val c
    | .Check f => RI p = S.test f ∧ S.tdom f

/-- Rows are determined by their values, and can be made from any. -/
structure Rowlike (I : coll.Tuple R V) (cells : R → List V) : Prop where
  rows : Cells I cells
  inj : Function.Injective cells
  make : ∀ v : alloc.vec.Vec V, ∃ r, I.make v = ok r ∧ cells r = v.val

/-! ### Joins -/

theorem joinAll_snoc (RI : Paper.Interpretation S.voc) (A : Set (Val V)) (κ : List (eval.Atom V))
    (γ : eval.Atom V) : joinAll RI A (κ ++ [γ]) =
      {u | ∃ E ∈ joinAll RI A κ, u ∈ extensions S E ((Atom.abs S γ).sem RI)} := by
  unfold joinAll
  rw [List.foldl_append]
  rfl

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

theorem cast_val (p : U32) : (UScalar.cast .Usize p).val = p.val := by
  simp [UScalar.cast_val_eq]
  have : p.val < 2 ^ 32 := by scalar_tac
  have h : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h
    · rw [h]
    · rw [h]; norm_num
  exact Nat.mod_eq_of_lt (by omega)

theorem index_ret {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    Ret (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i) fun x =>
      v.val[i.val]? = some x := by
  rw [index_eq v i h]; exact ret_ok.2 (List.getElem?_eq_getElem h)

section
variable (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V} (hR : Rowlike I cells)
  {rels : alloc.vec.Vec (Relation V R)} {RI : Paper.Interpretation S.voc}
  (hrels : RelsOk cells rels.val RI)
include hR hrels

theorem extend_spec (e : Env V) (γ : eval.Atom V) (hγ : ∀ p args, γ = .Pred p args → IsRows rels.val p) (out : alloc.vec.Vec (Env V)) :
    Ret (extend K I rels e γ out) fun out' => ∀ E', InVals out'.val E' ↔
      InVals out.val E' ∨ E' ∈ extensions S (envVal e) ((Atom.abs S γ).sem RI) := by
  unfold extend
  cases γ with
  | Pred p args =>
    refine rgo (x := UScalar.cast .Usize p) rfl ?_
    obtain ⟨t₀, ht₀⟩ := hγ p args rfl
    refine (index_ret rels _ (by rw [cast_val]; exact (hγ p args rfl).lt)).bind fun r hr => ?_
    rw [cast_val] at hr
    have hp := hrels p r hr
    cases r with
    | Test params c => rw [ht₀] at hr; cases hr
    | Check f => rw [ht₀] at hr; cases hr
    | Rows t =>
      obtain ⟨Sf, seen, hT, hRI⟩ := hp
      refine (constraints_spec K e args).bind fun cs hcs => ?_
      refine (candidates_spec K I hR.rows t hT (alloc.vec.Vec.deref cs)).bind ?_
      rintro rows ⟨h₁, h₂⟩
      refine (with_rows_spec K I hR.rows e args rows out).mono ?_
      intro out' ho E'
      rw [ho, show Atom.abs S (.Pred p args) = .pred p (args.val.map (Arg.abs S)) from rfl,
        extensions_pred, hRI]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨r, hr, hB⟩
        exact ⟨_, ⟨r, by simpa using h₁ r hr, rfl⟩, hB⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, hB⟩
        exact ⟨r, h₂ r (by simpa using hr) (binds_matches hB (fun c hc => hcs c (deref_val cs ▸ hc))), hB⟩
  | Eq x v =>
    refine Ret.bind (p := fun o : Option (Env V) => ∀ E', (∃ e', o = some e' ∧ envVal e' = E') ↔
      E' ∈ extensions S (envVal e) ((Atom.abs S (.Eq x v)).sem RI)) ?_ ?_
    · unfold with_value
      refine (env_copy_spec K e).bind fun e₁ he₁ => ?_
      refine (unify_spec K e₁ x v).bind ?_
      rintro ⟨b, e₂⟩ ⟨h₁, h₂⟩
      rw [he₁] at h₁ h₂
      dsimp only at h₁ h₂
      refine rgo_if (fun hb => ?_) (fun hb => ?_)
      · refine ret_ok.2 fun E' => ?_
        rw [show Atom.abs S (.Eq x v) = .eq x v from rfl, extensions_eq, ← h₂ hb]
        simp [h₁.1 hb, eq_comm]
      · refine ret_ok.2 fun E' => ?_
        rw [show Atom.abs S (.Eq x v) = .eq x v from rfl, extensions_eq]
        constructor
        · rintro ⟨_, h, _⟩; cases h
        · rintro ⟨h, _⟩; exact absurd (h₁.2 h) hb
    · intro o ho
      cases o with
      | none =>
        refine ret_ok.2 fun E' => ?_
        rw [← ho]; simp
      | some e' =>
        refine (ret_push out e').mono fun out' h E' => ?_
        rw [h, inVals_append, ← ho]
        simp [InVals]

theorem join_spec (e : Env V) (κ : alloc.vec.Vec (eval.Atom V))
    (hκ : ∀ p args, eval.Atom.Pred p args ∈ κ.val → IsRows rels.val p) :
    Ret (join K I rels e κ) fun out => ∀ E', InVals out.val E' ↔
      E' ∈ joinAll RI {envVal e} κ.val := by
  unfold join
  refine (ret_push _ _).bind fun envs₀ h₀ => ?_
  unfold join_loop0
  refine Ret.vec_loop κ (fun n (envs : alloc.vec.Vec (Env V)) => ∀ E', InVals envs.val E' ↔
    E' ∈ joinAll RI {envVal e} (κ.val.take n)) _ ?_ ?_ ?_
  · intro envs i h hI
    unfold join_loop0.body
    simp only [(lt_len _ i).2 h, if_true]
    refine Ret.bind (p := fun next : alloc.vec.Vec (Env V) => ∀ E', InVals next.val E' ↔
      ∃ e' ∈ envs.val, E' ∈ extensions S (envVal e') ((Atom.abs S κ.val[i.val]).sem RI)) ?_ ?_
    · unfold join_loop0_loop0
      refine Ret.vec_loop envs (fun n (next : alloc.vec.Vec (Env V)) => ∀ E', InVals next.val E' ↔
        ∃ e' ∈ envs.val.take n, E' ∈ extensions S (envVal e') ((Atom.abs S κ.val[i.val]).sem RI))
        _ ?_ ?_ (by simp [InVals])
      · intro next j hj hJ
        unfold join_loop0_loop0.body
        simp only [(lt_len _ j).2 hj, if_true]
        refine rgo (index_eq _ j hj) ?_
        refine rgo (index_eq _ i h) ?_
        refine (extend_spec K I hR hrels envs.val[j.val] κ.val[i.val]
          (fun p args h' => hκ p args (h' ▸ List.getElem_mem h)) next).bind fun next' hn => ?_
        refine (ret_succ j).bind fun j' hj' => ret_ok.2 ⟨hj', fun E' => ?_⟩
        rw [hn, hJ, ← List.take_append_getElem hj]
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      · intro next j hJ hj
        unfold join_loop0_loop0.body
        simp only [(lt_len _ j).not.2 hj, if_false]
        rw [List.take_length] at hJ
        exact ret_ok.2 hJ
    · intro next hn
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, fun E' => ?_⟩
      rw [hn, ← List.take_append_getElem h, joinAll_snoc]
      constructor
      · rintro ⟨e', he', hE⟩
        exact ⟨envVal e', (hI _).1 ⟨e', he', rfl⟩, hE⟩
      · rintro ⟨E, hE, hE'⟩
        obtain ⟨e', he', rfl⟩ := (hI E).2 hE
        exact ⟨e', he', hE'⟩
  · intro envs i hI h
    unfold join_loop0.body
    simp only [(lt_len _ i).not.2 h, if_false]
    rw [List.take_length] at hI
    exact ret_ok.2 hI
  · intro E'
    rw [h₀]
    simp [InVals, joinAll, eq_comm]

/-- If `empty` says so, the relation has no rows. -/
theorem empty_spec (p : U32) (h : p.val < rels.val.length) : Ret (eval.empty K I rels p) fun b => b = true → RI p = ∅ := by
  unfold eval.empty
  refine rgo (x := UScalar.cast .Usize p) rfl ?_
  refine (index_ret rels _ (by rw [cast_val]; exact h)).bind fun r hr => ?_
  rw [cast_val] at hr
  have hp := hrels p r hr
  cases r with
  | Rows t =>
    obtain ⟨Sf, seen, hT, hRI⟩ := hp
    unfold table.Table.is_empty
    refine rgo (x := decide ((0#usize).val < t.rows.card)) rfl ?_
    refine ret_ok.2 fun hb => ?_
    have h0 : t.rows.card = 0 := by simpa using hb
    rw [hRI, ← hT.rows, Finset.card_eq_zero.1 h0]; simp
  | Test _ _ => exact ret_ok.2 (by simp)
  | Check _ => exact ret_ok.2 (by simp)

/-- `may_hold` is `false` only if the filter cannot hold, and `may_fail` only if it cannot
    fail. -/
theorem may_spec (f : eval.Filter V) (hr : ∀ p ∈ freads f, p.val < rels.val.length) :
    Ret (eval.may_hold K I rels f) (fun b => b = false → ∀ v, ¬ (Filter.abs S f).holds RI v) ∧
    Ret (eval.may_fail K I rels f) (fun b => b = false → ∀ v, (Filter.abs S f).holds RI v) := by
  induction f with
  | True =>
    constructor
    · unfold eval.may_hold; exact ret_ok.2 (by simp)
    · unfold eval.may_fail; exact ret_ok.2 fun _ v => by simp [Filter.abs, Paper.Filter.holds]
  | False =>
    constructor
    · unfold eval.may_hold; exact ret_ok.2 fun _ v => by simp [Filter.abs, Paper.Filter.holds]
    · unfold eval.may_fail; exact ret_ok.2 (by simp)
  | Pred p ts =>
    constructor
    · unfold eval.may_hold
      refine (empty_spec K I hR hrels p (hr p rfl)).bind fun b hb => ret_ok.2 fun hb' v hv => ?_
      have : b = true := by simpa using hb'
      obtain ⟨ds, _, hds⟩ := hv
      have h := hb this
      rw [h] at hds; exact hds
    · unfold eval.may_fail; exact ret_ok.2 (by simp)
  | And f g ihf ihg =>
    replace ihf := ihf fun p h => hr p (Or.inl h)
    replace ihg := ihg fun p h => hr p (Or.inr h)
    constructor
    · unfold eval.may_hold
      refine ihf.1.bind fun b hb => rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · exact ihg.1.mono fun b' hb' h v hv => hb' h v hv.2
      · exact ret_ok.2 fun _ v hv => hb (by simpa using hbf) v hv.1
    · unfold eval.may_fail
      refine ihf.2.bind fun b hb => rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · exact ret_ok.2 (by simp)
      · exact ihg.2.mono fun b' hb' h v => ⟨hb (by simpa using hbf) v, hb' h v⟩
  | Or f g ihf ihg =>
    replace ihf := ihf fun p h => hr p (Or.inl h)
    replace ihg := ihg fun p h => hr p (Or.inr h)
    constructor
    · unfold eval.may_hold
      refine ihf.1.bind fun b hb => rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · exact ret_ok.2 (by simp)
      · exact ihg.1.mono fun b' hb' h v hv =>
          hv.elim (hb (by simpa using hbf) v) (hb' h v)
    · unfold eval.may_fail
      refine ihf.2.bind fun b hb => rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · exact ihg.2.mono fun b' hb' h v => Or.inr (hb' h v)
      · exact ret_ok.2 fun _ v => Or.inl (hb (by simpa using hbf) v)
  | Not f ih =>
    replace ih := ih hr
    constructor
    · unfold eval.may_hold
      exact ih.2.mono fun b hb h v hv => hv (hb h v)
    · unfold eval.may_fail
      exact ih.1.mono fun b hb h v => hb h v

omit hR hrels in
theorem joinAll_none (RI : Paper.Interpretation S.voc) :
    ∀ (κ : List (eval.Atom V)), joinAll RI ∅ κ = ∅ := by
  intro κ
  induction κ with
  | nil => rfl
  | cons γ κ ih =>
    unfold joinAll at *
    rw [List.foldl_cons]
    have : Paper.join (Voc := S.voc) (∅ : Set (Val V)) ((Atom.abs S γ).sem RI) = ∅ := by
      ext u; simp [Paper.join]
    rw [this]; exact ih

omit hR hrels in
/-- A conjunction with an atom that nothing satisfies has no valuations. -/
theorem joinAll_empty (RI : Paper.Interpretation S.voc) {γ : eval.Atom V}
    (hγ : (Atom.abs S γ).sem RI = ∅) :
    ∀ (κ : List (eval.Atom V)) (A : Set (Val V)), γ ∈ κ → joinAll RI A κ = ∅ := by
  intro κ
  induction κ with
  | nil => intro A h; cases h
  | cons δ κ ih =>
    intro A h
    unfold joinAll
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have : Paper.join (Voc := S.voc) A ((Atom.abs S γ).sem RI) = ∅ := by
        rw [hγ]; ext u; simp [Paper.join]
      rw [this]; exact joinAll_none RI κ
    · exact ih _ h

/-- `may_join` is `false` only if no valuation satisfies the atoms. -/
theorem may_join_spec (κ : alloc.vec.Vec (eval.Atom V))
    (hκ : ∀ p args, eval.Atom.Pred p args ∈ κ.val → IsRows rels.val p) :
    Ret (eval.may_join K I rels κ) fun b => b = false → ∀ A, joinAll RI A κ.val = ∅ := by
  unfold eval.may_join eval.may_join_loop
  refine Ret.loop (fun _ => True) (fun i => κ.val.length - i.val) _ (fun i _ => ?_) trivial
  unfold eval.may_join_loop.body
  by_cases h : i.val < κ.val.length
  · refine rgo_if (fun _ => ?_) (fun hn => absurd ((lt_len κ i).2 h) hn)
    refine rgo (index_eq κ i h) ?_
    cases hγ : κ.val[i.val] with
    | Pred p args =>
      refine (empty_spec K I hR hrels p (hκ p args (hγ ▸ List.getElem_mem h)).lt).bind fun b hb => rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · refine ret_ok.2 fun _ A => joinAll_empty RI ?_ κ.val A (hγ ▸ List.getElem_mem h)
        ext v
        simp only [Atom.abs, Paper.Atom.sem, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_exists]
        intro _ ds _ hds
        rw [hb hbt] at hds; exact hds
      · exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨trivial, by omega⟩
    | Eq x v => exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨trivial, by omega⟩
  · refine rgo_if (fun hn => absurd ((lt_len κ i).1 hn) h) (fun _ => ?_)
    exact ret_ok.2 (by simp)

end

/-! ### Lets -/

theorem val_union_apply (v w : Val V) (x : U32) :
    Paper.Val.union (Voc := S.voc) v w x = (v x).or (w x) := rfl

/-- Joining with `E` first or last is the same. -/
theorem joinAll_from (RI : Paper.Interpretation S.voc) (E : Val V) (κ : List (eval.Atom V)) :
    joinAll RI {E} κ = extensions S E (joinAll RI {fun _ => none} κ) := by
  induction κ using List.reverseRecOn with
  | nil =>
    ext u
    simp only [joinAll, List.foldl_nil, Set.mem_singleton_iff, extensions, Set.mem_setOf_eq,
      exists_eq_left]
    constructor
    · rintro rfl
      exact ⟨fun x a b _ h => (by cases h), by funext x; rw [val_union_apply]; simp⟩
    · rintro ⟨_, rfl⟩; funext x; rw [val_union_apply]; simp
  | append_singleton κ γ ih =>
    rw [joinAll_snoc, joinAll_snoc, ih]
    ext u
    constructor
    · rintro ⟨_, ⟨w, hw, hc, rfl⟩, a, ha, hc', rfl⟩
      refine ⟨Paper.Val.union (Voc := S.voc) w a, ⟨w, hw, a, ha, ?_, rfl⟩, ?_, ?_⟩
      · intro x c d hx hy
        cases hE : E x with
        | none => exact hc' x c d (by rw [val_union_apply, hE]; exact hx) hy
        | some e =>
          have h1 := hc x e c hE hx
          have h2 := hc' x e d (by rw [val_union_apply, hE]; rfl) hy
          rw [← h1, h2]
      · intro x c d hx hy
        rw [val_union_apply] at hy
        cases hw' : w x with
        | none => rw [hw'] at hy; exact hc' x c d (by rw [val_union_apply, hx]; rfl) hy
        | some e => rw [hw'] at hy; cases hy; exact hc x c d hx hw'
      · funext x
        simp only [val_union_apply]
        cases E x <;> rfl
    · rintro ⟨_, ⟨w, hw, a, ha, hc, rfl⟩, hc', rfl⟩
      refine ⟨_, ⟨w, hw, ?_, rfl⟩, a, ha, ?_, ?_⟩
      · intro x c d hx hy
        exact hc' x c d hx (by rw [val_union_apply, hy]; rfl)
      · intro x c d hx hy
        rw [val_union_apply] at hx
        cases hE : E x with
        | none => rw [hE] at hx; exact hc x c d hx hy
        | some e =>
          rw [hE] at hx; cases hx
          cases hw' : w x with
          | none => exact hc' x c d hE (by rw [val_union_apply, hw']; exact hy)
          | some f =>
            have h1 := hc' x c f hE (by rw [val_union_apply, hw']; rfl)
            rw [h1]; exact hc x f d hw' hy
      · funext x
        simp only [val_union_apply]
        cases E x <;> rfl

/-- Guards give values to their variables, and to no others. -/
theorem joinAll_dom (RI : Paper.Interpretation S.voc) (κ : List (eval.Atom V)) :
    ∀ w ∈ joinAll RI {fun _ => none} κ, ∀ x, w x ≠ none ↔ x ∈ guardVars κ := by
  induction κ using List.reverseRecOn with
  | nil =>
    rintro w hw x
    have : w = fun _ => none := hw
    subst this
    simp [guardVars]
  | append_singleton κ γ ih =>
    rw [joinAll_snoc]
    rintro _ ⟨w, hw, a, ha, hc, rfl⟩ x
    have hg : x ∈ guardVars (κ ++ [γ]) ↔ x ∈ guardVars κ ∨ x ∈ guardVars [γ] := by
      simp only [guardVars, Set.mem_setOf_eq, List.mem_append, or_and_right, exists_or]
    have hd : a x ≠ none ↔ x ∈ guardVars [γ] := by
      cases γ with
      | Pred p args =>
        have hdom := ha.1
        have : x ∈ Paper.Val.dom a ↔ eval.Arg.Var x ∈ args.val := by
          rw [hdom]; exact vars_abs args.val p x
        simp only [guardVars, List.mem_singleton, exists_eq_left, Set.mem_setOf_eq]
        rw [← this]
        exact (Option.isSome_iff_ne_none).symm
      | Eq y v =>
        have ha : a = Function.update (fun _ => none) y (some v) := ha
        subst ha
        simp only [guardVars, List.mem_singleton, exists_eq_left, Set.mem_setOf_eq]
        by_cases e : x = y
        · subst e; simp
        · simp [Function.update_of_ne e, e]
    rw [hg, ← ih w hw x, ← hd, val_union_apply]
    cases w x <;> simp

theorem sat_iff (RI : Paper.Interpretation S.voc) {params : List (eval.Arg V)} {c : eval.Clause V}
    (ht : TestOk S params c) {row : List V} {E : Val V} (hE : Binds (fun _ => none) params row E) :
    Sat RI E c ↔ ∃ v ∈ clauseSem RI c, params.map (argVal v) = row.map some := by
  have hdom : ∀ x, E x ≠ none ↔ eval.Arg.Var x ∈ params := by
    intro x
    constructor
    · intro h; exact (hE.dom x h).resolve_left (fun h => h rfl)
    · intro h hn
      obtain ⟨i, hi, hx⟩ := List.getElem_of_mem h
      have e := congrArg (·[i]?) hE.vals
      have hl : i < row.length := by
        have := congrArg List.length hE.vals; simp at this; omega
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hl,
        Option.map_some, hx, argVal, hn] at e
      cases e
  -- a valuation with the values `row` agrees with `E`
  have hagree : ∀ v : Val V, params.map (argVal v) = row.map some →
      ∀ x, eval.Arg.Var x ∈ params → v x = E x := by
    intro v hv x hx
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
    have e := congrArg (·[i]?) (hv.trans hE.vals.symm)
    simpa [List.getElem?_map, List.getElem?_eq_getElem hi, hxi, argVal] using e
  unfold Sat clauseSem
  by_cases h0 : c.guards.val = []
  · rw [if_pos h0, if_pos h0]
    constructor
    · intro h
      refine ⟨E, ⟨?_, h⟩, hE.vals⟩
      ext x
      rw [← ht.nofilter h0 x, ← hdom x]
      exact Option.isSome_iff_ne_none
    · rintro ⟨v, ⟨hd, hv⟩, hr⟩
      have : v = E := by
        funext x
        by_cases hx : eval.Arg.Var x ∈ params
        · exact hagree v hr x hx
        · have h1 : E x = none := by
            by_contra hne; exact hx ((hdom x).1 hne)
          have h2 : v x = none := by
            by_contra hne
            have : x ∈ Paper.Val.dom (Voc := S.voc) v := Option.isSome_iff_ne_none.2 hne
            rw [hd, ← ht.nofilter h0 x] at this
            exact hx this
          rw [h1, h2]
      rw [← this]; exact hv
  · rw [if_neg h0, if_neg h0]
    -- valuations that satisfy the guards extend `E` iff they have the values `row`
    have key : ∀ κ ∈ c.guards.val, ∀ u, u ∈ joinAll RI {E} κ.val ↔
        u ∈ joinAll RI {fun _ => none} κ.val ∧ params.map (argVal u) = row.map some := by
      intro κ hκ u
      rw [joinAll_from]
      have hunion : ∀ w ∈ joinAll RI {fun _ => none} κ.val,
          Paper.Val.Compat (Voc := S.voc) E w → Paper.Val.union (Voc := S.voc) E w = w := by
        intro w hw hc
        funext x
        rw [val_union_apply]
        cases hx : E x with
        | none => rfl
        | some d =>
          have h1 : x ∈ guardVars κ.val := ht.guards κ hκ x ((hdom x).1 (by rw [hx]; simp))
          obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 ((joinAll_dom RI κ.val w hw x).2 h1)
          rw [hd', hc x d d' hx hd']; rfl
      constructor
      · rintro ⟨w, hw, hc, rfl⟩
        have hu := hunion w hw hc
        rw [hu]
        refine ⟨hw, ?_⟩
        rw [← hE.vals]
        refine List.map_congr_left fun a ha => ?_
        obtain ⟨x, rfl⟩ := ht.vars a ha
        show w x = E x
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 ((hdom x).2 ha)
        rw [← hu, val_union_apply, hd]; rfl
      · rintro ⟨hw, hr⟩
        have hc : Paper.Val.Compat (Voc := S.voc) E u := by
          intro x a b ha hb
          have := hagree u hr x ((hdom x).1 (by rw [ha]; simp))
          rw [ha, hb] at this; exact (Option.some.inj this).symm
        exact ⟨u, hw, hc, (hunion u hw hc).symm⟩
    constructor
    · rintro ⟨κ, hκ, u, hu, hf⟩
      obtain ⟨h1, h2⟩ := (key κ hκ u).1 hu
      exact ⟨u, ⟨⟨κ, hκ, h1⟩, hf⟩, h2⟩
    · rintro ⟨u, ⟨⟨κ, hκ, h1⟩, hf⟩, h2⟩
      exact ⟨κ, hκ, u, (key κ hκ u).2 ⟨h1, h2⟩, hf⟩

/-! ### Filters -/

section
variable (K : coll.Key V) (I : coll.Tuple R V) {J : coll.Functions F V} {funs : F}
  {cells : R → List V} (hR : Rowlike I cells) (hf : Lawful J funs S)
  {rels : alloc.vec.Vec (Relation V R)} {RI : Paper.Interpretation S.voc}
  (hrels : RelsOk cells rels.val RI)
include hR hf hrels

/-- `b` says whether `p` holds. -/
abbrev Tells (m : Result Bool) (p : Prop) : Prop := Ret m fun b => b = true ↔ p

omit hR hrels in
/-- A filter, given that the relations that it reads are tested correctly. -/
theorem holds_of {n : ℕ} (hc : ∀ (p : U32) row, p.val < n → Tells (contains K I J rels funs p row) (row.val ∈ RI p))
    (e : Env V) (f : eval.Filter V) (hr : ∀ p ∈ freads f, p.val < n) (ht : FilterOk S f) :
    Tells (holds K I J rels funs e f) ((Filter.abs S f).holds RI (envVal e)) := by
  induction f with
  | True => rw [eval.holds]; exact ret_ok.2 (by simp [Filter.abs, Paper.Filter.holds])
  | False => rw [eval.holds]; exact ret_ok.2 (by simp [Filter.abs, Paper.Filter.holds])
  | Pred p ts =>
    rw [eval.holds]
    refine (terms_spec K hf e ts ht (alloc.vec.Vec.new V)).bind ?_
    rintro ⟨b, args⟩ hb
    simp only [Filter.abs, Paper.Filter.holds]
    refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
    · subst hbt
      obtain ⟨l, hl, ha⟩ := hb
      refine (hc p args (hr p rfl)).mono fun b hb' => ?_
      rw [hb', hl]
      have : args.val = l := by simpa using ha
      rw [this]; simp
    · have hbf : b = false := by simpa using hbf
      subst hbf
      have hb : Paper.Term.evalList (Voc := S.voc) (envVal e) (Terms.abs S ts) = none := hb
      refine ret_ok.2 ?_
      rw [hb]; simp
  | And f g ihf ihg =>
    rw [eval.holds]
    replace ihf := ihf (fun p h => hr p (Or.inl h)) ht.1
    replace ihg := ihg (fun p h => hr p (Or.inr h)) ht.2
    refine ihf.bind fun b hb => ?_
    simp only [Filter.abs, Paper.Filter.holds]
    refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
    · exact ihg.mono fun b' hb' => by rw [hb', ← hb]; simp [hbt]
    · exact ret_ok.2 (by rw [← hb]; simp [hbf])
  | Or f g ihf ihg =>
    rw [eval.holds]
    replace ihf := ihf (fun p h => hr p (Or.inl h)) ht.1
    replace ihg := ihg (fun p h => hr p (Or.inr h)) ht.2
    refine ihf.bind fun b hb => ?_
    simp only [Filter.abs, Paper.Filter.holds]
    refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
    · exact ret_ok.2 (by rw [← hb]; simp [hbt])
    · exact ihg.mono fun b' hb' => by rw [hb', ← hb]; simp [hbf]
  | Not f ih =>
    rw [eval.holds]
    refine (ih hr ht).bind fun b hb => ?_
    simp only [Filter.abs, Paper.Filter.holds]
    exact ret_ok.2 (by rw [← hb]; simp)

section
variable {f : eval.Filter V} (hh : ∀ e, Tells (holds K I J rels funs e f) ((Filter.abs S f).holds RI (envVal e)))
include hh

theorem any_of (es : alloc.vec.Vec (Env V)) :
    Tells (any_holds K I J rels funs es f) (∃ e ∈ es.val, (Filter.abs S f).holds RI (envVal e)) := by
  have hb : ∀ i : Usize, Ret (any_holds_loop.body K I J rels funs es f i) fun r => match r with
      | .done b => b = true ↔ ∃ e ∈ es.val.drop i.val, (Filter.abs S f).holds RI (envVal e)
      | .cont j => ((∃ e ∈ es.val.drop j.val, (Filter.abs S f).holds RI (envVal e)) ↔
          ∃ e ∈ es.val.drop i.val, (Filter.abs S f).holds RI (envVal e)) ∧
          es.val.length - j.val < es.val.length - i.val := by
    intro i
    rw [any_holds_loop.body]
    by_cases h : i.val < es.val.length
    · refine rgo_if (fun _ => ?_) (fun hn => absurd ((lt_len es i).2 h) hn)
      refine rgo (index_eq es i h) ?_
      refine (hh _).bind fun b hb => ?_
      refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · refine ret_ok.2 ?_
        rw [List.drop_eq_getElem_cons h]
        simp only [true_iff, List.mem_cons, exists_eq_or_imp]
        exact Or.inl (hb.1 hbt)
      · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨?_, by rw [hj]; omega⟩
        rw [List.drop_eq_getElem_cons h, hj]
        simp only [List.mem_cons, exists_eq_or_imp]
        exact ⟨Or.inr, fun h => h.resolve_left fun h => hbf (hb.2 h)⟩
    · refine rgo_if (fun hn => absurd ((lt_len es i).1 hn) h) (fun _ => ?_)
      refine ret_ok.2 ?_
      rw [List.drop_eq_nil_of_le (by omega)]; simp

  have hl : ∀ i : Usize, Tells (any_holds_loop K I J rels funs es f i)
      (∃ e ∈ es.val.drop i.val, (Filter.abs S f).holds RI (envVal e)) := by
    intro i
    rw [any_holds_loop]
    refine Ret.loop (fun j : Usize => (∃ e ∈ es.val.drop j.val, (Filter.abs S f).holds RI (envVal e)) ↔
      ∃ e ∈ es.val.drop i.val, (Filter.abs S f).holds RI (envVal e)) (fun j => es.val.length - j.val) _ ?_ Iff.rfl
    intro j hj
    refine (hb j).mono ?_
    rintro (j' | b) hr
    · exact ⟨hr.1.trans hj, hr.2⟩
    · exact hr.trans hj

  rw [any_holds]
  simpa using hl 0#usize

/-- A clause, given that its filter is evaluated correctly. -/
theorem sat_of' (c : eval.Clause V) (hf' : c.filter = f) (hlt : ∀ p ∈ freads f, p.val < rels.val.length)
    (hg : ∀ κ ∈ c.guards.val, ∀ p args, eval.Atom.Pred p args ∈ κ.val → IsRows rels.val p) (e : Env V) :
    Tells (satisfiable K I J rels funs e c) (Sat RI (envVal e) c) := by
  subst hf'
  generalize hgs : c.guards = gs at hg
  have hb : ∀ i : Usize, Ret (satisfiable_loop.body K I J rels funs e gs c.filter i) fun r => match r with
      | .done b => b = true ↔ ∃ κ ∈ gs.val.drop i.val, ∃ u ∈ joinAll RI {envVal e} κ.val,
          (Filter.abs S c.filter).holds RI u
      | .cont j => ((∃ κ ∈ gs.val.drop j.val, ∃ u ∈ joinAll RI {envVal e} κ.val,
          (Filter.abs S c.filter).holds RI u) ↔ ∃ κ ∈ gs.val.drop i.val, ∃ u ∈ joinAll RI {envVal e} κ.val,
          (Filter.abs S c.filter).holds RI u) ∧ gs.val.length - j.val < gs.val.length - i.val := by
    intro i
    rw [satisfiable_loop.body]
    by_cases h : i.val < gs.val.length
    · refine rgo_if (fun _ => ?_) (fun hn => absurd ((lt_len gs i).2 h) hn)
      refine rgo (index_eq gs i h) ?_
      refine (may_join_spec K I hR hrels gs.val[i.val] (hg _ (List.getElem_mem h))).bind fun bj hbj =>
        rgo_if (fun hjt => ?_) (fun hjf => ?_)
      swap
      · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨?_, by rw [hj]; omega⟩
        rw [List.drop_eq_getElem_cons h, hj]
        simp only [List.mem_cons, exists_eq_or_imp]
        refine ⟨Or.inr, fun h => h.resolve_left ?_⟩
        rintro ⟨u, hu, _⟩
        exact Set.eq_empty_iff_forall_notMem.1 (hbj (by simpa using hjf) _) u hu
      refine (env_copy_spec K e).bind fun e₁ he₁ => ?_
      refine (join_spec K I hR hrels e₁ gs.val[i.val] (hg _ (List.getElem_mem h))).bind fun es hes => ?_
      rw [he₁] at hes
      refine (any_of K I hR hf hrels hh es).bind fun b hb => ?_
      have hb' : b = true ↔ ∃ u ∈ joinAll RI {envVal e} gs.val[i.val].val,
          (Filter.abs S c.filter).holds RI u := by
        rw [hb]
        constructor
        · rintro ⟨e', he', hh⟩; exact ⟨_, (hes _).1 ⟨e', he', rfl⟩, hh⟩
        · rintro ⟨u, hu, hh⟩
          obtain ⟨e', he', rfl⟩ := (hes u).2 hu
          exact ⟨e', he', hh⟩
      refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · refine ret_ok.2 ?_
        rw [List.drop_eq_getElem_cons h]
        simp only [true_iff, List.mem_cons, exists_eq_or_imp]
        exact Or.inl (hb'.1 hbt)
      · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨?_, by rw [hj]; omega⟩
        rw [List.drop_eq_getElem_cons h, hj]
        simp only [List.mem_cons, exists_eq_or_imp]
        exact ⟨Or.inr, fun h => h.resolve_left fun h => hbf (hb'.2 h)⟩
    · refine rgo_if (fun hn => absurd ((lt_len gs i).1 hn) h) (fun _ => ?_)
      refine ret_ok.2 ?_
      rw [List.drop_eq_nil_of_le (by omega)]; simp

  have hl : ∀ i : Usize, Tells (satisfiable_loop K I J rels funs e gs c.filter i)
      (∃ κ ∈ gs.val.drop i.val, ∃ u ∈ joinAll RI {envVal e} κ.val, (Filter.abs S c.filter).holds RI u) := by
    intro i
    rw [satisfiable_loop]
    refine Ret.loop (fun j : Usize => (∃ κ ∈ gs.val.drop j.val, ∃ u ∈ joinAll RI {envVal e} κ.val,
      (Filter.abs S c.filter).holds RI u) ↔ ∃ κ ∈ gs.val.drop i.val, ∃ u ∈ joinAll RI {envVal e} κ.val,
      (Filter.abs S c.filter).holds RI u) (fun j => gs.val.length - j.val) _ ?_ Iff.rfl
    intro j hj
    refine (hb j).mono ?_
    rintro (j' | b) hr
    · exact ⟨hr.1.trans hj, hr.2⟩
    · exact hr.trans hj

  subst hgs
  rw [satisfiable]
  unfold Sat
  refine rgo_if (fun h0 => ?_) (fun h0 => ?_)
  · have : c.guards.val = [] := by
      have : c.guards.val.length = 0 := by scalar_tac
      exact List.length_eq_zero_iff.1 this
    rw [if_pos this]; exact hh e
  · have : c.guards.val ≠ [] := by
      intro h; apply h0
      have : c.guards.val.length = 0 := by rw [h]; rfl
      scalar_tac
    rw [if_neg this]
    refine (may_spec K I hR hrels c.filter hlt).1.bind fun b hbm =>
      rgo_if (fun hbt => ?_) (fun hbf => ?_)
    · simpa using hl 0#usize
    · refine ret_ok.2 ⟨fun h => by simp at h, ?_⟩
      rintro ⟨κ, -, u, -, hu⟩
      exact absurd hu (hbm (by simpa using hbf) u)

end

theorem sat_of {n : ℕ} (hc : ∀ (p : U32) row, p.val < n → Tells (contains K I J rels funs p row) (row.val ∈ RI p))
    {c : eval.Clause V} (hr : ReadsOk S rels.val n c) (hn : n ≤ rels.val.length) (e : Env V) :
    Tells (satisfiable K I J rels funs e c) (Sat RI (envVal e) c) :=
  sat_of' K I hR hf hrels (fun e => holds_of K I hf hc e c.filter hr.filter hr.terms) c rfl
    (fun p hp => (hr.filter p hp).trans_le hn) hr.guards e

/-- By induction on the number of the relation: filter lets read earlier ones. -/
theorem contains_spec (p : U32) (hp' : p.val < rels.val.length) (row : alloc.vec.Vec V) :
    Tells (contains K I J rels funs p row) (row.val ∈ RI p) := by
  generalize hn : p.val = n
  induction n using Nat.strong_induction_on generalizing p row with
  | _ n ih =>
    subst hn
    rw [eval.contains]
    refine rgo (x := UScalar.cast .Usize p) rfl ?_
    refine (index_ret rels _ (by rw [cast_val]; exact hp')).bind fun r hr => ?_
    rw [cast_val] at hr
    have hp := hrels p r hr
    cases r with
    | Rows t =>
      obtain ⟨Sf, seen, hT, hRI⟩ := hp
      obtain ⟨r, hr, hcr⟩ := hR.make row
      refine rgo hr ?_
      refine ret_ok.2 ?_
      rw [hRI, hT.rows, ← hcr]
      simp only [decide_eq_true_eq]
      constructor
      · intro h; exact ⟨r, by simpa using h, rfl⟩
      · rintro ⟨r', hr', he⟩
        rw [hR.inj he] at hr'; simpa using hr'
    | Check f =>
      obtain ⟨hp, hd⟩ : RI p = S.test f ∧ S.tdom f := hp
      refine (show Ret (J.check funs f row) _ from ?_)
      rw [hf.check _ _ hd, hp]
      exact ret_ok.2 (by simp)
    | Test params c =>
      obtain ⟨hRI, hrc⟩ : RI p = testRows RI params.val c ∧ ReadsOk S rels.val p.val c := hp
      obtain ⟨e₀, he₀, hv₀⟩ := env_new K
      refine rgo he₀ ?_
      refine (with_cells_spec K e₀ params (alloc.vec.Vec.deref row)).bind fun o ho => ?_
      rw [hv₀, deref_val] at ho
      rw [hRI]
      cases o with
      | none =>
        refine ret_ok.2 ?_
        simp only [Bool.false_eq_true, false_iff, testRows, Set.mem_setOf_eq, not_exists, not_and]
        intro E hB _
        obtain ⟨_, h, _⟩ := (ho _).2 hB
        cases h
      | some e =>
        have hB := (ho (envVal e)).1 ⟨e, rfl, rfl⟩
        refine (sat_of K I hR hf hrels (fun q row' hq => ih q.val hq q (hq.trans hp') row' rfl) hrc hp'.le e).mono fun b hb => ?_
        rw [hb]
        simp only [testRows, Set.mem_setOf_eq]
        constructor
        · intro h; exact ⟨envVal e, hB, h⟩
        · rintro ⟨E, hE, h⟩; rw [Binds.unique hB hE]; exact h

theorem holds_spec (e : Env V) (f : eval.Filter V) (hr : ∀ p ∈ freads f, p.val < rels.val.length) (ht : FilterOk S f) :
    Tells (holds K I J rels funs e f) ((Filter.abs S f).holds RI (envVal e)) :=
  holds_of K I hf (fun p row hp => contains_spec K I hR hf hrels p hp row) e f hr ht

theorem satisfiable_spec (e : Env V) (c : eval.Clause V) (hr : ReadsOk S rels.val rels.val.length c) :
    Tells (satisfiable K I J rels funs e c) (Sat RI (envVal e) c) :=
  sat_of K I hR hf hrels (fun p row hp => contains_spec K I hR hf hrels p hp row) hr le_rfl e

/-- The valuations that `clause` returns are those that satisfy the clause.  Without
    guards, the filter must have no variables. -/
theorem clause_spec (c : eval.Clause V)
    (hc : c.guards.val = [] → (Filter.abs S c.filter).fv = ∅) (hr : ReadsOk S rels.val rels.val.length c) :
    Ret (clause K I J rels funs c) fun out => ∀ v, InVals out.val v ↔ v ∈ clauseSem RI c := by
  have hh := fun e => holds_spec K I hR hf hrels e c.filter hr.filter hr.terms
  unfold clause
  refine Ret.bind (p := fun out : alloc.vec.Vec (Env V) => ∀ v, InVals out.val v ↔
    c.guards.val = [] ∧ v ∈ clauseSem RI c) ?_ ?_
  · refine rgo_if (fun h0 => ?_) (fun h0 => ?_)
    · have h0 : c.guards.val = [] := by
        have : c.guards.val.length = 0 := by scalar_tac
        exact List.length_eq_zero_iff.1 this
      obtain ⟨e₀, he₀, hv₀⟩ := env_new K
      refine rgo he₀ ?_
      refine (hh e₀).bind fun b hb => ?_
      have hv : ∀ v, v ∈ clauseSem RI c ↔ v = (fun _ => none) ∧ b = true := by
        intro v
        unfold clauseSem
        rw [if_pos h0, hc h0, hb, hv₀]
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨hd, hf⟩
          have : v = fun _ => none := by
            funext x
            by_contra hne
            have : x ∈ Paper.Val.dom (Voc := S.voc) v := Option.isSome_iff_ne_none.2 hne
            rw [hd] at this; exact this
          rw [this] at hf; exact ⟨this, hf⟩
        · rintro ⟨rfl, hf⟩
          refine ⟨?_, hf⟩
          ext x; simp [Paper.Val.dom]
      refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · refine (ret_push _ e₀).mono fun out ho v => ?_
        rw [ho, hv v]
        simp [InVals, h0, hbt, hv₀, eq_comm]
      · refine ret_ok.2 fun v => ?_
        rw [hv v]; simp [InVals, hbf]
    · refine ret_ok.2 fun v => ?_
      have : c.guards.val ≠ [] := by
        intro h; apply h0
        have : c.guards.val.length = 0 := by rw [h]; rfl
        scalar_tac
      simp [InVals, this]
  · intro out₀ h₀
    refine (may_spec K I hR hrels c.filter hr.filter).1.bind fun b hb =>
      rgo_if (fun hbt => ?_) (fun hbf => ?_)
    swap
    · refine ret_ok.2 fun v => ?_
      rw [h₀]
      refine ⟨fun h => h.2, fun hv => ⟨?_, hv⟩⟩
      by_contra hne
      unfold clauseSem at hv
      rw [if_neg hne] at hv
      exact hb (by simpa using hbf) v hv.2
    unfold clause_loop0
    refine Ret.vec_loop c.guards (fun n (out : alloc.vec.Vec (Env V)) => ∀ v, InVals out.val v ↔
      InVals out₀.val v ∨ (∃ κ ∈ c.guards.val.take n, v ∈ joinAll RI {fun _ => none} κ.val) ∧
        (Filter.abs S c.filter).holds RI v) _ ?_ ?_ (by simp)
    · intro out i h hI
      unfold clause_loop0.body
      simp only [(lt_len _ i).2 h, if_true]
      refine rgo (index_eq _ i h) ?_
      refine (may_join_spec K I hR hrels c.guards.val[i.val] (hr.guards _ (List.getElem_mem h))).bind fun bj hbj =>
        rgo_if (fun hjt => ?_) (fun hjf => ?_)
      swap
      · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, fun v => ?_⟩
        have hz : ∀ v, v ∉ joinAll RI {fun _ => none} c.guards.val[i.val].val := fun v =>
          Set.eq_empty_iff_forall_notMem.1 (hbj (by simpa using hjf) _) v
        rw [hI, ← List.take_append_getElem h]
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
          or_assoc, hz, false_and, or_false]
      obtain ⟨e₀, he₀, hv₀⟩ := env_new K
      refine rgo he₀ ?_
      refine (join_spec K I hR hrels e₀ c.guards.val[i.val] (hr.guards _ (List.getElem_mem h))).bind fun es hes => ?_
      rw [hv₀] at hes
      refine Ret.bind (p := fun out' : alloc.vec.Vec (Env V) => ∀ v, InVals out'.val v ↔
        InVals out.val v ∨ InVals es.val v ∧ (Filter.abs S c.filter).holds RI v) ?_ ?_
      · unfold clause_loop0_loop0
        refine Ret.vec_loop es (fun n (out' : alloc.vec.Vec (Env V)) => ∀ v, InVals out'.val v ↔
          InVals out.val v ∨ InVals (es.val.take n) v ∧ (Filter.abs S c.filter).holds RI v)
          _ ?_ ?_ (by simp [InVals])
        · intro out' j hj hJ
          unfold clause_loop0_loop0.body
          simp only [(lt_len _ j).2 hj, if_true]
          refine rgo (index_eq _ j hj) ?_
          refine (hh _).bind fun b hb => ?_
          refine Ret.bind (p := fun out'' : alloc.vec.Vec (Env V) => ∀ v, InVals out''.val v ↔
            InVals out'.val v ∨ envVal es.val[j.val] = v ∧ (Filter.abs S c.filter).holds RI v) ?_ ?_
          · refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
            · refine (env_copy_spec K _).bind fun e₁ he₁ => ?_
              refine (ret_push out' e₁).mono fun out'' ho v => ?_
              rw [ho, inVals_append]
              refine or_congr_right ?_
              simp only [InVals, List.mem_singleton, exists_eq_left, he₁]
              exact ⟨fun h => ⟨h, h ▸ hb.1 hbt⟩, fun h => h.1⟩
            · refine ret_ok.2 fun v => ?_
              refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
              rintro ⟨rfl, hf⟩; exact hbf (hb.2 hf)
          · intro out'' ho
            refine (ret_succ j).bind fun j' hj' => ret_ok.2 ⟨hj', fun v => ?_⟩
            rw [ho, hJ, ← List.take_append_getElem hj, inVals_append, or_and_right, or_assoc]
            simp [InVals]
        · intro out' j hJ hj
          unfold clause_loop0_loop0.body
          simp only [(lt_len _ j).not.2 hj, if_false]
          rw [List.take_length] at hJ
          exact ret_ok.2 hJ
      · intro out' ho
        refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, fun v => ?_⟩
        rw [ho, hI, hes, ← List.take_append_getElem h]
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
          or_assoc]
    · intro out i hI h
      unfold clause_loop0.body
      simp only [(lt_len _ i).not.2 h, if_false]
      rw [List.take_length] at hI
      refine ret_ok.2 fun v => ?_
      rw [hI, h₀]
      by_cases h0 : c.guards.val = []
      · simp [h0]
      · unfold clauseSem; simp [h0]

end

end EnfflashCore
