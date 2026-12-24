/-
  **Dropping dead let parameters, with renaming** (`dropDeadRen`, as the verified fragment runs
  it; `dropOk` checks it): a let whose body does not read some of its parameters loses them and
  gets a name of its own (`ddName`), and its uses lose the matching arguments. On a structure
  without events of the lets' names, old and new, the formula means what it meant (`drop_sem`).

  The relation (`DR`) is between the formula on a structure `σ₁` (with the lets of the input)
  and on `σ₂` (with the renamed lets): `DInv` says that both agree but on the names of the lets,
  that a let in scope has, at its arguments, the events its renamed version has at the kept ones,
  and that the lets out of scope have no events.
-/
import Proof.Front.PullMain
import Proof.Front.Pass
import Proof.Front.QuantFvRev
import Proof.FormMean

namespace EnfflashVerified.Front
open Paper Logic Efc

set_option linter.unusedSectionVars false

/-! ### `keepOnly` -/

section Keep
variable {α β : Type}

theorem keepOnly_nil_left (xs : List α) : keepOnly [] xs = [] := by cases xs <;> rfl

theorem keepOnly_nil_right (k : List Bool) : keepOnly k ([] : List α) = [] := by cases k <;> rfl

theorem keepOnly_cons (b : Bool) (k : List Bool) (x : α) (xs : List α) :
    keepOnly (b :: k) (x :: xs) = if b then x :: keepOnly k xs else keepOnly k xs := rfl

theorem keepOnly_map (f : α → β) : ∀ (k : List Bool) (xs : List α), keepOnly k (xs.map f) = (keepOnly k xs).map f
  | [], xs => by simp [keepOnly_nil_left]
  | _ :: _, [] => by simp [keepOnly_nil_right]
  | b :: k, x :: xs => by
    simp only [List.map_cons, keepOnly_cons]; cases b <;> simp [keepOnly_map f k xs]

theorem mem_keepOnly : ∀ {k : List Bool} {xs : List α} {x : α}, x ∈ keepOnly k xs → x ∈ xs
  | [], xs, x, h => by simp [keepOnly_nil_left] at h
  | _ :: _, [], x, h => by simp [keepOnly_nil_right] at h
  | b :: k, y :: xs, x, h => by
    rw [keepOnly_cons] at h
    cases b
    · exact List.mem_cons_of_mem _ (mem_keepOnly h)
    · simp only [if_true, List.mem_cons] at h
      rcases h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_keepOnly h)

theorem keepOnly_map_self (P : α → Bool) : ∀ xs : List α, keepOnly (xs.map P) xs = xs.filter P
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, keepOnly_cons, List.filter_cons]
    cases P x <;> simp [keepOnly_map_self P xs]

theorem keepOnly_length : ∀ {k : List Bool} {xs : List α} {ys : List β}, xs.length = ys.length →
    (keepOnly k xs).length = (keepOnly k ys).length
  | [], xs, ys, _ => by simp [keepOnly_nil_left]
  | _ :: _, [], [], _ => by simp [keepOnly_nil_right]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | b :: k, x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [keepOnly_cons]; cases b <;> simp [keepOnly_length h]

theorem keepOnly_all_true : ∀ {k : List Bool} {xs : List α}, k.all id = true → xs.length ≤ k.length →
    keepOnly k xs = xs
  | _, [], _, _ => keepOnly_nil_right _
  | [], _ :: _, _, h => by simp at h
  | b :: k, x :: xs, hk, h => by
    simp only [List.all_cons, Bool.and_eq_true, id] at hk
    simp only [keepOnly_cons, hk.1, if_true, List.length_cons, Nat.add_le_add_iff_right] at h ⊢
    rw [keepOnly_all_true hk.2 h]

/-- A kept element's position: where `keepOnly k xs` and `keepOnly k ys` agree pointwise (`R`), the
    kept elements of `xs` are related to those of `ys` at the same positions. -/
theorem keepOnly_forall₂ {R : α → β → Prop} : ∀ {k : List Bool} {xs : List α} {ys : List β},
    List.Forall₂ R (keepOnly k xs) (keepOnly k ys) → xs.length = ys.length →
    ∀ x ∈ keepOnly k xs, ∃ y ∈ keepOnly k ys, R x y ∧ ∃ j : ℕ, xs[j]? = some x ∧ ys[j]? = some y ∧ k[j]? = some true
  | [], xs, ys, _, _, x, hx => by simp [keepOnly_nil_left] at hx
  | _ :: _, [], ys, _, _, x, hx => by simp [keepOnly_nil_right] at hx
  | _ :: _, _ :: _, [], _, h, _, _ => by simp at h
  | b :: k, x0 :: xs, y0 :: ys, hR, hl, x, hx => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [keepOnly_cons] at hx hR; rw [keepOnly_cons]
    cases b
    · simp only [Bool.false_eq_true, if_false] at hx hR ⊢
      obtain ⟨y, hy, hxy, j, h1, h2, h3⟩ := keepOnly_forall₂ hR hl x hx
      exact ⟨y, hy, hxy, j + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
    · simp only [if_true] at hx hR ⊢
      obtain ⟨h0, hR⟩ := List.forall₂_cons.1 hR
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨y0, List.mem_cons_self, h0, 0, rfl, rfl, rfl⟩
      · obtain ⟨y, hy, hxy, j, h1, h2, h3⟩ := keepOnly_forall₂ hR hl x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy, j + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩

end Keep

/-! ### `AMap` -/

theorem amap_find_set {α : Type} (m : AMap α) (k k' : String) (a : α) :
    (m.set k a).find k' = if k' = k then some a else m.find k' := by
  simp only [AMap.set, AMap.find, List.find?_cons]
  by_cases h : k' = k
  · subst h; simp
  · have hk : (k == k') = false := by simp [Ne.symm h]
    simp only [hk, h, if_false]
    congr 1
    induction m with
    | nil => rfl
    | cons p m ih =>
      by_cases hp : p.1 = k
      · have : (p.1 == k') = false := by simp only [beq_eq_false_iff_ne]; exact fun e => h (e ▸ hp)
        have hpk : ¬ (p.1 != k) = true := by simp [hp]
        rw [List.filter_cons, if_neg hpk, ih, List.find?_cons, this]
      · have : (p.1 != k) = true := by simp [hp]
        rw [List.filter_cons, if_pos this, List.find?_cons, List.find?_cons, ih]

/-! ### Terms -/

section Terms
variable {V : Type} {S : EnfflashCore.Sem V} {N : Names String V}

theorem terms_keepOnly : ∀ (k : List Bool) (ts : List (Efc.Term String)),
    terms (S := S) N (keepOnly k ts) = keepOnly k (terms (S := S) N ts)
  | [], ts => by simp [keepOnly_nil_left, terms]
  | _ :: _, [] => by simp [keepOnly_nil_right, terms]
  | b :: k, t :: ts => by
    simp only [keepOnly_cons, terms]; cases b <;> simp [terms, terms_keepOnly k ts]

theorem terms_length : ∀ ts : List (Efc.Term String), (terms (S := S) N ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [terms, terms_length ts]

theorem evalList_keep {v : Val S.voc} : ∀ (k : List Bool) (ts : List (Paper.Term S.voc)) (ds : List S.voc.𝔻),
    Paper.Term.evalList v ts = some ds → Paper.Term.evalList v (keepOnly k ts) = some (keepOnly k ds)
  | [], ts, ds, _ => by simp [keepOnly_nil_left, Paper.Term.evalList]
  | _ :: _, [], ds, h => by
    simp only [Paper.Term.evalList, Option.some.injEq] at h; subst h; simp [keepOnly_nil_right, Paper.Term.evalList]
  | b :: k, t :: ts, ds, h => by
    simp only [Paper.Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', h⟩ := h
    have h' : d :: ds' = ds := Option.some.inj h
    subst h'
    have := evalList_keep k ts ds' hds'
    simp only [keepOnly_cons]
    cases b
    · simpa using this
    · simp [Paper.Term.evalList, hd, this]

/-- The terms the check drops are atoms: where the kept ones evaluate, all do. -/
theorem evalList_unkeep {v : Val S.voc} : ∀ (k : List Bool) (ts : List (Efc.Term String)) (ds' : List S.voc.𝔻),
    Paper.Term.evalList v (keepOnly k (terms (S := S) N ts)) = some ds' → ts.length = k.length →
    (keepOnly (k.map (!·)) ts).all Term.isAtom = true → v.Covers (Paper.Term.varsList (terms (S := S) N ts)) →
    ∃ ds, Paper.Term.evalList v (terms (S := S) N ts) = some ds ∧ keepOnly k ds = ds'
  | [], [], ds', h, _, _, _ => by
    simp only [keepOnly_nil_left, Paper.Term.evalList, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, keepOnly_nil_left _⟩
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | b :: k, t :: ts, ds', h, hl, ha, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hv1 : v.Covers (term (S := S) N t).vars := fun x hx => hv x (by simp [terms, Paper.Term.varsList, hx])
    have hv2 : v.Covers (Paper.Term.varsList (terms (S := S) N ts)) :=
      fun x hx => hv x (by simp [terms, Paper.Term.varsList, hx])
    simp only [terms, keepOnly_cons] at h
    cases b
    · simp only [Bool.false_eq_true, if_false] at h
      simp only [List.map_cons, Bool.not_false, keepOnly_cons, if_true, List.all_cons, Bool.and_eq_true] at ha
      obtain ⟨d, hd⟩ := eval_atom ha.1 hv1
      obtain ⟨ds, hds, hk⟩ := evalList_unkeep k ts ds' h hl ha.2 hv2
      exact ⟨d :: ds, by simp [terms, Paper.Term.evalList, hd, hds], by simpa [keepOnly_cons] using hk⟩
    · simp only [if_true, Paper.Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨d, hd, ds2, hds2, h⟩ := h
      have h' : d :: ds2 = ds' := Option.some.inj h
      subst h'
      simp only [List.map_cons, Bool.not_true, keepOnly_cons, Bool.false_eq_true, if_false] at ha
      obtain ⟨ds, hds, hk⟩ := evalList_unkeep k ts ds2 hds2 hl ha hv2
      exact ⟨d :: ds, by simp [terms, Paper.Term.evalList, hd, hds], by simp [keepOnly_cons, hk]⟩

theorem varsList_keep : ∀ (k : List Bool) (ts : List (Paper.Term S.voc)),
    Paper.Term.varsList (keepOnly k ts) ⊆ Paper.Term.varsList ts
  | [], ts => by simp [keepOnly_nil_left, Paper.Term.varsList]
  | _ :: _, [] => by simp [keepOnly_nil_right]
  | b :: k, t :: ts => by
    have ih := varsList_keep k ts
    simp only [keepOnly_cons]
    cases b
    · exact fun x hx => Or.inr (ih hx)
    · intro x hx
      simp only [Paper.Term.varsList, Set.mem_union] at hx ⊢
      exact hx.imp id (fun h => ih h)

end Terms

/-! ### A valuation given at a list of variables -/

section ZipVal
variable {Voc : Vocabulary}

/-- `w`, but `xs` at `ds`. -/
def zipVal (w : Val Voc) : List Voc.𝕍 → List Voc.𝔻 → Val Voc
  | x :: xs, d :: ds => Function.update (zipVal w xs ds) x (some d)
  | _, _ => w

theorem zipVal_off (w : Val Voc) : ∀ {xs : List Voc.𝕍} {ds : List Voc.𝔻} {y : Voc.𝕍}, y ∉ xs → zipVal w xs ds y = w y
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, d :: ds, y, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [zipVal, Function.update_of_ne h.1, zipVal_off w h.2]

theorem zipVal_map (w : Val Voc) : ∀ {xs : List Voc.𝕍} {ds : List Voc.𝔻}, xs.Nodup → xs.length = ds.length →
    xs.map (zipVal w xs ds) = ds.map some
  | [], [], _, _ => rfl
  | x :: xs, d :: ds, hnd, hl => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.map_cons, zipVal, Function.update_self, List.cons.injEq, true_and]
    rw [← zipVal_map w hnd.2 hl]
    exact List.map_congr_left fun y hy => Function.update_of_ne (fun (e : y = x) => hnd.1 (e ▸ hy)) _ _
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

theorem zipVal_at (w : Val Voc) : ∀ {xs : List Voc.𝕍} {ds : List Voc.𝔻} {j : ℕ} {x : Voc.𝕍} {d : Voc.𝔻}, xs.Nodup →
    xs[j]? = some x → ds[j]? = some d → zipVal w xs ds x = some d
  | [], _, j, x, d, _, h, _ => by simp at h
  | _ :: _, [], j, x, d, _, _, h => by simp at h
  | y :: xs, e :: ds, 0, x, d, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2; simp [zipVal]
  | y :: xs, e :: ds, j + 1, x, d, hnd, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simp only [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun e' => hnd.1 (e' ▸ List.mem_of_getElem? h1)
    simp only [zipVal, Function.update_of_ne hxy]
    exact zipVal_at w hnd.2 h1 h2

theorem zipVal_covers (w : Val Voc) : ∀ {xs : List Voc.𝕍} {ds : List Voc.𝔻}, xs.length = ds.length →
    ∀ x ∈ xs, (zipVal w xs ds x).isSome
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], hl, _, _ => by simp at hl
  | y :: xs, d :: ds, hl, x, hx => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    by_cases h : x = y
    · subst h; simp [zipVal]
    · simp only [zipVal, Function.update_of_ne h]
      exact zipVal_covers w hl x (by simpa [h] using hx)

end ZipVal

/-! ### The relation and its invariant -/

section Rel
variable {V : Type} {S : EnfflashCore.Sem V} (N : Names String V) (L W : List String)

theorem ddName_inj {a b : String} (h : ddName a = ddName b) : a = b := by
  have := congrArg String.toList h
  simp only [ddName, String.toList_append] at this
  exact String.toList_inj.1 (List.append_cancel_right this)

theorem evalList_len {Voc : Vocabulary} {v : Val Voc} : ∀ {ts : List (Paper.Term Voc)} {ds : List Voc.𝔻},
    Paper.Term.evalList v ts = some ds → ds.length = ts.length
  | [], ds, h => by simp only [Paper.Term.evalList, Option.some.injEq] at h; subst h; rfl
  | t :: ts, ds, h => by
    simp only [Paper.Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, -, ds', hds', h⟩ := h
    have h' : d :: ds' = ds := Option.some.inj h
    subst h'; simp [evalList_len hds']

/-- The numbers of the lets of the input. -/
def olds : Set Aeneas.Std.U32 := {e | ∃ r ∈ L, N.ev r = e}
/-- The numbers of the lets of the output. -/
def news : Set Aeneas.Std.U32 := {e | ∃ n ∈ W, N.ev n = e}
/-- The numbers of the lets in scope, and of their names after the pass. -/
def bOld (env : AMap (String × List Bool)) : Set Aeneas.Std.U32 := {e | ∃ r nk, env.find r = some nk ∧ N.ev r = e}
def bNew (env : AMap (String × List Bool)) : Set Aeneas.Std.U32 :=
  {e | ∃ r n k, env.find r = some (n, k) ∧ N.ev n = e}

/-- **The invariant**: `σ₁` (lets of the input) and `σ₂` (lets after the pass) agree but on the
    lets' names; the lets out of scope have no events; a let in scope has, at its arguments, the
    events its new version has at the kept ones. -/
structure DInv (env : AMap (String × List Bool)) (σ₁ σ₂ : Str S.voc.toSignature) : Prop where
  τ : σ₁.τ = σ₂.τ
  out : ∀ i (ev : Event S.voc.toSignature), ev.e ∉ olds N L → ev.e ∉ news N W → (ev ∈ σ₁.D i ↔ ev ∈ σ₂.D i)
  old : ∀ i (ev : Event S.voc.toSignature), ev.e ∈ olds N L → ev.e ∉ bOld N env → ev ∉ σ₁.D i ∧ ev ∉ σ₂.D i
  new : ∀ i (ev : Event S.voc.toSignature), ev.e ∈ news N W → ev.e ∉ bNew N env → ev ∉ σ₂.D i
  bnd : ∀ r n k, env.find r = some (n, k) → ∀ i (ev ev' : Event S.voc.toSignature), ev.e = N.ev r →
    ev'.e = N.ev n → ev'.args = keepOnly k ev.args → (ev ∈ σ₁.D i ↔ ev' ∈ σ₂.D i)

/-- **The relation**: `ψ` on `σ₂` means `φ` on `σ₁`, wherever the invariant holds. -/
def DR (env : AMap (String × List Bool)) (φ ψ : UFormula S.voc) : Prop :=
  ψ.fv ⊆ φ.fv ∧ ∀ σ₁ σ₂, DInv N L W env σ₁ σ₂ → Rel σ₂ σ₁ φ ψ

/-- The lets in scope: of the input, kept or renamed, with the arities of their names. -/
def EnvOk (env : AMap (String × List Bool)) : Prop :=
  ∀ r n k, env.find r = some (n, k) → r ∈ L ∧ (n = r ∨ n = ddName r) ∧ S.voc.ι (N.ev r) = k.length ∧
    ∀ l : List S.voc.𝔻, l.length = k.length → (keepOnly k l).length = S.voc.ι (N.ev n)

variable {N L W} {env : AMap (String × List Bool)}

theorem dr_const {φ : UFormula S.voc} (hn : φ.names = ∅) : DR N L W env φ φ :=
  ⟨subset_rfl, fun σ₁ σ₂ hI v _ i =>
    sat_agree φ σ₂ σ₁ ∅ hI.τ.symm (fun _ _ h => absurd h (Set.notMem_empty _)) (by rw [hn]) v i⟩

theorem dr_neg {φ ψ : UFormula S.voc} (h : DR N L W env φ ψ) : DR N L W env (.neg φ) (.neg ψ) :=
  ⟨by simpa [UFormula.fv] using h.1, fun σ₁ σ₂ hI => rel_neg (h.2 σ₁ σ₂ hI)⟩

theorem dr_and {φ ψ φ' ψ' : UFormula S.voc} (h : DR N L W env φ ψ) (h' : DR N L W env φ' ψ') :
    DR N L W env (.and φ φ') (.and ψ ψ') :=
  ⟨by simp only [UFormula.fv]; exact Set.union_subset_union h.1 h'.1,
    fun σ₁ σ₂ hI => rel_and (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem dr_ex (x : Aeneas.Std.U32) {φ ψ : UFormula S.voc} (h : DR N L W env φ ψ) : DR N L W env (.ex x φ) (.ex x ψ) :=
  ⟨by simp only [UFormula.fv]; exact Set.diff_subset_diff_left h.1, fun σ₁ σ₂ hI => rel_ex x (h.2 σ₁ σ₂ hI)⟩

theorem dr_next (I : Paper.Interval) {φ ψ : UFormula S.voc} (h : DR N L W env φ ψ) : DR N L W env (.next I φ) (.next I ψ) :=
  ⟨by simpa [UFormula.fv] using h.1, fun σ₁ σ₂ hI => rel_next hI.τ.symm (h.2 σ₁ σ₂ hI)⟩

theorem dr_prev (I : Paper.Interval) {φ ψ : UFormula S.voc} (h : DR N L W env φ ψ) : DR N L W env (.prev I φ) (.prev I ψ) :=
  ⟨by simpa [UFormula.fv] using h.1, fun σ₁ σ₂ hI => rel_prev hI.τ.symm (h.2 σ₁ σ₂ hI)⟩

theorem dr_since (I : Paper.Interval) {φ ψ φ' ψ' : UFormula S.voc} (h : DR N L W env φ ψ) (h' : DR N L W env φ' ψ') :
    DR N L W env (.since I φ φ') (.since I ψ ψ') :=
  ⟨by simp only [UFormula.fv]; exact Set.union_subset_union h.1 h'.1,
    fun σ₁ σ₂ hI => rel_since hI.τ.symm (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem dr_until (I : Paper.Interval) {φ ψ φ' ψ' : UFormula S.voc} (h : DR N L W env φ ψ) (h' : DR N L W env φ' ψ') :
    DR N L W env (.«until» I φ φ') (.«until» I ψ ψ') :=
  ⟨by simp only [UFormula.fv]; exact Set.union_subset_union h.1 h'.1,
    fun σ₁ σ₂ hI => rel_until hI.τ.symm (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem dr_agg {ys : List Aeneas.Std.U32} {ω : Aeneas.Std.U32} {ss : List (Paper.Term S.voc)} {gs : List Aeneas.Std.U32}
    {φ ψ : UFormula S.voc} (h : DR N L W env φ ψ) (hfv : ψ.fv = φ.fv) :
    DR N L W env (.agg ys ω ss gs φ) (.agg ys ω ss gs ψ) :=
  ⟨subset_rfl, fun σ₁ σ₂ hI => rel_agg (h.2 σ₁ σ₂ hI) hfv⟩

theorem dr_conjU : ∀ {φs ψs : List (UFormula S.voc)}, List.Forall₂ (DR N L W env) φs ψs → DR N L W env (conjU φs) (conjU ψs)
  | [], [], _ => dr_const (by simp [conjU, UFormula.names])
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => dr_and h (dr_conjU hs)
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

theorem dr_disjU : ∀ {φs ψs : List (UFormula S.voc)}, List.Forall₂ (DR N L W env) φs ψs → DR N L W env (disjU φs) (disjU ψs)
  | [], [], _ => dr_const (by simp [disjU, UFormula.names])
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => dr_neg (dr_and (dr_neg h) (dr_neg (dr_disjU hs)))
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

theorem forall₂_of_map {α β γ : Type} {f : α → γ} {g : β → γ} : ∀ {l : List α} {l' : List β},
    l.map f = l'.map g → List.Forall₂ (fun a b => f a = g b) l l'
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map h.2)

/-- **The events of a let and of its new version**: a valuation of the body at the arguments, and
    one of the new body at the kept ones, when the body's free variables are parameters and the new
    body's are kept ones. -/
theorem body_rel {σ₁ σ₂ : Str S.voc.toSignature} {C C' : UFormula S.voc} (hC : DR N L W env C C')
    (hI : DInv N L W env σ₁ σ₂) {xs : List Aeneas.Std.U32} {k : List Bool} (hnd : xs.Nodup)
    (hCx : ∀ y ∈ C.fv, y ∈ xs) (hdead : ∀ y ∈ C'.fv, y ∈ keepOnly k xs) (j : ℕ) (ds : List S.voc.𝔻)
    (hl : ds.length = xs.length) :
    (∃ v' : Val S.voc, v'.Covers C.fv ∧ xs.map v' = ds.map some ∧ C.sat σ₁ v' j) ↔
    (∃ w : Val S.voc, w.Covers C'.fv ∧ (keepOnly k xs).map w = (keepOnly k ds).map some ∧ C'.sat σ₂ w j) := by
  constructor
  · rintro ⟨v', hv, hm, hs⟩
    refine ⟨v', fun y hy => hv y (hC.1 hy), ?_, (hC.2 σ₁ σ₂ hI v' hv j).2 hs⟩
    rw [← keepOnly_map, hm, keepOnly_map]
  · rintro ⟨w, hw, hm, hs⟩
    let v' := zipVal w xs ds
    have hcov : v'.Covers C.fv := fun y hy => zipVal_covers w hl.symm y (hCx y hy)
    refine ⟨v', hcov, zipVal_map w hnd hl.symm, (hC.2 σ₁ σ₂ hI v' hcov j).1 ?_⟩
    refine (Mean.sat_congr C' σ₂ v' w j fun y hy => ?_).2 hs
    have hR : List.Forall₂ (fun a b => w a = some b) (keepOnly k xs) (keepOnly k ds) := by
      have := forall₂_of_map hm; exact this
    obtain ⟨d, -, hwd, i, h1, h2, -⟩ := keepOnly_forall₂ hR hl.symm y (hdead y hy)
    rw [hwd]; exact zipVal_at w hnd h1 h2

theorem bOld_set {r : String} {nk : String × List Bool} {e : Aeneas.Std.U32} (he : e ∉ bOld N (env.set r nk)) :
    e ∉ bOld N env ∧ e ≠ N.ev r := by
  refine ⟨fun ⟨r0, nk0, h0, he0⟩ => he ⟨r0, ?_⟩, fun h => he ⟨r, nk, by rw [amap_find_set]; simp, h.symm⟩⟩
  by_cases hr : r0 = r
  · subst hr; exact ⟨nk, by rw [amap_find_set]; simp, he0⟩
  · exact ⟨nk0, by rw [amap_find_set, if_neg hr]; exact h0, he0⟩

theorem bNew_set {r : String} {n : String} {k : List Bool} (hfr : env.find r = none) {e : Aeneas.Std.U32}
    (he : e ∉ bNew N (env.set r (n, k))) : e ∉ bNew N env ∧ e ≠ N.ev n := by
  refine ⟨fun ⟨r0, n0, k0, h0, he0⟩ => he ⟨r0, n0, k0, ?_, he0⟩, fun h => he ⟨r, n, k, by rw [amap_find_set]; simp, h.symm⟩⟩
  have hr : r0 ≠ r := fun e => by subst e; rw [hfr] at h0; cases h0
  rw [amap_find_set, if_neg hr]; exact h0

/-- **Entering a let**: the invariant holds on the structures extended with the let and its new
    version, when the let is not in scope, its new name is no other's in scope, and their events
    correspond (`hbody`). -/
theorem dinv_extend {σ₁ σ₂ : Str S.voc.toSignature} (hI : DInv N L W env σ₁ σ₂) {r n : String} {k : List Bool}
    (hfr : env.find r = none) (h1 : N.ev r ∉ bOld N env) (h2 : N.ev n ∉ bNew N env) (h3 : N.ev r ∈ olds N L)
    (h4 : n = r ∨ (N.ev n ∈ news N W ∧ N.ev n ∉ olds N L))
    {xs xs' : List Aeneas.Std.U32} {C C' : UFormula S.voc}
    (hbody : ∀ j (ds : List S.voc.𝔻), ds.length = S.voc.ι (N.ev r) →
      ((∃ v' : Val S.voc, v'.Covers C.fv ∧ xs.map v' = ds.map some ∧ C.sat σ₁ v' j) ↔
       (∃ w : Val S.voc, w.Covers C'.fv ∧ xs'.map w = (keepOnly k ds).map some ∧ C'.sat σ₂ w j))) :
    DInv N L W (env.set r (n, k)) (σ₁.extend (N.ev r) xs C.fv fun v' j => C.sat σ₁ v' j)
      (σ₂.extend (N.ev n) xs' C'.fv fun v' j => C'.sat σ₂ v' j) := by
  have hn2 : ∀ (ev : Event S.voc.toSignature) i, ev.e = N.ev n → ev ∉ σ₂.D i := fun ev i he => by
    rcases h4 with rfl | ⟨hnN, -⟩
    · exact (hI.old i ev (he ▸ h3) (he ▸ h1)).2
    · exact hI.new i ev (he ▸ hnN) (he ▸ h2)
  refine ⟨hI.τ, fun i ev ho hn => ?_, fun i ev ho hb => ?_, fun i ev hn hb => ?_, fun r0 n0 k0 h0 i ev ev' he he' ha => ?_⟩
  · have hr : ev.e ≠ N.ev r := fun h => ho (h ▸ h3)
    have hnn : ev.e ≠ N.ev n := fun h => by
      rcases h4 with rfl | ⟨hnN, -⟩
      · exact ho (h ▸ h3)
      · exact hn (h ▸ hnN)
    simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, hr, hnn, false_and, or_false]
    exact hI.out i ev ho hn
  · obtain ⟨hb', hr⟩ := bOld_set hb
    have hnn : ev.e ≠ N.ev n := fun h => by
      rcases h4 with rfl | ⟨-, hno⟩
      · exact hr h
      · exact hno (h ▸ ho)
    obtain ⟨n1, n2⟩ := hI.old i ev ho hb'
    simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, hr, hnn, false_and, or_false]
    exact ⟨n1, n2⟩
  · obtain ⟨hb', hnn⟩ := bNew_set hfr hb
    simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, hnn, false_and, or_false]
    exact hI.new i ev hn hb'
  · rw [amap_find_set] at h0
    by_cases hr0 : r0 = r
    · subst hr0
      simp only [if_true, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have hn1 : ev ∉ σ₁.D i := (hI.old i ev (he ▸ h3) (he ▸ h1)).1
      simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, hn1, hn2 ev' i he', false_or, he, he', true_and]
      rw [ha]
      have := hbody i ev.args (by rw [ev.arity]; exact congrArg _ he)
      rw [this]
    · simp only [if_neg hr0] at h0
      have hr : ev.e ≠ N.ev r := fun h => h1 ⟨r0, (n0, k0), h0, he ▸ h⟩
      have hnn : ev'.e ≠ N.ev n := fun h => h2 ⟨r0, n0, k0, h0, he' ▸ h⟩
      simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, hr, hnn, false_and, or_false]
      exact hI.bnd r0 n0 k0 h0 i ev ev' he he' ha

end Rel

/-! ### Equal terms -/

section TermEq
variable {V : Type} {S : EnfflashCore.Sem V} {N : Names String V}
  (hD : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b)
include hD

mutual
theorem termS_beq : ∀ a b : Efc.Term String, Efc.Term.beq a b = true → term (S := S) N a = term N b
  | .var x, .var y, h => by
    simp only [Efc.Term.beq, beq_iff_eq] at h; rw [h]
  | .const c, .const d, h => by
    simp only [Efc.Term.beq] at h; simp only [term, hD c d h]
  | .app f ts, .app g us, h => by
    simp only [Efc.Term.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [term, term, termsS_beq ts us h]
  | .var _, .const _, h | .var _, .app _ _, h | .const _, .var _, h | .const _, .app _ _, h
  | .app _ _, .var _, h | .app _ _, .const _, h => by simp [Efc.Term.beq] at h

theorem termsS_beq : ∀ xs ys : List (Efc.Term String), Efc.Term.beqList xs ys = true →
    terms (S := S) N xs = terms N ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [Efc.Term.beqList, Bool.and_eq_true] at h
    rw [terms, terms, termS_beq x y h.1, termsS_beq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Efc.Term.beqList] at h
end

theorem termsS_listBeq : ∀ xs ys : List (Efc.Term String), (xs == ys) = true → terms (S := S) N xs = terms N ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.cons_beq_cons, Bool.and_eq_true] at h
    rw [terms, terms, termS_beq hD x y h.1, termsS_listBeq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

end TermEq

/-! ### The induction -/

section Main
variable {V : Type} {S : EnfflashCore.Sem V} {N : Names String V} {A L W : List String} {X : Set String}

/-- The facts on the whole formula. -/
structure DGlob (S : EnfflashCore.Sem V) (N : Names String V) (A L W : List String) (X : Set String) : Prop where
  inj : EvInj N {s | s ∈ A ∨ ∃ r ∈ L, s = ddName r}
  var : VarInj N X
  lA : ∀ r ∈ L, r ∈ A
  dA : ∀ r ∈ L, ddName r ∉ A
  dom : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b
  hW : ∀ w ∈ W, w ∈ L ∨ ∃ r ∈ L, w = ddName r

/-- The facts on a part (the formula's and its new version's lists of names, as `F.hasPrime`,
    `fNames`, `F.letNames`, `F.letArs`, `F.allVars` give them). -/
structure LOk (S : EnfflashCore.Sem V) (N : Names String V) (A L W : List String) (X : Set String)
    (env : AMap (String × List Bool)) (pa0 pb0 : Bool) (nm0 ln0 lb0 : List String) (ara0 arb0 : List (String × Nat))
    (va0 vb0 : List String) : Prop where
  hpa : pa0 = false
  hpb : pb0 = false
  hnm : ∀ s ∈ nm0, s ∈ A
  hln : ∀ s ∈ ln0, s ∈ L ∧ env.find s = none
  hnd : ln0.Nodup
  hlb : ∀ s ∈ lb0, s ∈ W
  hara : ∀ p ∈ ara0, S.voc.ι (N.ev p.1) = p.2
  harb : ∀ p ∈ arb0, S.voc.ι (N.ev p.1) = p.2
  hva : ∀ x ∈ va0, x ∈ X
  hvb : ∀ x ∈ vb0, x ∈ X

namespace LOk
variable {env : AMap (String × List Bool)} {nm ln lb : List String} {ara arb : List (String × Nat)} {va vb : List String}

theorem left {a b a' b' : Bool} {n1 n2 l1 l2 b1 b2 v1 v2 w1 w2 : List String} {r1 r2 s1 s2 : List (String × Nat)}
    (h : LOk S N A L W X env (a || b) (a' || b') (n1 ++ n2) (l1 ++ l2) (b1 ++ b2) (r1 ++ r2) (s1 ++ s2) (v1 ++ v2) (w1 ++ w2)) :
    LOk S N A L W X env a a' n1 l1 b1 r1 s1 v1 w1 :=
  ⟨by have := h.hpa; simp at this; exact this.1, by have := h.hpb; simp at this; exact this.1,
    fun s hs => h.hnm s (List.mem_append_left _ hs), fun s hs => h.hln s (List.mem_append_left _ hs),
    (List.nodup_append.1 h.hnd).1, fun s hs => h.hlb s (List.mem_append_left _ hs), fun p hp => h.hara p (List.mem_append_left _ hp),
    fun p hp => h.harb p (List.mem_append_left _ hp), fun x hx => h.hva x (List.mem_append_left _ hx),
    fun x hx => h.hvb x (List.mem_append_left _ hx)⟩

theorem right {a b a' b' : Bool} {n1 n2 l1 l2 b1 b2 v1 v2 w1 w2 : List String} {r1 r2 s1 s2 : List (String × Nat)}
    (h : LOk S N A L W X env (a || b) (a' || b') (n1 ++ n2) (l1 ++ l2) (b1 ++ b2) (r1 ++ r2) (s1 ++ s2) (v1 ++ v2) (w1 ++ w2)) :
    LOk S N A L W X env b b' n2 l2 b2 r2 s2 v2 w2 :=
  ⟨by have := h.hpa; simp at this; exact this.2, by have := h.hpb; simp at this; exact this.2,
    fun s hs => h.hnm s (List.mem_append_right _ hs), fun s hs => h.hln s (List.mem_append_right _ hs),
    (List.nodup_append.1 h.hnd).2.1, fun s hs => h.hlb s (List.mem_append_right _ hs),
    fun p hp => h.hara p (List.mem_append_right _ hp),
    fun p hp => h.harb p (List.mem_append_right _ hp), fun x hx => h.hva x (List.mem_append_right _ hx),
    fun x hx => h.hvb x (List.mem_append_right _ hx)⟩

theorem vars {pa pb : Bool} {va' vb' : List String} (h : LOk S N A L W X env pa pb nm ln lb ara arb va vb)
    (hva : ∀ x ∈ va', x ∈ va) (hvb : ∀ x ∈ vb', x ∈ vb) : LOk S N A L W X env pa pb nm ln lb ara arb va' vb' :=
  ⟨h.hpa, h.hpb, h.hnm, h.hln, h.hnd, h.hlb, h.hara, h.harb, fun x hx => h.hva x (hva x hx), fun x hx => h.hvb x (hvb x hx)⟩

end LOk

theorem hidS (N : Names String V) : ∀ x y : String, VarLike.ident x = VarLike.ident y → N.var x = N.var y :=
  fun _ _ h => congrArg N.var h

/-- The free variables of the translation of a part whose variables are numbered injectively. -/
theorem fvS {f : G String} (hg : VarInj N X) (hp : F.hasPrime f = false) (hV : ∀ x ∈ F.allVars f, x ∈ X)
    {φ : UFormula S.voc} (hφ : formula N f = some φ) : φ.fv = {y | ∃ x ∈ fv f, N.var x = y} :=
  fv_corr (hidS N) X hg hp hV hφ

/-- Unfolds the lists of names of a part. -/
macro "lunfold" h:ident : tactic => `(tactic| simp only [F.hasPrime, Form.hasPrime, F.hasPrimeL, fNames,
  formNames, fNamesL, F.letNames, Form.letNames, F.letNamesL, F.letArs, Form.letArs, F.letArsL, F.allVars,
  Form.allVars, F.allVarsL] at $h:ident)

mutual
theorem dd_form (hg : DGlob S N A L W X) : ∀ (env : AMap (String × List Bool)) (f f' : Form String Unit)
    {φ : UFormula S.voc}, ddForm env f f' = true → form N f = some φ → EnvOk (S := S) N L env →
    LOk S N A L W X env (F.hasPrime (.mk f ())) (F.hasPrime (.mk f' ())) (fNames (.mk f ())) (F.letNames (.mk f ()))
      (F.letNames (.mk f' ()))
      (F.letArs (.mk f ())) (F.letArs (.mk f' ())) (F.allVars (.mk f ())) (F.allVars (.mk f' ())) →
    ∃ ψ, form N f' = some ψ ∧ DR N L W env φ ψ
  | env, .TT, f', φ, h, hφ, _, _ => by
    cases f' with
    | TT =>
      simp only [form, Option.some.injEq] at hφ; subst hφ
      exact ⟨_, rfl, dr_const (by simp [UFormula.names])⟩
    | _ => simp [ddForm] at h
  | env, .FF, f', φ, h, hφ, _, _ => by
    cases f' with
    | FF =>
      simp only [form, Option.some.injEq] at hφ; subst hφ
      exact ⟨_, rfl, dr_const (by simp [UFormula.names, UFormula.bot])⟩
    | _ => simp [ddForm] at h
  | env, .eqConst t c, f', φ, h, hφ, _, _ => by
    cases f' with
    | eqConst t' c' =>
      simp only [ddForm, Bool.and_eq_true] at h
      simp only [form, Option.some.injEq] at hφ; subst hφ
      refine ⟨_, rfl, ?_⟩
      rw [show term (S := S) N t' = term N t from (termS_beq hg.dom t t' h.1).symm,
        show N.dom c' = N.dom c from (hg.dom c c' h.2).symm]
      exact dr_const (by simp [UFormula.names])
    | _ => simp [ddForm] at h
  | env, .pred r ts, f', φ, h, hφ, he, hs => by
    cases f' with
    | pred r' ts' =>
      simp only [form, Option.some.injEq] at hφ; subst hφ
      simp only [ddForm] at h
      have hrA : r ∈ A := hs.hnm r (by simp [fNames, formNames])
      cases hf : env.find r with
      | none =>
        simp only [hf, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hts⟩ := h
        refine ⟨_, by simp only [form, termsS_listBeq hg.dom ts' ts hts], subset_rfl, fun σ₁ σ₂ hI v _ i => ?_⟩
        by_cases ho : N.ev r' ∈ olds N L
        · have hb : N.ev r' ∉ bOld N env := fun ⟨r0, nk, h0, heq⟩ => by
            obtain ⟨hr0L, -⟩ := he r0 nk.1 nk.2 h0
            have := hg.inj r0 (.inl (hg.lA r0 hr0L)) r' (.inl hrA) heq
            subst this; rw [hf] at h0; cases h0
          simp only [UFormula.sat]
          constructor
          · rintro ⟨-, -, ev, hev, hee, -⟩; exact absurd hev (hI.old i ev (hee ▸ ho) (hee ▸ hb)).2
          · rintro ⟨-, -, ev, hev, hee, -⟩; exact absurd hev (hI.old i ev (hee ▸ ho) (hee ▸ hb)).1
        · have hn : N.ev r' ∉ news N W := fun ⟨w, hw, heq⟩ => by
            rcases hg.hW w hw with hwL | ⟨r0, hr0L, rfl⟩
            · have := hg.inj w (.inl (hg.lA w hwL)) r' (.inl hrA) heq
              subst this; exact ho ⟨w, hwL, rfl⟩
            · have := hg.inj (ddName r0) (.inr ⟨r0, hr0L, rfl⟩) r' (.inl hrA) heq
              exact hg.dA r0 hr0L (this ▸ hrA)
          simp only [UFormula.sat]
          constructor
          · rintro ⟨ds, hds, ev, hev, hee, hea⟩
            exact ⟨ds, hds, ev, (hI.out i ev (hee ▸ ho) (hee ▸ hn)).2 hev, hee, hea⟩
          · rintro ⟨ds, hds, ev, hev, hee, hea⟩
            exact ⟨ds, hds, ev, (hI.out i ev (hee ▸ ho) (hee ▸ hn)).1 hev, hee, hea⟩
      | some nk =>
        obtain ⟨n, k⟩ := nk
        simp only [hf, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, hlen⟩, hts⟩, hatom⟩ := h
        obtain ⟨-, -, hιr, hιn⟩ := he r r' k hf
        have hts' : terms (S := S) N ts' = keepOnly k (terms (S := S) N ts) := by
          rw [termsS_listBeq hg.dom ts' (keepOnly k ts) hts, terms_keepOnly]
        have hlt : (terms (S := S) N ts).length = ts.length := terms_length ts
        refine ⟨_, rfl, ?_, fun σ₁ σ₂ hI v hv i => ?_⟩
        · simp only [UFormula.fv, hts']; exact varsList_keep k _
        · simp only [UFormula.sat, hts']
          constructor
          · rintro ⟨ds', hds', ev', hev', hee', hea'⟩
            obtain ⟨ds, hds, hk⟩ := evalList_unkeep k ts ds' hds' hlen hatom hv
            have hdl : ds.length = S.voc.ι (N.ev r) := by
              rw [evalList_len hds, hlt, hlen, hιr]
            let ev : Event S.voc.toSignature := ⟨N.ev r, ds, hdl⟩
            have := (hI.bnd r r' k hf i ev ev' rfl hee' (by rw [hea', ← hk])).2 hev'
            exact ⟨ds, hds, ev, this, rfl, rfl⟩
          · rintro ⟨ds, hds, ev, hev, hee, hea⟩
            have hdl : ds.length = k.length := by rw [evalList_len hds, hlt, hlen]
            let ev' : Event S.voc.toSignature := ⟨N.ev r', keepOnly k ds, hιn ds hdl⟩
            have := (hI.bnd r r' k hf i ev ev' hee rfl (by rw [hea])).1 hev
            exact ⟨keepOnly k ds, evalList_keep k _ ds hds, ev', this, rfl, rfl⟩
    | _ => simp [ddForm] at h
  | env, .pred' _ _ _, f', φ, h, hφ, he, hs => by
    have := hs.hpa; simp [F.hasPrime, Form.hasPrime] at this
  | env, .flet' _ _ _ _ _, f', φ, h, hφ, he, hs => by
    have := hs.hpa; simp [F.hasPrime, Form.hasPrime] at this
  | env, .flet r e vs c d, f', φ, h, hφ, he, hs => by
    cases f' with
    | flet r' e' vs' c' d' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨-, hcc⟩, hfvc⟩, hndv⟩, hrest⟩ := h
      generalize hk : ddKeep e vs c' = k at hrest
      have hkl : k.length = vs.length := by rw [← hk]; simp [ddKeep]
      obtain ⟨n, hr', hvs', hdd, hn⟩ : ∃ n, r' = n ∧ vs' = keepOnly k vs ∧
          ddRel (env.set r (n, k)) d d' = true ∧ (n = r ∨ n = ddName r) := by
        split at hrest
        · rename_i hall
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨h1, h2⟩, hd⟩ := hrest
          exact ⟨r, h1, h2.trans (keepOnly_all_true hall (le_of_eq hkl.symm)).symm, hd, .inl rfl⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨h1, h2⟩, hd⟩ := hrest
          exact ⟨ddName r, h1, h2, hd, .inr rfl⟩
      subst r' vs'
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      obtain ⟨D, hD, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      have hrl := hs.hln r List.mem_cons_self
      have hrA : r ∈ A := hs.hnm r List.mem_cons_self
      have hnd := List.nodup_cons.1 hs.hnd
      have hpa := hs.hpa; have hpb := hs.hpb
      simp only [Bool.or_eq_false_iff] at hpa hpb
      have hsc : LOk S N A L W X env (F.hasPrime c) (F.hasPrime c') (fNames c) (F.letNames c) (F.letNames c') (F.letArs c)
          (F.letArs c') (F.allVars c) (F.allVars c') :=
        ⟨hpa.1, hpb.1, fun s hs' => hs.hnm s (by simp [hs']), fun s hs' => hs.hln s (by simp [hs']),
          (List.nodup_append.1 hnd.2).1, fun s hs' => hs.hlb s (by simp [hs']), fun p hp => hs.hara p (by simp [hp]), fun p hp => hs.harb p (by simp [hp]),
          fun x hx => hs.hva x (by simp [hx]), fun x hx => hs.hvb x (by simp [hx])⟩
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' hcc hC he hsc
      have hιr : S.voc.ι (N.ev r) = vs.length := hs.hara (r, vs.length) List.mem_cons_self
      have he' : EnvOk (S := S) N L (env.set r (n, k)) := by
        intro r0 n0 k0 h0
        rw [amap_find_set] at h0
        split at h0
        · rename_i hr0; obtain rfl := hr0
          simp only [Option.some.injEq, Prod.mk.injEq] at h0; obtain ⟨rfl, rfl⟩ := h0
          exact ⟨hrl.1, hn, hιr.trans hkl.symm, fun l hl =>
            (keepOnly_length (hl.trans hkl)).trans (hs.harb _ List.mem_cons_self).symm⟩
        · exact he r0 n0 k0 h0
      have hsd : LOk S N A L W X (env.set r (n, k)) (F.hasPrime d) (F.hasPrime d') (fNames d) (F.letNames d) (F.letNames d')
          (F.letArs d) (F.letArs d') (F.allVars d) (F.allVars d') :=
        ⟨hpa.2, hpb.2, fun s hs' => hs.hnm s (by simp [hs']),
          fun s hs' => by
            obtain ⟨h1, h2⟩ := hs.hln s (by simp [hs'])
            refine ⟨h1, ?_⟩
            rw [amap_find_set, if_neg (fun (e : s = r) => hnd.1 (e ▸ List.mem_append_right _ hs'))]; exact h2,
          (List.nodup_append.1 hnd.2).2.1, fun s hs' => hs.hlb s (by simp [hs']), fun p hp => hs.hara p (by simp [hp]), fun p hp => hs.harb p (by simp [hp]),
          fun x hx => hs.hva x (by simp [hx]), fun x hx => hs.hvb x (by simp [hx])⟩
      obtain ⟨D', hD', iD⟩ := dd_formula hg (env.set r (n, k)) d d' hdd hD he' hsd
      -- the parameters
      let xs := vs.map fun p => N.var p.1
      have hvsX : ∀ p ∈ vs, p.1 ∈ X := fun p hp => hs.hva p.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp)))
      have hndx : xs.Nodup := by
        have h0 : (vs.map (·.1)).Nodup := nodupB_nodup _ hndv
        have : xs = (vs.map (·.1)).map N.var := by simp [xs]
        rw [this]
        refine h0.map_on fun a ha b hb e => hg.var a ?_ b ?_ e
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact hvsX p hp
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb; exact hvsX p hp
      have hCx : ∀ y ∈ C.fv, y ∈ xs := by
        intro y hy
        rw [fvS hg.var hsc.hpa hsc.hva hC] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (isSub_mem hfvc x hx)
        exact List.mem_map.2 ⟨p, hp, rfl⟩
      have hdead : ∀ y ∈ C'.fv, y ∈ keepOnly k xs := by
        intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hCx y (iC.1 hy))
        rw [fvS hg.var hsc.hpb hsc.hvb hC'] at hy
        obtain ⟨x', hx', hxe⟩ := hy
        have hpx : x' = p.1 := hg.var x' (hsc.hvb x' (fv_allVars c' x' hx')) p.1 (hvsX p hp) hxe
        have hkv : k = vs.map fun q => Enftype.isSuppressable e || Enftype.isCausable e ||
            (fv c').any (VarLike.ident · == VarLike.ident q.1) := by rw [← hk]; rfl
        show N.var p.1 ∈ keepOnly k (vs.map fun p => N.var p.1)
        rw [keepOnly_map, hkv, keepOnly_map_self]
        refine List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, rfl⟩
        simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        exact .inr ⟨x', hx', by rw [hpx]⟩
      have hxs' : (keepOnly k vs).map (fun p => N.var p.1) = keepOnly k xs := (keepOnly_map _ k vs).symm
      -- the names
      have h1 : N.ev r ∉ bOld N env := fun ⟨r0, nk, h0, heq⟩ => by
        obtain ⟨hr0L, -⟩ := he r0 nk.1 nk.2 h0
        have := hg.inj r0 (.inl (hg.lA r0 hr0L)) r (.inl hrA) heq
        subst this; rw [hrl.2] at h0; cases h0
      have h2 : N.ev n ∉ bNew N env := fun ⟨r0, n0, k0, h0, heq⟩ => by
        obtain ⟨hr0L, hn0, -, -⟩ := he r0 n0 k0 h0
        have hr0r : r0 ≠ r := fun e => by subst e; rw [hrl.2] at h0; cases h0
        have hm : ∀ s, (s = r ∨ s = ddName r) → s ∈ {s | s ∈ A ∨ ∃ r ∈ L, s = ddName r} := by
          rintro s (rfl | rfl)
          · exact .inl hrA
          · exact .inr ⟨r, hrl.1, rfl⟩
        have hm0 : n0 ∈ {s | s ∈ A ∨ ∃ r ∈ L, s = ddName r} := by
          rcases hn0 with rfl | rfl
          · exact .inl (hg.lA _ hr0L)
          · exact .inr ⟨r0, hr0L, rfl⟩
        have heq' := hg.inj n0 hm0 n (hm n hn) heq
        rcases hn with rfl | rfl <;> rcases hn0 with rfl | rfl
        · exact hr0r heq'
        · exact hg.dA r0 hr0L (heq' ▸ hrA)
        · exact hg.dA r hrl.1 (heq' ▸ hg.lA _ hr0L)
        · exact hr0r (ddName_inj heq')
      have h3 : N.ev r ∈ olds N L := ⟨r, hrl.1, rfl⟩
      have h4 : n = r ∨ (N.ev n ∈ news N W ∧ N.ev n ∉ olds N L) := by
        rcases hn with rfl | rfl
        · exact .inl rfl
        · refine .inr ⟨⟨ddName r, hs.hlb _ List.mem_cons_self, rfl⟩, fun ⟨r0, h0, heq⟩ => hg.dA r hrl.1 ?_⟩
          have := hg.inj r0 (.inl (hg.lA r0 h0)) (ddName r) (.inr ⟨r, hrl.1, rfl⟩) heq
          exact this ▸ hg.lA r0 h0
      refine ⟨_, by simp only [form, hC', hD']; rfl, by simp only [UFormula.fv]; exact iD.1, fun σ₁ σ₂ hI v hv i => ?_⟩
      simp only [UFormula.sat]
      refine iD.2 _ _ (dinv_extend hI hrl.2 h1 h2 h3 h4 fun j ds hl => ?_) v hv i
      rw [hxs']
      exact body_rel iC hI hndx hCx hdead j ds (by rw [hl, hιr]; simp [xs])
    | _ => simp [ddForm] at h
  | env, .agg y op t gs c, f', φ, h, hφ, he, hs => by
    cases f' with
    | agg y' op' t' gs' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ht⟩, rfl⟩, hcc⟩, hs1⟩, hs2⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      have hsc := hs.vars (va' := F.allVars c) (vb' := F.allVars c') (fun x hx => by simp [hx]) (fun x hx => by simp [hx])
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' hcc hC he hsc
      have hfv : C'.fv = C.fv := by
        rw [fvS hg.var hsc.hpb hsc.hvb hC', fvS hg.var hsc.hpa hsc.hva hC]
        ext y; simp only [Set.mem_setOf_eq]
        exact ⟨fun ⟨x, hx, e⟩ => ⟨x, isSub_mem hs2 x hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, isSub_mem hs1 x hx, e⟩⟩
      refine ⟨_, by simp only [form, hC']; rfl, ?_⟩
      rw [show term (S := S) N t' = term N t from (termS_beq hg.dom t t' ht).symm]
      exact dr_agg iC hfv
    | _ => simp [ddForm] at h
  | env, .top ys op ts gs c, f', φ, h, hφ, he, hs => by
    cases f' with
    | top ys' op' ts' gs' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ht⟩, rfl⟩, hcc⟩, hs1⟩, hs2⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      have hsc := hs.vars (va' := F.allVars c) (vb' := F.allVars c') (fun x hx => by simp [hx]) (fun x hx => by simp [hx])
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' hcc hC he hsc
      have hfv : C'.fv = C.fv := by
        rw [fvS hg.var hsc.hpb hsc.hvb hC', fvS hg.var hsc.hpa hsc.hva hC]
        ext y; simp only [Set.mem_setOf_eq]
        exact ⟨fun ⟨x, hx, e⟩ => ⟨x, isSub_mem hs2 x hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, isSub_mem hs1 x hx, e⟩⟩
      refine ⟨_, by simp only [form, hC']; rfl, ?_⟩
      rw [show terms (S := S) N ts' = terms N ts from (termsS_listBeq hg.dom ts ts' ht).symm]
      exact dr_agg iC hfv
    | _ => simp [ddForm] at h
  | env, .neg c, f', φ, h, hφ, he, hs => by
    cases f' with
    | neg c' =>
      simp only [ddForm] at h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he hs
      exact ⟨_, by simp only [form, hC']; rfl, dr_neg iC⟩
    | _ => simp [ddForm] at h
  | env, .exists x c, f', φ, h, hφ, he, hs => by
    cases f' with
    | «exists» x' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he
        (hs.vars (fun y hy => List.mem_cons_of_mem _ hy) (fun y hy => List.mem_cons_of_mem _ hy))
      exact ⟨_, by simp only [form, hC']; rfl, dr_ex _ iC⟩
    | _ => simp [ddForm] at h
  | env, .forall x c, f', φ, h, hφ, he, hs => by
    cases f' with
    | «forall» x' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he
        (hs.vars (fun y hy => List.mem_cons_of_mem _ hy) (fun y hy => List.mem_cons_of_mem _ hy))
      exact ⟨_, by simp only [form, hC']; rfl, dr_neg (dr_ex _ (dr_neg iC))⟩
    | _ => simp [ddForm] at h
  | env, .type c ty, f', φ, h, hφ, he, hs => by
    cases f' with
    | type c' ty' =>
      simp only [ddForm, Bool.and_eq_true] at h
      simp only [form] at hφ
      lunfold hs
      exact dd_formula hg env c c' h.2 hφ he hs
    | _ => simp [ddForm] at h
  | env, .label l c, f', φ, h, hφ, he, hs => by
    cases f' with
    | label l' c' =>
      simp only [ddForm, Bool.and_eq_true] at h
      simp only [form] at hφ
      lunfold hs
      exact dd_formula hg env c c' h.2 hφ he hs
    | _ => simp [ddForm] at h
  | env, .prev itv c, f', φ, h, hφ, he, hs => by
    cases f' with
    | prev itv' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he hs
      exact ⟨_, by simp only [form, hC', hI]; rfl, dr_prev I iC⟩
    | _ => simp [ddForm] at h
  | env, .next itv c, f', φ, h, hφ, he, hs => by
    cases f' with
    | next itv' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he hs
      exact ⟨_, by simp only [form, hC', hI]; rfl, dr_next I iC⟩
    | _ => simp [ddForm] at h
  | env, .once itv c, f', φ, h, hφ, he, hs => by
    cases f' with
    | once itv' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he hs
      exact ⟨_, by simp only [form, hC', hI]; rfl, dr_since I (dr_const (by simp [UFormula.names])) iC⟩
    | _ => simp [ddForm] at h
  | env, .eventually itv c, f', φ, h, hφ, he, hs => by
    cases f' with
    | eventually itv' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he hs
      exact ⟨_, by simp only [form, hC', hI]; rfl, dr_until I (dr_const (by simp [UFormula.names])) iC⟩
    | _ => simp [ddForm] at h
  | env, .historically itv c, f', φ, h, hφ, he, hs => by
    cases f' with
    | historically itv' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he hs
      exact ⟨_, by simp only [form, hC', hI]; rfl,
        dr_neg (dr_since I (dr_const (by simp [UFormula.names])) (dr_neg iC))⟩
    | _ => simp [ddForm] at h
  | env, .always itv c, f', φ, h, hφ, he, hs => by
    cases f' with
    | always itv' c' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h hC he hs
      exact ⟨_, by simp only [form, hC', hI]; rfl,
        dr_neg (dr_until I (dr_const (by simp [UFormula.names])) (dr_neg iC))⟩
    | _ => simp [ddForm] at h
  | env, .imp sd c d, f', φ, h, hφ, he, hs => by
    cases f' with
    | imp sd' c' d' =>
      simp only [ddForm, Bool.and_eq_true] at h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      obtain ⟨D, hD, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h.1.2 hC he hs.left
      obtain ⟨D', hD', iD⟩ := dd_formula hg env d d' h.2 hD he hs.right
      exact ⟨_, by simp only [form, hC', hD']; rfl, dr_neg (dr_and iC (dr_neg iD))⟩
    | _ => simp [ddForm] at h
  | env, .since sd itv c d, f', φ, h, hφ, he, hs => by
    cases f' with
    | since sd' itv' c' d' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨-, rfl⟩, h1⟩, h2⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      obtain ⟨D, hD, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h1 hC he hs.left
      obtain ⟨D', hD', iD⟩ := dd_formula hg env d d' h2 hD he hs.right
      exact ⟨_, by simp only [form, hC', hD', hI]; rfl, dr_since I iC iD⟩
    | _ => simp [ddForm] at h
  | env, .until sd itv c d, f', φ, h, hφ, he, hs => by
    cases f' with
    | «until» sd' itv' c' d' =>
      simp only [ddForm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨-, rfl⟩, h1⟩, h2⟩ := h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      obtain ⟨D, hD, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      lunfold hs
      obtain ⟨C', hC', iC⟩ := dd_formula hg env c c' h1 hC he hs.left
      obtain ⟨D', hD', iD⟩ := dd_formula hg env d d' h2 hD he hs.right
      exact ⟨_, by simp only [form, hC', hD', hI]; rfl, dr_until I iC iD⟩
    | _ => simp [ddForm] at h
  | env, .and sd fs, f', φ, h, hφ, he, hs => by
    cases f' with
    | and sd' fs' =>
      simp only [ddForm, Bool.and_eq_true] at h
      simp only [form] at hφ
      obtain ⟨φs, hφs, rfl⟩ := conj_some (N := N) (S := S) hφ
      lunfold hs
      obtain ⟨ψs, hψs, iψ⟩ := dd_list hg env fs fs' h.2 hφs he hs
      exact ⟨_, conj_of N hψs, dr_conjU iψ⟩
    | _ => simp [ddForm] at h
  | env, .or sd fs, f', φ, h, hφ, he, hs => by
    cases f' with
    | or sd' fs' =>
      simp only [ddForm, Bool.and_eq_true] at h
      simp only [form] at hφ
      obtain ⟨φs, hφs, rfl⟩ := disj_some (N := N) (S := S) hφ
      lunfold hs
      obtain ⟨ψs, hψs, iψ⟩ := dd_list hg env fs fs' h.2 hφs he hs
      exact ⟨_, disj_of N hψs, dr_disjU iψ⟩
    | _ => simp [ddForm] at h

theorem dd_formula (hg : DGlob S N A L W X) : ∀ (env : AMap (String × List Bool)) (f f' : G String)
    {φ : UFormula S.voc}, ddRel env f f' = true → formula N f = some φ → EnvOk (S := S) N L env →
    LOk S N A L W X env (F.hasPrime f) (F.hasPrime f') (fNames f) (F.letNames f) (F.letNames f') (F.letArs f) (F.letArs f')
      (F.allVars f) (F.allVars f') →
    ∃ ψ, formula N f' = some ψ ∧ DR N L W env φ ψ
  | env, .mk f (), .mk f' (), φ, h, hφ, he, hs => dd_form hg env f f' h hφ he hs

theorem dd_list (hg : DGlob S N A L W X) : ∀ (env : AMap (String × List Bool)) (fs fs' : List (G String))
    {φs : List (UFormula S.voc)}, ddRelL env fs fs' = true →
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs → EnvOk (S := S) N L env →
    LOk S N A L W X env (F.hasPrimeL fs) (F.hasPrimeL fs') (fNamesL fs) (F.letNamesL fs) (F.letNamesL fs') (F.letArsL fs)
      (F.letArsL fs') (F.allVarsL fs) (F.allVarsL fs') →
    ∃ ψs, List.Forall₂ (fun f ψ => formula N f = some ψ) fs' ψs ∧ List.Forall₂ (DR N L W env) φs ψs
  | env, [], [], [], _, _, _, _ => ⟨[], .nil, .nil⟩
  | env, f :: fs, f' :: fs', φ :: φs, h, .cons hf hfs, he, hs => by
    simp only [ddRelL, Bool.and_eq_true] at h
    simp only [F.hasPrimeL, fNamesL, F.letNamesL, F.letArsL, F.allVarsL] at hs
    obtain ⟨ψ, hψ, i1⟩ := dd_formula hg env f f' h.1 hf he hs.left
    obtain ⟨ψs, hψs, i2⟩ := dd_list hg env fs fs' h.2 hfs he hs.right
    exact ⟨ψ :: ψs, .cons hψ hψs, .cons i1 i2⟩
  | env, [], _ :: _, _, h, _, _, _ => by simp [ddRelL] at h
  | env, _ :: _, [], _, h, _, _, _ => by simp [ddRelL] at h
  | env, [], [], _ :: _, _, hf, _, _ => by cases hf
  | env, _ :: _, _ :: _, [], _, hf, _, _ => by cases hf
end

end Main

/-! ### The pass -/

section Top
variable {V : Type} {S : EnfflashCore.Sem V}

theorem dom_beq_eq (hfl : ∀ a b : Float, a.toBits = b.toBits → a = b) {a b : Efc.Dom}
    (h : Efc.Dom.beq a b = true) : a = b := by
  cases a <;> cases b <;> simp [Efc.Dom.beq] at h
  · subst h; rfl
  · subst h; rfl
  · rw [hfl _ _ h]

/-- **The renaming drop of dead parameters keeps the meaning** (`dropOk`), on the structures
    without events of the lets' names, before and after. -/
theorem drop_sem {N : Names String V} {X : Set String} (hvar : VarInj N X)
    (hfl : ∀ a b : Float, a.toBits = b.toBits → a = b) {a b : Efc.TyFormula} (h : Efc.dropOk a b = true)
    (haX : ∀ x ∈ F.allVars (F.spec (Efc.erase a)), x ∈ X) (hbX : ∀ x ∈ F.allVars (F.spec (Efc.erase b)), x ∈ X)
    (hinj : EvInj N {s | s ∈ fNames (F.spec (Efc.erase a)) ∨ ∃ r ∈ F.letNames (F.spec (Efc.erase a)), s = ddName r})
    (hara : ∀ p ∈ F.letArs (F.spec (Efc.erase a)), S.voc.ι (N.ev p.1) = p.2)
    (harb : ∀ p ∈ F.letArs (F.spec (Efc.erase b)), S.voc.ι (N.ev p.1) = p.2)
    {φ : UFormula S.voc} (ha : formula (liftN N) a = some φ) :
    ∃ ψ, formula (liftN N) b = some ψ ∧ ψ.fv = φ.fv ∧ ∀ σ0 : Str S.voc.toSignature,
      NoEv σ0 (evs N (F.letNames (F.spec (Efc.erase a)))) → NoEv σ0 (evs N (F.letNames (F.spec (Efc.erase b)))) →
      ∀ v : Val S.voc, v.Covers φ.fv → ∀ i, (ψ.sat σ0 v i ↔ φ.sat σ0 v i) := by
  rw [formula_erase, ← formula_spec] at ha
  change formula N (F.spec (Efc.erase a)) = some φ at ha
  unfold Efc.dropOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, List.contains_iff,
    List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hdd, hsub⟩, hnd⟩, hpa⟩, hpb⟩, hA⟩, hW⟩ := h
  generalize F.spec (Efc.erase a) = a' at *
  generalize hb' : F.spec (Efc.erase b) = b' at *
  have hg : DGlob S N (fNames a') (F.letNames a') (F.letNames b') X :=
    ⟨hinj, hvar, fun r hr => by simpa using (hA r hr).1, fun r hr hm => by
        have := (hA r hr).2; simp [hm] at this,
      fun c d hcd => by rw [dom_beq_eq hfl hcd],
      fun w hw => by
        rcases hW w hw with h1 | ⟨r, hr, e⟩
        · exact .inl (by simpa using h1)
        · exact .inr ⟨r, hr, e.symm⟩⟩
  have hs : LOk S N (fNames a') (F.letNames a') (F.letNames b') X [] (F.hasPrime a') (F.hasPrime b') (fNames a')
      (F.letNames a') (F.letNames b') (F.letArs a') (F.letArs b') (F.allVars a') (F.allVars b') :=
    ⟨hpa, hpb, fun _ hs => hs, fun _ hs => ⟨hs, rfl⟩, nodupB_nodup _ hnd, fun _ hs => hs, hara, harb, haX, hbX⟩
  have he : EnvOk (S := S) N (F.letNames a') [] := fun r n k h0 => by cases h0
  obtain ⟨ψ, hψ, hdr⟩ := dd_formula hg [] a' b' hdd ha he hs
  have hfv : ψ.fv = φ.fv := by
    refine Set.Subset.antisymm hdr.1 ?_
    rw [fvS hvar hpa haX ha, fvS hvar hpb hbX hψ]
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, isSub_mem hsub x hx, rfl⟩
  refine ⟨ψ, ?_, hfv, fun σ0 hno1 hno2 v hv i => ?_⟩
  · rw [← hb'] at hψ
    rw [formula_spec, Efc.erase, ← formula_erase] at hψ; exact hψ
  have hI : DInv N (F.letNames a') (F.letNames b') [] σ0 σ0 :=
    ⟨rfl, fun _ _ _ _ => Iff.rfl, fun i ev ho _ => ⟨fun hev => hno1 i ev hev ho, fun hev => hno1 i ev hev ho⟩,
      fun i ev hn _ hev => hno2 i ev hev hn, fun r n k h0 => by cases h0⟩
  exact hdr.2 σ0 σ0 hI v hv i

end Top

end EnfflashVerified.Front
