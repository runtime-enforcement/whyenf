/-
  **Inlining a let** (`subE`, the `sub` mode of `pullLets`): a let `e(x̄) := a'` whose pulled body
  `a'` is one event of variables and constants with exactly the parameters as variables, used with
  variables and constants only, means the same as its body substituted at each use
  (`inline_rel`), on a structure without events of the let's name.
-/
import Proof.Front.PullSem

namespace EnfflashVerified.Front
open Paper Logic Efc

set_option linter.unusedSectionVars false

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

/-! ### `VMap.ofListExn` and `substOf` -/

section
variable {α : Type}

theorem find_set' (m : VMap ν α) (k k' : ν) (a : α) :
    (m.set k a).find k' = if (k == k') = true then some a else m.find k' := by
  simp only [VMap.set, VMap.find, List.find?_cons]
  by_cases h : (k == k') = true
  · simp [h]
  · simp only [h, if_false, Bool.false_eq_true]
    congr 1
    have h' : k ≠ k' := fun e => h (by simp [e])
    induction m with
    | nil => rfl
    | cons p m ih =>
      by_cases hp : p.1 = k
      · have : p.1 ≠ k' := fun e => h' (hp ▸ e)
        simp [List.filter_cons, hp, this, ih, List.find?_cons, h']
      · by_cases hp' : p.1 = k'
        · have : (p.1 != k) = true := by simp [hp]
          rw [List.filter_cons, if_pos this, List.find?_cons]; simp [hp']
        · have : (p.1 != k) = true := by simp [hp]
          simp [List.filter_cons, this, hp', List.find?_cons, ih]

/-- One step of `VMap.ofListExn`. -/
def olStep (m : VMap ν α) (p : ν × α) : Except String (VMap ν α) :=
  if (m.find p.1).isSome then .error "Map.of_alist_exn: duplicate key" else .ok (m.set p.1 p.2)

theorem ofList_keep : ∀ (kvs : List (ν × α)) (m1 m : VMap ν α), kvs.foldlM olStep m1 = .ok m →
    ∀ k', (m1.find k').isSome → (∀ p ∈ kvs, p.1 ≠ k') ∧ m.find k' = m1.find k'
  | [], m1, m, h, k', _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨by simp, rfl⟩
  | q :: kvs, m1, m, h, k', hk' => by
    simp only [List.foldlM_cons, bind, Except.bind, olStep] at h
    by_cases hq : (m1.find q.1).isSome = true
    · simp [hq] at h
    · simp only [hq, Bool.false_eq_true, if_false] at h
      have hne : q.1 ≠ k' := fun e => hq (e ▸ hk')
      have hne' : (q.1 == k') = false := by simpa using hne
      have hk'' : ((m1.set q.1 q.2).find k').isSome := by rw [find_set']; simp [hne', hk']
      obtain ⟨a1, a2⟩ := ofList_keep kvs _ m h k' hk''
      refine ⟨fun p hp => ?_, by rw [a2, find_set']; simp [hne']⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hne
      · exact a1 p hp

theorem ofList_fold : ∀ (kvs : List (ν × α)) (m0 m : VMap ν α), kvs.foldlM olStep m0 = .ok m →
    (∀ p ∈ kvs, m.find p.1 = some p.2) ∧ (kvs.map (·.1)).Nodup
  | [], m0, m, h => by simp
  | (k, a) :: kvs, m0, m, h => by
    have h0 := h
    simp only [List.foldlM_cons, bind, Except.bind, olStep] at h
    by_cases hk : (m0.find k).isSome = true
    · simp [hk] at h
    · simp only [hk, Bool.false_eq_true, if_false] at h
      obtain ⟨h1, h2⟩ := ofList_fold kvs _ m h
      have hself : ((m0.set k a).find k).isSome := by rw [find_set']; simp
      obtain ⟨k1, k2⟩ := ofList_keep kvs _ m h k hself
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · rw [k2, find_set']; simp
        · exact h1 p hp
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => by
          obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
          exact k1 p hp he, h2⟩
end

theorem substOf_spec {xs : List ν} {ts : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)}
    (h : substOf xs ts = .ok m) :
    xs.length = ts.length ∧ xs.Nodup ∧ ∀ p ∈ xs.zip ts, m.find p.1 = some p.2 := by
  simp only [substOf, zipExn, bind, Except.bind] at h
  by_cases hl : (xs.length == ts.length) = true
  · simp only [hl, if_true] at h
    obtain ⟨h1, h2⟩ := ofList_fold (xs.zip ts) [] m (by simp only [VMap.ofListExn] at h; exact h)
    have hl' : xs.length = ts.length := by simpa using hl
    refine ⟨hl', ?_, h1⟩
    rwa [List.map_fst_zip (le_of_eq hl')] at h2
  · simp [hl] at h

/-! ### Terms that are variables or constants -/

theorem terms_cons (t : Efc.Term ν) (ts : List (Efc.Term ν)) :
    terms (S := S) N (t :: ts) = term N t :: terms N ts := rfl

theorem evalList_iff (v : Val S.voc) : ∀ (ts : List (Efc.Term ν)) (ds : List V),
    Paper.Term.evalList v (terms (S := S) N ts) = some ds ↔
      List.Forall₂ (fun t d => Paper.Term.eval v (term (S := S) N t) = some d) ts ds
  | [], ds => by cases ds <;> simp [terms, Paper.Term.evalList]
  | t :: ts, ds => by
    rw [terms_cons]
    simp only [Paper.Term.evalList, bind, Option.bind_eq_some_iff, pure]
    cases ds with
    | nil => simp
    | cons d ds =>
      rw [List.forall₂_cons, ← evalList_iff v ts ds]
      constructor
      · rintro ⟨d', h1, ds', h2, h3⟩; simp only [Option.some.injEq, List.cons.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨d, h1, ds, h2, rfl⟩

theorem eval_atom {t : Efc.Term ν} (ht : Term.isAtom t = true) {v : Val S.voc}
    (hv : v.Covers (term (S := S) N t).vars) : ∃ d, Paper.Term.eval v (term (S := S) N t) = some d := by
  cases t with
  | var x =>
    have := hv (N.var x) (by simp [term, Paper.Term.vars])
    simp only [term, Paper.Term.eval]
    exact Option.isSome_iff_exists.1 this
  | const c => exact ⟨_, rfl⟩
  | app => simp [Term.isAtom] at ht

theorem varsList_cons' (t : Efc.Term ν) (ts : List (Efc.Term ν)) :
    Paper.Term.varsList (terms (S := S) N (t :: ts)) = (term (S := S) N t).vars ∪ Paper.Term.varsList (terms (S := S) N ts) := rfl

theorem evalList_atoms {v : Val S.voc} : ∀ {ts : List (Efc.Term ν)}, ts.all Term.isAtom = true →
    v.Covers (Paper.Term.varsList (terms (S := S) N ts)) →
    ∃ ds, List.Forall₂ (fun t d => Paper.Term.eval v (term (S := S) N t) = some d) ts ds
  | [], _, _ => ⟨[], .nil⟩
  | t :: ts, h, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [varsList_cons'] at hv
    obtain ⟨d, hd⟩ := eval_atom h.1 (fun x hx => hv x (.inl hx))
    obtain ⟨ds, hds⟩ := evalList_atoms h.2 (fun x hx => hv x (.inr hx))
    exact ⟨d :: ds, .cons hd hds⟩

theorem arOkL_all {FA : List (String × Nat)} : ∀ {us : List (Efc.Term ν)}, us.all (Term.arOk FA) = true →
    Term.arOkL FA us = true
  | [], _ => rfl
  | u :: us, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Term.arOkL, h.1, arOkL_all h.2, Bool.and_self]

section Ar
variable {FA : List (String × Nat)} (hFA : ∀ p ∈ FA, S.voc.ιF (N.fn p.1) = p.2) {v : Val S.voc}
include hFA

mutual
/-- A term whose applications have their functions' arities is defined where its variables are. -/
theorem eval_arOk : ∀ (t : Efc.Term ν), Term.arOk FA t = true → v.Covers (term (S := S) N t).vars →
    ∃ d, Paper.Term.eval v (term (S := S) N t) = some d
  | .var x, _, hv => eval_atom rfl hv
  | .const c, _, _ => ⟨_, rfl⟩
  | .app f us, ht, hv => by
    simp only [Term.arOk, Bool.and_eq_true, List.contains_iff_mem] at ht
    obtain ⟨ds, hds⟩ := evalList_arOk us ht.2 (by simpa [term, Paper.Term.vars] using hv)
    have hev := (evalList_iff v us ds).2 hds
    have hl : ds.length = S.voc.ιF (N.fn f) := by rw [hFA _ ht.1, ← hds.length_eq]
    simp only [term, Paper.Term.eval, hev, Option.bind_eq_bind, Option.bind_some, toVec, hl, dite_true]
    exact ⟨_, rfl⟩

theorem evalList_arOk : ∀ (us : List (Efc.Term ν)), Term.arOkL FA us = true →
    v.Covers (Paper.Term.varsList (terms (S := S) N us)) →
    ∃ ds, List.Forall₂ (fun t d => Paper.Term.eval v (term (S := S) N t) = some d) us ds
  | [], _, _ => ⟨[], .nil⟩
  | u :: us, h, hv => by
    simp only [Term.arOkL, Bool.and_eq_true] at h
    rw [varsList_cons'] at hv
    obtain ⟨d, hd⟩ := eval_arOk u h.1 (fun x hx => hv x (.inl hx))
    obtain ⟨ds, hds⟩ := evalList_arOk us h.2 (fun x hx => hv x (.inr hx))
    exact ⟨d :: ds, .cons hd hds⟩
end
end Ar

/-- `v'` gives each parameter the value under `v` of its argument. -/
def ArgsAt (N : Names ν V) (xs : List ν) (ts : List (Efc.Term ν)) (v v' : Val S.voc) : Prop :=
  ∀ p ∈ xs.zip ts, v' (N.var p.1) = Paper.Term.eval v (term (S := S) N p.2)

theorem subst_atom {xs : List ν} {ts : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)} (hm : substOf xs ts = .ok m)
    {v v' : Val S.voc} (hR : ArgsAt N xs ts v v') {u : Efc.Term ν} (hu : Term.isAtom u = true)
    (hux : ∀ x ∈ Term.fvList [u], x ∈ xs) :
    Paper.Term.eval v (term (S := S) N (u.subst m)) = Paper.Term.eval v' (term (S := S) N u) := by
  obtain ⟨hl, -, hf⟩ := substOf_spec hm
  cases u with
  | var x =>
    have hx : x ∈ xs := hux x (by simp [Term.fvList])
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hp : (xs[j], ts[j]'(hl ▸ hj)) ∈ xs.zip ts := by
      have := List.getElem_mem (l := xs.zip ts) (n := j) (by simp [hl ▸ hj, hl])
      simpa using this
    have h1 := hf _ hp
    simp only [Efc.Term.subst, h1, Option.getD_some]
    show _ = v' (N.var xs[j]); exact (hR _ hp).symm
  | const c => simp [Efc.Term.subst, term, Paper.Term.eval]
  | app => simp [Term.isAtom] at hu

theorem subst_atoms {xs : List ν} {ts : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)} (hm : substOf xs ts = .ok m)
    {v v' : Val S.voc} (hR : ArgsAt N xs ts v v') : ∀ {us : List (Efc.Term ν)}, us.all Term.isAtom = true →
    (∀ x ∈ Term.fvList us, x ∈ xs) →
    Paper.Term.evalList v (terms (S := S) N (us.map (·.subst m))) = Paper.Term.evalList v' (terms (S := S) N us)
  | [], _, _ => rfl
  | u :: us, h, hux => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, terms_cons, terms_cons]
    simp only [Paper.Term.evalList]
    rw [subst_atom hm hR h.1 (fun x hx => hux x (by rw [fvList_cons]; exact List.mem_append_left _ hx)),
      subst_atoms hm hR h.2 (fun x hx => hux x (by rw [fvList_cons]; exact List.mem_append_right _ hx))]

/-- From the arguments' values: `v'` at the parameters. -/
theorem argsAt_of : ∀ {xs : List ν} {ts : List (Efc.Term ν)} {ds : List V} {v v' : Val S.voc},
    xs.length = ts.length → List.Forall₂ (fun t d => Paper.Term.eval v (term (S := S) N t) = some d) ts ds →
    (xs.map N.var).map v' = ds.map some → ArgsAt N xs ts v v'
  | [], _, _, _, _, _, _, _ => by intro p hp; simp at hp
  | x :: xs, t :: ts, d :: ds, v, v', hl, .cons h1 h2, hm => by
    simp only [List.map_cons, List.cons.injEq] at hm
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only; rw [hm.1, h1]
    · exact argsAt_of (by simpa using hl) h2 hm.2 p hp
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl

theorem map_of_argsAt : ∀ {xs : List ν} {ts : List (Efc.Term ν)} {ds : List V} {v v' : Val S.voc},
    xs.length = ts.length → List.Forall₂ (fun t d => Paper.Term.eval v (term (S := S) N t) = some d) ts ds →
    ArgsAt N xs ts v v' → (xs.map N.var).map v' = ds.map some
  | [], [], [], _, _, _, .nil, _ => rfl
  | x :: xs, t :: ts, d :: ds, v, v', hl, .cons h1 h2, hR => by
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, map_of_argsAt (by simpa using hl) h2 (fun p hp => hR p (by simp [hp]))⟩
    rw [hR (x, t) (by simp), h1]
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl

/-- A valuation with the arguments' values at the parameters. -/
def argsVal (N : Names ν V) (xs : List ν) (ts : List (Efc.Term ν)) (v : Val S.voc) : Val S.voc := fun y =>
  ((xs.zip ts).find? (fun p => N.var p.1 == y)).bind fun p => Paper.Term.eval v (term (S := S) N p.2)

theorem argsAt_val {xs : List ν} {ts : List (Efc.Term ν)} (hl : xs.length = ts.length) (hnd : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, N.var x = N.var y → x = y) (v : Val S.voc) :
    ArgsAt N xs ts v (argsVal N xs ts v) := by
  intro p hp
  simp only [argsVal]
  have hfind : ((xs.zip ts).find? (fun q => N.var q.1 == N.var p.1)).isSome := by
    rw [List.find?_isSome]; exact ⟨p, hp, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hfind
  have hqm := List.mem_of_find?_eq_some hq
  have hqe := List.find?_some hq
  simp only [beq_iff_eq] at hqe
  have hq1 : q.1 = p.1 := hinj _ (List.of_mem_zip hqm).1 _ (List.of_mem_zip hp).1 hqe
  have hnd' : ((xs.zip ts).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (le_of_eq hl)]; exact hnd
  have : q = p := List.inj_on_of_nodup_map hnd' hqm hp hq1
  rw [hq, this]; rfl

theorem mem_zip_left {α β : Type} : ∀ {xs : List α} {ts : List β} {x : α}, x ∈ xs → xs.length = ts.length →
    ∃ t, (x, t) ∈ xs.zip ts
  | [], _, _, h, _ => by simp at h
  | a :: xs, t :: ts, x, h, hl => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨t, by simp⟩
    · obtain ⟨t', ht'⟩ := mem_zip_left h (by simpa using hl); exact ⟨t', by simp [ht']⟩
  | _ :: _, [], _, _, hl => by simp at hl

theorem mem_zip_right {α β : Type} : ∀ {xs : List α} {ts : List β} {t : β}, t ∈ ts → xs.length = ts.length →
    ∃ x, (x, t) ∈ xs.zip ts
  | _, [], _, h, _ => by simp at h
  | a :: xs, u :: ts, t, h, hl => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, by simp⟩
    · obtain ⟨x', hx'⟩ := mem_zip_right h (by simpa using hl); exact ⟨x', by simp [hx']⟩
  | [], _ :: _, _, _, hl => by simp at hl

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ a ∈ l, ∃ b, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons h1 h2, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, h1⟩
    · exact forall₂_mem_left h2 a h

theorem mem_varsList' {y : Aeneas.Std.U32} : ∀ (ts : List (Efc.Term ν)),
    y ∈ Paper.Term.varsList (terms (S := S) N ts) ↔ ∃ t ∈ ts, y ∈ (term (S := S) N t).vars
  | [] => by simp [terms, Paper.Term.varsList]
  | t :: ts => by
    rw [varsList_cons', Set.mem_union, mem_varsList' ts]; simp

theorem mem_fvList_atoms {x : ν} : ∀ {us : List (Efc.Term ν)}, us.all Term.isAtom = true →
    (x ∈ Term.fvList us ↔ Efc.Term.var x ∈ us)
  | [], _ => by simp [Term.fvList]
  | u :: us, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [fvList_cons, List.mem_append, mem_fvList_atoms h.2, List.mem_cons]
    cases u with
    | var z => simp [Term.fvList, eq_comm]
    | const c => simp [Term.fvList]
    | app => simp [Term.isAtom] at h

/-- **The free variables of a use**: those of its arguments, as every parameter occurs in the body. -/
theorem fv_atom {xs : List ν} {us ts : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)} (hm : substOf xs ts = .ok m)
    (hus : us.all Term.isAtom = true) (hux : ∀ x ∈ Term.fvList us, x ∈ xs) (hxu : ∀ x ∈ xs, x ∈ Term.fvList us) :
    Paper.Term.varsList (terms (S := S) N (us.map (·.subst m))) = Paper.Term.varsList (terms (S := S) N ts) := by
  obtain ⟨hl, -, hf⟩ := substOf_spec hm
  ext y; rw [mem_varsList', mem_varsList']
  constructor
  · rintro ⟨u', hu', hy⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
    have hua : Term.isAtom u = true := List.all_eq_true.1 hus u hu
    cases u with
    | var x =>
      have hx : x ∈ xs := hux x ((mem_fvList_atoms hus).2 hu)
      obtain ⟨t, ht⟩ := mem_zip_left hx hl
      have := hf _ ht
      simp only [Efc.Term.subst, this, Option.getD_some] at hy
      exact ⟨t, (List.of_mem_zip ht).2, hy⟩
    | const c => simp [Efc.Term.subst, term, Paper.Term.vars] at hy
    | app => simp [Term.isAtom] at hua
  · rintro ⟨t, ht, hy⟩
    obtain ⟨x, hx⟩ := mem_zip_right ht hl
    have hxu' := (mem_fvList_atoms hus).1 (hxu x (List.of_mem_zip hx).1)
    refine ⟨(Efc.Term.var x).subst m, List.mem_map_of_mem hxu', ?_⟩
    simp only [Efc.Term.subst, hf _ hx, Option.getD_some]; exact hy

/-- **A use of the inlined let**: the body with the arguments for the parameters, on a structure
    whose events of the let's name are those of the body (`hE`). -/
theorem atom_rel {σ₁ σ₂ : Str S.voc.toSignature} {E R0 : Aeneas.Std.U32} {xs : List ν}
    {us ts : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)}
    (hm : substOf xs ts = .ok m) (hts : ts.all Term.isAtom = true) (hus : us.all Term.isAtom = true)
    (hux : ∀ x ∈ Term.fvList us, x ∈ xs) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, N.var x = N.var y → x = y)
    (hι : S.voc.ι E = xs.length)
    (hE : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = E → (ev ∈ σ₁.D i ↔
      ∃ v' : Val S.voc, v'.Covers (Paper.Term.varsList (terms (S := S) N us)) ∧ (xs.map N.var).map v' = ev.args.map some ∧
        (UFormula.pred R0 (terms (S := S) N us)).sat σ₂ v' i)) :
    Rel σ₂ σ₁ (.pred E (terms (S := S) N ts)) (.pred R0 (terms (S := S) N (us.map (·.subst m)))) := by
  intro v hv i
  obtain ⟨hl, hnd, -⟩ := substOf_spec hm
  obtain ⟨ds, hds⟩ := evalList_atoms hts hv
  have hR := argsAt_val hl hnd hinj v
  have hmap := map_of_argsAt hl hds hR
  have hdsl : ds.length = xs.length := by rw [← hds.length_eq, hl]
  simp only [UFormula.sat]
  constructor
  · rintro ⟨cs, hcs, ev, hev, hee, hea⟩
    rw [subst_atoms hm hR hus hux] at hcs
    have hcov : (argsVal N xs ts v).Covers (Paper.Term.varsList (terms (S := S) N us)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := terms_efv us y hy
      obtain ⟨t, ht⟩ := mem_zip_left (hux x hx) hl
      rw [hR _ ht]
      obtain ⟨d, hd⟩ := forall₂_mem_left hds t (List.of_mem_zip ht).2
      simp [hd]
    refine ⟨ds, (evalList_iff v ts ds).2 hds, ⟨E, ds, by rw [hdsl, hι]⟩,
      (hE i _ rfl).2 ⟨_, hcov, hmap, cs, hcs, ev, hev, hee, hea⟩, rfl, rfl⟩
  · rintro ⟨ds', hds', ev, hev, hee, hea⟩
    obtain ⟨v', -, hmap', cs, hcs, ev2, hev2, hee2, hea2⟩ := (hE i ev hee).1 hev
    have hdd : ds' = ds := by
      rw [(evalList_iff v ts ds).2 hds] at hds'; exact (Option.some.inj hds').symm
    rw [hea, hdd] at hmap'
    have hR' := argsAt_of hl hds hmap'
    rw [← subst_atoms hm hR' hus hux] at hcs
    exact ⟨cs, hcs, ev2, hev2, hee2, hea2⟩

/-! ### The relation between a formula and its inlined version -/

section Inl
variable {Voc : Vocabulary} (E : Voc.ℰ) (xs : List Voc.𝕍) (A : UFormula Voc) (G : Set Voc.ℰ)

/-- `σ₁` (with the let) and `σ₂` (without it) agree on the names `G`, and the events of the
    let's name `E` on `σ₁` are those of its body `A` on `σ₂`. -/
def Inv (σ₁ σ₂ : Str Voc.toSignature) : Prop :=
  σ₁.τ = σ₂.τ ∧ (∀ i (ev : Paper.Event Voc.toSignature), ev.e ∈ G → (ev ∈ σ₁.D i ↔ ev ∈ σ₂.D i)) ∧
  ∀ i (ev : Paper.Event Voc.toSignature), ev.e = E →
    (ev ∈ σ₁.D i ↔ ∃ v' : Val Voc, v'.Covers A.fv ∧ xs.map v' = ev.args.map some ∧ A.sat σ₂ v' i)

/-- `B₁` is `B` with the let inlined. -/
def InlR (B B1 : UFormula Voc) : Prop :=
  B1.fv = B.fv ∧ ∀ σ₁ σ₂, Inv E xs A G σ₁ σ₂ → Rel σ₂ σ₁ B B1

variable {E xs A G}

theorem inl_refl {B : UFormula Voc} (hB : B.names ⊆ G) : InlR E xs A G B B :=
  ⟨rfl, fun σ₁ σ₂ h v _ i => (sat_agree B σ₁ σ₂ G h.1 h.2.1 hB v i).symm⟩

theorem inl_neg {B B1 : UFormula Voc} (h : InlR E xs A G B B1) : InlR E xs A G (.neg B) (.neg B1) :=
  ⟨by simp only [UFormula.fv, h.1], fun σ₁ σ₂ hI => rel_neg (h.2 σ₁ σ₂ hI)⟩

theorem inl_and {B B1 C C1 : UFormula Voc} (h : InlR E xs A G B B1) (h' : InlR E xs A G C C1) :
    InlR E xs A G (.and B C) (.and B1 C1) :=
  ⟨by simp only [UFormula.fv, h.1, h'.1], fun σ₁ σ₂ hI => rel_and (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem inl_ex (x : Voc.𝕍) {B B1 : UFormula Voc} (h : InlR E xs A G B B1) : InlR E xs A G (.ex x B) (.ex x B1) :=
  ⟨by simp only [UFormula.fv, h.1], fun σ₁ σ₂ hI => rel_ex x (h.2 σ₁ σ₂ hI)⟩

theorem inl_next (I : Paper.Interval) {B B1 : UFormula Voc} (h : InlR E xs A G B B1) :
    InlR E xs A G (.next I B) (.next I B1) :=
  ⟨by simp only [UFormula.fv, h.1], fun σ₁ σ₂ hI => rel_next hI.1.symm (h.2 σ₁ σ₂ hI)⟩

theorem inl_prev (I : Paper.Interval) {B B1 : UFormula Voc} (h : InlR E xs A G B B1) :
    InlR E xs A G (.prev I B) (.prev I B1) :=
  ⟨by simp only [UFormula.fv, h.1], fun σ₁ σ₂ hI => rel_prev hI.1.symm (h.2 σ₁ σ₂ hI)⟩

theorem inl_since (I : Paper.Interval) {B B1 C C1 : UFormula Voc} (h : InlR E xs A G B B1) (h' : InlR E xs A G C C1) :
    InlR E xs A G (.since I B C) (.since I B1 C1) :=
  ⟨by simp only [UFormula.fv, h.1, h'.1], fun σ₁ σ₂ hI => rel_since hI.1.symm (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem inl_until (I : Paper.Interval) {B B1 C C1 : UFormula Voc} (h : InlR E xs A G B B1) (h' : InlR E xs A G C C1) :
    InlR E xs A G (.«until» I B C) (.«until» I B1 C1) :=
  ⟨by simp only [UFormula.fv, h.1, h'.1], fun σ₁ σ₂ hI => rel_until hI.1.symm (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem inl_agg {ys : List Voc.𝕍} {ω : Voc.Ω} {ss : List (Paper.Term Voc)} {gs : List Voc.𝕍} {B B1 : UFormula Voc}
    (h : InlR E xs A G B B1) : InlR E xs A G (.agg ys ω ss gs B) (.agg ys ω ss gs B1) :=
  ⟨rfl, fun σ₁ σ₂ hI => rel_agg (h.2 σ₁ σ₂ hI) h.1⟩

/-- An inner let, of a name of `G` that the body `A` does not read. -/
theorem inl_letin (hEG : E ∉ G) {R : Voc.ℰ} (hR : R ∈ G) (hRA : R ∉ A.names) (ys : List Voc.𝕍)
    {C C1 D D1 : UFormula Voc} (hC : InlR E xs A G C C1) (hD : InlR E xs A G D D1) :
    InlR E xs A G (.letin R ys C D) (.letin R ys C1 D1) := by
  refine ⟨by simp only [UFormula.fv, hD.1], fun σ₁ σ₂ hI v hv i => ?_⟩
  simp only [UFormula.sat]
  refine hD.2 (σ₁.extend R ys C.fv fun v' j => C.sat σ₁ v' j) (σ₂.extend R ys C1.fv fun v' j => C1.sat σ₂ v' j)
    ⟨hI.1, fun j ev he => ?_, fun j ev he => ?_⟩ v hv i
  · simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, hC.1]
    rw [hI.2.1 j ev he]
    refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun v' => ?_))
    constructor
    · rintro ⟨hc, hm, hs⟩; exact ⟨hc, hm, (hC.2 σ₁ σ₂ hI v' hc j).2 hs⟩
    · rintro ⟨hc, hm, hs⟩; exact ⟨hc, hm, (hC.2 σ₁ σ₂ hI v' hc j).1 hs⟩
  · have hRE : ev.e ≠ R := fun h => hEG (he ▸ h ▸ hR)
    simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, hRE, false_and, or_false]
    rw [hI.2.2 j ev he]
    refine exists_congr fun v' => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    refine sat_agree A σ₂ (σ₂.extend R ys C1.fv fun v' j => C1.sat σ₂ v' j) A.names rfl
      (fun k ev' he' => ?_) subset_rfl v' j
    have : ev'.e ≠ R := fun h => hRA (h ▸ he')
    simp [Str.extend, this]

end Inl

/-! ### `subE` on the formula -/

theorem bind_ok' {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : x.bind k = .ok b) : ∃ v, x = .ok v ∧ k v = .ok b := by
  cases x with
  | error => simp [Except.bind] at h
  | ok v => exact ⟨v, rfl, h⟩

theorem bsome {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : x.bind f = some b) :
    ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff.1 h

/-- What `inline_rel` needs of a part of the formula: no `pred'`/`flet'`, the let not bound again,
    the other names in `G`, and its lets not named as the body's event. -/
structure SubOk (N : Names ν V) (e r0 : String) (G : Set Aeneas.Std.U32) (p : Bool) (fe ln : List String) : Prop where
  prime : p = false
  le : e ∉ ln
  fg : ∀ s ∈ fe, s ≠ e → N.ev s ∈ G
  lg : ∀ s ∈ ln, N.ev s ∈ G ∧ N.ev s ≠ N.ev r0

namespace SubOk
variable {e r0 : String} {G : Set Aeneas.Std.U32}

theorem left {a b : Bool} {x y u w : List String} (h : SubOk N e r0 G (a || b) (x ++ y) (u ++ w)) :
    SubOk N e r0 G a x u :=
  ⟨by have := h.prime; simp at this; exact this.1, fun hm => h.le (List.mem_append_left _ hm),
    fun s hs => h.fg s (List.mem_append_left _ hs), fun s hs => h.lg s (List.mem_append_left _ hs)⟩

theorem right {a b : Bool} {x y u w : List String} (h : SubOk N e r0 G (a || b) (x ++ y) (u ++ w)) :
    SubOk N e r0 G b y w :=
  ⟨by have := h.prime; simp at this; exact this.2, fun hm => h.le (List.mem_append_right _ hm),
    fun s hs => h.fg s (List.mem_append_right _ hs), fun s hs => h.lg s (List.mem_append_right _ hs)⟩
end SubOk

section Sub
variable (N) (e : String) (xs : List ν) (r0 : String) (us : List (Efc.Term ν)) (G : Set Aeneas.Std.U32)

/-- The facts on the inlined let and its body that hold everywhere. -/
structure Glob : Prop where
  hus : us.all Term.isAtom = true
  hux : ∀ x ∈ Term.fvList us, x ∈ xs
  hxu : ∀ x ∈ xs, x ∈ Term.fvList us
  hinj : ∀ x ∈ xs, ∀ y ∈ xs, N.var x = N.var y → x = y
  hι : S.voc.ι (N.ev e) = xs.length
  hEG : N.ev e ∉ G

/-- The relation for this let. -/
abbrev IR (φ ψ : UFormula S.voc) : Prop :=
  InlR (N.ev e) (xs.map N.var) (UFormula.pred (N.ev r0) (terms (S := S) N us)) G φ ψ

variable {N e xs r0 us G}

theorem inl_conjU : ∀ {φs ψs : List (UFormula S.voc)}, List.Forall₂ (IR N e xs r0 us G) φs ψs →
    IR N e xs r0 us G (conjU φs) (conjU ψs)
  | [], [], _ => inl_refl (by simp [conjU, disjU, UFormula.names])
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => inl_and h (inl_conjU hs)
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

theorem inl_disjU : ∀ {φs ψs : List (UFormula S.voc)}, List.Forall₂ (IR N e xs r0 us G) φs ψs →
    IR N e xs r0 us G (disjU φs) (disjU ψs)
  | [], [], _ => inl_refl (by simp [conjU, disjU, UFormula.names])
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => inl_neg (inl_and (inl_neg h) (inl_neg (inl_disjU hs)))
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

end Sub

section Sub2
variable {N : Names ν V} {e : String} {xs : List ν} {r0 : String} {us : List (Efc.Term ν)} {G : Set Aeneas.Std.U32}

/-- The atom cases (`⊤`, `⊥`, `t = c`): nothing to inline. -/
theorem sub_const {f : Form ν Unit} {φ : UFormula S.voc} (hφ : form N f = some φ) (hn : φ.names = ∅) :
    ∃ ψ, formula N (.mk f ()) = some ψ ∧ IR N e xs r0 us G φ ψ :=
  ⟨φ, hφ, inl_refl (by rw [hn]; exact Set.empty_subset _)⟩

mutual
theorem sub_form (hg : Glob (S := S) N e xs us G) (i0 : Unit) : ∀ (f : Form ν Unit) (i : Unit) {b1 : Efc.G ν}
    {φ : UFormula S.voc}, subE e xs (.mk (.pred r0 us) i0) (.mk f i) = .ok b1 → form N f = some φ →
    SubOk N e r0 G (F.hasPrime (.mk f i)) (F.freeEv (.mk f i)) (F.letNames (.mk f i)) →
    ∃ ψ, formula N b1 = some ψ ∧ IR N e xs r0 us G φ ψ
  | .TT, i, b1, φ, h, hφ, _ => by
    simp only [subE, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.some.injEq] at hφ; subst hφ
    exact ⟨_, rfl, inl_refl (by simp [UFormula.names])⟩
  | .FF, i, b1, φ, h, hφ, _ => by
    simp only [subE, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.some.injEq] at hφ; subst hφ
    exact ⟨_, rfl, inl_refl (by simp [UFormula.names, UFormula.bot])⟩
  | .eqConst t c, i, b1, φ, h, hφ, _ => by
    simp only [subE, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.some.injEq] at hφ; subst hφ
    exact ⟨_, rfl, inl_refl (by simp [UFormula.names])⟩
  | .pred r ts, i, b1, φ, h, hφ, hs => by
    simp only [form, Option.some.injEq] at hφ; subst hφ
    simp only [subE, bind, pure] at h
    by_cases hr : r = e
    · subst hr
      simp only [beq_self_eq_true, if_true] at h
      obtain ⟨fm, hfm, h⟩ := bind_ok' h
      simp only [Except.pure, Except.ok.injEq] at h; subst h
      unfold subAtom at hfm
      by_cases hts : ts.all Term.isAtom = true
      · simp only [hts, if_true, bind, pure] at hfm
        obtain ⟨m, hm, hfm⟩ := bind_ok' hfm
        obtain ⟨a1, ha1, hfm⟩ := bind_ok' hfm
        simp only [Except.pure, Except.ok.injEq] at hfm; subst hfm
        simp only [subst, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at ha1; subst ha1
        refine ⟨_, rfl, ⟨?_, fun σ₁ σ₂ hI => atom_rel hm hts hg.hus hg.hux hg.hinj hg.hι hI.2.2⟩⟩
        simp only [UFormula.fv]; exact fv_atom hm hg.hus hg.hux hg.hxu
      · simp [hts, throw, throwThe, MonadExceptOf.throw] at hfm
    · have hr' : (r == e) = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, if_false, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
      refine ⟨_, rfl, inl_refl ?_⟩
      intro x hx; simp only [UFormula.names, Set.mem_singleton_iff] at hx; subst hx
      exact hs.fg r (by simp [F.freeEv, Form.freeEv]) hr
  | .pred' _ _ _, i, b1, φ, h, hφ, hs => by have := hs.prime; simp [F.hasPrime, Form.hasPrime] at this
  | .flet' _ _ _ _ _, i, b1, φ, h, hφ, hs => by have := hs.prime; simp [F.hasPrime, Form.hasPrime] at this
  | .flet r ty vs c d, i, b1, φ, h, hφ, hs => by
    have hre : r ≠ e := fun hh => hs.le (by simp [F.letNames, Form.letNames, hh])
    simp only [subE, bind, pure] at h
    simp only [show (r == e) = false from by simpa using hre, Bool.false_eq_true, if_false] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨d1, hd1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    have hp := hs.prime
    simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
    have hsc : SubOk N e r0 G (F.hasPrime c) (F.freeEv c) (F.letNames c) :=
      ⟨hp.1, fun hm => hs.le (by simp [F.letNames, Form.letNames, hm]),
        fun s hs' hse => hs.fg s (by simp [F.freeEv, Form.freeEv, hs']) hse,
        fun s hs' => hs.lg s (by simp [F.letNames, Form.letNames, hs'])⟩
    have hsd : SubOk N e r0 G (F.hasPrime d) (F.freeEv d) (F.letNames d) :=
      ⟨hp.2, fun hm => hs.le (by simp [F.letNames, Form.letNames, hm]),
        fun s hs' hse => by
          by_cases hsr : s = r
          · subst hsr; exact (hs.lg s (by simp [F.letNames, Form.letNames])).1
          · exact hs.fg s (by simp [F.freeEv, Form.freeEv, hs', hsr]) hse,
        fun s hs' => hs.lg s (by simp [F.letNames, Form.letNames, hs'])⟩
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hsc
    obtain ⟨D1, hD1, iD⟩ := sub_formula hg i0 d hd1 hD hsd
    have hrl := hs.lg r (by simp [F.letNames, Form.letNames])
    refine ⟨_, by simp only [formula, form, hC1, hD1]; rfl, inl_letin hg.hEG hrl.1 ?_ _ iC iD⟩
    simp only [UFormula.names, Set.mem_singleton_iff]; exact hrl.2
  | .agg y op t gs c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1]; rfl, inl_agg iC⟩
  | .top y op t gs c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1]; rfl, inl_agg iC⟩
  | .neg c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1]; rfl, inl_neg iC⟩
  | .exists x c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1]; rfl, inl_ex _ iC⟩
  | .forall x c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1]; rfl, inl_neg (inl_ex _ (inl_neg iC))⟩
  | .type c ty, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hφ hs
    exact ⟨_, hC1, iC⟩
  | .label l c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hφ hs
    exact ⟨_, hC1, iC⟩
  | .prev itv c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1, hI]; rfl, inl_prev I iC⟩
  | .next itv c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1, hI]; rfl, inl_next I iC⟩
  | .once itv c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1, hI]; rfl,
      inl_since I (inl_refl (by simp [UFormula.names])) iC⟩
  | .eventually itv c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1, hI]; rfl,
      inl_until I (inl_refl (by simp [UFormula.names])) iC⟩
  | .historically itv c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1, hI]; rfl,
      inl_neg (inl_since I (inl_refl (by simp [UFormula.names])) (inl_neg iC))⟩
  | .always itv c, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs
    exact ⟨_, by simp only [formula, form, hC1, hI]; rfl,
      inl_neg (inl_until I (inl_refl (by simp [UFormula.names])) (inl_neg iC))⟩
  | .imp sd c d, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨d1, hd1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs.left
    obtain ⟨D1, hD1, iD⟩ := sub_formula hg i0 d hd1 hD hs.right
    exact ⟨_, by simp only [formula, form, hC1, hD1]; rfl, inl_neg (inl_and iC (inl_neg iD))⟩
  | .since sd itv c d, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨d1, hd1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs.left
    obtain ⟨D1, hD1, iD⟩ := sub_formula hg i0 d hd1 hD hs.right
    exact ⟨_, by simp only [formula, form, hC1, hD1, hI]; rfl, inl_since I iC iD⟩
  | .until sd itv c d, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨d1, hd1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs.left
    obtain ⟨D1, hD1, iD⟩ := sub_formula hg i0 d hd1 hD hs.right
    exact ⟨_, by simp only [formula, form, hC1, hD1, hI]; rfl, inl_until I iC iD⟩
  | .and sd fs, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨fs1, hfs1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hφ
    obtain ⟨φs, hφs, rfl⟩ := conj_some (N := N) (S := S) hφ
    obtain ⟨ψs, hψs, iψ⟩ := sub_list hg i0 fs hfs1 hφs hs
    exact ⟨_, conj_of N hψs, inl_conjU iψ⟩
  | .or sd fs, i, b1, φ, h, hφ, hs => by
    simp only [subE, bind, pure] at h
    obtain ⟨fs1, hfs1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hφ
    obtain ⟨φs, hφs, rfl⟩ := disj_some (N := N) (S := S) hφ
    obtain ⟨ψs, hψs, iψ⟩ := sub_list hg i0 fs hfs1 hφs hs
    exact ⟨_, disj_of N hψs, inl_disjU iψ⟩

theorem sub_formula (hg : Glob (S := S) N e xs us G) (i0 : Unit) : ∀ (f : Efc.G ν) {b1 : Efc.G ν}
    {φ : UFormula S.voc}, subE e xs (.mk (.pred r0 us) i0) f = .ok b1 → formula N f = some φ →
    SubOk N e r0 G (F.hasPrime f) (F.freeEv f) (F.letNames f) →
    ∃ ψ, formula N b1 = some ψ ∧ IR N e xs r0 us G φ ψ
  | .mk f i, _, _, h, hφ, hs => sub_form hg i0 f i h hφ hs

theorem sub_list (hg : Glob (S := S) N e xs us G) (i0 : Unit) : ∀ (fs : List (Efc.G ν)) {fs1 : List (Efc.G ν)}
    {φs : List (UFormula S.voc)}, subEL e xs (.mk (.pred r0 us) i0) fs = .ok fs1 →
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs →
    SubOk N e r0 G (F.hasPrimeL fs) (F.freeEvL fs) (F.letNamesL fs) →
    ∃ ψs, List.Forall₂ (fun f ψ => formula N f = some ψ) fs1 ψs ∧ List.Forall₂ (IR N e xs r0 us G) φs ψs
  | [], fs1, φs, h, hφs, _ => by
    simp only [subEL, pure, Except.pure, Except.ok.injEq] at h; subst h
    cases hφs; exact ⟨[], .nil, .nil⟩
  | c :: fs, fs1, φs, h, hφs, hs => by
    simp only [subEL, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨r1, hr1, h⟩ := bind_ok' h
    simp only [Except.pure, Except.ok.injEq] at h; subst h
    cases hφs with
    | cons hC hrest =>
      obtain ⟨C1, hC1, iC⟩ := sub_formula hg i0 c hc1 hC hs.left
      obtain ⟨ψs, hψs, iψ⟩ := sub_list hg i0 fs hr1 hrest hs.right
      exact ⟨C1 :: ψs, .cons hC1 hψs, .cons iC iψ⟩
end

end Sub2

/-! ### What `subE` keeps -/

mutual
theorem formNames_eq : ∀ f : Form ν Unit, Form.letNames f = (Form.letArs f).map (·.1)
  | .TT | .FF | .eqConst .. | .pred .. => rfl
  | .pred' _ _ f | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f
  | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => by
    simp only [Form.letNames, Form.letArs]; exact letNames_eq f
  | .flet _ _ _ f g | .flet' _ _ _ f g => by
    simp only [Form.letNames, Form.letArs, List.map_cons, List.map_append, letNames_eq f, letNames_eq g]; rfl
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by
    simp only [Form.letNames, Form.letArs, List.map_append, letNames_eq f, letNames_eq g]; rfl
  | .and _ fs | .or _ fs => by simp only [Form.letNames, Form.letArs]; exact letNamesL_eq fs
theorem letNames_eq : ∀ f : G ν, F.letNames f = lnm f
  | .mk f _ => formNames_eq f
theorem letNamesL_eq : ∀ fs : List (G ν), F.letNamesL fs = lnmL fs
  | [] => rfl
  | f :: fs => by
    simp only [F.letNamesL, lnmL, F.letArsL, List.map_append, letNames_eq f, letNamesL_eq fs]; rfl
end

theorem mem_allVarsL {x : ν} : ∀ {ts : List (Efc.Term ν)}, x ∈ Term.allVarsL ts ↔ ∃ t ∈ ts, x ∈ Term.allVars t
  | [] => by simp [Term.allVarsL]
  | t :: ts => by simp only [Term.allVarsL, List.mem_append, mem_allVarsL, List.mem_cons]; aesop

theorem allVars_subst {xs : List ν} {ts us : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)} (hm : substOf xs ts = .ok m)
    (hus : us.all Term.isAtom = true) (hux : ∀ x ∈ Term.fvList us, x ∈ xs) :
    ∀ x ∈ Term.allVarsL (us.map (·.subst m)), x ∈ Term.allVarsL ts := by
  obtain ⟨hl, -, hf⟩ := substOf_spec hm
  intro x hx
  obtain ⟨u', hu', hx⟩ := mem_allVarsL.1 hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
  have hua : Term.isAtom u = true := List.all_eq_true.1 hus u hu
  cases u with
  | var z =>
    obtain ⟨t, ht⟩ := mem_zip_left (hux z ((mem_fvList_atoms hus).2 hu)) hl
    simp only [Efc.Term.subst, hf _ ht, Option.getD_some] at hx
    exact mem_allVarsL.2 ⟨t, (List.of_mem_zip ht).2, hx⟩
  | const c => simp [Efc.Term.subst, Term.allVars] at hx
  | app => simp [Term.isAtom] at hua

/-- The facts on `subE`'s result: the same lets, no `pred'`/`flet'`, the free events of the
    formula but the let's and the body's, and no new variable. -/
def SynOk (e r0 : String) (f : Efc.G ν) (b1 : Efc.G ν) : Prop :=
  F.letArs b1 = F.letArs f ∧ F.hasPrime b1 = false ∧
    (∀ s ∈ F.freeEv b1, (s ∈ F.freeEv f ∧ s ≠ e) ∨ s = r0) ∧ ∀ x ∈ F.allVars b1, x ∈ F.allVars f

set_option hygiene false in
local macro "syn_un" ih:term : tactic => `(tactic| (
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨a1, a2, a3, a4⟩ := $ih
    refine ⟨by simp only [F.letArs, Form.letArs, a1], a2, a3, fun x hx => by
      simp only [F.allVars, Form.allVars, List.mem_cons, List.mem_append] at hx ⊢
      have := a4 x; tauto⟩))

set_option hygiene false in
local macro "syn_bin" ih1:term:max ih2:term:max : tactic => `(tactic| (
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨d1, hd1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    have hp' := hp
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp'
    obtain ⟨a1, a2, a3, a4⟩ := $ih1
    obtain ⟨b1', b2, b3, b4⟩ := $ih2
    refine ⟨by simp only [F.letArs, Form.letArs, a1, b1'], by simp only [F.hasPrime, Form.hasPrime, a2, b2]; rfl,
      fun s hs => ?_, fun x hx => by
      simp only [F.allVars, Form.allVars, List.mem_cons, List.mem_append] at hx ⊢
      have := a4 x; have := b4 x; tauto⟩
    simp only [F.freeEv, Form.freeEv, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · rcases a3 s hs with h | h
      · exact .inl ⟨.inl h.1, h.2⟩
      · exact .inr h
    · rcases b3 s hs with h | h
      · exact .inl ⟨.inr h.1, h.2⟩
      · exact .inr h))

section Syn
variable {e : String} {xs : List ν} {r0 : String} {us : List (Efc.Term ν)}

mutual
theorem syn_form (hus : us.all Term.isAtom = true) (hux : ∀ x ∈ Term.fvList us, x ∈ xs) (i0 : Unit) :
    ∀ (f : Form ν Unit) (i : Unit) {b1 : Efc.G ν}, subE e xs (.mk (.pred r0 us) i0) (.mk f i) = .ok b1 →
    Form.hasPrime f = false → SynOk e r0 (.mk f i) b1
  | .TT, i, b1, h, _ | .FF, i, b1, h, _ | .eqConst _ _, i, b1, h, _ => by
    simp only [subE, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨rfl, rfl, fun s hs => by simp [F.freeEv, Form.freeEv] at hs, fun x hx => hx⟩
  | .pred r ts, i, b1, h, _ => by
    simp only [subE, bind, pure] at h
    by_cases hr : r = e
    · subst hr
      simp only [beq_self_eq_true, if_true] at h
      obtain ⟨fm, hfm, h⟩ := bind_ok' h
      simp only [Except.pure, Except.ok.injEq] at h; subst h
      unfold subAtom at hfm
      by_cases hts : ts.all Term.isAtom = true
      · simp only [hts, if_true, bind, pure] at hfm
        obtain ⟨m, hm, hfm⟩ := bind_ok' hfm
        obtain ⟨a1, ha1, hfm⟩ := bind_ok' hfm
        simp only [Except.pure, Except.ok.injEq] at hfm; subst hfm
        simp only [subst, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at ha1; subst ha1
        exact ⟨rfl, rfl, fun s hs => by simp [F.freeEv, Form.freeEv, F.form] at hs; exact .inr hs,
          fun x hx => allVars_subst hm hus hux x hx⟩
      · simp [hts, throw, throwThe, MonadExceptOf.throw] at hfm
    · have hr' : (r == e) = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, if_false, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨rfl, rfl, fun s hs => by
        simp only [F.freeEv, Form.freeEv, List.mem_singleton] at hs; subst hs
        exact .inl ⟨by simp [F.freeEv, Form.freeEv], hr⟩, fun x hx => hx⟩
  | .pred' _ _ _, _, _, _, hp | .flet' _ _ _ _ _, _, _, _, hp => by simp [Form.hasPrime] at hp
  | .flet r ty vs c d, i, b1, h, hp => by
    simp only [subE, bind, pure] at h
    have hp' := hp
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp'
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨a1, a2, a3, a4⟩ := syn_formula hus hux i0 c hc1 hp'.1
    by_cases hre : r = e
    · subst hre
      simp only [beq_self_eq_true, if_true] at h
      simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
      refine ⟨by simp only [F.letArs, Form.letArs, a1], by simp only [F.hasPrime, Form.hasPrime, a2, hp'.2]; rfl,
        fun s hs => ?_, fun x hx => by
        simp only [F.allVars, Form.allVars, List.mem_cons, List.mem_append] at hx ⊢
        have := a4 x; tauto⟩
      simp only [F.freeEv, Form.freeEv, List.mem_append, List.mem_filter] at hs ⊢
      rcases hs with hs | hs
      · rcases a3 s hs with h | h
        · exact .inl ⟨.inl h.1, h.2⟩
        · exact .inr h
      · exact .inl ⟨.inr hs, by simpa using hs.2⟩
    · simp only [show (r == e) = false from by simpa using hre, Bool.false_eq_true, if_false] at h
      obtain ⟨d1, hd1, h⟩ := bind_ok' h
      simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
      obtain ⟨b1', b2, b3, b4⟩ := syn_formula hus hux i0 d hd1 hp'.2
      refine ⟨by simp only [F.letArs, Form.letArs, a1, b1'], by simp only [F.hasPrime, Form.hasPrime, a2, b2]; rfl,
        fun s hs => ?_, fun x hx => by
        simp only [F.allVars, Form.allVars, List.mem_cons, List.mem_append] at hx ⊢
        have := a4 x; have := b4 x; tauto⟩
      simp only [F.freeEv, Form.freeEv, List.mem_append, List.mem_filter] at hs ⊢
      rcases hs with hs | hs
      · rcases a3 s hs with h | h
        · exact .inl ⟨.inl h.1, h.2⟩
        · exact .inr h
      · rcases b3 s hs.1 with h | h
        · exact .inl ⟨.inr ⟨h.1, hs.2⟩, h.2⟩
        · exact .inr h
  | .agg _ _ _ _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .top _ _ _ _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .neg c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .exists _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .forall _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .prev _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .next _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .once _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .eventually _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .historically _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .always _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .type c _, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .label _ c, i, b1, h, hp => by simp only [subE, bind, pure] at h; syn_un syn_formula hus hux i0 c hc1 hp
  | .imp _ c d, i, b1, h, hp => by
    simp only [subE, bind, pure] at h
    syn_bin (syn_formula hus hux i0 c hc1 hp'.1) (syn_formula hus hux i0 d hd1 hp'.2)
  | .since _ _ c d, i, b1, h, hp => by
    simp only [subE, bind, pure] at h
    syn_bin (syn_formula hus hux i0 c hc1 hp'.1) (syn_formula hus hux i0 d hd1 hp'.2)
  | .until _ _ c d, i, b1, h, hp => by
    simp only [subE, bind, pure] at h
    syn_bin (syn_formula hus hux i0 c hc1 hp'.1) (syn_formula hus hux i0 d hd1 hp'.2)
  | .and _ fs, i, b1, h, hp => by
    simp only [subE, bind, pure] at h
    obtain ⟨fs1, hfs1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨a1, a2, a3, a4⟩ := syn_list hus hux i0 fs hfs1 hp
    exact ⟨by simp only [F.letArs, Form.letArs, a1], a2, a3, a4⟩
  | .or _ fs, i, b1, h, hp => by
    simp only [subE, bind, pure] at h
    obtain ⟨fs1, hfs1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨a1, a2, a3, a4⟩ := syn_list hus hux i0 fs hfs1 hp
    exact ⟨by simp only [F.letArs, Form.letArs, a1], a2, a3, a4⟩

theorem syn_formula (hus : us.all Term.isAtom = true) (hux : ∀ x ∈ Term.fvList us, x ∈ xs) (i0 : Unit) :
    ∀ (f : Efc.G ν) {b1 : Efc.G ν}, subE e xs (.mk (.pred r0 us) i0) f = .ok b1 →
    F.hasPrime f = false → SynOk e r0 f b1
  | .mk f i, _, h, hp => syn_form hus hux i0 f i h hp

theorem syn_list (hus : us.all Term.isAtom = true) (hux : ∀ x ∈ Term.fvList us, x ∈ xs) (i0 : Unit) :
    ∀ (fs : List (Efc.G ν)) {fs1 : List (Efc.G ν)}, subEL e xs (.mk (.pred r0 us) i0) fs = .ok fs1 →
    F.hasPrimeL fs = false →
    F.letArsL fs1 = F.letArsL fs ∧ F.hasPrimeL fs1 = false ∧
      (∀ s ∈ F.freeEvL fs1, (s ∈ F.freeEvL fs ∧ s ≠ e) ∨ s = r0) ∧ ∀ x ∈ F.allVarsL fs1, x ∈ F.allVarsL fs
  | [], fs1, h, _ => by
    simp only [subEL, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨rfl, rfl, fun s hs => by simp [F.freeEvL] at hs, fun x hx => hx⟩
  | c :: fs, fs1, h, hp => by
    simp only [subEL, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨r1, hr1, h⟩ := bind_ok' h
    simp only [Except.pure, Except.ok.injEq] at h; subst h
    have hp' := hp
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp'
    obtain ⟨a1, a2, a3, a4⟩ := syn_formula hus hux i0 c hc1 hp'.1
    obtain ⟨b1', b2, b3, b4⟩ := syn_list hus hux i0 fs hr1 hp'.2
    refine ⟨by simp only [F.letArsL, a1, b1'], by simp only [F.hasPrimeL, a2, b2]; rfl, fun s hs => ?_,
      fun x hx => by
        simp only [F.allVarsL, List.mem_append] at hx ⊢
        have := a4 x; have := b4 x; tauto⟩
    simp only [F.freeEvL, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · rcases a3 s hs with h | h
      · exact .inl ⟨.inl h.1, h.2⟩
      · exact .inr h
    · rcases b3 s hs with h | h
      · exact .inl ⟨.inr h.1, h.2⟩
      · exact .inr h
end

end Syn

/-! ### The inlined let in `pullLets` -/

theorem evs_map_sub' {l l' : List String} (h : ∀ s ∈ l, s ∈ l') : evs N l ⊆ evs N l' :=
  fun _ ⟨s, hs, he⟩ => ⟨s, h s hs, he⟩

theorem lnm_flet (e : String) (ty : Enftype) (vars : List (ν × Option Efc.Ty)) (a b : Efc.G ν) (i : Unit) :
    lnm (F.mk (.flet e ty vars a b) i) = e :: (lnm a ++ lnm b) := by
  simp [lnm, F.letArs, Form.letArs]

/-- **An inlined let**: `let e(x̄) = a in b` pulled as `b` with `a`'s pulled body (an event)
    substituted for `e`, then pulled. -/
theorem good_inline {E0 : Set String} (hinj : EvInj N E0) {e : String} {ty : Enftype}
    {vars : List (ν × Option Efc.Ty)} {a b b1 g : Efc.G ν} {r0 : String} {us : List (Efc.Term ν)} {i0 : Unit}
    {la lb : List (Efc.LetDef ν)} (info : Unit)
    (ha : PullGood S N a (.mk (.pred r0 us) i0) la) (hb : PullGood S N b1 g lb)
    (hsub : subE e (vars.map (·.1)) (.mk (.pred r0 us) i0) b = .ok b1)
    (hus : us.all Term.isAtom = true)
    (hset : setEq (fv (F.mk (.pred r0 us) i0 : Efc.G ν)) (vars.map (·.1)) = true)
    (hinjV : ∀ x ∈ vars.map (·.1), ∀ y ∈ vars.map (·.1), N.var x = N.var y → x = y)
    (hι : S.voc.ι (N.ev e) = vars.length)
    (hp : F.hasPrime b = false) (he2 : e ∉ F.letNames b)
    (hr0 : r0 ∈ F.freeEv a ∨ ∃ d ∈ la, d.name = r0)
    (hl : ∀ r ∈ F.letNames b, r ≠ r0 ∧ ∀ d ∈ la, d.name ≠ r)
    (hnd : ((la ++ lb).map (·.name)).Nodup)
    (hap : ∀ d ∈ la ++ lb, d.name ∉ F.freeEv (F.mk (.flet e ty vars a b) info))
    (hLE : ∀ d ∈ la ++ lb, d.name ∈ E0) (hFE : ∀ s ∈ F.freeEv (F.mk (.flet e ty vars a b) info), s ∈ E0)
    (hlnE : ∀ s ∈ lnm (F.mk (.flet e ty vars a b) info), s ∈ E0) :
    PullGood S N (.mk (.flet e ty vars a b) info) g (la ++ lb) := by
  intro φ hφ
  obtain ⟨A, B, eA, eB, rfl⟩ := formula_flet.1 hφ
  obtain ⟨La, A', hLa, hA', hfvA, hnA, hwA, hrA⟩ := ha A eA
  simp only [formula, form, Option.some.injEq] at hA'; subst hA'
  have hev : F.freeEv (F.mk (.flet e ty vars a b) info) = F.freeEv a ++ (F.freeEv b).filter (· != e) := rfl
  simp only [setEq, Bool.and_eq_true] at hset
  have hfa : fv (F.mk (.pred r0 us) i0 : Efc.G ν) = setOfList (Term.fvList us) := rfl
  have hux : ∀ x ∈ Term.fvList us, x ∈ vars.map (·.1) := fun x hx =>
    isSub_mem hset.1 x (by rw [hfa, mem_setOfList]; exact hx)
  have hxu : ∀ x ∈ vars.map (·.1), x ∈ Term.fvList us := fun x hx => by
    have := isSub_mem hset.2 x hx; rwa [hfa, mem_setOfList] at this
  have hlnf := lnm_flet e ty vars a b info
  have heE : e ∈ E0 := hlnE e (by rw [hlnf]; exact List.mem_cons_self)
  have hr0E : r0 ∈ E0 := by
    rcases hr0 with h | ⟨d, hd, rfl⟩
    · exact hFE r0 (by rw [hev]; exact List.mem_append_left _ h)
    · exact hLE d (List.mem_append_left _ hd)
  have hlb : ∀ s ∈ F.letNames b, s ∈ E0 := fun s hs =>
    hlnE s (by rw [hlnf, ← letNames_eq b]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hs))
  set G : Set Aeneas.Std.U32 := {x | x ∉ lnames La ∧ x ≠ N.ev e}
  have hg : Glob (S := S) N e (vars.map (·.1)) us G :=
    ⟨hus, hux, hxu, hinjV, by rw [hι, List.length_map], fun h => h.2 rfl⟩
  have hnotLa : ∀ s ∈ E0, (∀ d ∈ la, d.name ≠ s) → N.ev s ∉ lnames La := by
    intro s hs hd hm
    obtain ⟨d, hd', he⟩ := (mem_lnames hLa).1 hm
    exact hd d hd' (hinj _ (hLE d (List.mem_append_left _ hd')) _ hs he)
  have hso : SubOk N e r0 G (F.hasPrime b) (F.freeEv b) (F.letNames b) := by
    refine ⟨hp, he2, fun s hs hse => ?_, fun s hs => ?_⟩
    · have hsF : s ∈ F.freeEv (F.mk (.flet e ty vars a b) info) := by
        rw [hev]; exact List.mem_append_right _ (List.mem_filter.2 ⟨hs, by simpa using hse⟩)
      have hsE := hFE s hsF
      refine ⟨hnotLa s hsE fun d hd hde => hap d (List.mem_append_left _ hd) (hde ▸ hsF), fun h => hse ?_⟩
      exact hinj _ hsE _ heE h
    · have hsE := hlb s hs
      refine ⟨⟨hnotLa s hsE (hl s hs).2, fun h => he2 ?_⟩, fun h => (hl s hs).1 (hinj _ hsE _ hr0E h)⟩
      rw [← hinj _ hsE _ heE h]; exact hs
  obtain ⟨B1, hB1, iB⟩ := sub_formula hg i0 b hsub eB hso
  obtain ⟨Lb, ψ, hLb, hψ, hfvB, hnB, hwB, hrB⟩ := hb B1 hB1
  obtain ⟨y1, -, y3, -⟩ := syn_formula hus hux i0 b hsub hp
  have hL : letsB (S := S) N (la ++ lb) = some (La ++ Lb) := by rw [letsB_append, hLa, hLb]; rfl
  have hfe1 : evs N (F.freeEv b1) ⊆ evs N (F.freeEv (F.mk (.flet e ty vars a b) info)) ∪ lnames La := by
    rintro x ⟨s, hs, rfl⟩
    rcases y3 s hs with ⟨h1, h2⟩ | rfl
    · exact .inl ⟨s, by rw [hev]; exact List.mem_append_right _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), rfl⟩
    · rcases hnA (show N.ev s ∈ (UFormula.pred (N.ev s) (terms (S := S) N us)).names from rfl) with h | h
      · obtain ⟨t, ht, he⟩ := h
        exact .inl ⟨t, by rw [hev]; exact List.mem_append_left _ ht, he⟩
      · exact .inr h
  have hfa' : evs N (F.freeEv a) ⊆ evs N (F.freeEv (F.mk (.flet e ty vars a b) info)) := by
    rintro x ⟨t, ht, rfl⟩; exact ⟨t, by rw [hev]; exact List.mem_append_left _ ht, rfl⟩
  have hlnm1 : lnm b1 = lnm b := by simp only [lnm, y1]
  refine ⟨La ++ Lb, ψ, hL, hψ, by rw [hfvB, iB.1]; rfl, ?_, WfL.append (hwA.mono hfa') (hwB.mono hfe1), ?_⟩
  · intro x hx
    rw [lnames_append]
    rcases hnB hx with h | h
    · rcases hfe1 h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  intro σ hno v hv i
  have hndL := nodup_lnames hinj hLE hL hnd
  rw [extL_append]
  simp only [UFormula.sat]
  have hsubL : ∀ x ∈ lnames La, x ∉ lnames Lb ∪ evs N (lnm b1) := by
    intro x hxa hx
    rcases hx with hxb | ⟨s, hs, rfl⟩
    · rw [List.map_append] at hndL
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hxa
      obtain ⟨q, hq, hpq⟩ := List.mem_map.1 hxb
      exact (List.nodup_append.1 hndL).2.2 _ (List.mem_map_of_mem hp') _ (List.mem_map_of_mem hq) hpq.symm
    · rw [hlnm1, ← letNames_eq] at hs
      exact hnotLa s (hlb s hs) (hl s hs).2 hxa
  have hno2 : NoEv (extL La σ) (lnames Lb ∪ evs N (lnm b1)) := by
    refine noEv_extL La (hno.mono ?_) hsubL
    rw [lnames_append, hlnm1, hlnf]
    exact Set.union_subset_union Set.subset_union_right
      (evs_map_sub' (fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)))
  rw [hrB _ hno2 v (by rw [iB.1]; exact hv) i]
  have hnoA : NoEv σ (lnames La ∪ evs N (lnm a)) := hno.mono (by
    rw [lnames_append, hlnf]
    exact Set.union_subset_union Set.subset_union_left
      (evs_map_sub' (fun s hs => List.mem_cons_of_mem _ (List.mem_append_left _ hs))))
  have hxs : (vars.map (·.1)).map N.var = vars.map fun p => N.var p.1 := by simp
  refine iB.2 (σ.extend (N.ev e) (List.map (fun p => N.var p.1) vars) A.fv fun v' j => A.sat σ v' j) (extL La σ)
    ⟨(extL_τ La σ).symm, fun j ev he => ?_, fun j ev he => ?_⟩ v hv i
  · simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, he.2, false_and, or_false]
    exact (extL_other La σ j ev he.1).symm
  · have hσ : ev ∉ σ.D j := fun h => hno j ev h (.inr ⟨e, by rw [hlnf]; exact List.mem_cons_self, he.symm⟩)
    simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, hσ, false_or, he, true_and]
    rw [hxs]
    constructor
    · rintro ⟨v', hc, hm, hs⟩
      exact ⟨v', hfvA ▸ hc, hm, (hrA σ hnoA v' hc j).2 hs⟩
    · rintro ⟨v', hc, hm, hs⟩
      have hc' : v'.Covers A.fv := hfvA ▸ hc
      exact ⟨v', hc', hm, (hrA σ hnoA v' hc' j).1 hs⟩

end EnfflashVerified.Front
