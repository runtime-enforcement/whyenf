/-
  **Clauses by names and by numbers.** A clause of a file, loaded and lifted to the engine, has the same valuations, with
  the numbers of the variables for their names (`clause_num`, `clause_from`).
-/
import Proof.Named.EfMoved
import Proof.Compiler.LoadSem
import Proof.Clauses
import Proof.Compiler.Order

namespace EnfflashVerified.Gen.Ef.EfProof
open Paper Named Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

/-! ### Conjunctions of guards in the semantics of the paper -/

section
variable {Voc : Vocabulary} {R : Interpretation Voc}

/-- An atom holds under `w`. -/
def AtomAt (R : Interpretation Voc) (w : Val Voc) : Paper.Atom Voc → Prop
  | .pred p args => ∃ ds, args.mapM (GArg.eval w) = some ds ∧ ds ∈ R p
  | .eq x c => w x = some c

theorem garg_mapM_congr {v w : Val Voc} : ∀ {args : List (GArg Voc)}, (∀ a ∈ args, ∀ x ∈ a.vars, v x = w x) →
    args.mapM (GArg.eval v) = args.mapM (GArg.eval w)
  | [], _ => rfl
  | a :: args, h => by
    have h1 : GArg.eval v a = GArg.eval w a := by
      cases a with
      | var x => exact h _ (.head _) x rfl
      | val d => rfl
    simp only [List.mapM_cons, h1, garg_mapM_congr fun a ha => h a (.tail _ ha)]

theorem atomAt_local (γ : Paper.Atom Voc) : Local (fun w => AtomAt R w γ) γ.vars := fun v w h => by
  cases γ with
  | pred p args =>
    simp only [AtomAt]
    rw [garg_mapM_congr fun a ha x hx => h x ⟨a, ha, hx⟩]
  | eq x c => simp only [AtomAt, h x rfl]

theorem atom_sem_at (γ : Paper.Atom Voc) : γ.sem R = {w | w.dom = γ.vars ∧ AtomAt R w γ} := by
  cases γ with
  | pred p args => rfl
  | eq x c =>
    ext w
    simp only [Paper.Atom.sem, Set.mem_singleton_iff, Set.mem_setOf_eq, Paper.Atom.vars, AtomAt]
    constructor
    · rintro rfl
      refine ⟨?_, by simp [Val.upd]⟩
      ext y
      by_cases h : y = x
      · subst h; simp [Val.dom, Val.upd]
      · simp [Val.dom, Val.upd, Val.empty, Function.update_of_ne h, h]
    · rintro ⟨h1, h2⟩
      funext y
      by_cases h : y = x
      · subst h; simp [Val.upd, h2]
      · have : y ∉ w.dom := by rw [h1]; exact h
        simpa [Val.dom, Val.upd, Val.empty, Function.update_of_ne h] using this

def varsOf (γs : List (Paper.Atom Voc)) : Set Voc.𝕍 := {x | ∃ γ ∈ γs, x ∈ γ.vars}

theorem atoms_local (γs : List (Paper.Atom Voc)) : Local (fun w => ∀ γ ∈ γs, AtomAt R w γ) (varsOf γs) := fun v w h =>
  forall₂_congr fun γ hγ => atomAt_local γ v w fun x hx => h x ⟨γ, hγ, hx⟩

theorem foldl_join_at : ∀ (γs : List (Paper.Atom Voc)) {X : Set Voc.𝕍} {P : Val Voc → Prop}, Local P X →
    γs.foldl (fun A γ => join A (γ.sem R)) {w | w.dom = X ∧ P w} =
      {w | w.dom = X ∪ varsOf γs ∧ P w ∧ ∀ γ ∈ γs, AtomAt R w γ}
  | [], X, P, _ => by simp [varsOf]
  | γ :: γs, X, P, h => by
    have h2 : Local (fun w => P w ∧ AtomAt R w γ) (X ∪ γ.vars) := fun v w hvw =>
      and_congr (h v w fun x hx => hvw x (.inl hx)) (atomAt_local γ v w fun x hx => hvw x (.inr hx))
    rw [List.foldl_cons, atom_sem_at, join_char h (atomAt_local γ), foldl_join_at γs h2]
    ext w
    have : X ∪ γ.vars ∪ varsOf γs = X ∪ varsOf (γ :: γs) := by
      ext x; simp [varsOf, or_assoc]
    simp only [this, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem eguard_at (κ : EGuard Voc) : κ.sem R = {w | w.dom = varsOf κ.toList ∧ ∀ γ ∈ κ.toList, AtomAt R w γ} := by
  unfold EGuard.sem
  rw [atom_sem_at, foldl_join_at κ.tail (atomAt_local κ.head)]
  ext w
  have : κ.head.vars ∪ varsOf κ.tail = varsOf κ.toList := by ext x; simp [varsOf, NList.toList]
  simp only [this, Set.mem_setOf_eq, NList.toList, List.mem_cons, forall_eq_or_imp]

/-- The join with one valuation. -/
theorem join_from (E : Val Voc) (κ : EGuard Voc) (u : Val Voc) : u ∈ join {E} (κ.sem R) ↔
    (∀ x d, E x = some d → u x = some d) ∧ u.dom = E.dom ∪ varsOf κ.toList ∧ ∀ γ ∈ κ.toList, AtomAt R u γ := by
  have h1 : ({E} : Set (Val Voc)) = {w | w.dom = E.dom ∧ ∀ x d, E x = some d → w x = some d} := by
    ext w
    constructor
    · rintro rfl; exact ⟨rfl, fun _ _ h => h⟩
    · rintro ⟨h1, h2⟩
      funext x
      cases hx : E x with
      | some d => exact h2 x d hx
      | none =>
        have : x ∉ w.dom := by rw [h1]; simp [Val.dom, hx]
        simpa [Val.dom] using this
  have hl : Local (fun w : Val Voc => ∀ x d, E x = some d → w x = some d) E.dom := fun v w h =>
    forall_congr' fun x => forall_congr' fun d => imp_congr_right fun hx => by rw [h x (by simp [Val.dom, hx])]
  rw [h1, eguard_at, join_char hl (atoms_local κ.toList)]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

end

/-! ### Lists in the order of the columns -/

theorem mapM_f2 {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r ↔ List.Forall₂ (fun a b => f a = some b) l r
  | [], r => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq, List.forall₂_nil_left_iff]; exact eq_comm
  | a :: l, r => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      List.forall₂_cons_left_iff, mapM_f2]
    constructor
    · rintro ⟨b, hb, bs, hbs, rfl⟩; exact ⟨b, bs, hb, hbs, rfl⟩
    · rintro ⟨b, bs, hb, hbs, rfl⟩; exact ⟨b, hb, bs, hbs, rfl⟩

theorem mapM_get {α β : Type} {f : α → Option β} {l : List α} {r : List β} : l.mapM f = some r ↔
    l.length = r.length ∧ ∀ i (h : i < l.length) (h' : i < r.length), f l[i] = some r[i] := by
  rw [mapM_f2, List.forall₂_iff_get]; rfl

theorem order_perm {o : List ℕ} {n : ℕ} (hl : o.length = n) (h : ∀ j < n, j ∈ o) : o.Perm (List.range n) := by
  have h1 : (List.range n).Subperm o := List.subperm_of_subset List.nodup_range fun j hj => h j (List.mem_range.1 hj)
  exact (h1.perm_of_length_le (by simp [hl])).symm

/-- A map into `Option` on arguments in the order of the columns. -/
theorem ord_mapM {α β : Type} [Inhabited α] [Inhabited β] {o : Option (List ℕ)} {args out : List α} (h : OrdList o args out)
    (f : α → Option β) (r' : List β) : out.mapM f = some r' ↔ ∃ r, args.mapM f = some r ∧ OrdList o r r' := by
  cases o with
  | none =>
    obtain rfl : out = args := h
    exact ⟨fun h => ⟨r', h, rfl⟩, fun ⟨r, h, (e : r' = r)⟩ => e ▸ h⟩
  | some o =>
    obtain ⟨hl, hm, rfl⟩ := h
    have hp := order_perm hl hm
    have hix : ∀ j < args.length, o.idxOf j < args.length := fun j hj => by rw [← hl]; exact List.idxOf_lt_length_iff.2 (hm j hj)
    have up : ∀ r, args.mapM f = some r → ((List.range args.length).map fun j => args[o.idxOf j]!).mapM f =
        some ((List.range r.length).map fun j => r[o.idxOf j]!) := fun r hr => by
      rw [mapM_get] at hr ⊢
      refine ⟨by simp [hr.1], fun i h1 h2 => ?_⟩
      simp only [List.length_map, List.length_range] at h1 h2
      have h3 := hix i h1
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos args _ h3, getElem!_pos r _ (hr.1 ▸ h3)]
      exact hr.2 _ h3 (hr.1 ▸ h3)
    constructor
    · intro hr
      have hs : ∀ i (hi : i < args.length), ∃ b, f args[i] = some b := fun i hi => by
        have hio : i < o.length := hl.symm ▸ hi
        have hj : o[i] < args.length := List.mem_range.1 (hp.mem_iff.1 (List.getElem_mem hio))
        rw [mapM_get] at hr
        have h1 : o[i] < ((List.range args.length).map fun j => args[o.idxOf j]!).length := by simpa using hj
        have := hr.2 o[i] h1 (hr.1 ▸ h1)
        simp only [List.getElem_map, List.getElem_range] at this
        rw [(hp.nodup_iff.2 List.nodup_range).idxOf_getElem i hio, getElem!_pos args _ hi] at this
        exact ⟨_, this⟩
      choose g hg using hs
      have hr1 : args.mapM f = some (List.ofFn fun i : Fin args.length => g i i.2) := by
        rw [mapM_get]
        exact ⟨by simp, fun i h1 h2 => by rw [hg i h1]; simp⟩
      refine ⟨_, hr1, ?_⟩
      rw [up _ hr1, Option.some.injEq] at hr
      exact ⟨by simpa using hl, by simpa using hm, hr.symm⟩
    · rintro ⟨r, hr, -, -, rfl⟩
      exact up r hr

/-! ### Names and numbers -/

/-- What the names stand for in the engine. -/
structure Nums (M : Meaning V) (S : Sem V) (A : EFNames V) (sf : Load.St) : Prop where
  agree : Agree A sf
  ok : Ok sf
  fn : ∀ f i, sf.calls.findIdx? (· == f) = some i → ∀ ds, (toVec (S.ιF (A.fn f)) ds).map (S.fhat (A.fn f)) =
    (toVec (M.arity f) ds).map fun a => M.fn f (List.ofFn a)

/-- `y` is the number of the variable `x`. -/
def NumV (sf : Load.St) (x : String) (y : U32) : Prop := ∃ k, sf.vars.find x = some k ∧ u32 k = some y

variable {M : Meaning V} {S : Sem V} {A : EFNames V} {sf : Load.St}

/-- The valuation by names. -/
def back (A : EFNames V) (sf : Load.St) (w : Paper.Val S.voc) : Vl M := fun x =>
  if (sf.vars.find x).isSome then w (A.var x) else none

/-- All variables of `w` are numbers of names. -/
def Numd (sf : Load.St) (w : Paper.Val S.voc) : Prop := ∀ y, (w y).isSome → ∃ x, NumV sf x y

theorem back_num (hN : Nums M S A sf) {w : Paper.Val S.voc} {x : String} {y : U32} (h : NumV sf x y) :
    back (M := M) A sf w x = w y := by
  obtain ⟨k, hk, hy⟩ := h
  have := hN.agree.var x k hk
  rw [hy] at this; cases this
  simp [back, hk]

theorem numV_ex (hN : Nums M S A sf) {x : String} (h : (sf.vars.find x).isSome) : NumV sf x (A.var x) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  exact ⟨k, hk, hN.agree.var x k hk⟩

theorem numV_inj (hN : Nums M S A sf) {x x' : String} {y : U32} (h : NumV sf x y) (h' : NumV sf x' y) : x = x' := by
  obtain ⟨k, hk, hy⟩ := h
  obtain ⟨k', hk', hy'⟩ := h'
  have : k = k' := (u32_some hy).1.symm.trans (u32_some hy').1
  subst this
  exact hN.ok.varsInj x x' k hk hk'

theorem back_inj (hN : Nums M S A sf) {w w' : Paper.Val S.voc} (h : Numd sf w) (h' : Numd sf w')
    (he : back (M := M) A sf w = back A sf w') : w = w' := by
  funext y
  by_cases hy : ∃ x, NumV sf x y
  · obtain ⟨x, hx⟩ := hy
    exact (back_num (M := M) (w := w) hN hx).symm.trans ((congrFun he x).trans (back_num hN hx))
  · have h1 : w y = none := by simpa using fun h1 => hy (h y h1)
    have h2 : w' y = none := by simpa using fun h1 => hy (h' y h1)
    rw [h1, h2]

/-- The valuation by numbers. -/
theorem back_surj (hN : Nums M S A sf) (v : Vl M) (h : ∀ x, (v x).isSome → (sf.vars.find x).isSome) :
    ∃ w : Paper.Val S.voc, Numd sf w ∧ back A sf w = v := by
  classical
  let w : Paper.Val S.voc := fun y => if h : ∃ x, NumV sf x y then v h.choose else none
  have hw : ∀ x y, NumV sf x y → w y = v x := fun x y hx => by
    have h1 : ∃ x, NumV sf x y := ⟨x, hx⟩
    show (if h : ∃ x, NumV sf x y then v h.choose else none) = _
    rw [dif_pos h1, numV_inj hN h1.choose_spec hx]
  refine ⟨w, fun y hy => ?_, funext fun x => ?_⟩
  · by_contra hn
    have : w y = none := dif_neg hn
    rw [this] at hy; cases hy
  · by_cases hx : (sf.vars.find x).isSome
    · rw [back_num hN (numV_ex hN hx), hw x _ (numV_ex hN hx)]
    · have : v x = none := by simpa using fun h1 => hx (h x h1)
      simp [back, hx, this]

/-! ### Terms -/

mutual
theorem eval_num (hN : Nums M S A sf) (w : Paper.Val S.voc) : ∀ {e : TE} {ct : Efc.Core.Term} {et : eval.Term V},
    TermIs sf (te e) ct → liftTerm ct = some et → Term.eval w (Term.abs S et) = Term.eval (back A sf w) (tm M e)
  | .var x, .var k, et, h, hl => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at hl
    obtain ⟨y, hy, rfl⟩ := hl
    exact (back_num hN ⟨k, h, hy⟩).symm
  | .lit v, .const w0, et, h, hl => by
    simp only [liftTerm, Option.some.injEq] at hl; subst hl
    simp only [te, TermIs] at h; subst h; rfl
  | .app f es, .app i cts, et, h, hl => by
    obtain ⟨hi, hts⟩ := h
    simp only [liftTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨g, hg, ts, hts', rfl⟩ := hl
    rw [hN.agree.fn f i hi] at hg; cases hg
    have h1 := evals_num hN w hts hts'
    have h2 := hN.fn f i hi
    simp only [Term.abs, Term.eval, tm, Option.bind_eq_bind]
    simp only [value] at h1
    rw [h1]
    cases Term.evalList (back A sf w) (tms M es) with
    | none => rfl
    | some ds =>
      have := h2 ds
      simp only [Option.bind_some]
      rw [Option.map_eq_bind, Option.map_eq_bind] at this
      exact this
  | .var _, .const _, _, h, _ | .var _, .app .., _, h, _ | .lit _, .var _, _, h, _
  | .lit _, .app .., _, h, _ | .app .., .var _, _, h, _ | .app .., .const _, _, h, _ => h.elim

theorem evals_num (hN : Nums M S A sf) (w : Paper.Val S.voc) : ∀ {es : List TE} {cts : List Efc.Core.Term} {ets : eval.Terms V},
    TermIs.TermsIs sf (tes es) cts → liftTerms cts = some ets → Term.evalList w (Terms.abs S ets) = value (back (M := M) A sf w) es
  | [], [], ets, _, hl => by
    simp only [liftTerms, Option.some.injEq] at hl; subst hl; rfl
  | e :: es, ct :: cts, ets, ⟨h1, h2⟩, hl => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨a, ha, bs, hbs, rfl⟩ := hl
    simp only [Terms.abs, Term.evalList, value, tms, eval_num hN w h1 ha]
    rw [show Term.evalList w (Terms.abs S bs) = Term.evalList (back A sf w) (tms M es) from evals_num hN w h2 hbs]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
end

theorem value_mapM (v : Vl M) : ∀ ts : List TE, value v ts = ts.mapM fun t => Term.eval v (tm M t)
  | [] => rfl
  | t :: ts => by
    rw [value_cons, value_mapM v ts, List.mapM_cons]
    cases Term.eval v (tm M t) <;> [rfl; skip]
    cases ts.mapM (fun t => Term.eval v (tm M t)) <;> rfl

theorem tes_map : ∀ ts : List TE, tes ts = ts.map te
  | [] => rfl
  | t :: ts => by rw [tes, tes_map ts]; rfl

theorem ordList_map {α β : Type} [Inhabited α] [Inhabited β] {o : Option (List ℕ)} (f : α → β) {args : List α} {out : List β}
    (h : OrdList o (args.map f) out) : ∃ out', OrdList o args out' ∧ out = out'.map f := by
  cases o with
  | none => exact ⟨args, rfl, h⟩
  | some o =>
    obtain ⟨h1, h2, rfl⟩ := h
    simp only [List.length_map] at h1 h2
    refine ⟨_, ⟨h1, h2, rfl⟩, ?_⟩
    rw [List.map_map, List.length_map]
    refine List.map_congr_left fun j hj => ?_
    have : o.idxOf j < args.length := by rw [← h1]; exact List.idxOf_lt_length_iff.2 (h2 j (List.mem_range.1 hj))
    rw [getElem!_pos _ _ (by simpa using this), List.getElem_map, Function.comp_apply, getElem!_pos args _ this]


instance : Inhabited TE := ⟨.lit default⟩
instance : Inhabited PA := ⟨.lit default⟩

/-! ### Relations and filters -/

/-- The relations by names (`R`) and by numbers (`Re`) are the same: rows are in the order of the columns `ord`, and the
    comparisons are relations by numbers only. `Rd`: the names that are read. -/
structure RelsN (M : Meaning V) (S : Sem V) (A : EFNames V) (sf : Load.St) (ord : Efc.AMap (List ℕ)) (Rd : String → Prop)
    (R : Rels V) (Re : Interpretation S.voc) : Prop where
  rel : ∀ n p, Rd n → sf.numbers.find n = some p → ∀ r out, OrdList (ord.find n) r out → (out ∈ Re (A.rel n) ↔ r ∈ R n)
  cmp : ∀ op p, CmpIs sf op p → ∀ a b, [a, b] ∈ Re (A.cmp op) ↔ M.fn (opFn op) [a, b] = Vals.of (.int 1)

variable {ord : Efc.AMap (List ℕ)} {Rd : String → Prop} {R : Rels V} {Re : Interpretation S.voc}

theorem filter_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) (w : Paper.Val S.voc) :
    ∀ (φ : FE) {cf : Core.Filter} {ef : eval.Filter V}, (∀ n ∈ reads.go φ, Rd n) → FilterIs sf ord (fe φ) cf →
      liftFilter cf = some ef → ((Filter.abs S ef).holds Re w ↔ holds R (back (M := M) A sf w) φ)
  | .bool b, cf, ef, _, h, hl => by
    cases b <;> cases cf <;> first | exact h.elim | skip
    all_goals
      simp only [liftFilter, Option.some.injEq] at hl; subst hl
      simp [Filter.abs, Paper.Filter.holds, holds]
  | .lookup n args, cf, ef, hr, h, hl => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    obtain ⟨hn, out, ho, hts⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨q, hq, ts, hts', rfl⟩ := hl
    rw [hN.agree.rel n p hn] at hq; cases hq
    rw [tes_map] at ho
    obtain ⟨out', ho', rfl⟩ := ordList_map te ho
    rw [← tes_map] at hts
    simp only [Filter.abs, Paper.Filter.holds, holds, evals_num hN w hts hts', value_mapM]
    constructor
    · rintro ⟨ds, h1, h2⟩
      obtain ⟨r, hr1, hr2⟩ := (ord_mapM ho' _ ds).1 h1
      exact ⟨r, (hR.rel n p (hr n (by simp [reads.go])) hn r ds hr2).1 h2, hr1⟩
    · rintro ⟨r, h1, h2⟩
      obtain ⟨ds, hds⟩ : ∃ ds, OrdList (ord.find n) r ds := by
        have hlen : r.length = args.length := (mapM_get.1 h2).1.symm
        cases hn' : ord.find n with
        | none => exact ⟨r, rfl⟩
        | some o => rw [hn'] at ho'; exact ⟨_, by rw [hlen]; exact ho'.1, by rw [hlen]; exact ho'.2.1, rfl⟩
      exact ⟨ds, (ord_mapM ho' _ ds).2 ⟨r, h2, hds⟩, (hR.rel n p (hr n (by simp [reads.go])) hn r ds hds).2 h1⟩
  | .cmp l op r, cf, ef, _, h, hl => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    rcases cts with _ | ⟨cl, _ | ⟨cr, _ | ⟨_, _⟩⟩⟩ <;> first | exact h.elim | skip
    obtain ⟨hc, h1, h2⟩ := h
    have hts : TermIs.TermsIs sf (tes [l, r]) [cl, cr] := ⟨h1, h2, trivial⟩
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨q, hq, ts, hts', rfl⟩ := hl
    rw [hN.agree.cmp op p hc] at hq; cases hq
    simp only [Filter.abs, Paper.Filter.holds, holds, evals_num hN w hts hts']
    constructor
    · rintro ⟨ds, h1, h2⟩
      have hl := (mapM_get.1 ((value_mapM _ _).symm.trans h1)).1
      match ds, hl with
      | [a, b], _ => exact ⟨a, b, h1, (hR.cmp op p hc a b).1 h2⟩
    · rintro ⟨a, b, h1, h2⟩; exact ⟨[a, b], h1, (hR.cmp op p hc a b).2 h2⟩
  | .and a b, cf, ef, hr, h, hl => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨x, hx, y, hy, rfl⟩ := hl
    exact and_congr (filter_num hN hR w a (fun n hn => hr n (by simp [reads.go, hn])) h1 hx)
      (filter_num hN hR w b (fun n hn => hr n (by simp [reads.go, hn])) h2 hy)
  | .or a b, cf, ef, hr, h, hl => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨x, hx, y, hy, rfl⟩ := hl
    exact or_congr (filter_num hN hR w a (fun n hn => hr n (by simp [reads.go, hn])) h1 hx)
      (filter_num hN hR w b (fun n hn => hr n (by simp [reads.go, hn])) h2 hy)
  | .not a, cf, ef, hr, h, hl => by
    cases cf <;> first | exact h.elim | skip
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨x, hx, rfl⟩ := hl
    exact not_congr (filter_num hN hR w a hr h hx)

end EnfflashVerified.Gen.Ef.EfProof
