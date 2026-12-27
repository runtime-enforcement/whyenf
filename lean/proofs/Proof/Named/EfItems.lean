/-
  **One definition of an `.ef` file and what the engine makes of it** have the same rows, in the same relations and tables:
  a let or table (`rows_num`, with `rows_expand`), a filter let (`filterRows_num`) and an aggregation (`agg_num`).
-/
import Proof.Named.EfValidate
import Proof.Compiler.AggOrder

namespace EnfflashVerified.Gen.Ef.EfProof
open Paper Named Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {ord : Efc.AMap (List ℕ)} {Rd : String → Prop} {R : Rels V} {Re : Interpretation S.voc}

theorem loaded_isN {s0 : Load.St} (h0 : Ok s0) {c : EClause} {params : List String} {cc : Core.Clause}
    (h : LoadedIn s0 sf (ec c) params cc) : ClauseIs' sf sf.orders params c cc := by
  obtain ⟨reads, rs, s1, t1, hr, a, b⟩ := h
  obtain ⟨-, k1, -⟩ := a h0
  obtain ⟨-, k2, o2⟩ := clause_step hr k1
  obtain ⟨l3, -, o3⟩ := b k2
  have := clause_isN hr k1 l3
  rwa [← o2, ← o3] at this

/-! ### Valuations -/

/-- The variables of a loaded clause have numbers. -/
theorem clause_named (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause} {params : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord params c cc)
    (hl : liftClause cc = some cl) (hP : ∀ x ∈ params, (sf.vars.find x).isSome) {v : Vl M}
    (hv : v ∈ clause M R {x | x ∈ params} c) : ∀ x, (v x).isSome → (sf.vars.find x).isSome := by
  simp only [liftClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨G, hG, ef, hef, rfl⟩ := hl
  rw [moveAll_meets hc.bound] at hv
  obtain ⟨κ, hκ, -, -, hd⟩ := hv
  intro x hx
  have hx : x ∈ {x | (v x).isSome} := hx
  rw [hd] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hP x hx
  rcases hc.guards with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1 κ hκ] at hx; simp at hx
  · obtain ⟨cas, hcas, lo, hi, hi'⟩ := forall₂_mem_left h2 hκ
    obtain ⟨las, hlas, hl⟩ := forall₂_mem_left (liftList_some hG) hcas
    exact (conj_num hN hR (fun _ => none) ((moveAll_reads (params := params) hr).1 κ hκ) hi' (liftList_some hl)).2.1 x hx

theorem empty_params : (∅ : Set String) = {x | x ∈ ([] : List String)} := by ext; simp

theorem clause_ex (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord [] c cc)
    (hl : liftClause cc = some cl) {v : Vl M} (hv : v ∈ clause M R ∅ c) :
    ∃ w ∈ (clauseBack S cl).sem Re, Numd sf w ∧ back A sf w = v := by
  obtain ⟨w, h1, rfl⟩ := back_surj hN v (clause_named hN hR hr hc hl (by simp) (empty_params ▸ hv))
  exact ⟨w, (clause_num hN hR hr hc hl w).2 ⟨h1, hv⟩, h1, rfl⟩

theorem mapM_ext {v w : Vl M} (h : Ext v w) {xs : List String} {r : List V} (hr : xs.mapM v = some r) : xs.mapM w = some r := by
  rw [mapM_f2] at hr ⊢; exact hr.imp fun x d hx => h x d hx

theorem mapM_agree {α β : Type} {f g : α → Option β} {xs : List α} (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons, List.mapM_cons, h x (.head _), ih fun y hy => h y (.tail _ hy)]

theorem map_some {α β : Type} {f : α → Option β} {l : List α} {r : List β} : l.map f = r.map some ↔ l.mapM f = some r := by
  rw [mapM_f2]
  induction l generalizing r with
  | nil => cases r <;> simp
  | cons a l ih => cases r <;> simp [ih]

/-- The numbers of columns. -/
theorem cols_numV {names : List String} {ks : List ℕ} {us : List U32} (h : ColsIs sf names ks)
    (h' : List.Forall₂ (fun k u => u32 k = some u) ks us) : List.Forall₂ (NumV sf) names us := by
  induction h generalizing us with
  | nil => cases h'; exact .nil
  | cons h1 _ ih => cases h' with | cons h2 h3 => exact .cons ⟨_, h1, h2⟩ (ih h3)

theorem cols_mapM (hN : Nums M S A sf) {names : List String} {us : List U32} (h : List.Forall₂ (NumV sf) names us)
    (w : Paper.Val S.voc) : us.mapM w = names.mapM (back (M := M) A sf w) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.mapM_cons, List.mapM_cons, ih, back_num hN h1]

theorem cols_map (hN : Nums M S A sf) {names : List String} {us : List U32} (h : List.Forall₂ (NumV sf) names us)
    (w : Paper.Val S.voc) : us.map w = names.map (back (M := M) A sf w) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, ih, back_num hN h1]

/-! ### Rows -/

theorem rows_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord [] c cc)
    (hl : liftClause cc = some cl) {cols : List (String × Efc.Ty)} {us : List U32}
    (hu : List.Forall₂ (NumV sf) (cols.map (·.1)) us) :
    Paper.rows Re (clauseBack S cl) us = Ef.rows M R cols c := by
  ext r
  simp only [Paper.rows, Ef.rows, Set.mem_setOf_eq, Bool.false_eq_true, if_false, Paper.Val.proj]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ((clause_num hN hR hr hc hl w).1 hw).2, (cols_mapM hN hu w).symm.trans h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, -, rfl⟩ := clause_ex hN hR hr hc hl hv
    exact ⟨w, hw, (cols_mapM hN hu w).trans h⟩

theorem filterRows_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) {cols : List (String × Efc.Ty)}
    (hc : ClauseIs' sf ord (cols.map (·.1)) c cc) (hl : liftClause cc = some cl) {us : List U32}
    (hu : List.Forall₂ (NumV sf) (cols.map (·.1)) us) :
    filterRows Re (clauseBack S cl) us = Ef.rows M R cols c true := by
  have hnam : ∀ x ∈ cols.map (·.1), (sf.vars.find x).isSome := fun x hx => by
    obtain ⟨y, -, k, hk, -⟩ := forall₂_mem_left hu hx; simp [hk]
  have hE : ∀ (r : List V) (E : Paper.Val S.voc), Gives us r E → NumsOf sf (cols.map (·.1)) E.dom := by
    rintro r E ⟨h1, h2⟩
    refine ⟨hnam, fun y => ⟨fun hy => ?_, fun ⟨x, hx, hv⟩ => ?_⟩⟩
    · have : E y ≠ none := by
        intro h; have hy : (E y).isSome := hy; rw [h] at hy; cases hy
      obtain ⟨x, hx, hv⟩ := forall₂_mem_right hu (h2 y this)
      exact ⟨x, hx, hv⟩
    · obtain ⟨y', hy', hv'⟩ := forall₂_mem_left hu hx
      have : y' = y := by
        obtain ⟨k, hk, h3⟩ := hv; obtain ⟨k', hk', h3'⟩ := hv'
        rw [hk] at hk'; cases hk'; rw [h3] at h3'; exact (Option.some.inj h3').symm
      subst this
      have h4 : E y' ∈ r.map some := by rw [← h1]; exact List.mem_map_of_mem hy'
      obtain ⟨d, -, hd⟩ := List.mem_map.1 h4
      show (E y').isSome; rw [← hd]; rfl
  ext r
  simp only [filterRows, Ef.rows, Set.mem_setOf_eq, if_true]
  constructor
  · rintro ⟨E, hg, hs⟩
    obtain ⟨v, hv, he⟩ := (clause_from hN hR hr hc hl (hE r E hg)).1 hs
    exact ⟨v, hv, mapM_ext he ((cols_mapM hN hu E).symm.trans (map_some.1 hg.1))⟩
  · rintro ⟨v, hv, h⟩
    classical
    obtain ⟨E, h1, h2⟩ := back_surj hN (fun x => if x ∈ cols.map (·.1) then v x else none) (fun x hx => by
      by_cases hc : x ∈ cols.map (·.1)
      · exact hnam x hc
      · rw [if_neg hc] at hx; cases hx)
    have hg : Gives us r E := by
      refine ⟨map_some.2 ?_, fun y hy => ?_⟩
      · rw [cols_mapM (M := M) hN hu E, h2, ← h]
        exact mapM_agree fun x hx => if_pos hx
      · obtain ⟨x, hx⟩ := h1 y (Option.isSome_iff_ne_none.2 hy)
        have e := back_num (M := M) (w := E) hN hx
        rw [h2] at e
        have hc : x ∈ cols.map (·.1) := by
          by_contra hc; exact hy (e.symm.trans (if_neg hc))
        obtain ⟨y', hy', hv'⟩ := forall₂_mem_left hu hc
        obtain ⟨k, hk, h3⟩ := hx; obtain ⟨k', hk', h3'⟩ := hv'
        rw [hk] at hk'; cases hk'; rw [h3] at h3'; cases h3'; exact hy'
    refine ⟨E, hg, (clause_from hN hR hr hc hl (hE r E hg)).2 ⟨v, hv, fun x d hx => ?_⟩⟩
    rw [h2] at hx
    dsimp only at hx
    split at hx
    · exact hx
    · cases hx

/-- The guards of filter lets that a clause gets do not change the rows. -/
theorem rows_expand {lets : List (String × FLet)} (hL : LetsOk M R lets) (cols : List (String × Efc.Ty)) (c : EClause) :
    Ef.rows M R cols (expand lets [] (cols.map (·.1)) c) = Ef.rows M R cols c := by
  ext r
  simp only [Ef.rows, Set.mem_setOf_eq, Bool.false_eq_true, if_false]
  rw [empty_params]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨v, hv, -, ha⟩ := expand_down hw
    exact ⟨v, hv, (mapM_agree fun x hx => ha x (by simp only [List.nil_append, List.mem_append]; exact .inl hx)).trans h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, he⟩ := expand_up (others := cols.map (·.1)) hL hv
    exact ⟨w, hw, mapM_ext he h⟩

theorem filterRows_expand {lets : List (String × FLet)} (hL : LetsOk M R lets) (cols : List (String × Efc.Ty)) (c : EClause) :
    Ef.rows M R cols (expand lets (cols.map (·.1)) [] c) true = Ef.rows M R cols c true := by
  ext r
  simp only [Ef.rows, Set.mem_setOf_eq, if_true]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨v, hv, -, ha⟩ := expand_down hw
    exact ⟨v, hv, (mapM_agree fun x hx => ha x (by simp only [List.append_nil, List.mem_append]; exact .inl hx)).trans h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, he⟩ := expand_up (others := []) hL hv
    exact ⟨w, hw, mapM_ext he h⟩

/-! ### Windows -/

def winE : Option (ℕ × Option ℕ) → ℕ × ℕ∞
  | none => (0, ⊤)
  | some (a, b) => (a, match b with | none => ⊤ | some b => (b : ℕ∞))

theorem active_win (s : Set (ℕ × List V)) (τ : ℕ) (w : Option (ℕ × Option ℕ)) :
    window (Voc := S.voc) s τ (winE w).1 (winE w).2 = active s τ w := by
  ext r
  simp only [window, active, Set.mem_setOf_eq]
  refine exists_congr fun t => ?_
  rcases w with _ | ⟨a, _ | b⟩
  · simp [winE, and_comm]
  · simp only [winE, le_top, and_true, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true]
    tauto
  · simp only [winE, Nat.cast_le, Option.mem_def, Option.some.injEq, forall_eq']
    tauto

theorem winE_zero (w : Option (ℕ × Option ℕ)) : (winE w).1 = 0 ↔ ∀ y ∈ w, y.1 = 0 := by
  rcases w with _ | ⟨a, b⟩ <;> simp [winE]

/-! ### Aggregations -/

theorem fin_map {α β γ : Type} {X : Set α} {Y : Set β} {f : α → β} (hi : Set.InjOn f X) (h : Y = f '' X) (hX : X.Finite)
    (hY : Y.Finite) {g : α → γ} {g' : β → γ} (hg : ∀ x ∈ X, g x = g' (f x)) :
    hY.toFinset.val.map g' = hX.toFinset.val.map g := by
  classical
  have h1 : hY.toFinset = hX.toFinset.image f := by ext b; simp [h]
  rw [h1, Finset.image_val_of_injOn (by intro a ha b hb; exact hi (by simpa using ha) (by simpa using hb)), Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx => (hg x (by simpa using hx)).symm

theorem lookup_zip {α : Type} : ∀ {ks : List String} {vs : List α}, ks.Nodup → ks.length = vs.length →
    ks.map (fun k => (ks.zip vs).lookup k) = vs.map some
  | [], [], _, _ => rfl
  | k :: ks, v :: vs, hn, hl => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have ih := lookup_zip h2 (by simpa using hl)
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, List.cons.injEq, true_and]
    rw [← ih]
    refine List.map_congr_left fun x hx => ?_
    have : (x == k) = false := by simpa using fun h : x = k => h1 (h ▸ hx)
    rw [this]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- In a valid order, the groups and results have different names. -/
theorem aggOrder_names {nm : String} {columns : List (String × Efc.Ty)} {groups : List String}
    {results : List (String × Efc.Ty)} {o : List ℕ} (h : Efc.Load.aggOrder nm columns groups results = .ok o)
    (hlen : columns.length = groups.length + results.length) : (groups ++ results.map (·.1)).Nodup := by
  have hv := aggOrder_valid h hlen
  obtain ⟨hs, -⟩ := aggOrder_spec h
  -- the place of a column depends on its name only
  have hf : ∃ F : String → ℕ, List.Forall₂ (fun (c : String × Efc.Ty) k => k = F c.1) columns o := by
    unfold Efc.Load.aggOrder at h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    rename_i order hord
    split at h
    · cases h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨fun n => match groups.findIdx? (· == n) with
      | some i => i
      | none => match results.findIdx? (·.1 == n) with
        | some i => groups.length + i
        | none => 0, ?_⟩
    refine (mapM_forall2 _ hord).imp fun c k hk => ?_
    obtain ⟨cn, ct⟩ := c
    simp only at hk ⊢
    split at hk
    · rename_i i hi
      simp only [pure, Except.pure, Except.ok.injEq] at hk; simp only [hi, hk]
    · rename_i hi
      split at hk
      · rename_i j hj
        simp only [pure, Except.pure, Except.ok.injEq] at hk; simp only [hi, hj, hk]
      · cases hk
  obtain ⟨F, hF⟩ := hf
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj heq
  have hj' : j < groups.length + results.length := by simpa using hj
  obtain ⟨n1, hn1⟩ := List.getElem_of_mem (hv.2 i (hij.trans hj'))
  obtain ⟨n2, hn2⟩ := List.getElem_of_mem (hv.2 j hj')
  obtain ⟨l1, g1⟩ := List.forall₂_iff_get.1 hs
  obtain ⟨-, g2⟩ := List.forall₂_iff_get.1 hF
  obtain ⟨h1, e1⟩ := hn1
  obtain ⟨h2, e2⟩ := hn2
  have a1 := g1 n1 (l1 ▸ h1) h1
  have a2 := g1 n2 (l1 ▸ h2) h2
  have b1 := g2 n1 (l1 ▸ h1) h1
  have b2 := g2 n2 (l1 ▸ h2) h2
  simp only [List.get_eq_getElem] at a1 a2 b1 b2
  rw [e1] at a1 b1
  rw [e2] at a2 b2
  rw [heq, a2] at a1
  have := Option.some.inj a1
  rw [← this, ← b2] at b1
  omega

theorem agg_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord [] c cc)
    (hl : liftClause cc = some cl) {ts : List TE} {cts : List Efc.Core.Term} {ets : eval.Terms V}
    (ht : TermIs.TermsIs sf (tes ts) cts) (hlt : liftTerms cts = some ets) {gs : List String} {us : List U32}
    (hu : List.Forall₂ (NumV sf) gs us) {op : Efc.Core.Operator} {g : U32}
    (hop : ∀ X, S.ωhat g X = M.agg op (S.ι' g).1 (S.ι' g).2 X) {cols : List (String × Efc.Ty)}
    (hι : S.ι' g = (ts.length, cols.length - gs.length)) {nm : String} {results : List (String × Efc.Ty)}
    {rs : List String} (hrs : results.map (·.1) = rs) {o : List ℕ}
    (ho : Efc.Load.aggOrder nm cols gs results = .ok o) {r out : List V} (hrow : OrdList (some o) r out)
    (q : U32) (Te : Paper.Tables S.voc) (Ts : Ef.Tables V) (τ : ℕ) :
    out ∈ Eval (.agg none q [] g (Terms.abs S ets) us (clauseBack S cl)) Re Te τ ↔
      ∃ X, eval M R Ts τ (.agg nm cols op ts gs rs c) = some (nm, X) ∧ r ∈ X := by
  obtain ⟨hs, hd⟩ := aggOrder_spec ho
  have hrl : results.length = rs.length := by rw [← hrs, List.length_map]
  have hol : o.length = r.length := hrow.1
  have hcl : cols.length = o.length := hs.length_eq
  have hlen : cols.length = gs.length + results.length := by
    have h1 : o.eraseDups.length ≤ o.length :=
      (List.subperm_of_subset (nodup_eraseDups o) fun x hx => List.mem_eraseDups.1 hx).length_le
    have h2 : (List.range r.length).Subperm o := List.subperm_of_subset List.nodup_range fun j hj => hrow.2.1 j (List.mem_range.1 hj)
    have h3 : (List.range r.length).Subperm (List.range (gs.length + results.length)) :=
      List.subperm_of_subset List.nodup_range fun j hj => by
        obtain ⟨x, -, hx⟩ := forall₂_mem_right hs (hrow.2.1 j (List.mem_range.1 hj))
        have := (List.getElem?_eq_some_iff.1 hx).1
        simpa using this
    have := h3.length_le
    simp only [List.length_range] at this
    omega
  have hnd := aggOrder_names ho hlen
  rw [hrs] at hnd
  obtain ⟨hn1, hn2, hn3⟩ := List.nodup_append.1 hnd
  rw [show cols.length - gs.length = rs.length by omega] at hι
  have hout := OrdList.eq (o := some o) hrow
  -- the row by names and by places
  have hW : ∀ (u : Vl M) (w : Fin rs.length → V),
      cols.mapM (fun x => if x.1 ∈ gs then u x.1 else (rs.zip (List.ofFn w)).lookup x.1) = some r ↔
        ∃ gv, gs.mapM u = some gv ∧ out = gv ++ List.ofFn w := by
    intro u w
    rw [← map_some]
    have h1 := agg_cols ho hlen (fun x => if x ∈ gs then u x else (rs.zip (List.ofFn w)).lookup x) r (by omega)
    rw [h1, ← hout, hrs, List.map_append]
    have e1 : gs.map (fun x => if x ∈ gs then u x else (rs.zip (List.ofFn w)).lookup x) = gs.map u :=
      List.map_congr_left fun x hx => if_pos hx
    have e2 : rs.map (fun x => if x ∈ gs then u x else (rs.zip (List.ofFn w)).lookup x) = (List.ofFn w).map some := by
      rw [← lookup_zip hn2 (by simp)]
      exact List.map_congr_left fun x hx => if_neg fun h => hn3 x h x hx rfl
    rw [e1, e2]
    constructor
    · intro h
      obtain ⟨l1, l2, h3, h4, h5⟩ := List.map_eq_append_iff.1 h.symm
      refine ⟨l1, map_some.1 h4.symm, ?_⟩
      rw [h3, List.map_injective_iff.2 (Option.some_injective _) h5]
    · rintro ⟨gv, h3, rfl⟩
      rw [List.map_append, map_some.2 h3]
  simp only [eval, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', Set.mem_setOf_eq, hW]
  -- the arities
  have key : ∀ (p : ℕ × ℕ) (F : Multiset (Fin p.1 → V) → Finset (Fin p.2 → V)), p = (ts.length, rs.length) →
      (∀ X, F X = M.agg op p.1 p.2 X) →
      ((∃ vb ∈ (clauseBack S cl).sem Re, ∃ gv, vb.proj us = some gv ∧
        ∃ hfin : {v | v ∈ (clauseBack S cl).sem Re ∧ us.map v = us.map vb}.Finite, ∃ X : Multiset (Fin p.1 → V),
          X.map some = hfin.toFinset.val.map (fun v => (Term.evalList v (Terms.abs S ets)).bind (toVec _)) ∧
          ∃ w ∈ F X, out = gv ++ List.ofFn w) ↔
      ∃ u ∈ clause M R ∅ c, ∃ fin : {v | v ∈ clause M R ∅ c ∧ gs.map v = gs.map u}.Finite,
        ∃ X : Multiset (Fin ts.length → V),
          X.map some = fin.toFinset.val.map (fun v => (value v ts).bind (toVec _)) ∧
          ∃ w ∈ M.agg op ts.length rs.length X, ∃ gv, gs.mapM u = some gv ∧ out = gv ++ List.ofFn w) := by
    rintro _ F rfl hF
    have hinj : ∀ vb, Set.InjOn (back (M := M) A sf) {v | v ∈ (clauseBack S cl).sem Re ∧ us.map v = us.map vb} :=
      fun vb a ha b hb h => back_inj hN ((clause_num (M := M) hN hR hr hc hl a).1 ha.1).1
        ((clause_num (M := M) hN hR hr hc hl b).1 hb.1).1 h
    have himg : ∀ vb, {v | v ∈ clause M R ∅ c ∧ gs.map v = gs.map (back (M := M) A sf vb)} =
        back A sf '' {v | v ∈ (clauseBack S cl).sem Re ∧ us.map v = us.map vb} := by
      intro vb; ext v
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨w, hw, -, rfl⟩ := clause_ex hN hR hr hc hl h1
        exact ⟨w, ⟨hw, by rw [cols_map (M := M) hN hu, cols_map (M := M) hN hu]; exact h2⟩, rfl⟩
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        exact ⟨((clause_num hN hR hr hc hl w).1 h1).2, by
          rw [← cols_map (M := M) hN hu, ← cols_map (M := M) hN hu]; exact h2⟩
    have hval : ∀ v : Paper.Val S.voc, (Term.evalList v (Terms.abs S ets)).bind (toVec ts.length) =
        (value (back (M := M) A sf v) ts).bind (toVec ts.length) := fun v => by rw [evals_num hN v ht hlt]
    constructor
    · rintro ⟨vb, h1, gv, h2, hfin, X, h3, w, h4, h5⟩
      have hfin' : {v | v ∈ clause M R ∅ c ∧ gs.map v = gs.map (back (M := M) A sf vb)}.Finite := by
        rw [himg]; exact hfin.image _
      refine ⟨back A sf vb, ((clause_num hN hR hr hc hl vb).1 h1).2, hfin', X, ?_, w, by rw [← hF]; exact h4, gv,
        (cols_mapM hN hu vb).symm.trans h2, h5⟩
      rw [h3]
      exact (fin_map (hinj vb) (himg vb) hfin hfin' fun v _ => hval v).symm
    · rintro ⟨u, h1, hfin', X, h3, w, h4, gv, h2, h5⟩
      obtain ⟨vb, hw, -, rfl⟩ := clause_ex hN hR hr hc hl h1
      have hfin : {v | v ∈ (clauseBack S cl).sem Re ∧ us.map v = us.map vb}.Finite := by
        have := hfin'; rw [himg] at this; exact Set.Finite.of_finite_image this (hinj vb)
      refine ⟨vb, hw, gv, (cols_mapM hN hu vb).trans h2, hfin, X, ?_, w, by rw [hF]; exact h4, h5⟩
      rw [h3]
      exact fin_map (hinj vb) (himg vb) hfin hfin' fun v _ => hval v
  exact key (S.ι' g) (S.ωhat g) hι hop

end EnfflashVerified.Gen.Ef.EfProof
