/-
  **One definition of an `.ef` file and what the engine makes of it** have the same rows, in the same relations and tables:
  a let or table (`rows_num`, with `rows_expand`), a filter let (`filterRows_num`) and an aggregation (`agg_num`).
-/
import Proof.Named.EfValidate
import Proof.Compiler.AggOrder

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M] {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {ord : Efc.AMap (List ℕ)} {Rd : String → Prop} {R : Rels V} {Re : Draft.Interpretation S.voc}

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
  rw [moveAll_meets hc.bound] at hv
  obtain ⟨κ, hκ, -, -, hd⟩ := hv
  intro x hx
  have hx : x ∈ {x | (v x).isSome} := hx
  rw [hd] at hx
  exact (List.mem_append.1 hx).elim (hP x) (guard_named hN hR hr hc hl hκ x)

theorem empty_params : (∅ : Set String) = {x | x ∈ ([] : List String)} := by ext; simp

theorem numsOf_nil : NumsOf sf [] (∅ : Set U32) := ⟨by simp, by simp⟩

theorem clause_ex (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause} {params : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord params c cc)
    (hl : liftClause cc = some cl) {Y : Set U32} (hY : NumsOf sf params Y) {v : Vl M} (hv : v ∈ clause M R {x | x ∈ params} c) :
    ∃ w ∈ (clauseBack S cl).sem (V := S.voc) Re Y, Numd sf w ∧ back A sf w = v := by
  obtain ⟨w, h1, rfl⟩ := back_surj hN v (clause_named hN hR hr hc hl hY.1 hv)
  exact ⟨w, (clause_num hN hR hr hc hl hY w).2 ⟨h1, hv⟩, h1, rfl⟩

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
    (w : Draft.Val S.voc) : us.mapM w = names.mapM (back (M := M) A sf w) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.mapM_cons, List.mapM_cons, ih, back_num hN h1]

theorem cols_map (hN : Nums M S A sf) {names : List String} {us : List U32} (h : List.Forall₂ (NumV sf) names us)
    (w : Draft.Val S.voc) : us.map w = names.map (back (M := M) A sf w) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, ih, back_num hN h1]

/-! ### Rows -/

/-- The rows of a clause by names, for the columns `cols`; of a filter let if `filter`. -/
def rowsE (M : Meaning V) [NamesOf M] (R : Rels V) (cols : List (String × Efc.Ty)) (c : EClause) (filter : Bool := false) : Set (List V) :=
  {r | ∃ v ∈ clause M R (if filter then {x | x ∈ cols.map (·.1)} else ∅) c, (cols.map (·.1)).mapM v = some r}

theorem dcol_vars (cols : List (String × Efc.Ty)) : (cols.map dcol).map Draft.Col.var = cols.map (·.1) := by
  rw [List.map_map]; rfl

theorem rows_dc {c : EClause} (hF : Full c) (R : Rels V) (cols : List (String × Efc.Ty)) :
    Draft.rows (V := VE M) R (dc c) ((cols.map dcol).map Draft.Col.var) = rowsE M R cols c := by
  rw [dcol_vars]; unfold Draft.rows rowsE; rw [clause_dc R ∅ hF]; rfl

theorem filterRows_dc {c : EClause} (hF : Full c) (R : Rels V) (cols : List (String × Efc.Ty)) :
    Draft.rows (V := VE M) R (dc c) ((cols.map dcol).map Draft.Col.var) {x | x ∈ (cols.map dcol).map Draft.Col.var} = rowsE M R cols c true := by
  rw [dcol_vars]; unfold Draft.rows rowsE; rw [clause_dc R _ hF]; rfl

theorem rows_numX (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause} {params : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord params c cc)
    (hl : liftClause cc = some cl) {Y : Set U32} (hY : NumsOf sf params Y) {xs : List String} {us : List U32}
    (hu : List.Forall₂ (NumV sf) xs us) :
    Draft.rows (V := S.voc) Re (clauseBack S cl) us Y = {r | ∃ v ∈ clause M R {x | x ∈ params} c, xs.mapM v = some r} := by
  ext r
  simp only [Draft.rows, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ((clause_num hN hR hr hc hl hY w).1 hw).2, (cols_mapM hN hu w).symm.trans h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, -, rfl⟩ := clause_ex hN hR hr hc hl hY hv
    exact ⟨w, hw, (cols_mapM hN hu w).trans h⟩

theorem rows_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord [] c cc)
    (hl : liftClause cc = some cl) {cols : List (String × Efc.Ty)} {us : List U32}
    (hu : List.Forall₂ (NumV sf) (cols.map (·.1)) us) :
    Draft.rows (V := S.voc) Re (clauseBack S cl) us = rowsE M R cols c := by
  rw [rows_numX (M := M) hN hR hr hc hl numsOf_nil hu, ← empty_params]; rfl

theorem numsOf_cols (hN : Nums M S A sf) {xs : List String} {us : List U32} (hu : List.Forall₂ (NumV sf) xs us) :
    NumsOf sf xs {y | y ∈ us} := by
  refine ⟨fun x hx => ?_, fun y => ⟨fun hy => ?_, fun ⟨x, hx, k, hk, h1⟩ => ?_⟩⟩
  · obtain ⟨y, -, k, hk, -⟩ := forall₂_mem_left hu hx; simp [hk]
  · obtain ⟨x, hx, hv⟩ := forall₂_mem_right hu hy; exact ⟨x, hx, hv⟩
  · obtain ⟨y', hy', k', hk', h2⟩ := forall₂_mem_left hu hx
    rw [hk] at hk'; cases hk'; rw [h1] at h2; cases h2; exact hy'

theorem filterRows_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) {cols : List (String × Efc.Ty)}
    (hc : ClauseIs' sf ord (cols.map (·.1)) c cc) (hl : liftClause cc = some cl) {us : List U32}
    (hu : List.Forall₂ (NumV sf) (cols.map (·.1)) us) :
    Draft.rows (V := S.voc) Re (clauseBack S cl) us {y | y ∈ us} = rowsE M R cols c true := by
  rw [rows_numX (M := M) hN hR hr hc hl (numsOf_cols hN hu) hu]; rfl

/-- The guards of filter lets that a clause gets do not change the rows. -/
theorem rows_expand {lets : List (String × FLet)} (hL : LetsOk M R lets) (cols : List (String × Efc.Ty)) (c : EClause) :
    rowsE M R cols (expand lets [] (cols.map (·.1)) c) = rowsE M R cols c := by
  ext r
  simp only [rowsE, Set.mem_setOf_eq, Bool.false_eq_true, if_false]
  rw [empty_params]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨v, hv, -, ha⟩ := expand_down hw
    exact ⟨v, hv, (mapM_agree fun x hx => ha x (by simp only [List.nil_append, List.mem_append]; exact .inl hx)).trans h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, he⟩ := expand_up (others := cols.map (·.1)) hL hv
    exact ⟨w, hw, mapM_ext he h⟩

theorem filterRows_expand {lets : List (String × FLet)} (hL : LetsOk M R lets) (cols : List (String × Efc.Ty)) (c : EClause) :
    rowsE M R cols (expand lets (cols.map (·.1)) [] c) true = rowsE M R cols c true := by
  ext r
  simp only [rowsE, Set.mem_setOf_eq, if_true]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨v, hv, -, ha⟩ := expand_down hw
    exact ⟨v, hv, (mapM_agree fun x hx => ha x (by simp only [List.append_nil, List.mem_append]; exact .inl hx)).trans h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, he⟩ := expand_up (others := []) hL hv
    exact ⟨w, hw, mapM_ext he h⟩

/-! ### Aggregations -/

theorem fin_map {α β γ : Type} {X : Set α} {Y : Set β} {f : α → β} (hi : Set.InjOn f X) (h : Y = f '' X) (hX : X.Finite)
    (hY : Y.Finite) {g : α → γ} {g' : β → γ} (hg : ∀ x ∈ X, g x = g' (f x)) :
    hY.toFinset.val.map g' = hX.toFinset.val.map g := by
  classical
  have h1 : hY.toFinset = hX.toFinset.image f := by ext b; simp [h]
  rw [h1, Finset.image_val_of_injOn (by intro a ha b hb; exact hi (by simpa using ha) (by simpa using hb)), Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx => (hg x (by simpa using hx)).symm

theorem lookup_zip {K α : Type} [BEq K] [LawfulBEq K] : ∀ {ks : List K} {vs : List α}, ks.Nodup → ks.length = vs.length →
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

/-- The columns of the groups, then those of the results. -/
theorem split_cols {K α : Type} [BEq K] [LawfulBEq K] {gs ys : List K} [∀ x, Decidable (x ∈ gs)] (hn : ys.Nodup)
    (hd : ∀ x ∈ ys, x ∉ gs) (u : K → Option α) {w : List α} (hw : w.length = ys.length) (out : List α) :
    (gs ++ ys).map (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = out.map some ↔
      ∃ gv, gs.mapM u = some gv ∧ out = gv ++ w := by
  have e1 : gs.map (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = gs.map u :=
    List.map_congr_left fun x hx => if_pos hx
  have e2 : ys.map (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = w.map some := by
    rw [← lookup_zip hn hw.symm]
    exact List.map_congr_left fun x hx => if_neg (hd x hx)
  rw [List.map_append, e1, e2]
  constructor
  · intro h
    obtain ⟨l1, l2, h3, h4, h5⟩ := List.map_eq_append_iff.1 h.symm
    refine ⟨l1, map_some.1 h4.symm, ?_⟩
    rw [h3, List.map_injective_iff.2 (Option.some_injective _) h5]
  · rintro ⟨gv, h3, rfl⟩
    rw [List.map_append, map_some.2 h3]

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

theorem evalList?_length {Voc : Draft.Vocabulary} {v : Draft.Val Voc} {ts : List (Draft.Term Voc.toNames)} {r : List Voc.𝔻}
    (h : Draft.evalList? v ts = some r) : r.length = ts.length := (mapM_get.1 h).1.symm

theorem agg_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause} (hF : Full c)
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord [] c cc)
    (hl : liftClause cc = some cl) {ts : List TE} {cts : List Efc.Core.Term} {ets : eval.Terms V}
    (ht : TermIs.TermsIs sf (tes ts) cts) (hlt : liftTerms cts = some ets) {gs : List String} {us : List U32}
    (hu : List.Forall₂ (NumV sf) gs us) {op : Efc.Core.Operator} {g : U32}
    (hop : ∀ X w, w ∈ S.ωhat g (S.ι' g).2 X ↔ w ∈ M.agg op (S.ι' g).1 (S.ι' g).2 X ∧ w.length = (S.ι' g).2)
    {cols : List (String × Efc.Ty)}
    (hι : S.ι' g = (ts.length, cols.length - gs.length)) {nm : String} {results : List (String × Efc.Ty)}
    {rs : List String} (hrs : results.map (·.1) = rs) {o : List ℕ}
    (ho : Efc.Load.aggOrder nm cols gs results = .ok o) {r out : List V} (hrow : OrdList (some o) r out)
    (q : U32) {cs : List (Draft.Col S.voc.toNames)} {ys : List U32} (hcs : cs.map Draft.Col.var = us ++ ys) (hyn : ys.Nodup)
    (hyd : ∀ x ∈ ys, x ∉ us) (hyl : ys.length = (S.ι' g).2)
    (Te : Draft.Tables S.voc) (Ts : Tables V) (τ : ℕ) :
    out ∈ Draft.Eval (V := S.voc) (.agg none q cs g (Terms.abs S ets) us ys (clauseBack S cl)) Re Te τ ↔
      r ∈ Draft.Eval (V := VE M) (di (.agg nm cols op ts gs rs c)) R Ts τ := by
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
  rw [hι] at hop hyl
  have hyl : ys.length = rs.length := hyl
  have hout := OrdList.eq (o := some o) hrow
  -- the row by names
  have hW : ∀ (u : Vl M) (w : List V), w.length = rs.length →
      (((cols.map dcol).map Draft.Col.var).mapM (fun x => if x ∈ gs then u x else (rs.zip w).lookup x) = some r ↔
        ∃ gv, gs.mapM u = some gv ∧ out = gv ++ w) := by
    intro u w hw
    rw [dcol_vars, ← map_some, List.map_map]
    refine (agg_cols ho hlen (fun x => if x ∈ gs then u x else (rs.zip w).lookup x) r (by omega)).trans ?_
    rw [← hout, hrs]
    exact split_cols hn2 (fun x hx h => hn3 x h x hx rfl) u hw out
  -- the results
  have hA : ∀ (X : Multiset (List V)), X ≠ 0 → (∀ r ∈ X, r.length = ts.length) → ∀ w,
      w ∈ S.ωhat g ys.length X ↔ w ∈ NamesOf.agg M (opName op) rs.length X := fun X h0 hX w => by
    rw [NamesOf.agg_of op ts.length rs.length X h0 hX w, hyl]; exact hop X w
  have hAl : ∀ (X : Multiset (List V)), ∀ w ∈ S.ωhat g ys.length X, w.length = rs.length := fun X w hw => by
    rw [hyl] at hw; exact ((hop X w).1 hw).2
  have hY : NumsOf sf [] (∅ : Set U32) := numsOf_nil
  have hinj : ∀ vb, Set.InjOn (back (M := M) A sf) {v | v ∈ (clauseBack S cl).sem (V := S.voc) Re ∅ ∧ us.map v = us.map vb} :=
    fun vb a ha b hb h => back_inj hN ((clause_num (M := M) hN hR hr hc hl hY a).1 ha.1).1
      ((clause_num (M := M) hN hR hr hc hl hY b).1 hb.1).1 h
  have himg : ∀ vb, {v | v ∈ clause M R ∅ c ∧ gs.map v = gs.map (back (M := M) A sf vb)} =
      back A sf '' {v | v ∈ (clauseBack S cl).sem (V := S.voc) Re ∅ ∧ us.map v = us.map vb} := by
    intro vb; ext v
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hw, -, rfl⟩ := clause_ex hN hR hr hc hl hY (empty_params ▸ h1)
      exact ⟨w, ⟨hw, by rw [cols_map (M := M) hN hu, cols_map (M := M) hN hu]; exact h2⟩, rfl⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      exact ⟨empty_params ▸ ((clause_num hN hR hr hc hl hY w).1 h1).2, by
        rw [← cols_map (M := M) hN hu, ← cols_map (M := M) hN hu]; exact h2⟩
  have hval : ∀ v : Draft.Val S.voc, Draft.evalList? (V := S.voc) v (Terms.abs S ets) =
      Draft.evalList? (V := VE M) (back (M := M) A sf v) (ts.map dt) := fun v => evals_num hN v ht hlt
  -- the multisets are not empty, and their rows have the right length
  have hX : ∀ (u : Vl M) (_ : u ∈ clause M R ∅ c) (fin : {v | v ∈ clause M R ∅ c ∧ gs.map v = gs.map u}.Finite)
      (X : Multiset (List V)), X.map some = fin.toFinset.val.map (Draft.evalList? (V := VE M) · (ts.map dt)) →
      X ≠ 0 ∧ ∀ r ∈ X, r.length = ts.length := by
    intro u hu' fin X h
    constructor
    · rintro rfl
      have : u ∈ fin.toFinset.val := by
        show u ∈ fin.toFinset; rw [Set.Finite.mem_toFinset]; exact ⟨hu', rfl⟩
      rw [Multiset.map_zero, eq_comm, Multiset.map_eq_zero] at h
      rw [h] at this; exact Multiset.notMem_zero _ this
    · intro r hr
      have : some r ∈ X.map some := Multiset.mem_map_of_mem _ hr
      rw [h] at this
      obtain ⟨v, -, hv⟩ := Multiset.mem_map.1 this
      have := evalList?_length hv
      rwa [List.length_map] at this
  simp only [di, Draft.Eval, Set.mem_setOf_eq]
  rw [clause_dc R ∅ hF]
  constructor
  · rintro ⟨vb, h1, hfin, X, h3, w, h4, h5⟩
    have hwl := hAl X w h4
    rw [hcs, ← map_some] at h5
    obtain ⟨gv, h2, h6⟩ := (@split_cols U32 V (instBEqOfDecidableEq (α := U32)) _ us ys _ hyn hyd vb w (hwl.trans hyl.symm) out).1 h5
    have hfin' : {v | v ∈ clause M R ∅ c ∧ gs.map v = gs.map (back (M := M) A sf vb)}.Finite := by
      rw [himg]; exact hfin.image _
    have hm : back (M := M) A sf vb ∈ clause M R ∅ c := empty_params ▸ ((clause_num hN hR hr hc hl hY vb).1 h1).2
    have h3' : X.map some = hfin'.toFinset.val.map (Draft.evalList? (V := VE M) · (ts.map dt)) := by
      rw [h3]; exact (fin_map (hinj vb) (himg vb) hfin hfin' fun v _ => hval v).symm
    obtain ⟨x1, x2⟩ := hX _ hm hfin' X h3'
    exact ⟨back A sf vb, hm, hfin', X, h3', w, (hA X x1 x2 w).1 h4,
      (hW _ w hwl).2 ⟨gv, (cols_mapM hN hu vb).symm.trans h2, h6⟩⟩
  · rintro ⟨u, h1, hfin', X, h3', w, h4, h5⟩
    obtain ⟨x1, x2⟩ := hX _ h1 hfin' X h3'
    have h4 := (hA X x1 x2 w).2 h4
    have hwl := hAl X w h4
    obtain ⟨gv, h2, h6⟩ := (hW u w hwl).1 h5
    obtain ⟨vb, hw, -, rfl⟩ := clause_ex hN hR hr hc hl hY (empty_params ▸ h1)
    have hfin : {v | v ∈ (clauseBack S cl).sem (V := S.voc) Re ∅ ∧ us.map v = us.map vb}.Finite := by
      have := hfin'; rw [himg] at this; exact Set.Finite.of_finite_image this (hinj vb)
    refine ⟨vb, hw, hfin, X, ?_, w, h4, by
      rw [hcs, ← map_some]; exact (@split_cols U32 V (instBEqOfDecidableEq (α := U32)) _ us ys _ hyn hyd vb w (hwl.trans hyl.symm) out).2 ⟨gv, (cols_mapM hN hu vb).trans h2, h6⟩⟩
    rw [h3']
    exact fin_map (hinj vb) (himg vb) hfin hfin' fun v _ => hval v

end EnfflashVerified.Gen.Ef.EfProof
