import Proof.New.Lift
import Proof.New.Pull
import Proof.New.SharpenGo
import Proof.New.SharpenPol
import Efc.LetMore

/-! # The normal form of the LETs keeps the meaning (`norm_sat`) -/
namespace EnfflashVerified.LetMore
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen EnfflashVerified.Lift
variable {M : Meaning}

/-! ## `top` -/

theorem letsUp_sat {φ : MFOTL} {σ v j} : (Efc.Pol.letsUp φ).On M σ v j ↔ φ.On M σ v j := by
  unfold Efc.Pol.letsUp
  split
  · rename_i ls φ' h; exact wrap_sat.trans (raise_sat h)
  · exact Iff.rfl

/-! ## Uses -/

theorem replE_wrap {e A} : ∀ (ls : List Let) (β : MFOTL),
    replE e A (wrap ls β) = wrap (ls.map fun k => { k with body := replE e A k.body }) (replE e A β)
  | [], _ => rfl
  | l :: ls, β => by
    have := replE_wrap (e := e) (A := A) ls β
    simp only [wrap, List.foldr_cons, List.map_cons] at this ⊢
    simp only [replE, this]

theorem chain_wrap : ∀ φ : MFOTL, wrap (chain φ).1 (chain φ).2 = φ := by
  intro φ
  fun_induction chain φ with
  | case1 h e xs φ ψ ls β hc ih => simp only [wrap, List.foldr_cons] at ih ⊢; rw [hc] at ih; simp [ih]
  | case2 φ h => rfl

theorem ext_congr {σ : Read} {r : String} {xs : List String} {φ φ' : MFOTL} (h : ∀ v j, φ'.On M σ v j ↔ φ.On M σ v j) :
    (⟨σ.τ, fun j => σ.D j ∪ {ev | ∃ v', ev = (r, xs.map v') ∧ φ'.On M σ v' j}, σ.mono⟩ : Read) =
    ⟨σ.τ, fun j => σ.D j ∪ {ev | ∃ v', ev = (r, xs.map v') ∧ φ.On M σ v' j}, σ.mono⟩ := by
  congr 1; funext j; ext ev; simp only [Set.mem_union, Set.mem_setOf_eq, h]

/-- The free variables stay, if those of each replacement are those of the use. -/
theorem frees_replE {e A} : ∀ φ : MFOTL,
    (∀ ts ∈ usesOf e φ, (A ts).frees = Draft.Formula.frees (.pred (L := ToolNames) e ts)) → (replE e A φ).frees = φ.frees := by
  intro φ
  fun_induction replE e A φ <;> simp_all [ops, usesOf]

/-- A replacement that means the same as the use, on every trace. -/
theorem replE_pt {e A} : ∀ φ : MFOTL,
    (∀ ts ∈ usesOf e φ, (A ts).frees = Draft.Formula.frees (.pred (L := ToolNames) e ts) ∧
      ∀ σ v j, (A ts).On M σ v j ↔ (e, ts.map (Draft.Term.value M v)) ∈ σ.D j) →
    ∀ σ v j, (replE e A φ).On M σ v j ↔ φ.On M σ v j := by
  intro φ
  fun_induction replE e A φ with
  | case1 h ts => intro hu σ v j; simp only [ops]; exact (hu ts (by simp [usesOf])).2 σ v j
  | case2 h q ts hq => intro _ σ v j; exact Iff.rfl
  | case3 ts => intro hu σ v j; simp only [ops]; exact (hu ts (by simp [usesOf])).2 σ v j
  | case4 q ts hq => intro _ σ v j; exact Iff.rfl
  | case5 => intro _ σ v j; exact Iff.rfl
  | case6 t c => intro _ σ v j; exact Iff.rfl
  | case7 h φ _ ih => intro hu σ v j; simp only [ops]; exact ih (by simpa [usesOf] using hu) σ v j
  | case8 φ ih => intro hu σ v j; simp only [ops]; exact not_congr (ih (by simpa [usesOf] using hu) σ v j)
  | case9 x φ ih => intro hu σ v j; simp only [ops]; exact exists_congr fun _ => ih (by simpa [usesOf] using hu) σ _ j
  | case10 i φ ih => intro hu σ v j; simp only [ops, ih (by simpa [usesOf] using hu)]
  | case11 i φ ih => intro hu σ v j; simp only [ops, ih (by simpa [usesOf] using hu)]
  | case12 ys op ts gs φ ih =>
    intro hu σ v j
    simp only [ops, Group, ih (by simpa [usesOf] using hu), frees_replE φ (fun ts h => (hu ts (by simpa [usesOf] using h)).1)]
  | case13 φ ψ ih1 ih2 =>
    intro hu σ v j; simp only [usesOf, List.mem_append] at hu
    simp only [ops]; exact and_congr (ih1 (fun ts h => hu ts (.inl h)) σ v j) (ih2 (fun ts h => hu ts (.inr h)) σ v j)
  | case14 i φ ψ ih1 ih2 =>
    intro hu σ v j; simp only [usesOf, List.mem_append] at hu
    simp only [ops, ih1 (fun ts h => hu ts (.inl h)), ih2 (fun ts h => hu ts (.inr h))]
  | case15 i φ ψ ih1 ih2 =>
    intro hu σ v j; simp only [usesOf, List.mem_append] at hu
    simp only [ops, ih1 (fun ts h => hu ts (.inl h)), ih2 (fun ts h => hu ts (.inr h))]
  | case16 f xs φ ψ ih1 ih2 =>
    intro hu σ v j; simp only [usesOf, List.mem_append] at hu
    simp only [ops]
    rw [ext_congr (ih1 (fun ts h => hu ts (.inl h)) σ)]
    exact ih2 (fun ts h => hu ts (.inr h)) _ v j

/-! ## `flat` -/

theorem eq_sat (hM : M.Ok) {t u : Term} {σ : Read} {v j} :
    (Draft.Formula.eq (.app "eq" [t, u]) (.Int 1) : MFOTL).On M σ v j ↔ t.value M v = u.value M v := by
  simp only [ops, List.map_cons, List.map_nil]; exact hM.eq _ _

theorem value_upd {t : Term} {y : String} (h : y ∉ t.frees) (v : String → Value) (d) :
    t.value M (Function.update v y d) = t.value M v :=
  eval_fv t fun x hx => Function.update_of_ne (by rintro rfl; exact h (mem_varsL.1 hx)) _ _

/-- The hypothesis of `fold_sat`: the fresh variables are distinct, and in no argument. -/
def FlOk (ps : List (Term × String × Bool)) (pre : List Term) : Prop :=
  (ps.map (·.2.1)).Nodup ∧ ∀ y ∈ ps.map (·.2.1), (∀ t ∈ pre, y ∉ t.frees) ∧ ∀ p ∈ ps, y ∉ p.1.frees

theorem FlOk.tail {p : Term × String × Bool} {ps pre} (h : FlOk (p :: ps) pre) : FlOk ps (pre ++ [flSel p]) := by
  obtain ⟨hn, hy⟩ := h
  refine ⟨(List.nodup_cons.1 hn).2, fun y hyps => ?_⟩
  obtain ⟨h1, h2⟩ := hy y (List.mem_cons_of_mem _ hyps)
  refine ⟨fun t ht => ?_, fun q hq => h2 q (List.mem_cons_of_mem _ hq)⟩
  rcases List.mem_append.1 ht with ht | ht
  · exact h1 t ht
  · rw [List.mem_singleton] at ht; subst ht; unfold flSel; split
    · exact h2 p List.mem_cons_self
    · simp only [ops, Set.mem_singleton_iff]; rintro rfl; exact (List.nodup_cons.1 hn).1 hyps

theorem fold_sat (hM : M.Ok) {e : String} : ∀ (ps : List (Term × String × Bool)) (pre : List Term), FlOk ps pre →
    ∀ σ v j, (ps.foldr flStep (.note (words ["pred"]) (.pred e (pre ++ ps.map flSel)))).On M σ v j ↔
      (e, (pre ++ ps.map Prod.fst).map (Draft.Term.value M v)) ∈ σ.D j
  | [], pre, _, σ, v, j => by simp [ops]
  | p :: ps, pre, hok, σ, v, j => by
    have h' := fold_sat hM (e := e) ps (pre ++ [flSel p]) hok.tail
    have hb : pre ++ (p :: ps).map flSel = (pre ++ [flSel p]) ++ ps.map flSel := by simp
    have hy0 := hok.2 p.2.1 List.mem_cons_self
    rw [List.foldr_cons, hb, flStep]
    split
    · rename_i hp; rw [h']; simp [flSel, hp]
    · rename_i hp
      simp only [on_note, on_ex, on_and, eq_sat hM, value_var, Function.update_self, value_upd (hy0.2 p List.mem_cons_self)]
      have hs : flSel p = .var p.2.1 := by simp [flSel, hp]
      have hl : ∀ v', (pre ++ [flSel p] ++ ps.map Prod.fst).map (Draft.Term.value M (Function.update v' p.2.1 (p.1.value M v'))) =
          (pre ++ (p :: ps).map Prod.fst).map (Draft.Term.value M v') := fun v' => by
        rw [hs]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, value_var,
          Function.update_self]
        congr 1
        · exact List.map_congr_left fun t ht => value_upd (hy0.1 t ht) _ _
        · congr 1
          exact List.map_congr_left fun t ht => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht; exact value_upd (hy0.2 q (List.mem_cons_of_mem _ hq)) _ _
      constructor
      · rintro ⟨d, rfl, h2⟩; rw [h', hl] at h2; exact h2
      · intro h; exact ⟨_, rfl, by rw [h', hl]; exact h⟩

theorem fold_frees {e : String} : ∀ (ps : List (Term × String × Bool)) (pre : List Term), FlOk ps pre →
    (ps.foldr flStep (.note (words ["pred"]) (.pred e (pre ++ ps.map flSel)))).frees =
      Draft.Formula.frees (.pred (L := ToolNames) e (pre ++ ps.map Prod.fst))
  | [], pre, _ => by simp [ops]
  | p :: ps, pre, hok => by
    have h' := fold_frees (e := e) ps (pre ++ [flSel p]) hok.tail
    have hb : pre ++ (p :: ps).map flSel = (pre ++ [flSel p]) ++ ps.map flSel := by simp
    have hy0 := hok.2 p.2.1 List.mem_cons_self
    rw [List.foldr_cons, hb, flStep]
    split
    · rename_i hp; rw [h']; simp [flSel, hp]
    · rename_i hp
      have hs : flSel p = .var p.2.1 := by simp [flSel, hp]
      simp only [frees_note, frees_ex, frees_and, frees_eq, frees_app]
      rw [h']
      simp only [frees_pred, hs]
      ext x
      simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, List.mem_append, List.mem_cons,
        List.mem_map, List.not_mem_nil, or_false]
      have hv : ∀ t : Term, t = .var p.2.1 → x ∈ t.frees → x = p.2.1 := by rintro t rfl h; simpa [ops] using h
      constructor
      · rintro ⟨h1, hx⟩
        rcases h1 with ⟨t, ht | ht, hxt⟩ | ⟨t, (ht | ht) | ⟨a, ha, rfl⟩, hxt⟩
        · exact (hx (hv t ht hxt)).elim
        · exact ⟨t, .inr ⟨p, .inl rfl, ht.symm⟩, hxt⟩
        · exact ⟨t, .inl ht, hxt⟩
        · exact (hx (hv t ht hxt)).elim
        · exact ⟨a.1, .inr ⟨a, .inr ha, rfl⟩, hxt⟩
      · rintro ⟨t, ht, hxt⟩
        rcases ht with ht | ⟨a, ha | ha, rfl⟩
        · exact ⟨.inr ⟨t, .inl (.inl ht), hxt⟩, by rintro rfl; exact hy0.1 t ht hxt⟩
        · subst ha; exact ⟨.inl ⟨a.1, .inr rfl, hxt⟩, by rintro rfl; exact hy0.2 a List.mem_cons_self hxt⟩
        · exact ⟨.inr ⟨a.1, .inr ⟨a, ha, rfl⟩, hxt⟩, by rintro rfl; exact hy0.2 a (List.mem_cons_of_mem _ ha) hxt⟩

theorem zip_snd_sub {α β : Type} : ∀ (ts : List α) (ys : List β), List.Sublist ((ts.zip ys).map Prod.snd) ys
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: ts, y :: ys => by simpa using (zip_snd_sub ts ys).cons_cons y

theorem zip_mid_sub {α β γ : Type} : ∀ (ts : List α) (ys : List β) (bs : List γ), List.Sublist ((ts.zip (ys.zip bs)).map (·.2.1)) ys
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | _ :: ts, y :: ys, _ :: bs => by simpa using (zip_mid_sub ts ys bs).cons_cons y

theorem flOk_zip {ts : List Term} {ys : List String} {bs : List Bool} (hn : ys.Nodup) (hd : ∀ y ∈ ys, ∀ t ∈ ts, y ∉ t.frees) :
    FlOk (ts.zip (ys.zip bs)) [] :=
  ⟨hn.sublist (zip_mid_sub ts ys bs), fun y hy => ⟨by simp, fun p hp =>
    hd y ((zip_mid_sub ts ys bs).subset hy) p.1 (List.of_mem_zip hp).1⟩⟩

theorem flatBy_sat (hM : M.Ok) {ys bs e ts} (hn : ys.Nodup) (hd : ∀ y ∈ ys, ∀ t ∈ ts, y ∉ t.frees) (σ : Read) (v j) :
    (flatBy ys bs e ts).On M σ v j ↔ (e, ts.map (Draft.Term.value M v)) ∈ σ.D j := by
  unfold flatBy; split
  · simp [ops]
  · rename_i hl
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hl
    have := fold_sat hM (e := e) (ts.zip (ys.zip bs)) [] (flOk_zip hn hd) σ v j
    rw [List.nil_append, List.nil_append, List.map_fst_zip (by simp; omega)] at this; exact this

theorem flatBy_frees {ys bs e ts} (hn : ys.Nodup) (hd : ∀ y ∈ ys, ∀ t ∈ ts, y ∉ t.frees) :
    (flatBy ys bs e ts).frees = Draft.Formula.frees (.pred (L := ToolNames) e ts) := by
  unfold flatBy; split
  · simp [ops]
  · rename_i hl
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hl
    have := fold_frees (e := e) (ts.zip (ys.zip bs)) [] (flOk_zip hn hd)
    rw [List.nil_append, List.nil_append, List.map_fst_zip (by simp; omega)] at this; exact this

theorem flatA_sat (hM : M.Ok) {ys e ts} (hn : ys.Nodup) (hd : ∀ y ∈ ys, ∀ t ∈ ts, y ∉ t.frees) (σ : Read) (v j) :
    (flatA ys e ts).On M σ v j ↔ (e, ts.map (Draft.Term.value M v)) ∈ σ.D j := flatBy_sat hM hn hd σ v j

theorem flatA_frees {ys e ts} (hn : ys.Nodup) (hd : ∀ y ∈ ys, ∀ t ∈ ts, y ∉ t.frees) :
    (flatA ys e ts).frees = Draft.Formula.frees (.pred (L := ToolNames) e ts) := flatBy_frees hn hd

/-! ## Uses through the steps -/

theorem usesOf_replE_ne {k e A} (hk : k ≠ e) (hA : ∀ ts, usesOf k (A ts) = []) :
    ∀ φ : MFOTL, usesOf k (replE e A φ) = usesOf k φ := by
  intro φ
  fun_induction replE e A φ <;> simp_all [usesOf, Ne.symm hk]

theorem usesOf_fold {k} : ∀ (ps : List (Term × String × Bool)) (φ : MFOTL), usesOf k (ps.foldr flStep φ) = usesOf k φ
  | [], _ => rfl
  | p :: ps, φ => by rw [List.foldr_cons, flStep]; split <;> simp [usesOf, usesOf_fold ps φ]

theorem usesOf_flatBy {k e ys bs ts} (hk : k ≠ e) : usesOf k (flatBy ys bs e ts) = [] := by
  unfold flatBy; split
  · simp [usesOf, Ne.symm hk]
  · rw [usesOf_fold]; simp [usesOf, Ne.symm hk]

theorem usesOf_wrap {k} : ∀ (ls : List Let) (β : MFOTL), usesOf k (wrap ls β) = ls.flatMap (fun l => usesOf k l.body) ++ usesOf k β
  | [], _ => rfl
  | l :: ls, β => by
    have := usesOf_wrap (k := k) ls β
    simp only [wrap, List.foldr_cons, List.flatMap_cons] at this ⊢
    simp [usesOf, this]

theorem wrap_cons {l : Let} {ls β} : wrap (l :: ls) β = .note l.note (.letin l.nm l.xs l.body (wrap ls β)) := rfl

theorem uses_frees {e : String} : ∀ {φ : MFOTL} {ts}, ts ∈ usesOf e φ → ∀ t ∈ ts, ∀ x ∈ t.frees, x ∈ varsAll φ := by
  intro φ
  induction φ with
  | pred q us => intro ts h t ht x hx; simp only [usesOf] at h; split at h <;> simp at h; subst h
                 simp only [varsAll]; exact mem_varsLs.2 ⟨t, ht, hx⟩
  | top => intro ts h; simp [usesOf] at h
  | eq _ _ => intro ts h; simp [usesOf] at h
  | neg φ ih | note _ φ ih | ex _ φ ih | prev _ φ ih | next _ φ ih =>
    intro ts h t ht x hx; simp only [usesOf] at h; simp [varsAll, ih h t ht x hx]
  | agg _ _ _ _ φ ih => intro ts h t ht x hx; simp only [usesOf] at h; simp [varsAll, ih h t ht x hx]
  | and φ ψ ih1 ih2 | since _ φ ψ ih1 ih2 | «until» _ φ ψ ih1 ih2 | letin _ _ φ ψ ih1 ih2 =>
    intro ts h t ht x hx; simp only [usesOf, List.mem_append] at h
    rcases h with h | h
    · simp [varsAll, ih1 h t ht x hx]
    · simp [varsAll, ih2 h t ht x hx]

/-! ## `flat` keeps the meaning -/

theorem flChain_uses {ys B k} : ∀ (ls : List Let) (β : MFOTL), k ∉ ls.map (·.nm) →
    usesOf k (wrap (flChain ys B ls β).1 (flChain ys B ls β).2) = usesOf k (wrap ls β)
  | [], _, _ => rfl
  | l :: ls, β, hk => by
    have hk' : k ≠ l.nm := fun e => hk (e ▸ List.mem_cons_self)
    have ih := flChain_uses (ys := ys) (B := B) ls β (fun h => hk (List.mem_cons_of_mem _ h))
    simp only [flChain]
    rw [wrap_cons, ← replE_wrap, wrap_cons]
    simp only [usesOf, usesOf_replE_ne hk' (fun _ => usesOf_flatBy hk'), ih]

theorem flChain_sat (hM : M.Ok) {ys : List String} {B} (hy : ys.Nodup) : ∀ (ls : List Let) (β : MFOTL), (ls.map (·.nm)).Nodup →
    (∀ k ∈ ls, ∀ ts ∈ usesOf k.nm (wrap ls β), ∀ y ∈ ys, ∀ t ∈ ts, y ∉ t.frees) →
    ∀ σ v j, (wrap (flChain ys B ls β).1 (flChain ys B ls β).2).On M σ v j ↔ (wrap ls β).On M σ v j
  | [], _, _, _, _, _, _ => Iff.rfl
  | l :: ls, β, hn, hd, σ, v, j => by
    have hl : l.nm ∉ ls.map (·.nm) := (List.nodup_cons.1 hn).1
    have hsub : ∀ k, usesOf k (wrap ls β) ⊆ usesOf k (wrap (l :: ls) β) := fun k ts h => by
      rw [wrap_cons]; simp only [usesOf, List.mem_append]; exact .inr h
    have ih := flChain_sat hM (B := B) hy ls β (List.nodup_cons.1 hn).2
      (fun k hk ts hts => hd k (List.mem_cons_of_mem _ hk) ts (hsub _ hts))
    simp only [flChain]
    rw [wrap_cons, ← replE_wrap, wrap_cons]
    simp only [on_note, on_letin]
    refine (replE_pt _ (fun ts hts => ?_) _ v j).trans (ih _ v j)
    rw [flChain_uses ls β hl] at hts
    have h1 := hd l List.mem_cons_self ts (hsub _ hts)
    exact ⟨flatBy_frees hy h1, flatBy_sat hM hy h1⟩

theorem flat_sat (hM : M.Ok) {φ : MFOTL} {σ v j} : (flat φ).On M σ v j ↔ φ.On M σ v j := by
  unfold flat
  rcases hc : chain φ with ⟨ls, β⟩
  have hw : wrap ls β = φ := by have := chain_wrap φ; rw [hc] at this; exact this
  simp only
  split
  · exact Iff.rfl
  · rename_i h
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
      Bool.not_eq_false, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨-, ⟨hn, hy⟩, hfr⟩ := h
    conv_rhs => rw [← hw]
    refine flChain_sat hM (not_not.1 hy) ls β (not_not.1 hn) (fun k _ ts hts y hy' t ht hx => ?_) σ v j
    have := uses_frees hts t ht y hx
    rw [hw] at this
    simpa [this] using hfr y hy'

/-! ## Replacing the uses of a let, from one read to another (`replE_sat`) -/

section
variable (e : String) (A : List PTerm → MFOTL)

/-- What `replE_sat` asks of the formula: `e` is no let of it, the replacements name no let of it, and keep the free
    variables. -/
def Fit (φ : MFOTL) : Prop :=
  e ∉ Efc.Pol.lets φ ∧ (∀ ts ∈ usesOf e φ, ∀ f ∈ Efc.Pol.lets φ, f ∉ names (A ts)) ∧
    ∀ ts ∈ usesAgg e φ, (A ts).frees = Draft.Formula.frees (.pred (L := ToolNames) e ts)

/-- What `replE_sat` asks of the two reads: the same times, the same rows of the other names, and the rows of `e` are
    the solutions of the replacements. -/
def Agr (M : Meaning) (σ σ' : Read) (φ : MFOTL) : Prop :=
  σ.τ = σ'.τ ∧ (∀ r ∈ names φ, r ≠ e → ∀ a j, (r, a) ∈ σ.D j ↔ (r, a) ∈ σ'.D j) ∧
    ∀ ts ∈ usesOf e φ, ∀ v j, (e, ts.map (Draft.Term.value M v)) ∈ σ.D j ↔ (A ts).On M σ' v j

/-- `φ'` is part of `φ`. -/
def Sub (φ' φ : MFOTL) : Prop :=
  (∀ x ∈ Efc.Pol.lets φ', x ∈ Efc.Pol.lets φ) ∧ (∀ x ∈ names φ', x ∈ names φ) ∧ (∀ ts ∈ usesOf e φ', ts ∈ usesOf e φ) ∧
    ∀ ts ∈ usesAgg e φ', ts ∈ usesAgg e φ
end

theorem usesAgg_sub {e : String} : ∀ {φ : MFOTL} {ts}, ts ∈ usesAgg e φ → ts ∈ usesOf e φ := by
  intro φ; induction φ <;> intro ts h <;> simp_all [usesAgg, usesOf] <;> tauto

theorem Fit.mono {e A φ φ'} (h : Fit e A φ) (s : Sub e φ' φ) : Fit e A φ' :=
  ⟨fun h' => h.1 (s.1 _ h'), fun ts hts f hf => h.2.1 ts (s.2.2.1 ts hts) f (s.1 f hf), fun ts hts => h.2.2 ts (s.2.2.2 ts hts)⟩

theorem Agr.mono {e A σ σ' φ φ'} (h : Agr e A M σ σ' φ) (s : Sub e φ' φ) : Agr e A M σ σ' φ' :=
  ⟨h.1, fun r hr => h.2.1 r (s.2.1 r hr), fun ts hts => h.2.2 ts (s.2.2.1 ts hts)⟩

theorem Sub.l {e : String} {φ ψ : MFOTL} (hl : ∀ x, x ∈ Efc.Pol.lets φ → x ∈ Efc.Pol.lets ψ) (hn : ∀ x, x ∈ names φ → x ∈ names ψ)
    (hu : ∀ ts, ts ∈ usesOf e φ → ts ∈ usesOf e ψ) (ha : ∀ ts, ts ∈ usesAgg e φ → ts ∈ usesAgg e ψ) : Sub e φ ψ :=
  ⟨hl, hn, hu, ha⟩

theorem replE_sat {e A} : ∀ φ : MFOTL, Fit e A φ → ∀ σ σ', Agr e A M σ σ' φ →
    ∀ v j, φ.On M σ v j ↔ (replE e A φ).On M σ' v j := by
  intro φ
  fun_induction replE e A φ with
  | case1 h ts => intro _ σ σ' ha v j; simp only [ops]; exact ha.2.2 ts (by simp [usesOf]) v j
  | case2 h q ts hq => intro _ σ σ' ha v j; simp only [ops]; exact ha.2.1 q (by simp [names]) hq _ j
  | case3 ts => intro _ σ σ' ha v j; simp only [ops]; exact ha.2.2 ts (by simp [usesOf]) v j
  | case4 q ts hq => intro _ σ σ' ha v j; simp only [ops]; exact ha.2.1 q (by simp [names]) hq _ j
  | case5 => intro _ σ σ' _ v j; exact Iff.rfl
  | case6 t c => intro _ σ σ' _ v j; exact Iff.rfl
  | case7 h φ _ ih =>
    intro hf σ σ' ha v j
    have s : Sub e φ (.note h φ) := .l (by simp [Efc.Pol.lets]) (by simp [names]) (by simp [usesOf]) (by simp [usesAgg])
    simp only [ops]; exact ih (hf.mono s) σ σ' (ha.mono s) v j
  | case8 φ ih =>
    intro hf σ σ' ha v j
    have s : Sub e φ (.neg φ) := .l (by simp [Efc.Pol.lets]) (by simp [names]) (by simp [usesOf]) (by simp [usesAgg])
    simp only [ops]; exact not_congr (ih (hf.mono s) σ σ' (ha.mono s) v j)
  | case9 x φ ih =>
    intro hf σ σ' ha v j
    have s : Sub e φ (.ex x φ) := .l (by simp [Efc.Pol.lets]) (by simp [names]) (by simp [usesOf]) (by simp [usesAgg])
    simp only [ops]; exact exists_congr fun _ => ih (hf.mono s) σ σ' (ha.mono s) _ j
  | case10 i φ ih =>
    intro hf σ σ' ha v j
    have s : Sub e φ (.prev i φ) := .l (by simp [Efc.Pol.lets]) (by simp [names]) (by simp [usesOf]) (by simp [usesAgg])
    simp only [ops, ha.1, ih (hf.mono s) σ σ' (ha.mono s)]
  | case11 i φ ih =>
    intro hf σ σ' ha v j
    have s : Sub e φ (.next i φ) := .l (by simp [Efc.Pol.lets]) (by simp [names]) (by simp [usesOf]) (by simp [usesAgg])
    simp only [ops, ha.1, ih (hf.mono s) σ σ' (ha.mono s)]
  | case12 ys op ts gs φ ih =>
    intro hf σ σ' ha v j
    have s : Sub e φ (.agg ys op ts gs φ) := .l (by simp [Efc.Pol.lets]) (by simp [names]) (by simp [usesOf])
      (fun ts h => by simpa [usesAgg] using usesAgg_sub h)
    have hfr := frees_replE (A := A) (e := e) φ (fun ts h => hf.2.2 ts (by simpa [usesAgg] using h))
    simp only [ops, Group, ih (hf.mono s) σ σ' (ha.mono s), hfr]
  | case13 φ ψ ih1 ih2 =>
    intro hf σ σ' ha v j
    have s1 : Sub e φ (.and φ ψ) := .l (by simp +contextual [Efc.Pol.lets]) (by simp +contextual [names]) (by simp +contextual [usesOf]) (by simp +contextual [usesAgg])
    have s2 : Sub e ψ (.and φ ψ) := .l (by simp +contextual [Efc.Pol.lets]) (by simp +contextual [names]) (by simp +contextual [usesOf]) (by simp +contextual [usesAgg])
    simp only [ops]; exact and_congr (ih1 (hf.mono s1) σ σ' (ha.mono s1) v j) (ih2 (hf.mono s2) σ σ' (ha.mono s2) v j)
  | case14 i φ ψ ih1 ih2 =>
    intro hf σ σ' ha v j
    have s1 : Sub e φ (.since i φ ψ) := .l (by simp +contextual [Efc.Pol.lets]) (by simp +contextual [names]) (by simp +contextual [usesOf]) (by simp +contextual [usesAgg])
    have s2 : Sub e ψ (.since i φ ψ) := .l (by simp +contextual [Efc.Pol.lets]) (by simp +contextual [names]) (by simp +contextual [usesOf]) (by simp +contextual [usesAgg])
    simp only [ops, ha.1, ih1 (hf.mono s1) σ σ' (ha.mono s1), ih2 (hf.mono s2) σ σ' (ha.mono s2)]
  | case15 i φ ψ ih1 ih2 =>
    intro hf σ σ' ha v j
    have s1 : Sub e φ (.«until» i φ ψ) := .l (by simp +contextual [Efc.Pol.lets]) (by simp +contextual [names]) (by simp +contextual [usesOf]) (by simp +contextual [usesAgg])
    have s2 : Sub e ψ (.«until» i φ ψ) := .l (by simp +contextual [Efc.Pol.lets]) (by simp +contextual [names]) (by simp +contextual [usesOf]) (by simp +contextual [usesAgg])
    simp only [ops, ha.1, ih1 (hf.mono s1) σ σ' (ha.mono s1), ih2 (hf.mono s2) σ σ' (ha.mono s2)]
  | case16 f xs φ ψ ih1 ih2 =>
    intro hf σ σ' ha v j
    have s1 : Sub e φ (.letin f xs φ ψ) := .l (by simp +contextual [Efc.Pol.lets]) (by simp +contextual [names]) (by simp +contextual [usesOf]) (by simp +contextual [usesAgg])
    have s2 : Sub e ψ (.letin f xs φ ψ) := .l (by simp +contextual [Efc.Pol.lets]) (by simp +contextual [names]) (by simp +contextual [usesOf]) (by simp +contextual [usesAgg])
    have hfe : f ≠ e := fun h => hf.1 (by simp [Efc.Pol.lets, h])
    have hb := ih1 (hf.mono s1) σ σ' (ha.mono s1)
    simp only [ops]
    refine ih2 (hf.mono s2) _ _ ?_ v j
    refine ⟨ha.1, fun r hr hre a k => ?_, fun ts hts w k => ?_⟩
    · simp only [Set.mem_union, Set.mem_setOf_eq, Prod.mk.injEq, hb]
      rw [ha.2.1 r (by simp [names, hr]) hre]
    · simp only [Set.mem_union, Set.mem_setOf_eq, Prod.mk.injEq, Ne.symm hfe, false_and, exists_false, or_false]
      rw [ha.2.2 ts (s2.2.2.1 ts hts) w k]
      have hn : ∀ q ∈ names (A ts), q ≠ f := fun q hq hqf => (hf.2.1 ts (s2.2.2.1 ts hts) f (by simp [Efc.Pol.lets])) (hqf ▸ hq)
      refine uses_sat (M := M) (P := {q | q ∈ names (A ts)}) (φ := A ts) (σ := σ')
        (σ' := ⟨σ'.τ, fun j => σ'.D j ∪ {ev | ∃ v', ev = (f, xs.map v') ∧ (replE e A φ).On M σ' v' j}, σ'.mono⟩)
        (fun _ h => h) rfl (fun q hq a k => ?_) w k
      simp only [Set.mem_union, Set.mem_setOf_eq, Prod.mk.injEq, hn q hq, false_and, exists_false, or_false]

/-! ## `linearize` keeps the meaning -/

/-- `σ` has no rows of the names that `okName` takes and that are not in `avoid`. -/
def Fr (avoid : List String) (σ : Read) : Prop := ∀ q, okName q = true → q ∉ avoid → ∀ a j, (q, a) ∉ σ.D j

theorem wrap_append : ∀ (ls ks : List Let) (β : MFOTL), wrap (ls ++ ks) β = wrap ls (wrap ks β)
  | [], _, _ => rfl
  | l :: ls, ks, β => by simp only [List.cons_append, wrap_cons, wrap_append ls ks β]

/-- The rows of the lets of `linLets`: each new name stands for one use of `e`. -/
theorem mem_linLets {h e : String} {q a j} : ∀ (tab : List (List PTerm × String)) (σ : Read), (∀ p ∈ tab, p.2 ≠ e) →
    ((q, a) ∈ (extL M (linLets h e tab) σ).D j ↔ (q, a) ∈ σ.D j ∨
      ∃ p ∈ tab, p.2 = q ∧ ∃ v', a = (varsOf p.1).map v' ∧ (e, p.1.map (Draft.Term.value M v')) ∈ σ.D j)
  | [], σ, _ => by simp [linLets, extL]
  | p :: tab, σ, hne => by
    have ih := mem_linLets (h := h) (e := e) (q := q) (a := a) (j := j) tab
    simp only [linLets, List.map_cons, extL] at ih ⊢
    rw [ih _ (fun p hp => hne p (List.mem_cons_of_mem _ hp))]
    have hpe : p.2 ≠ e := hne p List.mem_cons_self
    have he : ∀ b, (e, b) ∈ (ext M σ p.2 (varsOf p.1) (.note (words ["pred"]) (.pred e p.1)) σ).D j ↔ (e, b) ∈ σ.D j :=
      fun b => by rw [mem_ext]; simp [Ne.symm hpe]
    simp only [he, mem_ext, on_note, on_pred, List.mem_cons, exists_eq_or_imp]
    rw [show (q = p.2) ↔ (p.2 = q) from eq_comm]
    exact or_assoc

/-- The free variables of the use of a new name are those of the use it stands for. -/
theorem frees_varsOf {n e : String} {ts : List PTerm} :
    Draft.Formula.frees (.pred (L := ToolNames) n ((varsOf ts).map .var)) = Draft.Formula.frees (.pred (L := ToolNames) e ts) := by
  ext x; simp [ops, varsOf, List.mem_eraseDups, ← mem_varsLs]

theorem linA_frees {e tab ts} : (linA e tab ts).frees = Draft.Formula.frees (.pred (L := ToolNames) e ts) := by
  unfold linA; split
  · rename_i us n hf
    have := sames_eq us ts (List.find?_some (p := fun p : List PTerm × String => Term.sames p.1 ts) hf); subst this
    simp only [frees_note]; exact frees_varsOf
  · simp [ops]

theorem names_linA {e tab ts q} (hq : q ∈ names (linA e tab ts)) : q = e ∨ ∃ p ∈ tab, p.2 = q := by
  unfold linA at hq; split at hq
  · rename_i us n hf; simp [names] at hq; exact .inr ⟨(us, n), List.mem_of_find?_eq_some hf, hq.symm⟩
  · simp [names] at hq; exact .inl hq

theorem lets_sub_names : ∀ {φ : MFOTL} {x}, x ∈ Efc.Pol.lets φ → x ∈ names φ := by
  intro φ; induction φ <;> intro x hx <;> simp_all [Efc.Pol.lets, names] <;> tauto

/-- One step of `linChain`: the new lets for the uses of `e` in `φ0`, at the reads `σ1` and the read with them. -/
theorem linStep_sat {h e : String} {av : List String} {tab : List (List PTerm × String)} {φ0 : MFOTL} {σ1 : Read}
    (hav : ∀ x ∈ names φ0, x ∈ av) (he : e ∈ av) (hfr : Fr av σ1)
    (hg : tab = [] ∨ (e ∉ Efc.Pol.lets φ0 ∧ (∀ p ∈ tab, okName p.2 = true ∧ p.2 ∉ av) ∧ (tab.map Prod.snd).Nodup)) (v j) :
    (replE e (linA e tab) φ0).On M (extL M (linLets h e tab) σ1) v j ↔ φ0.On M σ1 v j := by
  rcases hg with rfl | ⟨hl, hok, hnd⟩
  · refine replE_pt φ0 (fun ts _ => ⟨linA_frees, fun σ v j => ?_⟩) _ v j
    simp [linA, ops]
  have hne : ∀ p ∈ tab, p.2 ≠ e := fun p hp hpe => (hok p hp).2 (hpe ▸ he)
  refine (replE_sat φ0 ⟨hl, fun ts _ f hf hfn => ?_, fun _ _ => linA_frees⟩ σ1 _ ⟨extL_time.symm, fun r hr hre a k => ?_,
    fun ts hts w k => ?_⟩ v j).symm
  · rcases names_linA hfn with rfl | ⟨p, hp, rfl⟩
    · exact hl hf
    · exact (hok p hp).2 (hav _ (lets_sub_names hf))
  · rw [mem_linLets tab σ1 hne]
    refine ⟨.inl, fun h' => h'.elim id fun ⟨p, hp, hpr, _⟩ => ((hok p hp).2 (hpr ▸ hav r hr)).elim⟩
  · beta_reduce
    rcases hf : tab.find? (fun p => Term.sames p.1 ts) with _ | ⟨us, n⟩
    · simp only [linA, hf, on_note, on_pred]
      rw [mem_linLets tab σ1 hne]
      refine ⟨.inl, fun h' => h'.elim id fun ⟨p, hp, hpe, _⟩ => (hne p hp hpe).elim⟩
    · have hmem := List.mem_of_find?_eq_some hf
      have := sames_eq us ts (List.find?_some (p := fun p : List PTerm × String => Term.sames p.1 ts) hf); subst this
      simp only [linA, hf, on_note, on_pred, List.map_map, Function.comp_def, value_var]
      rw [mem_linLets tab σ1 hne]
      have hnot : ∀ b, (n, b) ∉ σ1.D k := fun b => hfr n (hok _ hmem).1 (hok _ hmem).2 b k
      have huniq : ∀ p ∈ tab, p.2 = n → p = (us, n) := fun p hp hpn =>
        List.inj_on_of_nodup_map hnd hp hmem hpn
      have hagree : ∀ v' : String → Value, (varsOf us).map w = (varsOf us).map v' →
          us.map (Draft.Term.value M w) = us.map (Draft.Term.value M v') := fun v' hv =>
        evals_fv us fun x hx => (List.map_inj_left.1 hv) x (by simpa [varsOf, List.mem_eraseDups] using hx)
      constructor
      · intro h'; exact .inr ⟨(us, n), hmem, rfl, w, rfl, h'⟩
      · rintro (h' | ⟨p, hp, hpn, v', hv, h'⟩)
        · exact (hnot _ h').elim
        · obtain rfl := huniq p hp hpn
          rwa [hagree v' hv]

/-- The read inside a let. -/
abbrev inside (M : Meaning) (σ : Read) (l : Let) : Read :=
  ⟨σ.τ, fun j => σ.D j ∪ {ev | ∃ v', ev = (l.nm, l.xs.map v') ∧ l.body.On M σ v' j}, σ.mono⟩

theorem on_wrap_cons {l : Let} {ls β σ v j} : (wrap (l :: ls) β).On M σ v j ↔ (wrap ls β).On M (inside M σ l) v j := Iff.rfl

theorem Fr.inside {avoid σ} (h : Fr avoid σ) {l : Let} (hl : l.nm ∈ avoid) : Fr avoid (inside M σ l) := by
  intro q hq hqa a j hm
  rcases hm with hm | ⟨v', he, _⟩
  · exact h q hq hqa a j hm
  · have : q = l.nm := congrArg Prod.fst he
    exact hqa (this ▸ hl)

theorem Fr.mono {avoid av σ} (h : Fr avoid σ) (hs : ∀ x ∈ avoid, x ∈ av) : Fr av σ :=
  fun q hq hqa => h q hq (fun h' => hqa (hs q h'))

theorem lin_step {avoid : List String} {l : Let} {rest : List Let} {β' : MFOTL} {tab} {σ1 : Read}
    (hfr : Fr avoid σ1) (hle : l.nm ∈ avoid)
    (hg : tab = [] ∨ (l.nm ∉ Efc.Pol.lets (wrap rest β') ∧
      (∀ p ∈ tab, okName p.2 = true ∧ p.2 ∉ avoid ++ names (wrap rest β')) ∧ (tab.map Prod.snd).Nodup)) (v j) :
    (wrap (linLets l.note l.nm tab ++ rest.map (fun k => { k with body := replE l.nm (linA l.nm tab) k.body }))
      (replE l.nm (linA l.nm tab) β')).On M σ1 v j ↔ (wrap rest β').On M σ1 v j := by
  rw [wrap_append, ← replE_wrap, wrap_sat]
  exact linStep_sat (av := avoid ++ names (wrap rest β')) (fun x hx => List.mem_append_right _ hx)
    (List.mem_append_left _ hle) (hfr.mono fun x hx => List.mem_append_left _ hx) hg v j

theorem names_wrap_cons {l : Let} {ls β x} : x ∈ names (wrap (l :: ls) β) ↔ x = l.nm ∨ x ∈ names l.body ∨ x ∈ names (wrap ls β) := by
  simp [wrap_cons, names]

theorem linChain_sat {avoid : List String} : ∀ (ls : List Let) (β : MFOTL) (σ : Read), Fr avoid σ →
    (∀ x ∈ names (wrap ls β), x ∈ avoid) →
    ∀ v j, (wrap (linChain avoid ls β).1 (linChain avoid ls β).2).On M σ v j ↔ (wrap ls β).On M σ v j
  | [], β, σ, _, _, v, j => Iff.rfl
  | l :: ls, β, σ, hfr, hav, v, j => by
    have hle : l.nm ∈ avoid := hav _ (names_wrap_cons.2 (.inl rfl))
    have hnl : ∀ x ∈ names (wrap ls β), x ∈ avoid := fun x hx => hav x (names_wrap_cons.2 (.inr (.inr hx)))
    have ih := linChain_sat ls β (inside M σ l) (hfr.inside hle) hnl
    rcases hr : linChain avoid ls β with ⟨rest, β'⟩
    rw [hr] at ih
    rw [on_wrap_cons, ← ih]
    simp only [linChain, hr]
    split_ifs with hc
    · exact lin_step (hfr.inside hle) hle (.inl rfl) v j
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false, List.all_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.contains_iff_mem] at hc
      obtain ⟨hc1, hc2, hc3⟩ := hc
      refine lin_step (hfr.inside hle) hle (.inr ⟨hc1, fun p hp => ?_, (hc3).sublist (zip_snd_sub _ _)⟩) v j
      have := hc2 p.2 (List.of_mem_zip hp).2
      simpa using this

theorem linearize_sat {evs : List String} {φ : MFOTL} {σ : Trace} (hσ : Named evs σ) {v j} :
    (linearize evs φ).On M σ.toRead v j ↔ φ.On M σ.toRead v j := by
  unfold linearize
  rcases hc : chain φ with ⟨ls, β⟩
  have hw : wrap ls β = φ := by have := chain_wrap φ; rw [hc] at this; exact this
  simp only
  conv_rhs => rw [← hw]
  refine linChain_sat ls β _ (fun q hq hqa a j => hσ.not_on hq (fun h => hqa (List.mem_append_left _ h)) a j)
    (fun x hx => List.mem_append_right _ (hw ▸ hx)) v j

/-! ## `inline` keeps the meaning -/

open Pull in
theorem varsL_ren' {x y z : String} {t : Term} (h : z ∈ Term.varsL (Term.ren x y t)) : z ∈ Term.varsL t ∨ z = y := by
  by_cases hzy : z = y; · exact .inr hzy
  by_cases hzx : z = x
  · subst hzx; exact absurd h (old_ren (Ne.symm hzy) t)
  · exact .inl ((vars_ren hzx hzy t).1 h)

open Pull in
theorem varsLs_ren' {x y z : String} {ts : List Term} (h : z ∈ Term.varsLs (Term.rens x y ts)) : z ∈ Term.varsLs ts ∨ z = y := by
  by_cases hzy : z = y; · exact .inr hzy
  by_cases hzx : z = x
  · subst hzx; exact absurd h (old_rens (Ne.symm hzy) ts)
  · exact .inl ((varss_ren hzx hzy ts).1 h)

theorem varsAll_ren {x y z : String} : ∀ {φ : MFOTL}, z ∈ varsAll (ren x y φ) → z ∈ varsAll φ ∨ z = y := by
  intro φ
  induction φ with
  | top => simp [ren, varsAll]
  | pred e ts => intro h; simp only [ren, varsAll] at h ⊢; exact varsLs_ren' h
  | eq t c => intro h; simp only [ren, varsAll] at h ⊢; exact varsL_ren' h
  | neg φ ih | prev _ φ ih | next _ φ ih | note _ φ ih => intro h; simp only [ren, varsAll] at h ⊢; exact ih h
  | and φ ψ ih1 ih2 | since _ φ ψ ih1 ih2 | «until» _ φ ψ ih1 ih2 =>
    intro h; simp only [ren, varsAll, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases ih1 h with h | h; exacts [.inl (.inl h), .inr h]
    · rcases ih2 h with h | h; exacts [.inl (.inr h), .inr h]
  | ex w φ ih =>
    intro h; simp only [ren] at h; split at h
    · exact .inl h
    · simp only [varsAll, List.mem_cons] at h ⊢
      rcases h with h | h; · exact .inl (.inl h)
      rcases ih h with h | h; exacts [.inl (.inr h), .inr h]
  | letin e zs φ ψ _ ih2 =>
    intro h; simp only [ren, varsAll, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · rcases ih2 h with h | h; exacts [.inl (.inr h), .inr h]
  | agg ys op ts gs φ ih =>
    intro h; simp only [ren] at h
    have hm : ∀ l : List String, z ∈ l.map (fun u => if u = x then y else u) → z ∈ l ∨ z = y := fun l hl => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl; split <;> simp_all
    split at h
    · simp only [varsAll, List.mem_append] at h ⊢
      rcases h with ((h | h) | h) | h
      · rcases hm _ h with h | h; exacts [.inl (.inl (.inl (.inl h))), .inr h]
      · rcases hm _ h with h | h; exacts [.inl (.inl (.inl (.inr h))), .inr h]
      · rcases varsLs_ren' h with h | h; exacts [.inl (.inl (.inr h)), .inr h]
      · rcases ih h with h | h; exacts [.inl (.inr h), .inr h]
    · simp only [varsAll, List.mem_append] at h ⊢
      rcases h with ((h | h) | h) | h
      · rcases hm _ h with h | h; exacts [.inl (.inl (.inl (.inl h))), .inr h]
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)

/-- The valuation after the renamings `ps`, done one after the other. -/
def upd : List (String × String) → (String → Value) → String → Value
  | [], v => v
  | p :: ps, v => Function.update (upd ps v) p.1 (upd ps v p.2)

theorem fold_ren : ∀ (ps : List (String × String)) (α : MFOTL), (ps.map Prod.snd).Nodup →
    (∀ p ∈ ps, p.1 = p.2 ∨ p.2 ∉ varsAll α) → ∀ σ v j, (ps.foldl renStep α).On M σ v j ↔ α.On M σ (upd ps v) j
  | [], _, _, _, _, _, _ => Iff.rfl
  | p :: ps, α, hn, hp, σ, v, j => by
    have hn' := List.nodup_cons.1 hn
    rw [List.foldl_cons]
    rw [fold_ren ps (renStep α p) hn'.2 (fun q hq => (hp q (List.mem_cons_of_mem _ hq)).elim .inl fun h => .inr fun h' => by
      unfold renStep at h'; split at h'
      · exact h h'
      · rcases varsAll_ren h' with h' | h'
        · exact h h'
        · exact hn'.1 (List.mem_map.2 ⟨q, hq, h'⟩)) σ v j]
    unfold renStep; split
    · rename_i he
      have he : p.1 = p.2 := by simpa using he
      simp only [upd]; rw [he, Function.update_eq_self]
    · rename_i he
      have he : p.1 ≠ p.2 := by simpa using he
      rcases hp p List.mem_cons_self with h | h
      · exact absurd h he
      · rw [Pull.ren_sat (Ne.symm he) h]; rfl

theorem upd_out : ∀ (ps : List (String × String)) (v : String → Value) z, z ∉ ps.map Prod.fst → upd ps v z = v z
  | [], _, _, _ => rfl
  | r :: rs, v, z, hz => by
    have hne : z ≠ r.1 := fun h => hz (h ▸ List.mem_cons_self)
    simp only [upd, Function.update_of_ne hne]
    exact upd_out rs v z (fun h => hz (List.mem_cons_of_mem _ h))

theorem upd_val : ∀ (ps : List (String × String)) (v : String → Value), (ps.map Prod.fst).Nodup →
    (∀ p ∈ ps, p.1 = p.2 ∨ p.2 ∉ ps.map Prod.fst) → ∀ p ∈ ps, upd ps v p.1 = v p.2
  | [], _, _, _, _, h => by simp at h
  | p :: ps, v, hn, hp, q, hq => by
    have hn' := List.nodup_cons.1 hn
    have h2 : p.2 ∉ ps.map Prod.fst := by
      rcases hp p List.mem_cons_self with h | h
      · exact h ▸ hn'.1
      · exact fun h' => h (List.mem_cons_of_mem _ h')
    have hz : ∀ z ∉ ps.map Prod.fst, upd ps v z = v z := fun z hz => upd_out ps v z hz
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [upd, Function.update_self]; exact hz _ h2
    · have hne : q.1 ≠ p.1 := fun h => hn'.1 (h ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
      simp only [upd, Function.update_of_ne hne]
      exact upd_val ps v hn'.2 (fun r hr => (hp r (List.mem_cons_of_mem _ hr)).elim .inl fun h => .inr fun h' => h (List.mem_cons_of_mem _ h')) q hq

theorem names_ren {x y : String} : ∀ φ : MFOTL, names (ren x y φ) = names φ := by
  intro φ; induction φ <;> simp only [ren, names] <;> (try split) <;> simp_all [names]

theorem names_fold : ∀ (ps : List (String × String)) (α : MFOTL), names (ps.foldl renStep α) = names α
  | [], _ => rfl
  | p :: ps, α => by
    rw [List.foldl_cons, names_fold ps]; unfold renStep; split
    · rfl
    · exact names_ren α

theorem eraseDups_of_nodup : ∀ {l : List String}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.eraseDups_cons, List.filter_eq_self.2 (fun b hb => by
      have : b ≠ a := fun e => (List.nodup_cons.1 h).1 (e ▸ hb)
      simpa using this), eraseDups_of_nodup (List.nodup_cons.1 h).2]

theorem linear_eq : ∀ {ts : List PTerm}, linear ts = true → ts = (varsOf ts).map (fun x => (.var x : PTerm)) := by
  intro ts h
  simp only [linear, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold varsOf; rw [eraseDups_of_nodup h2]
  clear h2
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := h1 t List.mem_cons_self
    cases t with
    | var x => simp only [Term.varsLs, Term.varsL, List.singleton_append, List.map_cons]
               rw [← ih (fun u hu => h1 u (List.mem_cons_of_mem _ hu))]
    | const _ | app _ _ => simp [isVar] at ht

theorem inA_sat {l : Let} {ts : List PTerm} (hlin : linear ts = true) (hlen : ts.length == l.xs.length)
    (hnd : l.xs.Nodup) (hfv : ∀ x ∈ fvL l.body, x ∈ l.xs) (hagg : aggOk l.body = true)
    (hs : (substVars l.xs (varsOf ts) l.body).isSome) (σ : Read) (v j) :
    (inA l ts).On M σ v j ↔ ∃ v', ts.map (Draft.Term.value M v) = l.xs.map v' ∧ l.body.On M σ v' j := by
  have hts := linear_eq hlin
  set ys := varsOf ts
  have hys : ys.Nodup := by
    have h := hlin; simp only [linear, Bool.and_eq_true, decide_eq_true_eq] at h
    show (varsOf ts).Nodup; unfold varsOf; rw [eraseDups_of_nodup h.2]; exact h.2
  unfold inA
  rcases hsv : substVars l.xs ys l.body with _ | α
  · simp [hsv] at hs
  simp only []
  unfold substVars at hsv
  split at hsv
  · rename_i hok
    cases hsv
    simp only [substOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem] at hok
    obtain ⟨hl, hp⟩ := hok
    have hp' : ∀ p ∈ l.xs.zip ys, p.1 = p.2 ∨ (p.2 ∉ varsAll l.body ∧ p.2 ∉ l.xs) := fun p hpm => by
      rcases hp p hpm with h | ⟨h1, h2⟩
      · exact .inl (by simpa using h)
      · exact .inr ⟨by simpa using h1, by simpa using h2⟩
    have hf : (l.xs.zip ys).map Prod.fst = l.xs := List.map_fst_zip (by omega)
    have hsn : (l.xs.zip ys).map Prod.snd = ys := List.map_snd_zip (by omega)
    rw [fold_ren _ _ (by rw [hsn]; exact hys) (fun p hpm => (hp' p hpm).imp id (·.1)) σ v j]
    have hval := upd_val (l.xs.zip ys) v (by rw [hf]; exact hnd)
      (fun p hpm => (hp' p hpm).imp id fun h => by rw [hf]; exact h.2)
    have hmap : ts.map (Draft.Term.value M v) = ys.map v := by
      conv_lhs => rw [hts]
      simp [List.map_map, Function.comp_def, value_var]
    rw [hmap]
    have hx : ∀ v' : String → Value, ys.map v = l.xs.map v' ↔ ∀ p ∈ l.xs.zip ys, v' p.1 = v p.2 := fun v' => by
      have e1 : ys.map v = (l.xs.zip ys).map (fun p => v p.2) := by
        conv_lhs => rw [← hsn]
        rw [List.map_map]; rfl
      have e2 : l.xs.map v' = (l.xs.zip ys).map (fun p => v' p.1) := by
        conv_lhs => rw [← hf]
        rw [List.map_map]; rfl
      rw [e1, e2, List.map_inj_left]; exact ⟨fun h p hp => (h p hp).symm, fun h p hp => (h p hp).symm⟩
    constructor
    · intro h; exact ⟨_, (hx _).2 fun p hpm => hval p hpm, h⟩
    · rintro ⟨v', hv', h⟩
      refine sat_fvL hagg (fun x hxf => ?_) h
      obtain ⟨p, hpm, rfl⟩ : ∃ p ∈ l.xs.zip ys, p.1 = x := by
        have := hfv x hxf; rw [← hf] at this; simpa using this
      rw [(hx v').1 hv' p hpm, hval p hpm]
  · cases hsv

theorem aggOk_of_plain : ∀ {φ : MFOTL}, plainBody φ = true → aggOk φ = true := by
  intro φ; induction φ <;> simp_all [plainBody, aggOk]

theorem inA_names {l : Let} {ts : List PTerm} {q} (hq : q ∈ names (inA l ts)) : q ∈ names l.body ∨ q = l.nm := by
  unfold inA at hq; split at hq
  · rename_i α hα
    unfold substVars at hα; split at hα
    · cases hα; rw [names_fold] at hq; exact .inl hq
    · cases hα
  · simp [names] at hq; exact .inr hq

theorem inChain_sat {seen : List String} : ∀ (ls : List Let) (β : MFOTL) (σ : Read), Fr seen σ →
    ∀ v j, (wrap (inChain seen ls β).1 (inChain seen ls β).2).On M σ v j ↔ (wrap ls β).On M σ v j
  | [], β, σ, _, v, j => Iff.rfl
  | l :: ls, β, σ, hfr, v, j => by
    have hfr1 : Fr (l.nm :: seen) (inside M σ l) :=
      (hfr.mono fun x hx => List.mem_cons_of_mem _ hx).inside List.mem_cons_self
    have ih := inChain_sat (seen := l.nm :: seen) ls β (inside M σ l) hfr1
    rcases hr : inChain (l.nm :: seen) ls β with ⟨rest, β'⟩
    rw [hr] at ih
    rw [on_wrap_cons, ← ih]
    simp only [inChain, hr]
    split
    · rename_i hc
      simp only [inlinable, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.isEmpty_iff, List.contains_iff_mem, Bool.not_eq_false'] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hplain⟩, hnd⟩, hfv⟩, hok⟩, hseen⟩, hlets⟩, hbody⟩, hagg0⟩, huses⟩ := hc
      have huses' : ∀ ts ∈ usesOf l.nm (wrap rest β'), linear ts = true ∧ (ts.length == l.xs.length) = true ∧
          (substVars l.xs (varsOf ts) l.body).isSome = true := fun ts hts => by
        rw [usesOf_wrap, List.mem_append, List.mem_flatMap] at hts
        have := huses ts (by simpa [List.mem_flatMap] using hts); simpa using this
      rw [← replE_wrap]
      refine (replE_sat _ ⟨fun h => ?_, fun ts _ f hf hfn => ?_, fun ts hts => ?_⟩ (inside M σ l) σ
        ⟨rfl, fun r _ hre a k => ?_, fun ts hts w k => ?_⟩ v j).symm
      · exact (by simpa using hlets : l.nm ∉ Efc.Pol.lets (wrap rest β')) (by simpa using h)
      · rcases inA_names hfn with h | rfl
        · exact (by simpa using hbody f h : f ∉ Efc.Pol.lets (wrap rest β')) (by simpa using hf)
        · exact (by simpa using hlets : l.nm ∉ Efc.Pol.lets (wrap rest β')) (by simpa using hf)
      · simp [hagg0] at hts
      · simp only [inside, Set.mem_union, Set.mem_setOf_eq, Prod.mk.injEq, hre, false_and, exists_false, or_false]
      · obtain ⟨h1, h2, h3⟩ := huses' ts hts
        simp only [inside, Set.mem_union, Set.mem_setOf_eq, Prod.mk.injEq, true_and]
        rw [inA_sat h1 h2 (by simpa using hnd) (by simpa using hfv) (aggOk_of_plain (by simpa using hplain)) h3]
        constructor
        · rintro (h | ⟨v', h1, h2⟩)
          · exact (hfr l.nm hok (by simpa using hseen) _ k h).elim
          · exact ⟨v', h1, h2⟩
        · intro h; exact .inr h
    · exact Iff.rfl

theorem inline_sat {evs : List String} {φ : MFOTL} {σ : Trace} (hσ : Named evs σ) {v j} :
    (Efc.Pol.inline evs φ).On M σ.toRead v j ↔ φ.On M σ.toRead v j := by
  unfold Efc.Pol.inline
  rcases hc : chain φ with ⟨ls, β⟩
  have hw : wrap ls β = φ := by have := chain_wrap φ; rw [hc] at this; exact this
  simp only
  conv_rhs => rw [← hw]
  exact inChain_sat ls β _ (fun q hq hqa a j => hσ.not_on hq hqa a j) v j

/-! ## `groups` keeps the meaning -/

theorem frees_groups : ∀ φ : MFOTL, (groups φ).frees = φ.frees := by
  intro φ
  fun_induction groups φ <;> simp_all [ops, List.mem_eraseDups]

theorem groups_sat {φ : MFOTL} : ∀ {σ : Read} {v j}, (groups φ).On M σ v j ↔ φ.On M σ v j := by
  induction φ with
  | top | pred _ _ | eq _ _ => exact Iff.rfl
  | neg φ ih | note _ φ ih | ex _ φ ih | prev _ φ ih | next _ φ ih => intro σ v j; simp only [groups, ops, ih]
  | and φ ψ ih1 ih2 | since _ φ ψ ih1 ih2 | «until» _ φ ψ ih1 ih2 | letin _ _ φ ψ ih1 ih2 =>
    intro σ v j; simp only [groups, ops, ih1, ih2]
  | agg _ _ _ _ φ ih => intro σ v j; simp only [groups, ops, Group, ih, frees_groups, List.mem_eraseDups]

/-! ## `norm` -/

/-- **The normal form of the LETs means the same**, on a trace with events of `evs`. -/
theorem norm_sat (hM : M.Ok) {evs : List String} {φ : MFOTL} {σ : Trace} (hσ : Named evs σ) {v j} :
    (norm evs φ).On M σ.toRead v j ↔ φ.On M σ.toRead v j :=
  (inline_sat hσ).trans ((linearize_sat hσ).trans ((flat_sat hM).trans (letsUp_sat.trans (groups_sat.trans sat_prune))))

end EnfflashVerified.LetMore
#print axioms EnfflashVerified.LetMore.norm_sat
