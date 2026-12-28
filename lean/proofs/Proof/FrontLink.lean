/-
  **The formula given means what its typed copy means** (`front_link`): `f`, which passes the
  front end's check with `f0`, means what `f0` means under the numbering `N0`, for a numbering
  that differs from `N0` only on variables that `f0` does not have (`fresh_ext`: `f`'s other
  variables get numbers of their own, which the bound on the number of variables leaves room for).
-/
import Proof.Front.Erase
import Proof.Compiler.NamesM

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std

/-! ### The meaning reads the numbers of the formula's variables only -/

section
variable {ν V : Type} {S : EnfflashCore.Sem V} (N : Names ν V) (r : ν → U32)

mutual
theorem term_var_congr : ∀ (t : Efc.Term ν), (∀ x ∈ Efc.Term.allVars t, r x = N.var x) →
    term (S := S) { N with var := r } t = term N t
  | .var x, h => by simp only [term, h x (by simp [Efc.Term.allVars])]
  | .const _, _ => rfl
  | .app f ts, h => by
    simp only [term, terms_var_congr ts (fun x hx => h x (by simpa [Efc.Term.allVars] using hx))]
theorem terms_var_congr : ∀ (ts : List (Efc.Term ν)), (∀ x ∈ Efc.Term.allVarsL ts, r x = N.var x) →
    terms (S := S) { N with var := r } ts = terms N ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [terms, term_var_congr t (fun x hx => h x (by simp [Efc.Term.allVarsL, hx])),
      terms_var_congr ts (fun x hx => h x (by simp [Efc.Term.allVarsL, hx]))]
end

theorem map_var_congr {xs : List ν} (h : ∀ x ∈ xs, r x = N.var x) : xs.map r = xs.map N.var :=
  List.map_congr_left h

mutual
theorem form_var_congr : ∀ (f : Efc.Form ν Unit), (∀ x ∈ Efc.Form.allVars f, r x = N.var x) →
    form (S := S) { N with var := r } f = form N f
  | .TT, _ | .FF, _ => rfl
  | .eqConst t d, h => by
    simp only [form, term_var_congr N r t (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .pred p ts, h => by
    simp only [form, terms_var_congr N r ts (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .pred' p ts _, h => by
    simp only [form, terms_var_congr N r ts (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .flet n ty vs a b, h | .flet' n ty vs a b, h => by
    have hv : (vs.map fun p => r p.1) = vs.map fun p => N.var p.1 :=
      List.map_congr_left fun p hp => h p.1 (by
        simp only [Efc.Form.allVars, List.mem_append]
        exact .inl (.inl (List.mem_map_of_mem hp)))
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      formula_var_congr b (fun x hx => h x (by simp [Efc.Form.allVars, hx])), hv]
  | .agg s op x y a, h => by
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      term_var_congr N r x (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      map_var_congr N r (xs := y) (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      h s (by simp [Efc.Form.allVars])]
  | .top s op x y a, h => by
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      terms_var_congr N r x (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      map_var_congr N r (xs := y) (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      map_var_congr N r (xs := s) (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .neg a, h => by
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .and _ fs, h => by
    simp only [form, conj_var_congr fs (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .or _ fs, h => by
    simp only [form, disj_var_congr fs (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .imp _ a b, h => by
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      formula_var_congr b (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .exists x a, h | .forall x a, h => by
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      h x (by simp [Efc.Form.allVars])]
  | .prev _ a, h | .next _ a, h | .once _ a, h | .eventually _ a, h | .historically _ a, h
  | .always _ a, h => by
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .since _ _ a b, h | .until _ _ a b, h => by
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx])),
      formula_var_congr b (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
  | .type a _, h | .label _ a, h => by
    simp only [form, formula_var_congr a (fun x hx => h x (by simp [Efc.Form.allVars, hx]))]
theorem formula_var_congr : ∀ (f : Efc.F ν Unit), (∀ x ∈ Efc.F.allVars f, r x = N.var x) →
    formula (S := S) { N with var := r } f = formula N f
  | .mk f _, h => form_var_congr f (fun x hx => h x (by simpa [Efc.F.allVars] using hx))
theorem conj_var_congr : ∀ (fs : List (Efc.F ν Unit)), (∀ x ∈ Efc.F.allVarsL fs, r x = N.var x) →
    conj (S := S) { N with var := r } fs = conj N fs
  | [], _ => rfl
  | [f], h => by
    simp only [conj, formula_var_congr f (fun x hx => h x (by simp [Efc.F.allVarsL, hx]))]
  | f :: g :: fs, h => by
    simp only [conj, formula_var_congr f (fun x hx => h x (by simp [Efc.F.allVarsL, hx])),
      conj_var_congr (g :: fs) (fun x hx => h x (by
        rw [Efc.F.allVarsL, List.mem_append]; exact .inr hx))]
theorem disj_var_congr : ∀ (fs : List (Efc.F ν Unit)), (∀ x ∈ Efc.F.allVarsL fs, r x = N.var x) →
    disj (S := S) { N with var := r } fs = disj N fs
  | [], _ => rfl
  | [f], h => by
    simp only [disj, formula_var_congr f (fun x hx => h x (by simp [Efc.F.allVarsL, hx]))]
  | f :: g :: fs, h => by
    simp only [disj, formula_var_congr f (fun x hx => h x (by simp [Efc.F.allVarsL, hx])),
      disj_var_congr (g :: fs) (fun x hx => h x (by
        rw [Efc.F.allVarsL, List.mem_append]; exact .inr hx))]
end
end

/-! ### Fresh numbers for more variables -/

/-- A number that a list of fewer than `2³²` does not have. -/
theorem exists_fresh (l : List U32) (h : l.length < 2 ^ 32) : ∃ u : U32, u ∉ l := by
  obtain ⟨n, hn, hnl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (l.map (·.val)).toFinset) (t := Finset.range (2 ^ 32)) (by
      rw [Finset.card_range]
      exact lt_of_le_of_lt (List.toFinset_card_le _) (by simpa using h))
  refine ⟨toU32 n, fun hm => hnl ?_⟩
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨_, hm, toU32_val (Finset.mem_range.1 hn)⟩

/-- A numbering injective on `A` has one, equal on `A`, injective on `A` and `B`. -/
theorem fresh_ext {α : Type} [DecidableEq α] : ∀ (B A : List α) (r : α → U32),
    (∀ x ∈ A, ∀ y ∈ A, r x = r y → x = y) → B.length + A.length < 2 ^ 32 →
    ∃ r' : α → U32, (∀ x ∈ A, r' x = r x) ∧
      ∀ x, x ∈ A ∨ x ∈ B → ∀ y, y ∈ A ∨ y ∈ B → r' x = r' y → x = y
  | [], A, r, hr, _ => ⟨r, fun _ _ => rfl, fun x hx y hy =>
      hr x (hx.resolve_right List.not_mem_nil) y (hy.resolve_right List.not_mem_nil)⟩
  | b :: B, A, r, hr, hl => by
    rw [List.length_cons] at hl
    by_cases hb : b ∈ A
    · obtain ⟨r', h1, h2⟩ := fresh_ext B A r hr (by omega)
      have hm : ∀ x, x ∈ A ∨ x ∈ b :: B → x ∈ A ∨ x ∈ B := fun x hx => by
        rcases hx with hx | hx
        · exact .inl hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact .inl hb
          · exact .inr hx
      exact ⟨r', h1, fun x hx y hy => h2 x (hm x hx) y (hm y hy)⟩
    · obtain ⟨u, hu⟩ := exists_fresh (A.map r) (by rw [List.length_map]; omega)
      have hne : ∀ x ∈ A, x ≠ b := fun x hx h => hb (h ▸ hx)
      have hnu : ∀ x ∈ A, r x ≠ u := fun x hx h => hu (h ▸ List.mem_map_of_mem hx)
      obtain ⟨r', h1, h2⟩ := fresh_ext B (b :: A) (Function.update r b u) (fun x hx y hy h => by
        rcases List.mem_cons.1 hx with hx | hx <;> rcases List.mem_cons.1 hy with hy | hy
        · rw [hx, hy]
        · rw [hx, Function.update_self, Function.update_of_ne (hne y hy)] at h
          exact absurd h.symm (hnu y hy)
        · rw [hy, Function.update_self, Function.update_of_ne (hne x hx)] at h
          exact absurd h (hnu x hx)
        · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne y hy)] at h
          exact hr x hx y hy h) (by rw [List.length_cons]; omega)
      have hm : ∀ x, x ∈ A ∨ x ∈ b :: B → x ∈ b :: A ∨ x ∈ B := fun x hx => by
        rcases hx with hx | hx
        · exact .inl (List.mem_cons_of_mem _ hx)
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact .inl List.mem_cons_self
          · exact .inr hx
      exact ⟨r', fun x hx => by
        rw [h1 x (List.mem_cons_of_mem _ hx), Function.update_of_ne (hne x hx)],
        fun x hx y hy => h2 x (hm x hx) y (hm y hy)⟩

/-! ### The variables of the formula without types -/

mutual
theorem term_vars_mapV {ν μ : Type} (r : ν → μ) : ∀ (t : Efc.Term ν),
    Efc.Term.allVars (Efc.Term.mapV r t) = (Efc.Term.allVars t).map r
  | .var _ | .const _ => rfl
  | .app f ts => by simp only [Efc.Term.mapV, Efc.Term.allVars, terms_vars_mapV r ts]
theorem terms_vars_mapV {ν μ : Type} (r : ν → μ) : ∀ (ts : List (Efc.Term ν)),
    Efc.Term.allVarsL (Efc.Term.mapVList r ts) = (Efc.Term.allVarsL ts).map r
  | [] => rfl
  | t :: ts => by
    simp only [Efc.Term.mapVList, Efc.Term.allVarsL, term_vars_mapV r t, terms_vars_mapV r ts, List.map_append]
end

mutual
theorem form_vars_mapV {ν μ ι : Type} (r : ν → μ) : ∀ (f : Efc.Form ν ι),
    Efc.Form.allVars (Efc.Form.mapV r f) = (Efc.Form.allVars f).map r
  | .TT | .FF => rfl
  | .eqConst t _ => by simp only [Efc.Form.mapV, Efc.Form.allVars, term_vars_mapV r t]
  | .pred _ ts => by simp only [Efc.Form.mapV, Efc.Form.allVars, terms_vars_mapV r ts]
  | .pred' _ ts f => by
    simp only [Efc.Form.mapV, Efc.Form.allVars, terms_vars_mapV r ts, formula_vars_mapV r f, List.map_append]
  | .flet _ _ vs f g | .flet' _ _ vs f g => by
    simp only [Efc.Form.mapV, Efc.Form.allVars, formula_vars_mapV r f, formula_vars_mapV r g, List.map_append,
      List.map_map]; rfl
  | .agg s _ t ys f => by
    simp only [Efc.Form.mapV, Efc.Form.allVars, term_vars_mapV r t, formula_vars_mapV r f, List.map_append,
      List.map_cons]
  | .top ss _ ts ys f => by
    simp only [Efc.Form.mapV, Efc.Form.allVars, terms_vars_mapV r ts, formula_vars_mapV r f, List.map_append]
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .type f _ | .label _ f => by
    simp only [Efc.Form.mapV, Efc.Form.allVars, formula_vars_mapV r f]
  | .and _ fs | .or _ fs => by simp only [Efc.Form.mapV, Efc.Form.allVars, formulas_vars_mapV r fs]
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by
    simp only [Efc.Form.mapV, Efc.Form.allVars, formula_vars_mapV r f, formula_vars_mapV r g, List.map_append]
  | .exists x f | .forall x f => by
    simp only [Efc.Form.mapV, Efc.Form.allVars, formula_vars_mapV r f, List.map_cons]
theorem formula_vars_mapV {ν μ ι : Type} (r : ν → μ) : ∀ (f : Efc.F ν ι),
    Efc.F.allVars (Efc.F.mapV r f) = (Efc.F.allVars f).map r
  | .mk f _ => by simp only [Efc.F.mapV, Efc.F.allVars, form_vars_mapV r f]
theorem formulas_vars_mapV {ν μ ι : Type} (r : ν → μ) : ∀ (fs : List (Efc.F ν ι)),
    Efc.F.allVarsL (Efc.F.mapVList r fs) = (Efc.F.allVarsL fs).map r
  | [] => rfl
  | f :: fs => by
    simp only [Efc.F.mapVList, Efc.F.allVarsL, formula_vars_mapV r f, formulas_vars_mapV r fs, List.map_append]
end

/-! ### The formula given and its typed copy -/

theorem front_link {V : Type} {S : EnfflashCore.Sem V} (N0 : Names String V) {f : Efc.Formula} {f0 : Efc.TyFormula}
    (hfront : Efc.frontOk f f0 = true)
    (hinj0 : ∀ x ∈ Efc.F.allVars f0, ∀ y ∈ Efc.F.allVars f0, N0.var x.1 = N0.var y.1 → x.1 = y.1)
    (hlen : (Efc.F.allVars f).length + (Efc.F.allVars f0).length < 4294967296)
    (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N0.dom a = N0.dom b) :
    ∃ N : Names String V, N.ev = N0.ev ∧ N.fn = N0.fn ∧ N.agg = N0.agg ∧ N.op = N0.op ∧ N.dom = N0.dom ∧
      (∀ x ∈ Efc.F.allVars f0, N.var x.1 = N0.var x.1) ∧
      (∀ x ∈ Efc.F.allVars f, ∀ y ∈ Efc.F.allVars f, N.var x = N.var y → x = y) ∧
      ∀ (φ ψ : UFormula S.voc), formula N f = some φ → formula (Front.liftN N0) f0 = some ψ →
        φ.fv = ψ.fv ∧ ∀ σ v i, φ.sat σ v i ↔ ψ.sat σ v i := by
  have hvars : Efc.F.allVars (Efc.erase f0) = (Efc.F.allVars f0).map Prod.fst := formula_vars_mapV _ f0
  obtain ⟨r, hrA, hrI⟩ := fresh_ext (Efc.F.allVars f) (Efc.F.allVars (Efc.erase f0)) N0.var (fun x hx y hy e => by
      rw [hvars, List.mem_map] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      exact hinj0 x hx y hy e) (by rw [hvars, List.length_map]; norm_num; exact hlen)
  refine ⟨{ N0 with var := r }, rfl, rfl, rfl, rfl, rfl, fun x hx => hrA x.1 (by
      rw [hvars]; exact List.mem_map_of_mem hx), fun x hx y hy e => hrI x (.inr hx) y (.inr hy) e,
    fun φ ψ hφ hψ => ?_⟩
  obtain ⟨ψ', hψ', he⟩ := Front.front_equiv (N := { N0 with var := r })
    (X := {x | x ∈ Efc.F.allVars (Efc.erase f0) ∨ x ∈ Efc.F.allVars f}) (fun x hx y hy e => hrI x hx y hy e) hfl
    (fun x hx => .inr hx) (fun x hx => .inl hx) hfront hφ
  rw [Front.formula_erase] at hψ hψ'
  have hc := formula_var_congr (S := S) N0 r (Efc.erase f0) hrA
  have : some ψ' = some ψ := hψ'.symm.trans (hc.trans hψ)
  cases this
  exact he

end EnfflashVerified
