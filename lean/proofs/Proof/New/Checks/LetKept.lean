import Proof.New.Checks.FreeFront

/-! **The names of the lets stay in the first passes** (`letArs_kept`): each let of the typed formula is one of the formula after
`convertLets`, under its own name (only its later occurrences get new names). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EnfflashVerified.LetKept
open Efc
open EnfflashVerified.EnfNames (lNames lForm lNamesL)
open EnfflashVerified.FrontNames (Res res_bind res_pure res_map res_true)
open EnfflashVerified.FreeNames (Fr fr frF frL)
open EnfflashVerified.Front (amap_find_set)
open Efc.Enf (except_map_ok except_bind_ok)

section
variable {ν : Type}

mutual
/-- A name of the formula is free or a let's. -/
theorem split : ∀ (f : F ν Unit), ∀ x ∈ fNames f, x ∈ fr f ∨ x ∈ lNames f
  | .mk f _, x, h => by simp only [fNames] at h; simp only [fr, lNames]; exact splitF f x h
theorem splitF : ∀ (f : Form ν Unit), ∀ x ∈ formNames f, x ∈ frF f ∨ x ∈ lForm f
  | .TT, x, h | .FF, x, h | .eqConst .., x, h => by simp [formNames] at h
  | .pred .., x, h => by simp only [formNames] at h; exact .inl (by simpa only [frF] using h)
  | .pred' e _ g, x, h => by
    simp only [formNames, List.mem_cons] at h; simp only [frF, lForm, List.mem_cons]
    rcases h with h | h
    · exact .inr (.inl h)
    · exact (split g x h).imp_right .inr
  | .flet e _ _ g k, x, h => by
    simp only [formNames, List.mem_cons, List.mem_append] at h; simp only [frF, lForm, List.mem_cons, List.mem_append, List.mem_filter, bne_iff_ne]
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact (split g x h).elim (fun h => .inl (.inl h)) fun h => .inr (.inr (.inl h))
    · by_cases hx : x = e
      · exact .inr (.inl hx)
      · exact (split k x h).elim (fun h => .inl (.inr ⟨h, hx⟩)) fun h => .inr (.inr (.inr h))
  | .flet' e _ _ g k, x, h => by
    simp only [formNames, List.mem_cons, List.mem_append] at h; simp only [frF, lForm, List.mem_cons, List.mem_append]
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact (split g x h).elim (fun h => .inl (.inl h)) fun h => .inr (.inr (.inl h))
    · exact (split k x h).elim (fun h => .inl (.inr h)) fun h => .inr (.inr (.inr h))
  | .agg _ _ _ _ g, x, h | .top _ _ _ _ g, x, h | .neg g, x, h | .exists _ g, x, h | .forall _ g, x, h | .prev _ g, x, h | .next _ g, x, h
  | .once _ g, x, h | .eventually _ g, x, h | .historically _ g, x, h | .always _ g, x, h | .type g _, x, h | .label _ g, x, h => by
    simp only [formNames] at h; simp only [frF, lForm]; exact split g x h
  | .and _ fs, x, h | .or _ fs, x, h => by simp only [formNames] at h; simp only [frF, lForm]; exact splitL fs x h
  | .imp _ g k, x, h | .since _ _ g k, x, h | .until _ _ g k, x, h => by
    simp only [formNames, List.mem_append] at h; simp only [frF, lForm, List.mem_append]
    exact h.elim (fun h => (split g x h).imp .inl .inl) fun h => (split k x h).imp .inr .inr
theorem splitL : ∀ (fs : List (F ν Unit)), ∀ x ∈ fNamesL fs, x ∈ frL fs ∨ x ∈ lNamesL fs
  | [], x, h => by simp [fNamesL] at h
  | f :: fs, x, h => by
    simp only [fNamesL, List.mem_append] at h; simp only [frL, lNamesL, List.mem_append]
    exact h.elim (fun h => (split f x h).imp .inl .inl) fun h => (splitL fs x h).imp .inr .inr
end

mutual
/-- A free name is a name. -/
theorem _root_.EnfflashVerified.FreeNames.fr_sub : ∀ (f : F ν Unit), ∀ x ∈ fr f, x ∈ fNames f
  | .mk f _, x, h => by simp only [fr] at h; simp only [fNames]; exact frF_sub f x h
theorem frF_sub : ∀ (f : Form ν Unit), ∀ x ∈ frF f, x ∈ formNames f
  | .TT, x, h | .FF, x, h | .eqConst .., x, h => by simp [frF] at h
  | .pred .., x, h => by simp only [frF] at h; simpa only [formNames] using h
  | .pred' _ _ g, x, h => by simp only [frF] at h; simp only [formNames]; exact .tail _ (FreeNames.fr_sub g x h)
  | .flet _ _ _ g k, x, h => by
    simp only [frF, List.mem_append, List.mem_filter] at h; simp only [formNames, List.mem_cons, List.mem_append]
    exact .inr (h.imp (FreeNames.fr_sub g x) fun h => FreeNames.fr_sub k x h.1)
  | .flet' _ _ _ g k, x, h => by
    simp only [frF, List.mem_append] at h; simp only [formNames, List.mem_cons, List.mem_append]
    exact .inr (h.imp (FreeNames.fr_sub g x) (FreeNames.fr_sub k x))
  | .agg _ _ _ _ g, x, h | .top _ _ _ _ g, x, h | .neg g, x, h | .exists _ g, x, h | .forall _ g, x, h | .prev _ g, x, h | .next _ g, x, h
  | .once _ g, x, h | .eventually _ g, x, h | .historically _ g, x, h | .always _ g, x, h | .type g _, x, h | .label _ g, x, h => by
    simp only [frF] at h; simp only [formNames]; exact FreeNames.fr_sub g x h
  | .and _ fs, x, h | .or _ fs, x, h => by simp only [frF] at h; simp only [formNames]; exact frL_sub fs x h
  | .imp _ g k, x, h | .since _ _ g k, x, h | .until _ _ g k, x, h => by
    simp only [frF, List.mem_append] at h; simp only [formNames, List.mem_append]
    exact h.imp (FreeNames.fr_sub g x) (FreeNames.fr_sub k x)
theorem frL_sub : ∀ (fs : List (F ν Unit)), ∀ x ∈ frL fs, x ∈ fNamesL fs
  | [], x, h => by simp [frL] at h
  | f :: fs, x, h => by
    simp only [frL, List.mem_append] at h; simp only [fNamesL, List.mem_append]; exact h.imp (FreeNames.fr_sub f x) (frL_sub fs x)
end

theorem lNames_form (f : F ν Unit) : lForm f.form = lNames f := by cases f; simp only [F.form, lNames]

mutual
theorem pn (p : Bool) : ∀ f : G ν, lNames (pushNegs p f) = lNames f
  | .mk f i => by
    unfold pushNegs
    cases f with
    | TT | FF | eqConst | pred => cases p <;> simp [lNames, lForm, F.form]
    | pred' _ _ g => cases p <;> simp [lNames, lForm, F.form]
    | flet _ _ _ g k | flet' _ _ _ g k => simp only [lNames, lForm, pn true g, pn p k]
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g =>
      cases p <;> simp [lNames, lForm, pn true g]
    | neg g => simp only [lNames, lForm, lNames_form, pn (!p) g]
    | eventually _ g | always _ g | type g _ => cases p <;> simp [lNames, lForm, pn true g, pn false g]
    | historically _ g => cases p <;> simp [lNames, lForm, pn false g]
    | label _ g => simp only [lNames, lForm, pn p g]
    | and _ gs | or _ gs => cases p <;> simp [lNames, lForm, pnL true gs, pnL false gs]
    | imp _ g k => cases p <;> simp [lNames, lForm, lNamesL, pn true g, pn true k, pn false k]
    | since _ _ g k | «until» _ _ g k => cases p <;> simp [lNames, lForm, pn true g, pn true k]
theorem pnL (p : Bool) : ∀ fs : List (G ν), lNamesL (pushNegsList p fs) = lNamesL fs
  | [] => by simp only [pushNegsList]
  | f :: fs => by simp only [pushNegsList, lNamesL, pn p f, pnL p fs]
end

/-! ### `convertVars` -/

section
variable [VarLike ν]
def Sm (f g : F ν Unit) : Prop := lNames g = lNames f
def SmF (f g : Form ν Unit) : Prop := lForm g = lForm f
def SmL (f g : List (F ν Unit)) : Prop := lNamesL g = lNamesL f

mutual
theorem cv : ∀ (f : G ν), Res (Sm f) (Convert.aux f)
  | .mk f u => by rw [Convert.aux]; exact res_bind (cvF f) fun _ h => res_pure (by simp only [Sm, lNames]; exact h)
theorem cvF : ∀ (f : Form ν Unit), Res (SmF f) (Convert.auxF f)
  | .TT | .FF => by rw [Convert.auxF]; exact res_pure rfl
  | .eqConst .. | .pred .. => by rw [Convert.auxF]; exact res_bind res_true fun _ _ => res_pure (by simp only [SmF, lForm])
  | .pred' _ _ g => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind (cv g) fun _ h => res_pure (by simp only [SmF, lForm]; rw [show lNames _ = _ from h])
  | .flet _ _ _ g k | .flet' _ _ _ g k => by
    rw [Convert.auxF]
    refine res_bind res_true fun st _ => ?_
    refine res_bind (Q := fun p => Sm g p.1) ?_ fun p hp => ?_
    · intro s a s' e
      obtain ⟨⟨g', s1⟩, h1, h2⟩ := except_bind_ok e
      cases h2; exact cv g _ _ _ h1
    · exact res_bind res_true fun _ _ => res_bind (cv k) fun _ h => res_pure (by
        simp only [SmF, lForm]; rw [show lNames _ = _ from h, show lNames _ = _ from hp])
  | .agg _ _ _ _ g | .top _ _ _ _ g => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind (cv g) fun _ h =>
      res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_pure (by simp only [SmF, lForm]; exact h)
  | .neg g | .prev _ g | .next _ g | .once _ g | .eventually _ g | .historically _ g | .always _ g
  | .type g _ | .label _ g => by rw [Convert.auxF]; exact res_map (cv g) fun _ h => (by simp only [SmF, lForm]; exact h)
  | .and _ fs | .or _ fs => by rw [Convert.auxF]; exact res_map (cvL fs) fun _ h => (by simp only [SmF, lForm]; exact h)
  | .imp _ g k | .since _ _ g k | .until _ _ g k => by
    rw [Convert.auxF]
    exact res_bind (cv g) fun _ h1 => res_bind (cv k) fun _ h2 => res_pure (by
      simp only [SmF, lForm]; rw [show lNames _ = _ from h1, show lNames _ = _ from h2])
  | .exists _ g | .forall _ g => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind (cv g) fun _ h => res_bind res_true fun _ _ =>
      res_pure (by simp only [SmF, lForm]; exact h)
theorem cvL : ∀ (fs : List (G ν)), Res (SmL fs) (Convert.auxL fs)
  | [] => by rw [Convert.auxL]; exact res_pure rfl
  | f :: fs => by
    rw [Convert.auxL]
    exact res_bind (cvL fs) fun _ h1 => res_bind (cv f) fun _ h2 => res_pure (by
      simp only [SmL, lNamesL]; rw [show lNamesL _ = _ from h1, show lNames _ = _ from h2])
end

theorem convertVars_lets {f g : G ν} (e : convertVars f = .ok g) : lNames g = lNames f := by
  unfold convertVars at e
  obtain ⟨⟨a, s⟩, h1, h2⟩ := except_map_ok (show Except.map Prod.fst _ = _ from e)
  cases h2; exact cv f _ _ _ h1
end

/-! ### `convertLets` -/

/-- The counters go from `s` to `t` while the lets `a` become `b`: `t` has those of `s` and `a`, and no other but from `b`. -/
def Sn (s t : AMap Nat) (a b : List String) : Prop :=
  (∀ r, (s.find r).isSome → (t.find r).isSome) ∧ (∀ r ∈ a, (t.find r).isSome) ∧ ∀ r, (t.find r).isSome → (s.find r).isSome ∨ r ∈ b

theorem Sn.nil (s : AMap Nat) : Sn s s [] [] := ⟨fun _ h => h, fun _ h => (by cases h), fun _ h => .inl h⟩
theorem Sn.app {s t u : AMap Nat} {a b c d : List String} (h : Sn s t a b) (k : Sn t u c d) : Sn s u (a ++ c) (b ++ d) :=
  ⟨fun r hr => k.1 r (h.1 r hr), fun r hr => (List.mem_append.1 hr).elim (fun hr => k.1 r (h.2.1 r hr)) (k.2.1 r), fun r hr => by
    rcases k.2.2 r hr with hr | hr
    · exact (h.2.2 r hr).imp_right (List.mem_append_left _)
    · exact .inr (List.mem_append_right _ hr)⟩
theorem Sn.swap {s t : AMap Nat} {a b c d : List String} (h : Sn s t (a ++ c) (b ++ d)) : Sn s t (c ++ a) (d ++ b) := by
  simpa only [Sn, List.mem_append, or_comm (a := _ ∈ c), or_comm (a := _ ∈ d)] using h

theorem Sn.let_ (s : AMap Nat) (r : String) :
    Sn s (s.set r (match s.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)).2) [r]
      [(match s.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)).1] := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [amap_find_set]; split <;> simp_all
  · rw [amap_find_set]; simp_all
  · rw [amap_find_set] at hx
    split at hx
    · rename_i h
      have h : x = r := by first | simpa using h | simpa using h.symm
      subst h
      cases e : s.find x with
      | none => exact .inr (by simp)
      | some k => exact .inl rfl
    · exact .inl hx

mutual
theorem cl : ∀ (f : G ν) (v : AMap String) (s : AMap Nat), F.hasPrime f = false → Sn s ((convertLets v f) s).2 (lNames f) (lNames ((convertLets v f) s).1)
  | .mk f u, v, s, hp => by
    unfold convertLets
    simp only [F.hasPrime] at hp
    cases f with
    | TT | FF | eqConst | pred => simp only [lNames, lForm]; exact Sn.nil s
    | pred' r ts g => simp [Form.hasPrime] at hp
    | flet' r e vs g k => simp [Form.hasPrime] at hp
    | flet r e vs g k =>
      simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp
      simp only [lNames, lForm]
      exact (Sn.let_ s r).app ((cl g _ _ hp.1).app (cl k _ _ hp.2))
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g =>
      simp only [Form.hasPrime] at hp; simp only [lNames, lForm]; exact cl g v s hp
    | and _ fs | or _ fs => simp only [Form.hasPrime] at hp; simp only [lNames, lForm]; exact clL fs v s hp
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp; simp only [lNames, lForm]; exact (cl g v s hp.1).app (cl k v _ hp.2)
theorem clL : ∀ (fs : List (G ν)) (v : AMap String) (s : AMap Nat), F.hasPrimeL fs = false → Sn s ((convertLetsL v fs) s).2 (lNamesL fs) (lNamesL ((convertLetsL v fs) s).1)
  | [], v, s, _ => by unfold convertLetsL; exact Sn.nil s
  | f :: fs, v, s, hp => by
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    unfold convertLetsL; simp only [lNamesL]
    exact ((clL fs v s hp.2).app (cl f v _ hp.1)).swap
end

/-- `convertLets` keeps the name of each let, for one occurrence. -/
theorem convertLets_kept {f : G ν} (hp : F.hasPrime f = false) {r : String} (h : r ∈ lNames f) : r ∈ lNames ((convertLets [] f).run' []) := by
  obtain ⟨-, h1, h2⟩ := cl f [] [] hp
  exact (h2 r (h1 r h)).resolve_left (by simp [AMap.find])

/-! ### The list `letArs` -/

mutual
theorem la : ∀ f : F ν Unit, F.hasPrime f = false → (F.letArs f).map (·.1) = lNames f
  | .mk f _, h => by simp only [F.hasPrime] at h; simp only [F.letArs, lNames]; exact laF f h
theorem laF : ∀ f : Form ν Unit, Form.hasPrime f = false → (Form.letArs f).map (·.1) = lForm f
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ => by simp only [Form.letArs, lForm, List.map_nil]
  | .pred' .., h | .flet' .., h => by simp [Form.hasPrime] at h
  | .flet _ _ _ f g, h => by
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at h; simp only [Form.letArs, lForm, List.map_cons, List.map_append, la f h.1, la g h.2]
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at h; simp only [Form.letArs, lForm, List.map_append, la f h.1, la g h.2]
  | .agg _ _ _ _ f, h | .top _ _ _ _ f, h | .neg f, h | .exists _ f, h | .forall _ f, h | .prev _ f, h | .next _ f, h
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h | .type f _, h | .label _ f, h => by
    simp only [Form.hasPrime] at h; simp only [Form.letArs, lForm]; exact la f h
  | .and _ fs, h | .or _ fs, h => by simp only [Form.hasPrime] at h; simp only [Form.letArs, lForm]; exact laL fs h
theorem laL : ∀ fs : List (F ν Unit), F.hasPrimeL fs = false → (F.letArsL fs).map (·.1) = lNamesL fs
  | [], _ => by simp only [F.letArsL, lNamesL, List.map_nil]
  | f :: fs, h => by
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at h; simp only [F.letArsL, lNamesL, List.map_append, la f h.1, laL fs h.2]
end

mutual
theorem ls : ∀ f : F ν Unit, F.hasPrime f = false → lNames (F.spec f) = lNames f
  | .mk f _, h => by simp only [F.hasPrime] at h; simp only [F.spec, lNames]; exact lsF f h
theorem lsF : ∀ f : Form ν Unit, Form.hasPrime f = false → lForm (Form.spec f) = lForm f
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ => by simp only [Form.spec]
  | .pred' .., h | .flet' .., h => by simp [Form.hasPrime] at h
  | .flet _ _ _ f g, h | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at h; simp only [Form.spec, lForm, ls f h.1, ls g h.2]
  | .agg _ _ _ _ f, h | .top _ _ _ _ f, h | .neg f, h | .exists _ f, h | .forall _ f, h | .prev _ f, h | .next _ f, h
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h | .type f _, h | .label _ f, h => by
    simp only [Form.hasPrime] at h; simp only [Form.spec, lForm]; exact ls f h
  | .and _ fs, h | .or _ fs, h => by simp only [Form.hasPrime] at h; simp only [Form.spec, lForm]; exact lsL fs h
theorem lsL : ∀ fs : List (F ν Unit), F.hasPrimeL fs = false → lNamesL (F.specList fs) = lNamesL fs
  | [], _ => by simp only [F.specList]
  | f :: fs, h => by simp only [F.hasPrimeL, Bool.or_eq_false_iff] at h; simp only [F.specList, lNamesL, ls f h.1, lsL fs h.2]
end

section
variable {μ : Type}
mutual
theorem lm (g : ν → μ) : ∀ f : F ν Unit, lNames (F.mapV g f) = lNames f
  | .mk f _ => by simp only [F.mapV, lNames]; exact lmF g f
theorem lmF (g : ν → μ) : ∀ f : Form ν Unit, lForm (Form.mapV g f) = lForm f
  | .TT | .FF | .eqConst .. | .pred .. => by simp only [Form.mapV, lForm]
  | .pred' _ _ f => by simp only [Form.mapV, lForm, lm g f]
  | .flet _ _ _ f k | .flet' _ _ _ f k | .imp _ f k | .since _ _ f k | .until _ _ f k => by simp only [Form.mapV, lForm, lm g f, lm g k]
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => by simp only [Form.mapV, lForm, lm g f]
  | .and _ fs | .or _ fs => by simp only [Form.mapV, lForm, lmL g fs]
theorem lmL (g : ν → μ) : ∀ fs : List (F ν Unit), lNamesL (F.mapVList g fs) = lNamesL fs
  | [] => by simp only [F.mapVList, lNamesL]
  | f :: fs => by simp only [F.mapVList, lNamesL, lm g f, lmL g fs]
end
end
end

/-- **Each let of the typed formula is in the list `frontLetsAt`**, if the formula has no instance. -/
theorem lets_listed {fs : Bool} {used : List String} {f : TyFormula} {lf : LFormula TVar} (hf : F.hasPrime f = false)
    (h : lformulaChecked fs false f used = .ok lf) {r : String} (hr : r ∈ lNames f) : ∃ p ∈ frontLetsAt fs false f used, p.1 = r := by
  obtain ⟨hc, hl, -, -⟩ := Front.lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, p2, -, -, -, h5, -, -, -, hpc⟩ := Front.frontChecks_spec hc
  obtain ⟨-, hpr, -, -, hnd, ls', g, n', -, hrun, -, -, -, -⟩ := Front.pullChecks_spec hpc
  have a : Fr False (fun _ => True) f := ⟨fun h => (by rw [hf] at h; cases h), fun _ _ => trivial⟩
  have a2 := FreeNames.convertVars_names (FreeNames.gpn true f a) h2
  have h3 : r ∈ lNames ((convertLets [] f2).run' []) :=
    convertLets_kept (FreeNames.noprime a2) (by rw [convertVars_lets h2, pn]; exact hr)
  have a3 : F.hasPrime (erase ((convertLets [] f2).run' [])) = false := FreeNames.noprime (FreeNames.mv Prod.fst _ (FreeNames.cl f2 [] [] a2))
  have a4 := FreeNames.noprime ((FreeNames.sp (P := True) (B := fun _ => True) _).1 (⟨fun h => (by rw [a3] at h; cases h), fun _ _ => trivial⟩ : Fr False (fun _ => True) _)).1
  have h4 : r ∈ (F.letArs (F.spec (erase ((convertLets [] f2).run' [])))).map (·.1) := by
    rw [la _ a4, ls _ a3]; unfold erase; rw [lm]; exact h3
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h4
  refine ⟨p, ?_, e⟩
  rw [Front.frontLets_eq h2 h5 hrun]
  simp only [List.mem_append]; tauto

#print axioms lets_listed

end EnfflashVerified.LetKept
