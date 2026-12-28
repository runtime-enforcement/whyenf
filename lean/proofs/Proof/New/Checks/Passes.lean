import Proof.New.Checks.Alike
import Proof.Front.Pass
import Proof.Front.Unroll
import Proof.New.LetOrder
import Proof.New.FrontNames

/-! **The first passes of `lformula`** (`pushNegs`, `convertVars`, `convertLets`, `dropDead`), for a formula with well-formed LETs (`WL`): they
succeed and pass the compiler's checks, and the last two change nothing. -/

namespace EnfflashVerified.Passes
open Efc Front Alike OwnVars

set_option linter.unusedSectionVars false

/-! ### Well-formed LETs -/

/-- The free variables of a definition are its parameters. -/
def Params (ps : List (String × Option Ty)) (f : F String Unit) : Prop := (∀ x, x ∈ fv f ↔ x ∈ ps.map (·.1)) ∧ (ps.map (·.1)).Nodup

mutual
/-- **The LETs are well-formed**, for a formula of the parser (without `pred'` and `flet'`): the parameters are different, and are the
    free variables of the definition; a use has as many arguments as the LET has parameters (`K`: the LETs in scope). -/
def WL (K : List (String × Nat)) : F String Unit → Prop
  | .mk f _ => WLF K f
def WLF (K : List (String × Nat)) : Form String Unit → Prop
  | .TT | .FF | .eqConst .. => True
  | .pred e ts => ∀ n, K.lookup e = some n → ts.length = n
  | .pred' .. | .flet' .. => False
  | .flet e _ ps f g => Params ps f ∧ WL K f ∧ WL ((e, ps.length) :: K) g
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f | .exists _ f | .forall _ f | .agg _ _ _ _ f | .top _ _ _ _ f => WL K f
  | .and _ fs | .or _ fs => WLL K fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => WL K f ∧ WL K g
def WLL (K : List (String × Nat)) : List (F String Unit) → Prop
  | [] => True
  | f :: fs => WL K f ∧ WLL K fs
end

mutual
theorem WL.lp : ∀ {f : F String Unit} {K}, WL K f → LP f
  | .mk f _, K, h => by rw [WL] at h; rw [LP]; exact WLF.lp h
theorem WLF.lp : ∀ {f : Form String Unit} {K}, WLF K f → LPF f
  | .TT, _, _ | .FF, _, _ | .eqConst .., _, _ | .pred .., _, _ => by simp [LPF]
  | .pred' .., _, h | .flet' .., _, h => by simp [WLF] at h
  | .flet e _ ps f g, K, h => by rw [WLF] at h; rw [LPF]; exact ⟨fun x hx => (h.1.1 x).1 hx, h.1.2, h.2.1.lp, h.2.2.lp⟩
  | .neg f, K, h | .prev _ f, K, h | .next _ f, K, h | .once _ f, K, h | .eventually _ f, K, h | .historically _ f, K, h | .always _ f, K, h
  | .type f _, K, h | .label _ f, K, h | .exists _ f, K, h | .forall _ f, K, h | .agg _ _ _ _ f, K, h | .top _ _ _ _ f, K, h => by
    rw [WLF] at h; rw [LPF]; exact h.lp
  | .and _ fs, K, h | .or _ fs, K, h => by rw [WLF] at h; rw [LPF]; exact WLL.lp h
  | .imp _ f g, K, h | .since _ _ f g, K, h | .until _ _ f g, K, h => by rw [WLF] at h; rw [LPF]; exact ⟨h.1.lp, h.2.lp⟩
theorem WLL.lp : ∀ {fs : List (F String Unit)} {K}, WLL K fs → LPL fs
  | [], _, _ => by simp [LPL]
  | f :: fs, K, h => by rw [WLL] at h; rw [LPL]; exact ⟨h.1.lp, WLL.lp h.2⟩
end

mutual
theorem WL.prime : ∀ {f : F String Unit} {K}, WL K f → F.hasPrime f = false
  | .mk f _, K, h => by rw [WL] at h; rw [F.hasPrime]; exact WLF.prime h
theorem WLF.prime : ∀ {f : Form String Unit} {K}, WLF K f → Form.hasPrime f = false
  | .TT, _, _ | .FF, _, _ | .eqConst .., _, _ | .pred .., _, _ => by simp [Form.hasPrime]
  | .pred' .., _, h | .flet' .., _, h => by simp [WLF] at h
  | .flet e _ ps f g, K, h => by rw [WLF] at h; simp [Form.hasPrime, h.2.1.prime, h.2.2.prime]
  | .neg f, K, h | .prev _ f, K, h | .next _ f, K, h | .once _ f, K, h | .eventually _ f, K, h | .historically _ f, K, h | .always _ f, K, h
  | .type f _, K, h | .label _ f, K, h | .exists _ f, K, h | .forall _ f, K, h | .agg _ _ _ _ f, K, h | .top _ _ _ _ f, K, h => by
    rw [WLF] at h; rw [Form.hasPrime]; exact h.prime
  | .and _ fs, K, h | .or _ fs, K, h => by rw [WLF] at h; rw [Form.hasPrime]; exact WLL.prime h
  | .imp _ f g, K, h | .since _ _ f g, K, h | .until _ _ f g, K, h => by rw [WLF] at h; simp [Form.hasPrime, h.1.prime, h.2.prime]
theorem WLL.prime : ∀ {fs : List (F String Unit)} {K}, WLL K fs → F.hasPrimeL fs = false
  | [], _, _ => by simp [F.hasPrimeL]
  | f :: fs, K, h => by rw [WLL] at h; simp [F.hasPrimeL, h.1.prime, WLL.prime h.2]
end

section
variable {ν : Type}
mutual
/-- Without `pred'` and `flet'` the formula that the checks read is the formula. -/
theorem spec_id : ∀ {f : F ν Unit}, F.hasPrime f = false → F.spec f = f
  | .mk f _, h => by rw [F.hasPrime] at h; rw [F.spec, specF_id h]
theorem specF_id : ∀ {f : Form ν Unit}, Form.hasPrime f = false → Form.spec f = f
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ => by simp [Form.spec]
  | .pred' .., h | .flet' .., h => by simp [Form.hasPrime] at h
  | .flet _ _ _ f g, h | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at h; rw [Form.spec, spec_id h.1, spec_id h.2]
  | .neg f, h | .prev _ f, h | .next _ f, h | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h
  | .type f _, h | .label _ f, h | .exists _ f, h | .forall _ f, h | .agg _ _ _ _ f, h | .top _ _ _ _ f, h => by
    rw [Form.hasPrime] at h; rw [Form.spec, spec_id h]
  | .and _ fs, h | .or _ fs, h => by rw [Form.hasPrime] at h; rw [Form.spec, specL_id h]
theorem specL_id : ∀ {fs : List (F ν Unit)}, F.hasPrimeL fs = false → F.specList fs = fs
  | [], _ => by rw [F.specList]
  | f :: fs, h => by simp only [F.hasPrimeL, Bool.or_eq_false_iff] at h; rw [F.specList, spec_id h.1, specL_id h.2]
end
end

/-! ### `pushNegs` -/

section
variable {ν : Type} [VarLike ν]
theorem map_info (f : F ν Unit) : (F.mapV VarLike.ident f).info = f.info := by cases f; rfl
theorem map_form (f : F ν Unit) : (F.mapV VarLike.ident f).form = Form.mapV VarLike.ident f.form := by cases f; rfl
mutual
theorem pn_nf : ∀ (p : Bool) (f : F ν Unit), F.mapV VarLike.ident (pushNegs p f) = pushNegs p (F.mapV VarLike.ident f)
  | p, .mk f u => by
    cases f with
    | TT | FF => cases p <;> rfl
    | eqConst | pred => cases p <;> rfl
    | pred' _ _ k => cases p <;> rfl
    | flet _ _ _ g h | flet' _ _ _ g h => simp only [F.mapV, pushNegs, Form.mapV, pn_nf true g, pn_nf p h]
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g =>
      cases p <;> simp [F.mapV, pushNegs, Form.mapV, pn_nf true g, map_info]
    | neg g => simp only [F.mapV, pushNegs, Form.mapV, ← map_form, pn_nf (!p) g]
    | and _ fs | or _ fs => cases p <;> simp [F.mapV, pushNegs, Form.mapV, pn_nfL true fs, pn_nfL false fs]
    | imp _ g h => cases p <;> simp [F.mapV, F.mapVList, pushNegs, Form.mapV, pn_nf true g, pn_nf true h, pn_nf false h]
    | eventually _ g | historically _ g | always _ g => cases p <;> simp [F.mapV, pushNegs, Form.mapV, pn_nf true g, pn_nf false g, map_info]
    | since _ _ g h | «until» _ _ g h => cases p <;> simp [F.mapV, pushNegs, Form.mapV, pn_nf true g, pn_nf true h, map_info]
    | type g _ => cases p <;> simp [F.mapV, pushNegs, Form.mapV, pn_nf true g, pn_nf false g]
    | label _ g => simp [F.mapV, pushNegs, Form.mapV, pn_nf p g]
theorem pn_nfL : ∀ (p : Bool) (fs : List (F ν Unit)), F.mapVList VarLike.ident (pushNegsList p fs) = pushNegsList p (F.mapVList VarLike.ident fs)
  | _, [] => rfl
  | p, f :: fs => by simp only [F.mapVList, pushNegsList, pn_nf p f, pn_nfL p fs]
end

/-- What `pushNegs` keeps. -/
structure Keeps (K : List (String × Nat)) (f g : F String Unit) : Prop where
  wl : WL K g
  fv : ∀ x, x ∈ Efc.fv g ↔ x ∈ Efc.fv f
  lets : F.letNames g = F.letNames f
structure KeepsL (K : List (String × Nat)) (f g : List (F String Unit)) : Prop where
  wl : WLL K g
  fv : ∀ x, x ∈ Efc.fvs g ↔ x ∈ Efc.fvs f
  lets : F.letNamesL g = F.letNamesL f

mutual
theorem pn_keeps : ∀ (p : Bool) (f : F String Unit) {K}, WL K f → Keeps K f (pushNegs p f)
  | p, .mk f u, K, h => by
    rw [WL] at h
    cases f with
    | TT | FF | eqConst | pred => cases p <;> (rw [pushNegs]; constructor <;> simp_all [WL, WLF, fv, fvForm, F.letNames, Form.letNames, F.form])
    | pred' | flet' => exact absurd h (by simp [WLF])
    | flet e _ ps g k =>
      rw [WLF] at h
      have a := pn_keeps true g h.2.1; have b := pn_keeps p k h.2.2
      rw [pushNegs]
      exact ⟨by simp only [WL, WLF]; exact ⟨⟨fun x => (a.fv x).trans (h.1.1 x), h.1.2⟩, a.wl, b.wl⟩, fun x => by simp only [fv, fvForm]; exact b.fv x,
        by simp only [F.letNames, Form.letNames, a.lets, b.lets]⟩
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g =>
      rw [WLF] at h
      have a := pn_keeps true g h
      cases p <;> (rw [pushNegs]; constructor <;> simp [WL, WLF, fv, fvForm, F.letNames, Form.letNames, a.lets, a.fv, a.wl])
    | neg g =>
      rw [WLF] at h
      have a := pn_keeps (!p) g h
      have e : ∀ f : F String Unit, F.mk f.form u = f := fun f => by cases f; rfl
      rw [pushNegs, e]
      exact ⟨a.wl, fun x => by rw [a.fv]; simp [fv, fvForm], by rw [a.lets]; simp [F.letNames, Form.letNames]⟩
    | and _ fs | or _ fs =>
      rw [WLF] at h
      have a := pn_keepsL true fs h; have b := pn_keepsL false fs h
      cases p <;> (rw [pushNegs]; constructor <;> simp [WL, WLF, fv, fvForm, F.letNames, Form.letNames, Front.mem_setOfList, a.lets, a.fv, a.wl, b.lets, b.fv, b.wl])
    | eventually _ g | historically _ g | always _ g | type g _ | label _ g =>
      rw [WLF] at h
      have a := pn_keeps true g h; have b := pn_keeps false g h
      cases p <;> (rw [pushNegs]; constructor <;> simp [WL, WLF, fv, fvForm, F.letNames, Form.letNames, a.lets, a.fv, a.wl, b.lets, b.fv, b.wl])
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      rw [WLF] at h
      have a := pn_keeps true g h.1; have b := pn_keeps true k h.2; have c := pn_keeps false k h.2
      cases p <;> (rw [pushNegs]; constructor <;> simp [WL, WLF, WLL, fv, fvs, fvForm, F.letNames, F.letNamesL, Form.letNames, Front.mem_setOfList, Front.mem_setUnion,
        a.lets, a.fv, a.wl, b.lets, b.fv, b.wl, c.lets, c.fv, c.wl])
theorem pn_keepsL : ∀ (p : Bool) (fs : List (F String Unit)) {K}, WLL K fs → KeepsL K fs (pushNegsList p fs)
  | _, [], K, h => by rw [pushNegsList]; exact ⟨h, fun _ => Iff.rfl, rfl⟩
  | p, f :: fs, K, h => by
    rw [WLL] at h
    have a := pn_keeps p f h.1; have b := pn_keepsL p fs h.2
    rw [pushNegsList]
    exact ⟨by rw [WLL]; exact ⟨a.wl, b.wl⟩, fun x => by simp [fvs, a.fv, b.fv], by simp [F.letNamesL, a.lets, b.lets]⟩
end

mutual
theorem pn_vars : ∀ (p : Bool) (f : F ν Unit), ∀ x ∈ F.allVars (pushNegs p f), x ∈ F.allVars f
  | p, .mk f u, x, hx => by
    cases f with
    | TT | FF | eqConst | pred | pred' => cases p <;> simp_all [pushNegs, F.allVars, Form.allVars, F.form]
    | flet _ _ _ g k | flet' _ _ _ g k =>
      simp only [pushNegs, F.allVars, Form.allVars, List.mem_append] at hx ⊢
      exact hx.imp (Or.imp_right (pn_vars _ g x)) (pn_vars _ k x)
    | neg g =>
      have e : ∀ f : F ν Unit, F.mk f.form u = f := fun f => by cases f; rfl
      rw [pushNegs, e] at hx; exact pn_vars _ g x hx
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g
    | eventually _ g | historically _ g | always _ g | type g _ | label _ g =>
      have a := pn_vars true g x; have b := pn_vars false g x
      cases p <;> simp only [pushNegs, F.allVars, Form.allVars, List.mem_append, List.mem_cons, if_true, Bool.false_eq_true, if_false] at hx ⊢ <;> tauto
    | and _ fs | or _ fs =>
      have a := pn_varsL true fs x; have b := pn_varsL false fs x
      cases p <;> simp only [pushNegs, F.allVars, Form.allVars, if_true, Bool.false_eq_true, if_false] at hx ⊢ <;> tauto
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      have a := pn_vars true g x; have b := pn_vars true k x; have c := pn_vars false k x
      cases p <;> simp only [pushNegs, F.allVars, F.allVarsL, Form.allVars, List.mem_append, List.not_mem_nil, or_false, if_true, Bool.false_eq_true, if_false] at hx ⊢ <;> tauto
theorem pn_varsL : ∀ (p : Bool) (fs : List (F ν Unit)), ∀ x ∈ F.allVarsL (pushNegsList p fs), x ∈ F.allVarsL fs
  | _, [], x, hx => by simp [pushNegsList, F.allVarsL] at hx
  | p, f :: fs, x, hx => by
    simp only [pushNegsList, F.allVarsL, List.mem_append] at hx ⊢
    exact hx.imp (pn_vars p f x) (pn_varsL p fs x)
end
end

/-! ### α-equivalence keeps the LETs and the free variables -/

theorem vrel_other {env : List (String × String)} {a b x y : String} (h : vrel ((a, b) :: env) x y = true) (hx : x ≠ a) : y ≠ b ∧ vrel env x y = true := by
  simp only [vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  rcases h with h | h
  · exact absurd h.1 hx
  · exact ⟨h.1.2, h.2⟩
theorem vrel_other' {env : List (String × String)} {a b x y : String} (h : vrel ((a, b) :: env) x y = true) (hy : y ≠ b) : x ≠ a ∧ vrel env x y = true := by
  simp only [vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  rcases h with h | h
  · exact absurd h.2 hy
  · exact ⟨h.1.1, h.2⟩

/-- The variables of the two lists belong together. -/
def Both (env : List (String × String)) (l l' : List String) : Prop :=
  (∀ x ∈ l, ∃ y ∈ l', vrel env x y = true) ∧ ∀ y ∈ l', ∃ x ∈ l, vrel env x y = true

variable {env : List (String × String)}

theorem Both.of {l1 l2 l1' l2' l l' : List String} (h : Both env l1 l1') (h' : Both env l2 l2') (e : ∀ x, x ∈ l ↔ x ∈ l1 ∨ x ∈ l2)
    (e' : ∀ x, x ∈ l' ↔ x ∈ l1' ∨ x ∈ l2') : Both env l l' :=
  ⟨fun x hx => ((e x).1 hx).elim (fun hx => (h.1 x hx).imp fun y h => ⟨(e' y).2 (.inl h.1), h.2⟩) fun hx => (h'.1 x hx).imp fun y h => ⟨(e' y).2 (.inr h.1), h.2⟩,
    fun y hy => ((e' y).1 hy).elim (fun hy => (h.2 y hy).imp fun x h => ⟨(e x).2 (.inl h.1), h.2⟩) fun hy => (h'.2 y hy).imp fun x h => ⟨(e x).2 (.inr h.1), h.2⟩⟩
theorem Both.nil : Both env [] [] := ⟨by simp, by simp⟩
theorem Both.congr {l l' m m' : List String} (h : Both env l l') (e : ∀ x, x ∈ m ↔ x ∈ l) (e' : ∀ x, x ∈ m' ↔ x ∈ l') : Both env m m' :=
  h.of .nil (by simpa using e) (by simpa using e')

theorem Both.pairs : ∀ {l l' : List String}, pairsRel env l l' = true → Both env l l'
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by simp [pairsRel] at h
  | a :: l, b :: l', h => by
    simp only [pairsRel, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have := Both.pairs (l := l) (l' := l') (by simp [pairsRel, h.1, h.2.2])
    exact Both.of (l1 := [a]) (l1' := [b]) ⟨by simpa using h.2.1, by simpa using h.2.1⟩ this (by simp) (by simp)

mutual
theorem al_term : ∀ {t t' : Term String}, Term.alpha env t t' = true → Both env (Term.fvList [t]) (Term.fvList [t'])
  | .var x, .var y, h => by rw [Term.alpha] at h; exact ⟨by simpa [Term.fvList] using h, by simpa [Term.fvList] using h⟩
  | .const _, .const _, h => by simpa [Term.fvList] using Both.nil
  | .app f ts, .app f' ts', h => by
    simp only [Term.alpha, Bool.and_eq_true] at h
    simpa [Term.fvList] using al_terms h.2
  | .var _, .const _, h | .var _, .app .., h | .const _, .var _, h | .const _, .app .., h | .app .., .var _, h | .app .., .const _, h => by simp [Term.alpha] at h
theorem al_terms : ∀ {ts ts' : List (Term String)}, Term.alphaList env ts ts' = true → Both env (Term.fvList ts) (Term.fvList ts')
  | [], [], _ => by simpa [Term.fvList] using Both.nil
  | t :: ts, t' :: ts', h => by
    simp only [Term.alphaList, Bool.and_eq_true] at h
    exact (al_term h.1).of (al_terms h.2) (fun x => by rw [fvList_cons, List.mem_append]) (fun x => by rw [fvList_cons, List.mem_append])
  | [], _ :: _, h | _ :: _, [], h => by simp [Term.alphaList] at h
end

theorem al_len : ∀ {ts ts' : List (Term String)}, Term.alphaList env ts ts' = true → ts.length = ts'.length
  | [], [], _ => rfl
  | t :: ts, t' :: ts', h => by simp only [Term.alphaList, Bool.and_eq_true] at h; simp [al_len h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Term.alphaList] at h

theorem bind_both {a b : String} {l l' : List String} (h : Both ((a, b) :: env) l l') : Both env (l.filter (· != a)) (l'.filter (· != b)) := by
  constructor
  · intro x hx
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
    obtain ⟨y, hy, h1⟩ := h.1 x hx.1
    obtain ⟨h2, h3⟩ := vrel_other h1 hx.2
    exact ⟨y, by simp [hy, h2], h3⟩
  · intro y hy
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hy
    obtain ⟨x, hx, h1⟩ := h.2 y hy.1
    obtain ⟨h2, h3⟩ := vrel_other' h1 hy.2
    exact ⟨x, by simp [hx, h2], h3⟩

/-- A partner in the parameters is a parameter. -/
theorem zip_partner : ∀ {xs ys : List String} {x y : String}, xs.length = ys.length → vrel (xs.zip ys) x y = true → (x ∈ xs ↔ y ∈ ys)
  | [], [], _, _, _, _ => by simp
  | a :: xs, b :: ys, x, y, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨h1, h2⟩, h3⟩
    · simp
    · simp [h1, h2, zip_partner hl h3]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h

/-- The partners of different places are different: each parameter is one's partner. -/
theorem zip_onto : ∀ {xs ys : List String}, xs.length = ys.length → xs.Nodup → ys.Nodup → ∀ y ∈ ys, ∃ x ∈ xs, ∀ z, vrel (xs.zip ys) x z = true → z = y
  | [], [], _, _, _, y, hy => by simp at hy
  | a :: xs, b :: ys, hl, hx, hy, y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [List.nodup_cons] at hx hy
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨a, List.mem_cons_self, fun z hz => ?_⟩
      simp only [List.zip_cons_cons, vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hz
      rcases hz with hz | hz
      · exact hz.2
      · exact absurd rfl hz.1.1
    · obtain ⟨x, h1, h2⟩ := zip_onto hl hx.2 hy.2 y h
      refine ⟨x, List.mem_cons_of_mem _ h1, fun z hz => h2 z ?_⟩
      simp only [List.zip_cons_cons, vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hz
      rcases hz with hz | hz
      · exact absurd (hz.1 ▸ h1) hx.1
      · exact hz.2
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => by simp at h

theorem nodup_of : ∀ {l : List String}, nodupB l = true → l.Nodup := fun h => nodupB_nodup _ h

set_option maxHeartbeats 1000000 in
mutual
/-- **An α-equivalent formula has the same LETs and corresponding free variables.** -/
theorem al : ∀ (f g : F String Unit) {env K}, WL K f → F.alpha env f g = true → WL K g ∧ Both env (fv f) (fv g) ∧ F.letNames f = F.letNames g
  | .mk f _, .mk g _, env, K, h, e => by
    rw [WL] at h; rw [F.alpha] at e
    obtain ⟨h1, h2, h3⟩ := alF f g h e
    exact ⟨by rw [WL]; exact h1, by rw [fv, fv]; exact h2, by rw [F.letNames, F.letNames]; exact h3⟩
theorem alF : ∀ (f g : Form String Unit) {env K}, WLF K f → Form.alpha env f g = true → WLF K g ∧ Both env (fvForm f) (fvForm g) ∧ Form.letNames f = Form.letNames g
  | .TT, g, env, K, h, e | .FF, g, env, K, h, e => by
    cases g <;> simp [Form.alpha] at e
    exact ⟨h, by simpa [fvForm] using Both.nil, rfl⟩
  | .eqConst t c, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at e
    exact ⟨by simp [WLF], by simp only [fvForm]; exact (al_term e.1).congr (Front.mem_setOfList · _) (Front.mem_setOfList · _), rfl⟩
  | .pred p ts, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨rfl, e⟩ := e
    exact ⟨by rw [WLF] at h ⊢; rw [← al_len e]; exact h, by simp only [fvForm]; exact (al_terms e).congr (Front.mem_setOfList · _) (Front.mem_setOfList · _), rfl⟩
  | .pred' .., _, _, _, h, _ | .flet' .., _, _, _, h, _ => by simp [WLF] at h
  | .flet n _ ps a b, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rename_i n' _ ps' a' b'
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, hl⟩, hnx⟩, hny⟩, -⟩, hs⟩, ha⟩, hb⟩ := e
    rw [WLF] at h
    obtain ⟨a1, a2, a3⟩ := al a a' h.2.1 ha
    obtain ⟨b1, b2, b3⟩ := al b b' h.2.2 hb
    refine ⟨?_, by simp only [fvForm]; exact b2, by simp only [Form.letNames, a3, b3]⟩
    rw [WLF]
    refine ⟨⟨fun y => ⟨fun hy => ?_, fun hy => ?_⟩, nodup_of hny⟩, a1, by rw [show ps'.length = ps.length by simpa using hl.symm]; exact b1⟩
    · simp only [List.all_eq_true, List.contains_iff_mem] at hs; exact hs y hy
    · obtain ⟨x, hx, h1⟩ := zip_onto hl h.1.2 (nodup_of hny) y hy
      obtain ⟨z, hz, h2⟩ := a2.1 x ((h.1.1 x).2 hx)
      rw [← h1 z h2]; exact hz
  | .agg y op t gs a, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hy⟩, hg⟩, hl⟩, hn⟩, hn'⟩, hg'⟩, ht⟩, ha⟩ := e
    rw [WLF] at h
    obtain ⟨a1, -, a3⟩ := al a _ h ha
    refine ⟨by rw [WLF]; exact a1, ?_, by simp only [Form.letNames, a3]⟩
    simp only [fvForm]
    exact (Both.of (l1 := [y]) (l1' := [_]) (l := y :: gs) (l' := _ :: _) ⟨by simpa using hy, by simpa using hy⟩ (Both.pairs hg) (by simp) (by simp)).congr
      (Front.mem_setOfList · _) (Front.mem_setOfList · _)
  | .top ys op ts gs a, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hy⟩, hg⟩, hl⟩, hn⟩, hn'⟩, hg'⟩, ht⟩, ha⟩ := e
    rw [WLF] at h
    obtain ⟨a1, -, a3⟩ := al a _ h ha
    refine ⟨by rw [WLF]; exact a1, ?_, by simp only [Form.letNames, a3]⟩
    simp only [fvForm]
    exact ((Both.pairs hy).of (Both.pairs hg) (fun _ => List.mem_append) (fun _ => List.mem_append)).congr (Front.mem_setOfList · _) (Front.mem_setOfList · _)
  | .neg a, g, env, K, h, e | .type a _, g, env, K, h, e | .label _ a, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true] at e
    rw [WLF] at h
    obtain ⟨a1, a2, a3⟩ := al a _ h e
    exact ⟨by rw [WLF]; exact a1, by simp only [fvForm]; exact a2, by simp only [Form.letNames, a3]⟩
  | .prev _ a, g, env, K, h, e | .next _ a, g, env, K, h, e | .once _ a, g, env, K, h, e | .eventually _ a, g, env, K, h, e
  | .historically _ a, g, env, K, h, e | .always _ a, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at e
    rw [WLF] at h
    obtain ⟨a1, a2, a3⟩ := al a _ h e.2
    exact ⟨by rw [WLF]; exact a1, by simp only [fvForm]; exact a2, by simp only [Form.letNames, a3]⟩
  | .exists x a, g, env, K, h, e | .forall x a, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true] at e
    rw [WLF] at h
    obtain ⟨a1, a2, a3⟩ := al a _ h e
    exact ⟨by rw [WLF]; exact a1, by simp only [fvForm]; exact bind_both a2, by simp only [Form.letNames, a3]⟩
  | .and _ fs, g, env, K, h, e | .or _ fs, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true] at e
    rw [WLF] at h
    obtain ⟨a1, a2, a3⟩ := alL fs _ h e
    exact ⟨by rw [WLF]; exact a1, by simp only [fvForm]; exact a2.congr (Front.mem_setOfList · _) (Front.mem_setOfList · _), by simp only [Form.letNames, a3]⟩
  | .imp _ a b, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at e
    rw [WLF] at h
    obtain ⟨a1, a2, a3⟩ := al a _ h.1 e.1
    obtain ⟨b1, b2, b3⟩ := al b _ h.2 e.2
    exact ⟨by rw [WLF]; exact ⟨a1, b1⟩, by simp only [fvForm]; exact a2.of b2 (Front.mem_setUnion · _ _) (Front.mem_setUnion · _ _), by simp only [Form.letNames, a3, b3]⟩
  | .since _ _ a b, g, env, K, h, e | .until _ _ a b, g, env, K, h, e => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at e
    rw [WLF] at h
    obtain ⟨a1, a2, a3⟩ := al a _ h.1 e.1.2
    obtain ⟨b1, b2, b3⟩ := al b _ h.2 e.2
    exact ⟨by rw [WLF]; exact ⟨a1, b1⟩, by simp only [fvForm]; exact a2.of b2 (Front.mem_setUnion · _ _) (Front.mem_setUnion · _ _), by simp only [Form.letNames, a3, b3]⟩
theorem alL : ∀ (fs gs : List (F String Unit)) {env K}, WLL K fs → F.alphaList env fs gs = true → WLL K gs ∧ Both env (fvs fs) (fvs gs) ∧ F.letNamesL fs = F.letNamesL gs
  | [], [], env, K, h, e => ⟨h, by simpa [fvs] using Both.nil, rfl⟩
  | f :: fs, g :: gs, env, K, h, e => by
    simp only [F.alphaList, Bool.and_eq_true] at e; rw [WLL] at h
    obtain ⟨a1, a2, a3⟩ := al f g h.1 e.1; obtain ⟨b1, b2, b3⟩ := alL fs gs h.2 e.2
    exact ⟨by rw [WLL]; exact ⟨a1, b1⟩, by simp only [fvs]; exact a2.of b2 (fun _ => List.mem_append) (fun _ => List.mem_append), by simp only [F.letNamesL, a3, b3]⟩
  | [], _ :: _, _, _, _, e | _ :: _, [], _, _, _, e => by simp [F.alphaList] at e
end

/-! ### `convertLets` changes nothing if the LETs have different names -/

/-- The renaming so far is the identity. -/
def Idm (v : AMap String) : Prop := ∀ r r', v.find r = some r' → r' = r

theorem amap_find_set {α : Type} (m : AMap α) (k k' : String) (a : α) : (m.set k a).find k' = if k = k' then some a else m.find k' := by
  simp only [AMap.set, AMap.find, List.find?_cons]
  by_cases h : k = k'
  · simp [h]
  · have h1 : (k == k') = false := by simpa using h
    simp only [h1, h, if_false]
    rw [List.find?_filter]
    congr 2
    funext p
    by_cases e : p.1 = k'
    · simp [e, Ne.symm h]
    · simp [e]

theorem Idm.set {v : AMap String} (h : Idm v) (r : String) : Idm (v.set r r) := fun a b e => by
  rw [amap_find_set] at e; split at e
  · rename_i h1; cases e; exact h1
  · exact h a b e

/-- The LETs seen: `i` has the names `l` more than `i'`. -/
def Seen (i i' : AMap Nat) (l : List String) : Prop := ∀ n, n ∉ l → i.find n = none → i'.find n = none

section
variable {ν : Type} [VarLike ν]
set_option maxHeartbeats 1000000 in
mutual
theorem cl : ∀ (f : F ν Unit) {v : AMap String} {i : AMap Nat}, Idm v → (F.letNames f).Nodup → (∀ n ∈ F.letNames f, i.find n = none) →
    ((convertLets v f) i).1 = f ∧ Seen i ((convertLets v f) i).2 (F.letNames f)
  | .mk f u, v, i, hv, hn, hi => by
    unfold convertLets
    rw [F.letNames] at hn hi ⊢
    have id0 : ∀ r, (v.find r).getD r = r := fun r => by
      cases h : v.find r with
      | none => rfl
      | some r' => exact hv _ _ h
    have mk : ∀ {f f' : Form ν Unit}, f = f' → F.mk f u = F.mk f' u := fun e => by rw [e]
    cases f with
    | TT | FF | eqConst => exact ⟨rfl, fun _ _ h => h⟩
    | pred r ts => exact ⟨mk (congrArg (Form.pred · ts) (id0 r)), fun _ _ h => h⟩
    | pred' r ts g =>
      rw [Form.letNames] at hn hi ⊢
      obtain ⟨e, s⟩ := cl g hv hn hi
      exact ⟨mk (congrArg₂ (Form.pred' · ts ·) (id0 r) e), s⟩
    | flet r e ps g k | flet' r e ps g k =>
      simp only [Form.letNames, List.nodup_cons, List.nodup_append, List.mem_append, not_or, List.mem_cons, forall_eq_or_imp] at hn hi ⊢
      have h0 := hi.1
      obtain ⟨e1, s1⟩ := cl g (hv.set r) hn.2.1 (i := i.set r 0) fun n h => by
        rw [amap_find_set, if_neg (fun e => hn.1.1 (e ▸ h) : ¬ r = n)]; exact hi.2 n (.inl h)
      obtain ⟨e2, s2⟩ := cl k (hv.set r) hn.2.2.1 (i := ((convertLets (v.set r r) g) (i.set r 0)).2) fun n h => by
        refine s1 n (fun h' => hn.2.2.2 n h' n h rfl) ?_
        rw [amap_find_set, if_neg (fun e => hn.1.2 (e ▸ h) : ¬ r = n)]; exact hi.2 n (.inr h)
      have key : ∀ M : String × Nat, M = (r, 0) → ∀ mkf : String → F ν Unit → F ν Unit → Form ν Unit, mkf r g k = Form.flet r e ps g k ∨ mkf r g k = Form.flet' r e ps g k →
          F.mk (mkf M.1 ((convertLets (v.set r M.1) g) (i.set r M.2)).1 ((convertLets (v.set r M.1) k) ((convertLets (v.set r M.1) g) (i.set r M.2)).2).1) u = F.mk (mkf r g k) u ∧
          Seen i ((convertLets (v.set r M.1) k) ((convertLets (v.set r M.1) g) (i.set r M.2)).2).2 (r :: (F.letNames g ++ F.letNames k)) := by
        rintro _ rfl mkf -
        refine ⟨by rw [e1, e2], fun n h h' => ?_⟩
        simp only [List.mem_cons, List.mem_append, not_or] at h
        refine s2 n h.2.2 (s1 n h.2.1 ?_)
        rw [amap_find_set, if_neg (fun e => h.1 e.symm)]; exact h'
      have hM : (match i.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)) = (r, 0) := by rw [h0]
      first
      | exact key _ hM (fun r g k => Form.flet r e ps g k) (.inl rfl)
      | exact key _ hM (fun r g k => Form.flet' r e ps g k) (.inr rfl)
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g =>
      rw [Form.letNames] at hn hi ⊢
      obtain ⟨e, s⟩ := cl g hv hn hi
      refine ⟨mk ?_, s⟩
      first
      | exact congrArg (Form.agg _ _ _ _ ·) e
      | exact congrArg (Form.top _ _ _ _ ·) e
      | exact congrArg Form.neg e
      | exact congrArg (Form.exists _ ·) e
      | exact congrArg (Form.forall _ ·) e
      | exact congrArg (Form.prev _ ·) e
      | exact congrArg (Form.next _ ·) e
      | exact congrArg (Form.once _ ·) e
      | exact congrArg (Form.eventually _ ·) e
      | exact congrArg (Form.historically _ ·) e
      | exact congrArg (Form.always _ ·) e
      | exact congrArg (Form.type · _) e
      | exact congrArg (Form.label _ ·) e
    | and _ fs | or _ fs =>
      rw [Form.letNames] at hn hi ⊢
      obtain ⟨e, s⟩ := clL fs hv hn hi
      refine ⟨mk ?_, s⟩
      first
      | exact congrArg (Form.and _ ·) e
      | exact congrArg (Form.or _ ·) e
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      simp only [Form.letNames, List.nodup_append, List.mem_append] at hn hi ⊢
      obtain ⟨e1, s1⟩ := cl g hv hn.1 fun n h => hi n (.inl h)
      obtain ⟨e2, s2⟩ := cl k hv hn.2.1 (i := ((convertLets v g) i).2) fun n h => s1 n (fun h' => hn.2.2 n h' n h rfl) (hi n (.inr h))
      refine ⟨mk ?_, fun n h h' => s2 n (fun hh => h (List.mem_append_right _ hh)) (s1 n (fun hh => h (List.mem_append_left _ hh)) h')⟩
      first
      | exact congrArg₂ (Form.imp _ · ·) e1 e2
      | exact congrArg₂ (Form.since _ _ · ·) e1 e2
      | exact congrArg₂ (Form.until _ _ · ·) e1 e2
theorem clL : ∀ (fs : List (F ν Unit)) {v : AMap String} {i : AMap Nat}, Idm v → (F.letNamesL fs).Nodup → (∀ n ∈ F.letNamesL fs, i.find n = none) →
    ((convertLetsL v fs) i).1 = fs ∧ Seen i ((convertLetsL v fs) i).2 (F.letNamesL fs)
  | [], v, i, _, _, _ => by unfold convertLetsL; exact ⟨rfl, fun _ _ h => h⟩
  | f :: fs, v, i, hv, hn, hi => by
    simp only [F.letNamesL, List.nodup_append, List.mem_append] at hn hi
    obtain ⟨e1, s1⟩ := clL fs hv hn.2.1 fun n h => hi n (.inr h)
    obtain ⟨e2, s2⟩ := cl f hv hn.1 (i := ((convertLetsL v fs) i).2) fun n h => s1 n (fun h' => hn.2.2 n h n h' rfl) (hi n (.inl h))
    unfold convertLetsL
    exact ⟨congrArg₂ List.cons e2 e1, fun n h h' => by
      simp only [F.letNamesL, List.mem_append, not_or] at h; exact s2 n h.1 (s1 n h.2 h')⟩
end

/-- **`convertLets` changes nothing** if the LETs have different names. -/
theorem convertLets_id {f : F ν Unit} (h : (F.letNames f).Nodup) : (convertLets [] f).run' [] = f := by
  exact (cl f (v := []) (i := []) (fun _ _ e => by cases e) h (fun _ _ => rfl)).1
end

/-! ### `dropDead` drops nothing if the parameters are used -/

/-- The LETs in scope keep all parameters. -/
def Alive (K : List (String × Nat)) (al : AMap (String × List Bool)) : Prop :=
  ∀ r, match K.lookup r with
    | some n => al.find r = some (r, List.replicate n true)
    | none => al.find r = none

theorem Alive.set {K al} (h : Alive K al) (r : String) (n : Nat) : Alive ((r, n) :: K) (al.set r (r, List.replicate n true)) := fun x => by
  rw [amap_find_set, List.lookup_cons]
  by_cases e : r = x
  · subst e; simp
  · have e' : (x == r) = false := by simpa using Ne.symm e
    simp only [e, if_false, e']; exact h x

theorem keepOnly_all {α : Type} : ∀ (xs : List α), keepOnly (List.replicate xs.length true) xs = xs
  | [] => rfl
  | x :: xs => by simp [keepOnly, List.replicate_succ, keepOnly_all xs]
theorem keepOnly_none {α : Type} : ∀ (xs : List α), keepOnly ((List.replicate xs.length true).map (!·)) xs = []
  | [] => rfl
  | x :: xs => by simp only [List.length_cons, List.replicate_succ, List.map_cons, keepOnly]; exact keepOnly_none xs

section
variable {ν : Type} [VarLike ν] [LawfulBEq ν]

mutual
/-- The names of the free variables. -/
theorem fv_nf : ∀ (f : F ν Unit) (s : String), s ∈ fv (F.mapV VarLike.ident f) ↔ ∃ x ∈ fv f, VarLike.ident x = s
  | .mk f _, s => by rw [F.mapV, fv, fv]; exact fvF_nf f s
theorem fvF_nf : ∀ (f : Form ν Unit) (s : String), s ∈ fvForm (Form.mapV VarLike.ident f) ↔ ∃ x ∈ fvForm f, VarLike.ident x = s
  | .TT, s | .FF, s => by simp [Form.mapV, fvForm]
  | .eqConst t _, s => by
    have := fvT_nf [t] s
    simp only [Term.mapVList] at this
    simp only [Form.mapV, fvForm, Front.mem_setOfList, this]
  | .pred _ ts, s => by simp only [Form.mapV, fvForm, Front.mem_setOfList, fvT_nf ts s]
  | .pred' _ ts f, s => by simp only [Form.mapV, fvForm, Front.mem_setUnion, fvT_nf ts s, fv_nf f s, or_and_right, exists_or]
  | .flet _ _ _ _ f, s | .flet' _ _ _ _ f, s | .neg f, s | .prev _ f, s | .once _ f, s | .historically _ f, s
  | .eventually _ f, s | .always _ f, s | .next _ f, s | .type f _, s | .label _ f, s => by simp only [Form.mapV, fvForm, fv_nf f s]
  | .agg y _ _ gs _, s | .top y _ _ gs _, s => by simp [Form.mapV, fvForm, Front.mem_setOfList, or_and_right, exists_or, eq_comm]
  | .exists x f, s | .forall x f, s => by
    simp only [Form.mapV, fvForm, List.mem_filter, fv_nf f s, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h⟩
  | .and _ fs, s | .or _ fs, s => by simp only [Form.mapV, fvForm, Front.mem_setOfList, fvL_nf fs s]
  | .imp _ f g, s | .since _ _ f g, s | .until _ _ f g, s => by
    simp only [Form.mapV, fvForm, Front.mem_setUnion, fv_nf f s, fv_nf g s, or_and_right, exists_or]
theorem fvL_nf : ∀ (fs : List (F ν Unit)) (s : String), s ∈ fvs (F.mapVList VarLike.ident fs) ↔ ∃ x ∈ fvs fs, VarLike.ident x = s
  | [], s => by simp [F.mapVList, fvs]
  | f :: fs, s => by simp only [F.mapVList, fvs, List.mem_append, fv_nf f s, fvL_nf fs s, or_and_right, exists_or]
theorem fvT_nf : ∀ (ts : List (Term ν)) (s : String), s ∈ Term.fvList (Term.mapVList VarLike.ident ts) ↔ ∃ x ∈ Term.fvList ts, VarLike.ident x = s
  | [], s => by simp [Term.mapVList, Term.fvList]
  | .var x :: ts, s => by simp [Term.mapVList, Term.mapV, Term.fvList, fvT_nf ts s, eq_comm]
  | .const _ :: ts, s => by simp [Term.mapVList, Term.mapV, Term.fvList, fvT_nf ts s]
  | .app _ us :: ts, s => by simp only [Term.mapVList, Term.mapV, Term.fvList, List.mem_append, fvT_nf us s, fvT_nf ts s, or_and_right, exists_or]
end

theorem params_nf (ps : List (ν × Option Ty)) : (ps.map fun (x, t) => (VarLike.ident x, t)).map (·.1) = (ps.map (·.1)).map VarLike.ident := by
  simp [List.map_map, Function.comp_def]

theorem keep_all {e : Enftype} {ps : List (ν × Option Ty)} {f : F ν Unit} (h : Params (ps.map fun (x, t) => (VarLike.ident x, t)) (nf f)) :
    (if Enftype.isSuppressable e || Enftype.isCausable e then ps.map fun _ => true
      else ps.map fun (x, _) => (fv f).any (VarLike.ident · == VarLike.ident x)) = List.replicate ps.length true := by
  split
  · exact List.map_const'
  · rw [← List.map_const']
    refine List.map_congr_left fun p hp => ?_
    have := (h.1 (VarLike.ident p.1)).2 (by rw [params_nf]; exact List.mem_map_of_mem (List.mem_map_of_mem hp))
    obtain ⟨x, hx, e⟩ := (fv_nf f _).1 this
    exact List.any_eq_true.2 ⟨x, hx, by simpa using e⟩

theorem mapVList_len : ∀ ts : List (Term ν), (Term.mapVList VarLike.ident ts).length = ts.length
  | [] => rfl
  | t :: ts => by simp [Term.mapVList, mapVList_len ts]

theorem replicate_id (n : Nat) : (List.replicate n true).all id = true := by simp

mutual
theorem dd : ∀ (f : F ν Unit) {K al}, Alive K al → WL K (nf f) → dropDeadRen al f = f
  | .mk f u, K, al, ha, h => by
    rw [nf, F.mapV, WL] at h
    cases f with
    | TT | FF | eqConst => rfl
    | pred' | flet' => exact absurd h (by simp [Form.mapV, WLF])
    | pred r ts =>
      rw [Form.mapV, WLF] at h
      rw [dropDeadRen]
      have := ha r
      cases hk : K.lookup r with
      | none => rw [hk] at this; simp only at this; simp only [this]
      | some n =>
        rw [hk] at this; simp only at this
        have hl : ts.length = n := by have := h n hk; rwa [mapVList_len] at this
        simp only [this, ← hl, keepOnly_all]
    | flet r e ps g k =>
      rw [Form.mapV, WLF] at h
      have a := dd g ha h.2.1
      have b := dd k (ha.set r ps.length) (by rw [List.length_map] at h; exact h.2.2)
      have hk := keep_all (e := e) h.1
      rw [dropDeadRen]
      dsimp only
      rw [a, hk, if_pos (replicate_id _), b]
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g =>
      rw [Form.mapV, WLF] at h
      rw [dropDeadRen]; rw [dd g ha h]
    | and _ fs | or _ fs =>
      rw [Form.mapV, WLF] at h
      rw [dropDeadRen]; rw [ddL fs ha h]
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      rw [Form.mapV, WLF] at h
      rw [dropDeadRen]; rw [dd g ha h.1, dd k ha h.2]
theorem ddL : ∀ (fs : List (F ν Unit)) {K al}, Alive K al → WLL K (nfL fs) → dropDeadRenL al fs = fs
  | [], _, _, _, _ => by rw [dropDeadRenL]
  | f :: fs, K, al, ha, h => by
    rw [nfL, F.mapVList, WLL] at h
    rw [dropDeadRenL, dd f ha h.1, ddL fs ha h.2]
end
end

/-! ### The check of `dropDead` for a formula that it keeps -/

mutual
theorem term_refl : ∀ t : Term String, (t == t) = true
  | .var x => by show Term.beq _ _ = true; simp [Term.beq]
  | .const (.int _) | .const (.str _) | .const (.float _) => by show Term.beq _ _ = true; rw [Term.beq]; show Dom.beq _ _ = true; simp [Dom.beq]
  | .app f ts => by show Term.beq _ _ = true; rw [Term.beq, terms_refl' ts]; simp
theorem terms_refl' : ∀ ts : List (Term String), Term.beqList ts ts = true
  | [] => by rw [Term.beqList]
  | t :: ts => by rw [Term.beqList, terms_refl' ts, Bool.and_true]; exact term_refl t
end
instance : ReflBEq (Term String) := ⟨term_refl _⟩
theorem dom_refl (c : Dom) : (c == c) = true := by cases c <;> (show Dom.beq _ _ = true; simp [Dom.beq])
theorem type_refl (c : Enftype) : (c == c) = true := by
  rcases c with ⟨a, b⟩; show (a == a && b == b) = true
  cases a <;> cases b <;> first | rfl | simp [BEq.beq]

theorem isSub_refl (l : List String) : isSub l l = true := by simp [isSub]

mutual
theorem rel : ∀ (f : F String Unit) {K al}, Alive K al → WL K f → ddRel al f f = true
  | .mk f u, K, al, ha, h => by rw [WL] at h; rw [ddRel]; exact relF f ha h
theorem relF : ∀ (f : Form String Unit) {K al}, Alive K al → WLF K f → ddForm al f f = true
  | .TT, K, al, ha, h | .FF, K, al, ha, h => by rw [ddForm]
  | .eqConst t c, K, al, ha, h => by simp [ddForm, dom_refl]
  | .pred' .., K, al, ha, h | .flet' .., K, al, ha, h => absurd h (by simp [WLF])
  | .pred r ts, K, al, ha, h => by
    rw [WLF] at h
    rw [ddForm]
    have := ha r
    cases hk : K.lookup r with
    | none => rw [hk] at this; simp only at this; simp [this]
    | some n =>
      rw [hk] at this; simp only at this
      have hl := h n hk
      simp only [this, ← hl, keepOnly_all, keepOnly_none]
      simp
  | .flet r e ps g k, K, al, ha, h => by
    rw [WLF] at h
    have hk : ddKeep e ps g = List.replicate ps.length true := by
      unfold ddKeep
      rw [← List.map_const']
      refine List.map_congr_left fun p hp => ?_
      have := (h.1.1 p.1).2 (List.mem_map_of_mem hp)
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.2 ⟨p.1, this, by simp⟩)
    rw [ddForm]
    rw [hk, if_pos (replicate_id _), rel g ha h.2.1, rel k (ha.set r ps.length) h.2.2, nodupB_of h.1.2]
    have : isSub (fv g) (ps.map (·.1)) = true := by
      simp only [isSub, List.all_eq_true, List.contains_iff_mem]; exact fun x hx => (h.1.1 x).1 hx
    rw [this]; simp [type_refl]
  | .agg _ _ _ _ g, K, al, ha, h | .top _ _ _ _ g, K, al, ha, h => by
    rw [WLF] at h; rw [ddForm, rel g ha h, isSub_refl]; simp
  | .neg g, K, al, ha, h | .exists _ g, K, al, ha, h | .forall _ g, K, al, ha, h | .prev _ g, K, al, ha, h | .next _ g, K, al, ha, h | .once _ g, K, al, ha, h
  | .eventually _ g, K, al, ha, h | .historically _ g, K, al, ha, h | .always _ g, K, al, ha, h | .type g _, K, al, ha, h | .label _ g, K, al, ha, h => by
    rw [WLF] at h; rw [ddForm, rel g ha h]; try simp [type_refl]
  | .and _ fs, K, al, ha, h | .or _ fs, K, al, ha, h => by rw [WLF] at h; rw [ddForm, relL fs ha h]; try simp
  | .imp _ g k, K, al, ha, h | .since _ _ g k, K, al, ha, h | .until _ _ g k, K, al, ha, h => by
    rw [WLF] at h; rw [ddForm, rel g ha h.1, rel k ha h.2]; simp
theorem relL : ∀ (fs : List (F String Unit)) {K al}, Alive K al → WLL K fs → ddRelL al fs fs = true
  | [], _, _, _, _ => by rw [ddRelL]
  | f :: fs, K, al, ha, h => by rw [WLL] at h; rw [ddRelL, rel f ha h.1, relL fs ha h.2]; rfl
end

/-! ### A formula is α-equivalent to itself -/

/-- Each variable is paired with itself. -/
def Diag (env : List (String × String)) : Prop := ∀ p ∈ env, p.2 = p.1

theorem vrel_diag : ∀ {env : List (String × String)}, Diag env → ∀ x, vrel env x x = true
  | [], _, x => by simp [vrel]
  | (a, b) :: env, h, x => by
    have e : b = a := h (a, b) List.mem_cons_self
    subst e
    simp only [vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
    by_cases e : x = b
    · exact .inl ⟨e, e⟩
    · exact .inr ⟨⟨e, e⟩, vrel_diag (fun p hp => h p (List.mem_cons_of_mem _ hp)) x⟩

theorem zip_diag (l : List String) : Diag (l.zip l) := fun p hp => by
  rw [show l.zip l = l.map fun x => (x, x) from by have := zip_map (r := id) l; simpa using this] at hp
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; rfl

theorem pairs_diag {env : List (String × String)} (h : Diag env) (l : List String) : pairsRel env l l = true := by
  have := pairs_map env id l fun s _ => vrel_diag h s
  simpa using this

theorem dsame (c : Dom) : Dom.same c c = true := by cases c <;> simp [Dom.same]

mutual
theorem trefl {env : List (String × String)} (h : Diag env) : ∀ t : Term String, Term.alpha env t t = true
  | .var x => by rw [Term.alpha]; exact vrel_diag h x
  | .const c => by rw [Term.alpha]; exact dsame c
  | .app f ts => by rw [Term.alpha, tsrefl h ts]; simp
theorem tsrefl {env : List (String × String)} (h : Diag env) : ∀ ts : List (Term String), Term.alphaList env ts ts = true
  | [] => by rw [Term.alphaList]
  | t :: ts => by rw [Term.alphaList, trefl h t, tsrefl h ts]; rfl
end

theorem scope_diag (ts : List (Term String)) (gs : List String) (f : F String Unit) :
    let ps := aggScope ts gs f ts gs f
    ps.map (·.2) = ps.map (·.1) ∧ (ps.map (·.1)).Nodup := by
  intro ps
  have h : ∀ p ∈ ps, p.2 = p.1 := fun p hp => zip_diag _ p (List.mem_filter.1 (mem_uniqB'.1 hp)).1
  exact ⟨List.map_congr_left h, List.Nodup.map_on (fun p hp q hq e => Prod.ext e (by rw [h p hp, h q hq, e])) (nodup_uniqB _)⟩

mutual
theorem refl : ∀ (f : F String Unit) {env}, Diag env → LP f → F.alpha env f f = true
  | .mk f _, env, hd, h => by rw [LP] at h; rw [F.alpha]; exact reflF f hd h
theorem reflF : ∀ (f : Form String Unit) {env}, Diag env → LPF f → Form.alpha env f f = true
  | .TT, env, hd, h | .FF, env, hd, h => by rw [Form.alpha]
  | .eqConst t c, env, hd, h => by rw [Form.alpha, trefl hd, dsame]; rfl
  | .pred _ ts, env, hd, h | .pred' _ ts _, env, hd, h => by rw [Form.alpha, tsrefl hd]; simp
  | .flet _ _ ps f g, env, hd, h | .flet' _ _ ps f g, env, hd, h => by
    rw [LPF] at h
    rw [Form.alpha]
    have h1 : (fv f).all (ps.map (·.1)).contains = true := by simp only [List.all_eq_true, List.contains_iff_mem]; exact h.1
    simp only [h1, refl f (zip_diag _) h.2.2.1, refl g hd h.2.2.2, nodupB_of h.2.1, beq_self_eq_true, Bool.and_self]
  | .agg y op t gs f, env, hd, h => by
    rw [LPF] at h
    obtain ⟨e, n⟩ := scope_diag [t] gs f
    rw [Form.alpha]
    simp only [e, nodupB_of n, vrel_diag hd, pairs_diag hd, pairs_diag (zip_diag _), trefl (zip_diag _), refl f (zip_diag _) h, beq_self_eq_true, Bool.and_self]
  | .top ys op ts gs f, env, hd, h => by
    rw [LPF] at h
    obtain ⟨e, n⟩ := scope_diag ts gs f
    rw [Form.alpha]
    simp only [e, nodupB_of n, pairs_diag hd, pairs_diag (zip_diag _), tsrefl (zip_diag _), refl f (zip_diag _) h, beq_self_eq_true, Bool.and_self]
  | .neg f, env, hd, h | .type f _, env, hd, h | .label _ f, env, hd, h | .prev _ f, env, hd, h | .next _ f, env, hd, h | .once _ f, env, hd, h
  | .eventually _ f, env, hd, h | .historically _ f, env, hd, h | .always _ f, env, hd, h => by
    rw [LPF] at h; simp only [Form.alpha, refl f hd h, beq_self_eq_true, Bool.and_self]
  | .and _ fs, env, hd, h | .or _ fs, env, hd, h => by rw [LPF] at h; rw [Form.alpha]; exact reflL fs hd h
  | .imp _ f g, env, hd, h | .since _ _ f g, env, hd, h | .until _ _ f g, env, hd, h => by
    rw [LPF] at h; simp only [Form.alpha, refl f hd h.1, refl g hd h.2, beq_self_eq_true, Bool.and_self]
  | .exists x f, env, hd, h | .forall x f, env, hd, h => by
    rw [LPF] at h; rw [Form.alpha]
    exact refl f (fun p hp => (List.mem_cons.1 hp).elim (fun e => by rw [e]) (hd p)) h
theorem reflL : ∀ (fs : List (F String Unit)) {env}, Diag env → LPL fs → F.alphaList env fs fs = true
  | [], _, _, _ => by rw [F.alphaList]
  | f :: fs, env, hd, h => by rw [LPL] at h; rw [F.alphaList, refl f hd h.1, reflL fs hd h.2]; rfl
end

/-! ### The names in the formula with erased types -/

section
variable {ν μ : Type} [VarLike ν] [VarLike μ] (r : ν → μ)
mutual
theorem names_map : ∀ f : F ν Unit, fNames (F.mapV r f) = fNames f
  | .mk f _ => by rw [F.mapV, fNames, fNames, namesF_map f]
theorem namesF_map : ∀ f : Form ν Unit, formNames (Form.mapV r f) = formNames f
  | .TT | .FF | .eqConst .. | .pred .. => by simp [Form.mapV, formNames]
  | .pred' _ _ f | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f | .exists _ f | .forall _ f | .agg _ _ _ _ f | .top _ _ _ _ f => by simp only [Form.mapV, formNames, names_map f]
  | .flet _ _ _ f g | .flet' _ _ _ f g | .imp _ f g | .since _ _ f g | .until _ _ f g => by simp only [Form.mapV, formNames, names_map f, names_map g]
  | .and _ fs | .or _ fs => by simp only [Form.mapV, formNames, namesL_map fs]
theorem namesL_map : ∀ fs : List (F ν Unit), fNamesL (F.mapVList r fs) = fNamesL fs
  | [] => rfl
  | f :: fs => by simp only [F.mapVList, fNamesL, names_map f, namesL_map fs]
end
mutual
theorem lets_map : ∀ f : F ν Unit, F.letNames (F.mapV r f) = F.letNames f
  | .mk f _ => by rw [F.mapV, F.letNames, F.letNames, letsF_map f]
theorem letsF_map : ∀ f : Form ν Unit, Form.letNames (Form.mapV r f) = Form.letNames f
  | .TT | .FF | .eqConst .. | .pred .. => by simp [Form.mapV, Form.letNames]
  | .pred' _ _ f | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f | .exists _ f | .forall _ f | .agg _ _ _ _ f | .top _ _ _ _ f => by simp only [Form.mapV, Form.letNames, lets_map f]
  | .flet _ _ _ f g | .flet' _ _ _ f g | .imp _ f g | .since _ _ f g | .until _ _ f g => by simp only [Form.mapV, Form.letNames, lets_map f, lets_map g]
  | .and _ fs | .or _ fs => by simp only [Form.mapV, Form.letNames, letsL_map fs]
theorem letsL_map : ∀ fs : List (F ν Unit), F.letNamesL (F.mapVList r fs) = F.letNamesL fs
  | [] => rfl
  | f :: fs => by simp only [F.mapVList, F.letNamesL, lets_map f, letsL_map fs]
end
end

/-! ### The passes together -/

/-- What B3 needs of the typed formula. -/
structure Ready (f : TyFormula) : Prop where
  /-- Each name of a variable has one type. -/
  one : oneTypeEach f = true
  closed : fv f = []
  /-- The LETs are well-formed. -/
  wl : WL [] (erase f)
  /-- The LETs have different names. -/
  lets : (F.letNames f).Nodup
  /-- No event and no LET has the name of a LET with `_dd`. -/
  apart : ∀ r ∈ F.letNames f, ddName r ∉ fNames f

theorem fv_nil {f : TyFormula} (h : fv f = []) : fv (erase f) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun s hs => ?_
  obtain ⟨x, hx, -⟩ := (fv_nf f s).1 hs
  rw [h] at hx; cases hx
theorem fv_nil' {f : TyFormula} (h : fv (erase f) = []) : fv f = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
  have := (fv_nf f _).2 ⟨x, hx, rfl⟩
  rw [show fv (F.mapV VarLike.ident f) = [] from h] at this; cases this

/-- **The passes before `vsimp`** succeed and pass their checks; `convertLets` and `dropDead` change nothing. -/
theorem first_passes {f : TyFormula} (h : Ready f) : ∃ g, convertVars (pushNegs true f) = .ok g ∧ passOk (pushNegs true f) g = true ∧
    (convertLets [] g).run' [] = g ∧ letsOk g g = true ∧ dropDead false g = g ∧ dropCheck false g g = true ∧
    fv g = [] ∧ WL [] (erase g) ∧ F.letNames g = F.letNames f ∧ ∀ x ∈ fNames g, x ∈ fNames f := by
  have k : Keeps [] (erase f) (erase (pushNegs true f)) := by
    have := pn_keeps true (erase f) h.wl
    rwa [show pushNegs true (erase f) = erase (pushNegs true f) from (pn_nf true f).symm] at this
  have c1 : fv (pushNegs true f) = [] := fv_nil' (List.eq_nil_iff_forall_not_mem.2 fun s hs => by
    have := (k.fv s).1 hs; rw [fv_nil h.closed] at this; cases this)
  obtain ⟨g, e, a⟩ := convert_second (f := pushNegs true f)
    (fun x hx y hy e => oneType h.one (pn_vars true f x hx) (pn_vars true f y hy) e) c1 k.wl.lp
  obtain ⟨w, b, l⟩ := al _ _ k.wl a
  have cg : fv g = [] := fv_nil' (List.eq_nil_iff_forall_not_mem.2 fun s hs => by
    obtain ⟨x, hx, -⟩ := b.2 s hs; rw [fv_nil c1] at hx; cases hx)
  have lg : F.letNames g = F.letNames f := by
    have : F.letNames (erase g) = F.letNames (erase f) := l.symm.trans k.lets
    rwa [erase, erase, lets_map, lets_map] at this
  have ng : ∀ x ∈ fNames g, x ∈ fNames f := fun x hx => (FrontNames.convertVars_names (E := (· ∈ fNames f)) (L := fun _ => True)
    (EnfflashVerified.EnfNames.gpn true f ⟨fun _ h => h, fun _ _ => trivial⟩) e).1 x hx
  have nd : (F.letNames g).Nodup := lg ▸ h.lets
  have pg : passOk g g = true := by rw [passOk, spec_id w.prime]; exact refl _ (fun _ h => by cases h) w.lp
  have dg : dropDead false g = g := Passes.dd g (K := []) (al := []) (fun _ => rfl) w
  have c3 := convertLets_id nd
  refine ⟨g, e, ?_, c3, by rw [letsOk, pg]; rfl, dg, ?_, cg, w, lg, ng⟩
  · rw [passOk, spec_id k.wl.prime, spec_id w.prime]; exact a
  · have lge : F.letNames (erase g) = F.letNames g := lets_map _ g
    have nge : fNames (erase g) = fNames g := names_map _ g
    have q1 : ddRel [] (erase g) (erase g) = true := rel (erase g) (K := []) (al := []) (fun _ => rfl) w
    have q2 : (F.letNames (erase g)).all (fun r => (fNames (erase g)).contains r && !(fNames (erase g)).contains (ddName r)) = true := by
      rw [lge, nge, List.all_eq_true]
      intro r hr
      have h1 : (fNames g).contains r = true := List.contains_iff_mem.2 (LetOrder.letNames_fNames g r hr)
      have h2 : (fNames g).contains (ddName r) = false := by
        rw [← Bool.not_eq_true, List.contains_iff_mem]; exact fun hd => h.apart r (lg ▸ hr) (ng _ hd)
      rw [h1, h2]; rfl
    have q3 : (F.letNames (erase g)).all (fun n => (F.letNames (erase g)).contains n || (F.letNames (erase g)).any (fun r => ddName r == n)) = true := by
      rw [List.all_eq_true]; intro r hr; rw [List.contains_iff_mem.2 hr]; rfl
    have q4 : nodupB (F.letNames (erase g)) = true := by rw [lge]; exact nodupB_of nd
    simp only [dropCheck, dropOk, Bool.false_eq_true, if_false, spec_id w.prime, q1, q2, q3, q4, isSub_refl, w.prime, Bool.not_false, Bool.and_self]

#print axioms first_passes

end EnfflashVerified.Passes
