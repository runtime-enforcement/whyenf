import Proof.New.FrontNames
import Proof.Front.QuantFv
import Proof.Front.Inline

/-! **After `convertVars` no variable has a name of the compiler** (`EF.ownVar`: `_start`, `_held`, `_ep…`, `_h0`, …).
`convertVars_own`: for a closed formula whose `LET` definitions have no other free variables than their parameters.
`convertVars_keep`: if no variable has such a name before, none has one after (for the typed formula, too). -/

namespace EnfflashVerified.OwnVars
open Efc FrontNames Front

set_option linter.unusedSectionVars false

variable {ν : Type} [VarLike ν] [LawfulBEq ν]

/-- What `convertVars` needs of a sort of variables: what the made names are. -/
class LawVar (ν : Type) [VarLike ν] : Prop where
  of (s : String) : VarLike.ident (VarLike.ofIdent s : ν) = s
  rep (z x : ν) : VarLike.ident (VarLike.replace z x) = VarLike.ident z

instance : LawVar String := ⟨fun _ => rfl, fun _ _ => rfl⟩
instance : LawVar TVar := ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- The variable has no name of the compiler. -/
def G (x : ν) : Prop := EF.ownVar (VarLike.ident x) = false

/-! ### The made names -/

theorem ownVar_iff (s : String) : EF.ownVar s = true ↔ s.toList = "_start".toList ∨ s.toList = "_held".toList ∨
    (∃ l, s.toList = '_' :: 'e' :: 'p' :: l) ∨ ∃ c l, s.toList = '_' :: 'h' :: c :: l ∧ c.isDigit = true := by
  have hp : EF.isPrefix s "_ep" = true ↔ ∃ l, s.toList = '_' :: 'e' :: 'p' :: l := by
    unfold EF.isPrefix
    rw [List.isPrefixOf_iff_prefix]
    exact ⟨fun ⟨l, h⟩ => ⟨l, h.symm⟩, fun ⟨l, h⟩ => ⟨l, h.symm⟩⟩
  have hd : (match s.toList with | '_' :: 'h' :: c :: _ => c.isDigit | _ => false) = true ↔
      ∃ c l, s.toList = '_' :: 'h' :: c :: l ∧ c.isDigit = true := by
    constructor
    · intro h; split at h
      · rename_i c l e; exact ⟨c, l, e, h⟩
      · cases h
    · rintro ⟨c, l, e, h⟩; rw [e]; exact h
  unfold EF.ownVar
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, hp, beq_iff_eq, beq_iff_eq, String.toList_inj, String.toList_inj]
  refine (or_congr Iff.rfl hd).trans ?_
  tauto

theorem num_list (s : String) (k : Nat) : (s!"{s}.{k}").toList = s.toList ++ '.' :: (toString k).toList := by
  simp [String.toList_append, ToString.toString]

theorem num_ok {s : String} (k : Nat) (h : EF.ownVar s = false) : EF.ownVar s!"{s}.{k}" = false := by
  rw [Bool.eq_false_iff, Ne, ownVar_iff, num_list]
  have h : ¬ EF.ownVar s = true := by simp [h]
  rw [ownVar_iff] at h
  generalize s.toList = l at *
  have dot : ∀ {m : List Char}, l ++ '.' :: (toString k).toList = m → '.' ∈ m := fun e => e ▸ by simp
  rintro (e | e | ⟨m, e⟩ | ⟨c, m, e, hc⟩)
  · exact absurd (dot e) (by decide)
  · exact absurd (dot e) (by decide)
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at e
    exact h (.inr (.inr (.inl ⟨l, by simp [e]⟩)))
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> simp at e
    · rw [← e.2.2.1] at hc; exact absurd hc (by decide)
    · exact h (.inr (.inr (.inr ⟨c, l, by simp [e], hc⟩)))

theorem num_own {s : String} (k : Nat) (h : EF.ownVar s = true) : EF.ownVar s!"{"_" ++ s}.{k}_" = false := by
  rw [Bool.eq_false_iff, Ne, ownVar_iff, show s!"{"_" ++ s}.{k}_" = s!"{"_" ++ s}.{k}" ++ "_" from rfl, String.toList_append, num_list]
  have hs : ∃ l, s.toList = '_' :: l := by
    rcases (ownVar_iff s).1 h with e | e | ⟨_, e⟩ | ⟨_, _, e, _⟩ <;> exact ⟨_, e⟩
  obtain ⟨l, hl⟩ := hs
  rw [String.toList_append, hl]
  rintro (e | e | ⟨m, e⟩ | ⟨c, m, e, hc⟩) <;> simp at e

/-! ### `fresh`, `locals` -/

/-- The renaming gives only good names. -/
def R (st : Convert.St ν) : Prop := ∀ x t, st.v.find x = some t → ∃ z, t = .var z ∧ G z

/-- `b` renames what `a` renames, and `xs`. -/
structure Ext (a b : Convert.St ν) (xs : List ν) : Prop where
  r : R b
  own : b.own = a.own
  old : ∀ x, (a.v.find x).isSome → (b.v.find x).isSome
  new : ∀ x ∈ xs, (b.v.find x).isSome

theorem Ext.refl {a : Convert.St ν} (h : R a) : Ext a a [] := ⟨h, rfl, fun _ h => h, fun _ h => by cases h⟩

theorem Ext.trans {a b c : Convert.St ν} {xs ys} (h : Ext a b xs) (h' : Ext b c ys) : Ext a c (xs ++ ys) :=
  ⟨h'.r, h'.own.trans h.own, fun x hx => h'.old x (h.old x hx), fun x hx =>
    (List.mem_append.1 hx).elim (fun hx => h'.old x (h.new x hx)) (h'.new x)⟩

variable [LawVar ν]

theorem fresh_good (st : Convert.St ν) (x : ν) : G (Convert.fresh st x).2 := by
  unfold G Convert.fresh
  by_cases ho : EF.ownVar (VarLike.ident x) = true
  · cases hi : st.i.find x <;> simp only [ho, hi, if_true, LawVar.rep, LawVar.of] <;> exact num_own _ ho
  · have ho : EF.ownVar (VarLike.ident x) = false := by simpa using ho
    cases hi : st.i.find x <;> simp only [ho, hi, LawVar.rep, LawVar.of, Bool.false_eq_true, if_false]
    exact num_ok _ ho

theorem fresh_ext {st : Convert.St ν} (h : R st) (x : ν) : Ext st (Convert.fresh st x).1 [x] := by
  have e : (Convert.fresh st x).1.v = st.v.set x (.var (Convert.fresh st x).2) := rfl
  refine ⟨fun y t hy => ?_, rfl, fun y hy => ?_, fun y hy => ?_⟩
  · rw [e, find_set'] at hy; split at hy
    · cases hy; exact ⟨_, rfl, fresh_good st x⟩
    · exact h y t hy
  · rw [e, find_set']; split
    · rfl
    · exact hy
  · rw [e, find_set', List.mem_singleton.1 hy]; simp

theorem folds_ext : ∀ (xs : List ν) {st : Convert.St ν}, R st → Ext st (xs.foldl (fun a z => (Convert.fresh a z).1) st) xs
  | [], _, h => .refl h
  | x :: xs, _, h => (fresh_ext h x).trans (folds_ext xs (fresh_ext h x).r)

theorem params_ext {α : Type} : ∀ (xs : List (ν × α)) (acc : List (ν × α)) {st : Convert.St ν}, R st → (∀ p ∈ acc, G p.1) →
    let r := xs.foldl (fun (a, acc) (x, ty) => let (a, xk) := Convert.fresh a x; (a, acc ++ [(xk, ty)])) (st, acc)
    Ext st r.1 (xs.map (·.1)) ∧ ∀ p ∈ r.2, G p.1
  | [], _, _, h, ha => ⟨.refl h, ha⟩
  | (x, ty) :: xs, acc, st, h, ha => by
    have := params_ext xs (acc ++ [((Convert.fresh st x).2, ty)]) (fresh_ext h x).r (by
      intro p hp; rcases List.mem_append.1 hp with hp | hp
      · exact ha p hp
      · rw [List.mem_singleton.1 hp]; exact fresh_good st x)
    exact ⟨(fresh_ext h x).trans this.1, this.2⟩

/-- `x` has a good name, or gets one. -/
def D (st : Convert.St ν) (x : ν) : Prop := G x ∨ (st.v.find x).isSome

theorem Ext.d {a b : Convert.St ν} {xs} (h : Ext a b xs) {x} (hx : D a x ∨ x ∈ xs) : D b x :=
  hx.elim (·.imp_right (h.old x)) fun hx => .inr (h.new x hx)

theorem locals_ext {st : Convert.St ν} (h : R st) (ts : List (Efc.Term ν)) (gs : List ν) (g : F ν Unit) :
    ∃ xs, Ext st (Convert.locals ts gs g st) xs ∧ (st.own = true → ∀ x, x ∈ fv g ∨ x ∈ Term.fvList ts → x ∈ gs ∨ x ∈ xs) := by
  unfold Convert.locals
  by_cases ho : st.own = true
  · simp only [ho, Bool.not_true, Bool.false_eq_true, if_false]
    refine ⟨_, folds_ext _ h, fun _ x hx => ?_⟩
    by_cases hg : x ∈ gs
    · exact .inl hg
    · refine .inr (List.mem_filter.2 ⟨?_, by simp [hg]⟩)
      by_cases hv : x ∈ fv g
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨hx.resolve_left hv, by simp [hv]⟩)
  · have ho : st.own = false := by simpa using ho
    simp only [ho, Bool.not_false, if_true]
    exact ⟨[], ⟨h, by simp [ho], fun _ h => h, fun _ h => by cases h⟩, fun h => by simp at h⟩

/-! ### Terms -/

mutual
theorem subst_good {st : Convert.St ν} (h : R st) : ∀ (t : Efc.Term ν), (∀ x ∈ Term.allVars t, D st x) → ∀ x ∈ Term.allVars (t.subst st.v), G x
  | .var y, hd, x, hx => by
    rw [Term.subst] at hx
    cases hf : st.v.find y with
    | none =>
      rw [hf] at hx
      simp only [Option.getD_none, Term.allVars, List.mem_singleton] at hx; subst hx
      exact (hd x (by simp [Term.allVars])).resolve_right (by simp [hf])
    | some t =>
      obtain ⟨z, rfl, hz⟩ := h _ _ hf
      rw [hf] at hx
      simp only [Option.getD_some, Term.allVars, List.mem_singleton] at hx; subst hx; exact hz
  | .const _, _, x, hx => by rw [Term.subst] at hx; simp [Term.allVars] at hx
  | .app f ts, hd, x, hx => by
    rw [Term.subst, Term.allVars] at hx
    exact substs_good h ts (fun y hy => hd y (by rwa [Term.allVars])) x hx
theorem substs_good {st : Convert.St ν} (h : R st) : ∀ (ts : List (Efc.Term ν)), (∀ x ∈ Term.allVarsL ts, D st x) →
    ∀ x ∈ Term.allVarsL (ts.map (·.subst st.v)), G x
  | [], _, x, hx => by simp [Term.allVarsL] at hx
  | t :: ts, hd, x, hx => by
    rw [List.map_cons, Term.allVarsL, List.mem_append] at hx
    exact hx.elim (subst_good h t (fun y hy => hd y (by simp [Term.allVarsL, hy])) x)
      (substs_good h ts (fun y hy => hd y (by simp [Term.allVarsL, hy])) x)
end

mutual
theorem allVars_fvList : ∀ (t : Efc.Term ν) (x : ν), x ∈ Term.allVars t → x ∈ Term.fvList [t]
  | .var y, x, h => by simpa [Term.allVars, Term.fvList] using h
  | .const _, x, h => by simp [Term.allVars] at h
  | .app _ ts, x, h => by
    rw [Term.allVars] at h; rw [Term.fvList, Term.fvList, List.append_nil]; exact allVarsL_fvList ts x h
theorem allVarsL_fvList : ∀ (ts : List (Efc.Term ν)) (x : ν), x ∈ Term.allVarsL ts → x ∈ Term.fvList ts
  | [], x, h => by simp [Term.allVarsL] at h
  | t :: ts, x, h => by
    rw [Term.allVarsL, List.mem_append] at h
    have e : Term.fvList (t :: ts) = Term.fvList [t] ++ Term.fvList ts := by cases t <;> simp [Term.fvList]
    rw [e]; exact List.mem_append.2 (h.imp (allVars_fvList t x) (allVarsL_fvList ts x))
end

theorem substVar_good {st : Convert.St ν} (h : R st) {x y : ν} (hd : D st x) (e : substVar st.v x = .ok y) : G y := by
  unfold substVar at e
  split at e
  · rename_i z hz; cases e
    obtain ⟨z', h1, h2⟩ := h _ _ hz; cases h1
    unfold G at *; rwa [LawVar.rep]
  · cases e
  · rename_i hz; cases e; exact hd.resolve_right (by simp [hz])

theorem substVars_good {st : Convert.St ν} (h : R st) : ∀ {xs ys : List ν}, (∀ x ∈ xs, D st x) → xs.mapM (substVar st.v) = .ok ys → ∀ y ∈ ys, G y
  | [], ys, _, e => by cases e; simp
  | x :: xs, ys, hd, e => by
    rw [List.mapM_cons] at e
    obtain ⟨y, h1, h2⟩ := Enf.except_bind_ok e
    obtain ⟨zs, h3, h4⟩ := Enf.except_bind_ok h2
    cases h4
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact substVar_good h (hd x (by simp)) h1
    · exact substVars_good h (fun x hx => hd x (by simp [hx])) h3 z hz

/-! ### The formula -/

mutual
/-- The definition of each `LET` has no free variables besides its parameters. -/
def LetsClosed : F ν Unit → Prop
  | .mk f _ => LetsClosedF f
def LetsClosedF : Form ν Unit → Prop
  | .TT | .FF | .eqConst .. | .pred .. => True
  | .pred' _ _ f | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f | .exists _ f | .forall _ f | .agg _ _ _ _ f | .top _ _ _ _ f => LetsClosed f
  | .flet _ _ ps f g | .flet' _ _ ps f g => (∀ x ∈ fv f, x ∈ ps.map (·.1)) ∧ LetsClosed f ∧ LetsClosed g
  | .and _ fs | .or _ fs => LetsClosedL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => LetsClosed f ∧ LetsClosed g
def LetsClosedL : List (F ν Unit) → Prop
  | [] => True
  | f :: fs => LetsClosed f ∧ LetsClosedL fs
end

/-- Why the variables `all`, of which `free` are free, get good names: all have some already; or the free ones have some or get some,
the others get new ones where they are bound, and `lets` holds. -/
def H (st : Convert.St ν) (all free : List ν) (lets : Prop) : Prop :=
  (∀ x ∈ all, G x) ∨ ((st.own = true ∧ ∀ a b : ν, VarLike.ident a = VarLike.ident b → a = b) ∧ lets ∧ ∀ x ∈ free, D st x)

theorem H.mono {a b : Convert.St ν} {xs all free lets all' free' lets'} (h : H a all free lets) (e : Ext a b xs)
    (h1 : ∀ x ∈ all', x ∈ all) (h2 : lets → lets') (h3 : a.own = true → (∀ x y : ν, VarLike.ident x = VarLike.ident y → x = y) →
      lets → ∀ x ∈ free', x ∈ free ∨ x ∈ xs) : H b all' free' lets' :=
  h.imp (fun h x hx => h x (h1 x hx)) fun ⟨⟨h, hi⟩, hl, hf⟩ =>
    ⟨⟨e.own.trans h, hi⟩, h2 hl, fun x hx => e.d ((h3 h hi hl x hx).imp_left (hf x))⟩

/-- A variable that is free, among all. -/
theorem H.d {st : Convert.St ν} {all free lets} (h : H st all free lets) {x} (ha : x ∈ all) (hf : x ∈ free) : D st x :=
  h.elim (fun h => .inl (h x ha)) fun h => h.2.2 x hf

/-- The state after a step: the renaming is the one before. -/
def Same (a b : Convert.St ν) : Prop := b.v = a.v ∧ b.own = a.own

theorem Same.ext {a b : Convert.St ν} (h : Same a b) (r : R a) : Ext a b [] :=
  ⟨fun x t e => r x t (h.1 ▸ e), h.2, fun x e => by rw [h.1]; exact e, fun _ h => by cases h⟩

theorem Same.trans {a b c : Convert.St ν} (h : Same a b) (h' : Same b c) : Same a c := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- All variables of the result have good names. -/
def GF (f : F ν Unit) : Prop := ∀ x ∈ F.allVars f, G x

section
variable {α β : Type}
theorem bnd {x : Convert.M ν α} {k : α → Convert.M ν β} {s r} (h : (x >>= k) s = .ok r) : ∃ a s1, x s = .ok (a, s1) ∧ k a s1 = .ok r := by
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := Enf.except_bind_ok (x := x s) (k := fun p => k p.1 p.2) h
  exact ⟨a, s1, h1, h2⟩
theorem mp {x : Convert.M ν α} {k : α → β} {s r} (h : (k <$> x) s = .ok r) : ∃ a s1, x s = .ok (a, s1) ∧ (k a, s1) = r := by
  have h : (x s >>= fun p => (.ok (k p.1, p.2) : Except String _)) = .ok r := h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := Enf.except_bind_ok h
  cases h2; exact ⟨a, s1, h1, rfl⟩
theorem get_ok {s a s' : Convert.St ν} (h : (get : Convert.M ν (Convert.St ν)) s = .ok (a, s')) : a = s ∧ s' = s := by
  have h : (.ok (s, s) : Except String _) = .ok (a, s') := h
  cases h; exact ⟨rfl, rfl⟩
theorem set_ok {t s s' : Convert.St ν} {a} (h : (set t : Convert.M ν PUnit) s = .ok (a, s')) : s' = t := by
  have h : (.ok (PUnit.unit, t) : Except String _) = .ok (a, s') := h
  cases h; rfl
theorem mod_ok {g : Convert.St ν → Convert.St ν} {s s' : Convert.St ν} {a} (h : (modify g : Convert.M ν PUnit) s = .ok (a, s')) : s' = g s := by
  have h : (.ok (PUnit.unit, g s) : Except String _) = .ok (a, s') := h
  cases h; rfl
theorem lift_ok {x : Except String α} {s s' : Convert.St ν} {a} (h : Convert.liftM x s = .ok (a, s')) : x = .ok a ∧ s' = s := by
  have h : (x >>= fun a => (.ok (a, s) : Except String _)) = .ok (a, s') := h
  obtain ⟨b, h1, h2⟩ := Enf.except_bind_ok h
  cases h2; exact ⟨h1, rfl⟩
theorem pure_ok {a b : α} {s s' : Convert.St ν} (h : (pure a : Convert.M ν α) s = .ok (b, s')) : b = a ∧ s' = s := by
  have h : (.ok (a, s) : Except String _) = .ok (b, s') := h
  cases h; exact ⟨rfl, rfl⟩
end

theorem H.sub {st : Convert.St ν} {all free lets all' free' lets'} (h : H st all free lets)
    (h1 : ∀ x ∈ all', x ∈ all) (h2 : lets → lets') (h3 : ∀ x ∈ free', x ∈ free) : H st all' free' lets' :=
  h.imp (fun h x hx => h x (h1 x hx)) fun ⟨i, hl, hf⟩ => ⟨i, h2 hl, fun x hx => hf x (h3 x hx)⟩

theorem H.same {a b : Convert.St ν} {all free lets} (h : H a all free lets) (s : Same a b) : H b all free lets :=
  h.imp id fun ⟨⟨h, hi⟩, hl, hf⟩ => ⟨⟨s.2.trans h, hi⟩, hl, fun x hx => (hf x hx).imp_right (by rw [s.1]; exact id)⟩

theorem R.same {a b : Convert.St ν} (h : R a) (s : Same a b) : R b := fun x t e => h x t (s.1 ▸ e)

/-- A quantifier: the state for its body. -/
theorem H.bind {st : Convert.St ν} (r : R st) (x : ν) {g : F ν Unit} {free} (h : H st (x :: F.allVars g) free (LetsClosed g))
    (hf : ∀ y ∈ fv g, VarLike.ident y ≠ VarLike.ident x → y ∈ free) : H (Convert.fresh st x).1 (F.allVars g) (fv g) (LetsClosed g) :=
  h.mono (fresh_ext r x) (fun y hy => List.mem_cons_of_mem _ hy) id fun _ hi _ y hy => by
    by_cases e : VarLike.ident y = VarLike.ident x
    · exact .inr (by simp [hi _ _ e])
    · exact .inl (hf y hy e)

mutual
theorem go : ∀ (f : F ν Unit) {st : Convert.St ν}, R st → H st (F.allVars f) (fv f) (LetsClosed f) →
    ∀ {g st'}, Convert.aux f st = .ok (g, st') → GF g ∧ Same st st'
  | .mk f u, st, r, h, g, st', e => by
    rw [Convert.aux] at e
    replace e := bnd e; obtain ⟨f', s1, h1, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    rw [F.allVars, fv, LetsClosed] at h
    have := goF f r h h1
    exact ⟨fun x hx => this.1 x (by rwa [F.allVars] at hx), this.2⟩
theorem goF : ∀ (f : Form ν Unit) {st : Convert.St ν}, R st → H st (Form.allVars f) (fvForm f) (LetsClosedF f) →
    ∀ {g st'}, Convert.auxF f st = .ok (g, st') → (∀ x ∈ Form.allVars g, G x) ∧ Same st st'
  | .TT, st, r, h, g, st', e | .FF, st, r, h, g, st', e => by
    rw [Convert.auxF] at e; obtain ⟨rfl, rfl⟩ := pure_ok e; exact ⟨by simp [Form.allVars], rfl, rfl⟩
  | .eqConst t c, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1; obtain ⟨rfl, rfl⟩ := pure_ok e
    refine ⟨fun x hx => ?_, rfl, rfl⟩
    rw [Form.allVars] at hx h
    exact subst_good r t (fun y hy => h.d hy (by rw [fvForm, Front.mem_setOfList]; exact allVars_fvList t y hy)) x hx
  | .pred e0 ts, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1; obtain ⟨rfl, rfl⟩ := pure_ok e
    refine ⟨fun x hx => ?_, rfl, rfl⟩
    rw [Form.allVars] at hx h
    exact substs_good r ts (fun y hy => h.d hy (by rw [fvForm, Front.mem_setOfList]; exact allVarsL_fvList ts y hy)) x hx
  | .pred' e0 ts k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨k', s2, h2, e⟩ := e; obtain ⟨rfl, rfl⟩ := pure_ok e
    rw [Form.allVars, fvForm, LetsClosedF] at h
    obtain ⟨hk, hs⟩ := go k r (h.sub (by simp +contextual) id
      (fun x hx => by rw [setUnion, Front.mem_setOfList]; exact List.mem_append_right _ hx)) h2
    refine ⟨fun x hx => ?_, hs⟩
    rw [Form.allVars] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact substs_good r ts (fun y hy => h.d (List.mem_append_left _ hy)
        (by rw [setUnion, Front.mem_setOfList]; exact List.mem_append_left _ (allVarsL_fvList ts y hy))) x hx
    · exact hk x hx
  | .flet e0 t vs k l, st, r, h, g, st', e | .flet' e0 t vs k l, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars, fvForm, LetsClosedF] at h
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    have hp := params_ext vs [] r (by simp)
    dsimp only at hp
    generalize List.foldl _ (_, []) vs = q at hp e
    obtain ⟨b, vs'⟩ := q
    obtain ⟨hx, hv⟩ := hp
    dsimp only at hx hv e
    replace e := bnd e; obtain ⟨⟨k', s2⟩, s3, h2, e⟩ := e
    obtain ⟨l2, rfl⟩ := lift_ok (x := Convert.aux k b) h2
    dsimp only at e
    replace e := bnd e; obtain ⟨_, s4, h3, e⟩ := e
    cases set_ok h3
    replace e := bnd e; obtain ⟨l', s5, h4, e⟩ := e; obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hk, -⟩ := go k hx.r (h.mono hx (by simp +contextual) (fun h => h.2.1) (fun _ _ h y hy => .inr (h.1 y hy))) l2
    have sm : Same s3 { s3 with i := s2.i } := ⟨rfl, rfl⟩
    obtain ⟨hl, hs⟩ := go l (r.same sm) ((h.sub (by simp +contextual) (fun h => h.2.2) (fun _ h => h)).same sm) h4
    refine ⟨fun x hx => ?_, sm.trans hs⟩
    rw [Form.allVars] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact hv p hp
      · exact hk x hx
    · exact hl x hx
  | .agg s op t ys k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars, fvForm, LetsClosedF] at h
    replace e := bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    replace e := bnd e; obtain ⟨s', s5, h4, e⟩ := e; obtain ⟨l4, rfl⟩ := lift_ok h4
    replace e := bnd e; obtain ⟨ys', s5, h5, e⟩ := e; obtain ⟨l5, rfl⟩ := lift_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨xs, hx, hc⟩ := locals_ext r [t] ys k
    have fr : ∀ y, y = s ∨ y ∈ ys → y ∈ setOfList (s :: ys) := fun y hy => by rw [Front.mem_setOfList]; simpa using hy
    obtain ⟨hk, hs⟩ := go k hx.r (h.mono hx (by simp +contextual) id
      (fun ho _ _ y hy => (hc ho y (.inl hy)).imp_left fun h => fr y (.inr h))) h2
    refine ⟨fun x hz => ?_, rfl, hs.2.trans hx.own⟩
    simp only [Form.allVars, List.mem_append, List.mem_cons] at hz
    rcases hz with ((rfl | hz) | hz) | hz
    · exact substVar_good r (h.d (by simp) (fr _ (.inl rfl))) l4
    · refine subst_good hx.r t (fun y hy => ?_) x hz
      exact (h.elim (fun h => .inl (.inl (h y (by simp [hy])))) fun h =>
        (hc h.1.1 y (.inr (allVars_fvList t y hy))).imp_left fun hy => h.2.2 y (fr y (.inr hy))) |> hx.d
    · exact substVars_good r (fun y hy => h.d (by simp [hy]) (fr y (.inr hy))) l5 x hz
    · exact hk x hz
  | .top ss op ts ys k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars, fvForm, LetsClosedF] at h
    replace e := bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    replace e := bnd e; obtain ⟨s', s5, h4, e⟩ := e; obtain ⟨l4, rfl⟩ := lift_ok h4
    replace e := bnd e; obtain ⟨ys', s5, h5, e⟩ := e; obtain ⟨l5, rfl⟩ := lift_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨xs, hx, hc⟩ := locals_ext r ts ys k
    have fr : ∀ y, y ∈ ss ∨ y ∈ ys → y ∈ setOfList (ss ++ ys) := fun y hy => by rw [Front.mem_setOfList]; simpa using hy
    obtain ⟨hk, hs⟩ := go k hx.r (h.mono hx (by simp +contextual) id
      (fun ho _ _ y hy => (hc ho y (.inl hy)).imp_left fun h => fr y (.inr h))) h2
    refine ⟨fun x hz => ?_, rfl, hs.2.trans hx.own⟩
    simp only [Form.allVars, List.mem_append] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact substVars_good r (fun y hy => h.d (by simp [hy]) (fr y (.inl hy))) l4 x hz
    · refine substs_good hx.r ts (fun y hy => ?_) x hz
      exact (h.elim (fun h => .inl (.inl (h y (by simp [hy])))) fun h =>
        (hc h.1.1 y (.inr (allVarsL_fvList ts y hy))).imp_left fun hy => h.2.2 y (fr y (.inr hy))) |> hx.d
    · exact substVars_good r (fun y hy => h.d (by simp [hy]) (fr y (.inr hy))) l5 x hz
    · exact hk x hz
  | .neg k, st, r, h, g, st', e | .prev _ k, st, r, h, g, st', e | .next _ k, st, r, h, g, st', e | .once _ k, st, r, h, g, st', e
  | .eventually _ k, st, r, h, g, st', e | .historically _ k, st, r, h, g, st', e | .always _ k, st, r, h, g, st', e
  | .type k _, st, r, h, g, st', e | .label _ k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars, fvForm, LetsClosedF] at h
    replace e := mp e; obtain ⟨k', s1, h1, e⟩ := e; cases e
    obtain ⟨hk, hs⟩ := go k r h h1
    exact ⟨fun x hx => hk x (by rwa [Form.allVars] at hx), hs⟩
  | .and _ fs, st, r, h, g, st', e | .or _ fs, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars, fvForm, LetsClosedF] at h
    replace e := mp e; obtain ⟨k', s1, h1, e⟩ := e; cases e
    obtain ⟨hk, hs⟩ := goL fs r (h.sub (fun _ h => h) id (fun x hx => by rwa [Front.mem_setOfList])) h1
    exact ⟨fun x hx => hk x (by rwa [Form.allVars] at hx), hs⟩
  | .imp _ k l, st, r, h, g, st', e | .since _ _ k l, st, r, h, g, st', e | .until _ _ k l, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars, fvForm, LetsClosedF] at h
    replace e := bnd e; obtain ⟨k', s1, h1, e⟩ := e
    replace e := bnd e; obtain ⟨l', s2, h2, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    have fr : ∀ y, y ∈ fv k ∨ y ∈ fv l → y ∈ setUnion (fv k) (fv l) := fun y hy => by
      rw [setUnion, Front.mem_setOfList]; exact List.mem_append.2 hy
    obtain ⟨hk, hs⟩ := go k r (h.sub (by simp +contextual) (·.1) (fun x hx => fr x (.inl hx))) h1
    obtain ⟨hl, hs'⟩ := go l (r.same hs) ((h.sub (by simp +contextual) (·.2) (fun x hx => fr x (.inr hx))).same hs) h2
    refine ⟨fun x hx => ?_, hs.trans hs'⟩
    rw [Form.allVars] at hx
    exact (List.mem_append.1 hx).elim (hk x) (hl x)
  | .exists y k, st, r, h, g, st', e | .forall y k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars, fvForm, LetsClosedF] at h
    replace e := bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    dsimp only at e
    replace e := bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hk, hs⟩ := go k (fresh_ext r y).r (h.bind r y (fun z hz hn => List.mem_filter.2 ⟨hz, by simpa using hn⟩)) h2
    refine ⟨fun x hx => ?_, rfl, hs.2⟩
    rw [Form.allVars] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have := fresh_good s1 y
      unfold G at this ⊢; rwa [LawVar.rep]
    · exact hk x hx
theorem goL : ∀ (fs : List (F ν Unit)) {st : Convert.St ν}, R st → H st (F.allVarsL fs) (fvs fs) (LetsClosedL fs) →
    ∀ {gs st'}, Convert.auxL fs st = .ok (gs, st') → (∀ x ∈ F.allVarsL gs, G x) ∧ Same st st'
  | [], st, r, h, g, st', e => by
    rw [Convert.auxL] at e; obtain ⟨rfl, rfl⟩ := pure_ok e; exact ⟨by simp [F.allVarsL], rfl, rfl⟩
  | f :: fs, st, r, h, g, st', e => by
    rw [Convert.auxL] at e
    rw [F.allVarsL, fvs, LetsClosedL] at h
    replace e := bnd e; obtain ⟨l', s1, h1, e⟩ := e
    replace e := bnd e; obtain ⟨k', s2, h2, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hl, hs⟩ := goL fs r (h.sub (by simp +contextual) (·.2) (by simp +contextual)) h1
    obtain ⟨hk, hs'⟩ := go f (r.same hs) ((h.sub (by simp +contextual) (·.1) (by simp +contextual)).same hs) h2
    refine ⟨fun x hx => ?_, hs.trans hs'⟩
    rw [F.allVarsL] at hx
    exact (List.mem_append.1 hx).elim (hk x) (hl x)
end

/-! ### `convertVars` -/

theorem start_keep {f : F ν Unit} (own : Bool) (h : GF f) : H (Convert.start own f) (F.allVars f) (fv f) (LetsClosed f) := .inl h

theorem start_own {f : F String Unit} (own : Bool) (hf : fv f = []) (hl : LetsClosed f) :
    H (Convert.start own f) (F.allVars f) (fv f) (LetsClosed f) := by
  by_cases h : ∀ x ∈ F.allVars f, G x
  · exact .inl h
  · push Not at h
    obtain ⟨x, hx, hn⟩ := h
    refine .inr ⟨⟨?_, fun _ _ e => e⟩, hl, by simp [hf]⟩
    have hn : EF.ownVar x = true := by simpa [G, VarLike.ident] using hn
    have : ((F.allVars f).map fun x => EF.san (VarLike.ident x)).any EF.ownVar = true :=
      List.any_eq_true.2 ⟨x, List.mem_map.2 ⟨x, hx, rfl⟩, hn⟩
    show (own || _ || _) = true
    rw [this, Bool.or_true, Bool.true_or]

theorem start_r (own : Bool) (f : F ν Unit) : R (Convert.start own f) := fun x t e => by cases e

theorem run_ok {f g : F ν Unit} {st : Convert.St ν} (e : (Convert.aux f).run' st = .ok g) : ∃ s, Convert.aux f st = .ok (g, s) := by
  obtain ⟨⟨a, s⟩, h1, h2⟩ := Enf.except_map_ok (show Except.map Prod.fst _ = _ from e)
  cases h2; exact ⟨s, h1⟩

/-- **After `convertVars` no variable has a name of the compiler.** -/
theorem convertVars_own {f g : Formula} (hf : fv f = []) (hl : LetsClosed f) (e : convertVars f = .ok g) : GF g := by
  obtain ⟨s, h⟩ := run_ok e; exact (go f (start_r _ f) (start_own _ hf hl) h).1
theorem convertVarsOwn_own {f g : Formula} (hf : fv f = []) (hl : LetsClosed f) (e : convertVarsOwn f = .ok g) : GF g := by
  obtain ⟨s, h⟩ := run_ok e; exact (go f (start_r _ f) (start_own _ hf hl) h).1

/-- **If no variable has such a name, none has one after `convertVars`**; for the typed formula, too. -/
theorem convertVars_keep {f g : F ν Unit} (h : GF f) (e : convertVars f = .ok g) : GF g := by
  obtain ⟨s, h'⟩ := run_ok e; exact (go f (start_r _ f) (start_keep _ h) h').1

/-- No `_h0` in particular (what `Names` asks for). -/
theorem GF.held {f : F ν Unit} (h : GF f) : ∀ x ∈ F.allVars f, VarLike.ident x ≠ "_h0" := fun x hx e => by
  have := h x hx
  rw [G, e, Bool.eq_false_iff, Ne, ownVar_iff] at this
  exact this (.inr (.inr (.inr ⟨'0', [], rfl, by decide⟩)))

#print axioms convertVars_own
#print axioms convertVars_keep
#print axioms GF.held

end EnfflashVerified.OwnVars
