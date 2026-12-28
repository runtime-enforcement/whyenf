import Proof.New.Checks.Passes

/-! **`convertVars` keeps one type for each name** (`convertVars_one`): each variable of the result has the type of the variable it was made from,
and its name was made from that one's name; two variables of different names never get one name. -/

namespace EnfflashVerified.OneType
open Efc Front Alike OwnVars

variable {U : List String}

/-- `y` is `x`, perhaps with a new name. -/
def From (U : List String) (x y : TVar) : Prop := y.2 = x.2 ∧ N U x.1 y.1

/-- `y` is a variable of `S`, perhaps with a new name. -/
def P (U : List String) (S : List TVar) (y : TVar) : Prop := ∃ x ∈ S, From U x y

/-- The state is good. -/
structure Ok (U : List String) (st : Convert.St TVar) : Prop where
  used : st.used = U
  var : ∀ x t, st.v.find x = some t → ∃ z, t = .var z ∧ From U x z

theorem Ok.same {a b : Convert.St TVar} (h : Ok U a) (e : Kept a b) : Ok U b := ⟨e.2.1.trans h.used, e.1 ▸ h.var⟩

theorem fresh_from {st : Convert.St TVar} (h : st.used = U) (x : TVar) : From U x (Convert.fresh st x).2 := ⟨rfl, fresh_n h x⟩

theorem fresh_okT {st : Convert.St TVar} (h : Ok U st) (x : TVar) : Ok U (Convert.fresh st x).1 := by
  have e : (Convert.fresh st x).1.v = st.v.set x (.var (Convert.fresh st x).2) := rfl
  refine ⟨h.used, fun y t hy => ?_⟩
  rw [e, find_set'] at hy; split at hy
  · rename_i e; cases hy; cases eq_of_beq e; exact ⟨_, rfl, fresh_from h.used _⟩
  · exact h.var y t hy

theorem folds_okT : ∀ (xs : List TVar) {st : Convert.St TVar}, Ok U st →
    Ok U (xs.foldl (fun a z => (Convert.fresh a z).1) st) ∧ (xs.foldl (fun a z => (Convert.fresh a z).1) st).own = st.own
  | [], _, h => ⟨h, rfl⟩
  | x :: xs, _, h => folds_okT xs (fresh_okT h x)

theorem locals_okT {st : Convert.St TVar} (h : Ok U st) (ts : List (Efc.Term TVar)) (gs : List TVar) (g : F TVar Unit) :
    Ok U (Convert.locals ts gs g st) ∧ (Convert.locals ts gs g st).own = st.own := by
  unfold Convert.locals
  by_cases ho : st.own = true
  · simp only [ho, Bool.not_true, Bool.false_eq_true, if_false]
    exact ⟨(folds_okT _ h).1, (folds_okT _ h).2.trans ho⟩
  · have ho : st.own = false := by simpa using ho
    simp only [ho, Bool.not_false, if_true]
    exact ⟨⟨h.used, h.var⟩, trivial⟩

section
variable {S : List TVar}

theorem params_okT : ∀ (xs acc : List (TVar × Option Ty)) {st : Convert.St TVar}, Ok U st → (∀ x ∈ xs.map (·.1), x ∈ S) → (∀ p ∈ acc, P U S p.1) →
    let r := xs.foldl (fun (a, acc) (x, ty) => let (a, xk) := Convert.fresh a x; (a, acc ++ [(xk, ty)])) (st, acc)
    Ok U r.1 ∧ r.1.own = st.own ∧ ∀ p ∈ r.2, P U S p.1
  | [], _, _, h, _, ha => ⟨h, rfl, ha⟩
  | (x, ty) :: xs, acc, st, h, hs, ha => params_okT xs (acc ++ [((Convert.fresh st x).2, ty)]) (fresh_okT h x) (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (by
      intro p hp; rcases List.mem_append.1 hp with hp | hp
      · exact ha p hp
      · rw [List.mem_singleton.1 hp]; exact ⟨x, hs x (by simp), fresh_from h.used x⟩)

theorem self {x : TVar} (h : x ∈ S) : P U S x := ⟨x, h, rfl, .inl rfl⟩

mutual
theorem subst_from {st : Convert.St TVar} (h : Ok U st) : ∀ (t : Efc.Term TVar), (∀ x ∈ Term.allVars t, x ∈ S) → ∀ x ∈ Term.allVars (t.subst st.v), P U S x
  | .var y, hd, x, hx => by
    rw [Term.subst] at hx
    have hy : y ∈ S := hd y (by simp [Term.allVars])
    cases hf : st.v.find y with
    | none =>
      simp only [hf, Option.getD_none, Term.allVars, List.mem_singleton] at hx
      rw [hx]; exact self hy
    | some t =>
      obtain ⟨z, rfl, hz⟩ := h.var y t hf
      simp only [hf, Option.getD_some, Term.allVars, List.mem_singleton] at hx
      rw [hx]; exact ⟨y, hy, hz⟩
  | .const c, _, x, hx => by simp [Term.subst, Term.allVars] at hx
  | .app f ts, hd, x, hx => by
    rw [Term.subst, Term.allVars] at hx
    exact substs_from h ts (fun y hy => hd y (by rwa [Term.allVars])) x (by simpa using hx)
theorem substs_from {st : Convert.St TVar} (h : Ok U st) : ∀ (ts : List (Efc.Term TVar)), (∀ x ∈ Term.allVarsL ts, x ∈ S) →
    ∀ x ∈ Term.allVarsL (ts.map (·.subst st.v)), P U S x
  | [], _, x, hx => by simp [Term.allVarsL] at hx
  | t :: ts, hd, x, hx => by
    rw [List.map_cons, Term.allVarsL, List.mem_append] at hx
    exact hx.elim (subst_from h t (fun y hy => hd y (by simp [Term.allVarsL, hy])) x) (substs_from h ts (fun y hy => hd y (by simp [Term.allVarsL, hy])) x)
end

theorem substVar_from {st : Convert.St TVar} (h : Ok U st) {x y : TVar} (hd : x ∈ S) (e : substVar st.v x = .ok y) : P U S y := by
  unfold substVar at e
  split at e
  · rename_i z hz; cases e
    obtain ⟨z', h1, h2⟩ := h.var _ _ hz; cases h1
    exact ⟨x, hd, rfl, h2.2⟩
  · cases e
  · cases e; exact self hd

theorem substVars_from {st : Convert.St TVar} (h : Ok U st) : ∀ {xs ys : List TVar}, (∀ x ∈ xs, x ∈ S) → xs.mapM (substVar st.v) = .ok ys → ∀ y ∈ ys, P U S y
  | [], ys, _, e => by cases e; simp
  | x :: xs, ys, hd, e => by
    rw [List.mapM_cons] at e
    obtain ⟨y, h1, h2⟩ := Enf.except_bind_ok e
    obtain ⟨zs, h3, h4⟩ := Enf.except_bind_ok h2
    cases h4
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact substVar_from h (hd x (by simp)) h1
    · exact substVars_from h (fun x hx => hd x (by simp [hx])) h3 z hz

mutual
theorem go : ∀ (f : F TVar Unit) {st : Convert.St TVar}, Ok U st → (∀ x ∈ F.allVars f, x ∈ S) →
    ∀ {g st'}, Convert.aux f st = .ok (g, st') → (∀ x ∈ F.allVars g, P U S x) ∧ Kept st st'
  | .mk f u, st, r, h, g, st', e => by
    rw [Convert.aux] at e
    replace e := bnd e; obtain ⟨f', s1, h1, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    rw [F.allVars] at h
    have := goF f r h h1
    exact ⟨fun x hx => this.1 x (by rwa [F.allVars] at hx), this.2⟩
theorem goF : ∀ (f : Form TVar Unit) {st : Convert.St TVar}, Ok U st → (∀ x ∈ Form.allVars f, x ∈ S) →
    ∀ {g st'}, Convert.auxF f st = .ok (g, st') → (∀ x ∈ Form.allVars g, P U S x) ∧ Kept st st'
  | .TT, st, r, h, g, st', e | .FF, st, r, h, g, st', e => by
    rw [Convert.auxF] at e; obtain ⟨rfl, rfl⟩ := pure_ok e; exact ⟨by simp [Form.allVars], .refl _⟩
  | .eqConst t c, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1; obtain ⟨rfl, rfl⟩ := pure_ok e
    rw [Form.allVars] at h ⊢
    exact ⟨subst_from r t h, .refl _⟩
  | .pred e0 ts, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1; obtain ⟨rfl, rfl⟩ := pure_ok e
    rw [Form.allVars] at h ⊢
    exact ⟨substs_from r ts h, .refl _⟩
  | .pred' e0 ts k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨k', s2, h2, e⟩ := e; obtain ⟨rfl, rfl⟩ := pure_ok e
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at h ⊢
    obtain ⟨hk, hs⟩ := go k r h.2 h2
    exact ⟨⟨substs_from r ts h.1, hk⟩, hs⟩
  | .flet e0 t vs k l, st, r, h, g, st', e | .flet' e0 t vs k l, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at h
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    have hp := params_okT vs [] r h.1.1 (by simp)
    dsimp only at hp
    generalize List.foldl _ (_, []) vs = q at hp e
    obtain ⟨b, vs'⟩ := q
    obtain ⟨hx, -, hv⟩ := hp
    dsimp only at hx hv e
    replace e := bnd e; obtain ⟨⟨k', s2⟩, s3, h2, e⟩ := e
    obtain ⟨l2, rfl⟩ := lift_ok (x := Convert.aux k b) h2
    dsimp only at e
    replace e := bnd e; obtain ⟨_, s4, h3, e⟩ := e
    cases set_ok h3
    replace e := bnd e; obtain ⟨l', s5, h4, e⟩ := e; obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hk, -⟩ := go k hx h.1.2 l2
    have sm : Kept s3 { s3 with i := s2.i } := ⟨rfl, rfl, rfl⟩
    obtain ⟨hl, hs⟩ := go l (r.same sm) h.2 h4
    simp only [Form.allVars, List.mem_append, or_imp, forall_and]
    exact ⟨⟨⟨fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact hv p hp, hk⟩, hl⟩, sm.trans hs⟩
  | .agg s op t ys k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at h
    replace e := bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    replace e := bnd e; obtain ⟨s', s5, h4, e⟩ := e; obtain ⟨l4, rfl⟩ := lift_ok h4
    replace e := bnd e; obtain ⟨ys', s5, h5, e⟩ := e; obtain ⟨l5, rfl⟩ := lift_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hx, ho⟩ := locals_okT r [t] ys k
    obtain ⟨hk, hs⟩ := go k hx h.2 h2
    simp only [Form.allVars, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq]
    exact ⟨⟨⟨⟨substVar_from r h.1.1.1 l4, subst_from hx t h.1.1.2⟩, substVars_from r h.1.2 l5⟩, hk⟩,
      rfl, hs.2.1.trans (hx.used.trans r.used.symm), hs.2.2.trans ho⟩
  | .top ss op ts ys k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at h
    replace e := bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    replace e := bnd e; obtain ⟨s', s5, h4, e⟩ := e; obtain ⟨l4, rfl⟩ := lift_ok h4
    replace e := bnd e; obtain ⟨ys', s5, h5, e⟩ := e; obtain ⟨l5, rfl⟩ := lift_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hx, ho⟩ := locals_okT r ts ys k
    obtain ⟨hk, hs⟩ := go k hx h.2 h2
    simp only [Form.allVars, List.mem_append, or_imp, forall_and]
    exact ⟨⟨⟨⟨substVars_from r h.1.1.1 l4, substs_from hx ts h.1.1.2⟩, substVars_from r h.1.2 l5⟩, hk⟩,
      rfl, hs.2.1.trans (hx.used.trans r.used.symm), hs.2.2.trans ho⟩
  | .neg k, st, r, h, g, st', e | .prev _ k, st, r, h, g, st', e | .next _ k, st, r, h, g, st', e | .once _ k, st, r, h, g, st', e
  | .eventually _ k, st, r, h, g, st', e | .historically _ k, st, r, h, g, st', e | .always _ k, st, r, h, g, st', e
  | .type k _, st, r, h, g, st', e | .label _ k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars] at h
    replace e := mp e; obtain ⟨k', s1, h1, e⟩ := e; cases e
    obtain ⟨hk, hs⟩ := go k r h h1
    exact ⟨fun x hx => hk x (by rwa [Form.allVars] at hx), hs⟩
  | .and _ fs, st, r, h, g, st', e | .or _ fs, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars] at h
    replace e := mp e; obtain ⟨k', s1, h1, e⟩ := e; cases e
    obtain ⟨hk, hs⟩ := goL fs r h h1
    exact ⟨fun x hx => hk x (by rwa [Form.allVars] at hx), hs⟩
  | .imp _ k l, st, r, h, g, st', e | .since _ _ k l, st, r, h, g, st', e | .until _ _ k l, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at h
    replace e := bnd e; obtain ⟨k', s1, h1, e⟩ := e
    replace e := bnd e; obtain ⟨l', s2, h2, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hk, hs⟩ := go k r h.1 h1
    obtain ⟨hl, hs'⟩ := go l (r.same hs) h.2 h2
    simp only [Form.allVars, List.mem_append, or_imp, forall_and]
    exact ⟨⟨hk, hl⟩, hs.trans hs'⟩
  | .exists y k, st, r, h, g, st', e | .forall y k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_cons, or_imp, forall_and, forall_eq] at h
    replace e := bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    dsimp only at e
    replace e := bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hk, hs⟩ := go k (fresh_okT r y) h.2 h2
    simp only [Form.allVars, List.mem_cons, or_imp, forall_and, forall_eq]
    exact ⟨⟨⟨y, h.1, rfl, (fresh_from r.used y).2⟩, hk⟩, rfl, hs.2.1, hs.2.2⟩
theorem goL : ∀ (fs : List (F TVar Unit)) {st : Convert.St TVar}, Ok U st → (∀ x ∈ F.allVarsL fs, x ∈ S) →
    ∀ {gs st'}, Convert.auxL fs st = .ok (gs, st') → (∀ x ∈ F.allVarsL gs, P U S x) ∧ Kept st st'
  | [], st, r, h, g, st', e => by
    rw [Convert.auxL] at e; obtain ⟨rfl, rfl⟩ := pure_ok e; exact ⟨by simp [F.allVarsL], .refl _⟩
  | f :: fs, st, r, h, g, st', e => by
    rw [Convert.auxL] at e
    simp only [F.allVarsL, List.mem_append, or_imp, forall_and] at h
    replace e := bnd e; obtain ⟨l', s1, h1, e⟩ := e
    replace e := bnd e; obtain ⟨k', s2, h2, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨hl, hs⟩ := goL fs r h.2 h1
    obtain ⟨hk, hs'⟩ := go f (r.same hs) h.1 h2
    simp only [F.allVarsL, List.mem_append, or_imp, forall_and]
    exact ⟨⟨hk, hl⟩, hs.trans hs'⟩
end
end

/-- One type for each name of a variable. -/
def One (f : TyFormula) : Prop := ∀ x ∈ F.allVars f, ∀ y ∈ F.allVars f, x.1 = y.1 → x = y

/-- **`convertVars` keeps one type for each name.** -/
theorem convertVars_one {f g : TyFormula} (h : One f) (e : convertVars f = .ok g) : One g := by
  obtain ⟨s, e⟩ := run_ok e
  have k := go (U := (F.allVars f).map Prod.fst) (S := F.allVars f) f (st := Convert.start false f) ⟨rfl, fun x t e => by cases e⟩ (fun _ h => h) e
  intro y hy z hz e
  obtain ⟨a, ha, ta, na⟩ := k.1 y hy
  obtain ⟨b, hb, tb, nb⟩ := k.1 z hz
  have : a = b := h a ha b hb (N.inj (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) na (e ▸ nb))
  exact Prod.ext e (by rw [ta, tb, this])

theorem typesOf_ok : ∀ (xs acc : List TVar), (∀ x ∈ acc ++ xs, ∀ y ∈ acc ++ xs, x.1 = y.1 → x = y) → (typesOf acc xs).isSome = true
  | [], _, _ => rfl
  | x :: xs, acc, h => by
    rw [typesOf]
    split
    · rename_i y hy
      have h1 := List.mem_of_find?_eq_some hy
      have h2 : y.1 = x.1 := by simpa using List.find?_some hy
      have h3 : y = x := h y (by simp [h1]) x (by simp) h2
      rw [if_pos (by rw [h3]; exact by simp)]
      exact typesOf_ok xs acc fun a ha b hb => h a (by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) b (by simp only [List.mem_append, List.mem_cons] at hb ⊢; tauto)
    · exact typesOf_ok xs (x :: acc) fun a ha b hb => h a (by simp only [List.mem_append, List.mem_cons, List.cons_append] at ha ⊢; tauto) b
        (by simp only [List.mem_append, List.mem_cons, List.cons_append] at hb ⊢; tauto)

theorem one_iff {f : TyFormula} : oneTypeEach f = true ↔ One f :=
  ⟨fun h x hx y hy e => oneType h hx hy e, fun h => typesOf_ok _ [] (by rw [List.nil_append]; exact h)⟩

#print axioms convertVars_one
end EnfflashVerified.OneType
