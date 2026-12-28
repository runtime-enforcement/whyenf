import Proof.New.Checks.Simp

/-! **After `convertVars` no quantifier and no parameter of a LET has the name of another** (`convertVars_uniq`). The own variables of the
aggregations are not counted: without `own` they keep their names. -/

namespace EnfflashVerified.Uniq
open Efc Front Alike
open OwnVars hiding bnd

section
variable {ν : Type} [VarLike ν]

mutual
/-- **The names that the formula binds**, with repetitions: of its quantifiers and of the parameters of its LETs. -/
def bnd : F ν Unit → List String
  | .mk f _ => bndF f
def bndF : Form ν Unit → List String
  | .TT | .FF | .eqConst .. | .pred .. => []
  | .pred' _ _ f | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f
  | .agg _ _ _ _ f | .top _ _ _ _ f => bnd f
  | .flet _ _ ps f g | .flet' _ _ ps f g => ps.map (VarLike.ident ·.1) ++ (bnd f ++ bnd g)
  | .exists x f | .forall x f => VarLike.ident x :: bnd f
  | .and _ fs | .or _ fs => bndL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => bnd f ++ bnd g
def bndL : List (F ν Unit) → List String
  | [] => []
  | f :: fs => bnd f ++ bndL fs
end
end

section
variable {ν : Type} [VarLike ν] [LawfulBEq ν] [LawVar ν] {V : List ν}

/-- The names of the variables. -/
abbrev nms (V : List ν) : List String := V.map VarLike.ident

/-- The name `y` was given to a variable of `V` before the state `st`. -/
def S (V : List ν) (st : Convert.St ν) (y : String) : Prop :=
  ∃ x ∈ V, ∃ m, st.i.find x = some m ∧ (y = VarLike.ident x ∨ ∃ k ≤ m, y = nm (VarLike.ident x) k ∧ y ∉ nms V)

/-- What was given stays given. -/
def Le (V : List ν) (a b : Convert.St ν) : Prop := ∀ y, S V a y → S V b y

theorem Le.refl (a : Convert.St ν) : Le V a a := fun _ h => h
theorem Le.trans {a b c : Convert.St ν} (h : Le V a b) (h' : Le V b c) : Le V a c := fun y hy => h' y (h y hy)
theorem Le.i {a b : Convert.St ν} (h : b.i = a.i) : Le V a b := fun y hy => by unfold S at *; rwa [h]

/-- The number `fresh` gives after `k`. -/
def num (U : List String) (a : String) (k : Nat) : Nat :=
  if U.contains (nm a (k + 1)) then (((List.range (U.length + 2)).map (k + 1 + ·)).find? (fun n => !U.contains (nm a n))).getD (k + 1) else k + 1

theorem num_gt (U : List String) (a : String) (k : Nat) : k < num U a k ∧ nm a (num U a k) ∉ U := by
  unfold num
  split
  · obtain ⟨m, e1, hm⟩ := free_num U a k
    rw [e1]
    have := List.mem_of_find?_eq_some e1
    simp only [List.mem_map, List.mem_range] at this
    obtain ⟨j, -, rfl⟩ := this
    exact ⟨by simp only [Option.getD_some]; omega, hm⟩
  · rename_i h; exact ⟨by omega, by simpa using h⟩

theorem fresh_eq (st : Convert.St ν) (x : ν) : VarLike.ident (Convert.fresh st x).2 = (match st.i.find x, EF.ownVar (VarLike.ident x) with
      | none, false => VarLike.ident x
      | k, _ => nm (VarLike.ident x) (num st.used (VarLike.ident x) (k.getD 0))) ∧
    (Convert.fresh st x).1.i = st.i.set x (match st.i.find x, EF.ownVar (VarLike.ident x) with
      | none, false => 0
      | k, _ => num st.used (VarLike.ident x) (k.getD 0)) := by
  unfold Convert.fresh num nm EF.san
  constructor
  · dsimp only; rw [LawVar.rep, LawVar.of]
    cases st.i.find x <;> cases EF.ownVar (VarLike.ident x) <;> rfl
  · cases st.i.find x <;> cases EF.ownVar (VarLike.ident x) <;> rfl

/-- What is fixed: the names in use are those of `V`, and `V` has each name once. -/
structure Fix (V : List ν) (st : Convert.St ν) : Prop where
  used : st.used = nms V
  one : ∀ x ∈ V, ∀ y ∈ V, VarLike.ident x = VarLike.ident y → x = y

/-- **A fresh name was not given before.** -/
theorem fresh_new {st : Convert.St ν} (hu : Fix V st) {x : ν} (hx : x ∈ V) :
    ¬ S V st (VarLike.ident (Convert.fresh st x).2) ∧ S V (Convert.fresh st x).1 (VarLike.ident (Convert.fresh st x).2) ∧
      Le V st (Convert.fresh st x).1 ∧ Fix V (Convert.fresh st x).1 := by
  obtain ⟨e2, ei⟩ := fresh_eq st x
  have hxU : VarLike.ident x ∈ nms V := List.mem_map_of_mem hx
  refine and_assoc.1 (and_assoc.1 ⟨?_, ⟨hu.used, hu.one⟩⟩)
  generalize hr : Convert.fresh st x = r at e2 ei ⊢
  have key : ∀ k n, (∀ m, st.i.find x = some m → m ≤ k) → k < n → nm (VarLike.ident x) n ∉ nms V → r.1.i = st.i.set x n →
      VarLike.ident r.2 = nm (VarLike.ident x) n → (¬ S V st (VarLike.ident r.2) ∧ S V r.1 (VarLike.ident r.2)) ∧ Le V st r.1 := by
    intro k n hk hn hU hi h2
    refine ⟨⟨?_, x, hx, n, by rw [hi, find_set']; simp, .inr ⟨n, Nat.le_refl _, h2, h2 ▸ hU⟩⟩, ?_⟩
    · rw [h2]; rintro ⟨x', hx', m, h3, h4 | ⟨k', h4, h5, -⟩⟩
      · exact hU (h4 ▸ List.mem_map_of_mem hx')
      · obtain ⟨e, rfl⟩ := nm_inj h5
        obtain rfl := hu.one x hx x' hx' e
        have := hk m h3; omega
    · rintro y ⟨x', hx', m, h3, h4⟩
      by_cases e : x = x'
      · subst e
        refine ⟨x, hx, n, by rw [hi, find_set']; simp, h4.imp id ?_⟩
        rintro ⟨k', h5, h6⟩; have := hk m h3; exact ⟨k', by omega, h6⟩
      · exact ⟨x', hx', m, by rw [hi, find_set', if_neg (by simpa using e)]; exact h3, h4⟩
  cases hf : st.i.find x with
  | none =>
    cases ho : EF.ownVar (VarLike.ident x) with
    | true =>
      rw [hf, ho, hu.used] at e2 ei
      obtain ⟨g1, g2⟩ := num_gt (nms V) (VarLike.ident x) 0
      exact key 0 _ (by simp [hf]) g1 g2 ei e2
    | false =>
      rw [hf, ho] at e2 ei
      refine ⟨⟨?_, x, hx, 0, by rw [ei, find_set']; simp, .inl e2⟩, ?_⟩
      · rw [e2]; rintro ⟨x', hx', m, h3, h4 | ⟨_, -, -, h⟩⟩
        · obtain rfl := hu.one x hx x' hx' h4; rw [hf] at h3; cases h3
        · exact h hxU
      · rintro y ⟨x', hx', m, h3, h4⟩
        refine ⟨x', hx', m, ?_, h4⟩
        rw [ei, find_set', if_neg]; exact h3
        intro e; rw [eq_of_beq e, h3] at hf; cases hf
  | some m =>
    rw [hf, hu.used] at e2 ei
    obtain ⟨g1, g2⟩ := num_gt (nms V) (VarLike.ident x) m
    exact key m _ (by simp [hf]) g1 g2 ei e2

/-- The names given to `xs`, one after the other. -/
def names (st : Convert.St ν) : List ν → List String
  | [] => []
  | x :: xs => VarLike.ident (Convert.fresh st x).2 :: names (Convert.fresh st x).1 xs

/-- Several fresh names. -/
theorem many : ∀ (xs : List ν) {st : Convert.St ν}, Fix V st → (∀ x ∈ xs, x ∈ V) →
    let a := xs.foldl (fun a z => (Convert.fresh a z).1) st
    Fix V a ∧ Le V st a ∧ (names st xs).Nodup ∧ ∀ n ∈ names st xs, ¬ S V st n ∧ S V a n
  | [], st, h, _ => ⟨h, .refl _, by simp [names], by simp [names]⟩
  | x :: xs, st, h, hs => by
    obtain ⟨a1, a2, a3, a4⟩ := fresh_new h (hs x (by simp))
    obtain ⟨b1, b2, b3, b4⟩ := many xs a4 fun y hy => hs y (by simp [hy])
    refine ⟨b1, a3.trans b2, ?_, ?_⟩
    · rw [names, List.nodup_cons]; exact ⟨fun hn => (b4 _ hn).1 a2, b3⟩
    · intro n hn; rw [names] at hn
      rcases List.mem_cons.1 hn with rfl | hn
      · exact ⟨a1, b2 _ a2⟩
      · exact ⟨fun hs => (b4 n hn).1 (a3 n hs), (b4 n hn).2⟩

theorem params : ∀ (xs acc : List (ν × Option Ty)) (st : Convert.St ν),
    let q := xs.foldl (fun (a, acc) (x, ty) => let (a, xk) := Convert.fresh a x; (a, acc ++ [(xk, ty)])) (st, acc)
    q.1 = (xs.map (·.1)).foldl (fun a z => (Convert.fresh a z).1) st ∧
      q.2.map (VarLike.ident ·.1) = acc.map (VarLike.ident ·.1) ++ names st (xs.map (·.1))
  | [], acc, st => by simp [names]
  | (x, ty) :: xs, acc, st => by
    have := params xs (acc ++ [((Convert.fresh st x).2, ty)]) (Convert.fresh st x).1
    exact ⟨this.1, this.2.trans (by simp [names])⟩

/-- What a step gives, with the names `bs` that its result binds. -/
structure Res (V : List ν) (st st' : Convert.St ν) (bs : List String) : Prop where
  nodup : bs.Nodup
  new : ∀ b ∈ bs, ¬ S V st b ∧ S V st' b
  le : Le V st st'
  fix : Fix V st'

theorem Res.none {st : Convert.St ν} (h : Fix V st) : Res V st st [] := ⟨.nil, by simp, .refl _, h⟩

/-- Two steps. -/
theorem Res.join {a b c : Convert.St ν} {b1 b2} (h1 : Res V a b b1) (h2 : Res V b c b2) : Res V a c (b1 ++ b2) :=
  ⟨List.nodup_append.2 ⟨h1.nodup, h2.nodup, fun x hx y hy e => (h2.new y hy).1 (e ▸ (h1.new x hx).2)⟩,
    fun x hx => (List.mem_append.1 hx).elim (fun h => ⟨(h1.new x h).1, h2.le x (h1.new x h).2⟩) fun h => ⟨fun hs => (h2.new x h).1 (h1.le x hs), (h2.new x h).2⟩,
    h1.le.trans h2.le, h2.fix⟩

theorem Res.swap {a b : Convert.St ν} {b1 b2} (h : Res V a b (b1 ++ b2)) : Res V a b (b2 ++ b1) :=
  ⟨(List.perm_append_comm.nodup_iff).1 h.nodup, fun x hx => h.new x (by simpa [or_comm] using hx), h.le, h.fix⟩

/-- Another state with the same numbers. -/
theorem Res.to {a b c : Convert.St ν} {bs} (h : Res V a b bs) (e : c.i = b.i) (eu : c.used = b.used) : Res V a c bs :=
  ⟨h.nodup, fun x hx => ⟨(h.new x hx).1, Le.i e x (h.new x hx).2⟩, h.le.trans (.i e), ⟨eu.trans h.fix.used, h.fix.one⟩⟩

/-- The state for an aggregation's body. -/
theorem locs {st : Convert.St ν} (h : Fix V st) {ts gs} {f : F ν Unit} (hu : ∀ x, x ∈ fv f ∨ x ∈ Term.fvList ts → x ∈ V) :
    Res V st (Convert.locals ts gs f st) [] := by
  unfold Convert.locals
  dsimp only
  split
  · obtain ⟨b1, b2, -, -⟩ := many ((fv f).filter (!(Term.fvList ts ++ gs).contains ·)) h fun x hx => hu x (.inl (List.mem_filter.1 hx).1)
    exact ⟨.nil, by simp, b2.trans (.i rfl), h.used, h.one⟩
  · obtain ⟨b1, b2, -, -⟩ := many ((fv f ++ (Term.fvList ts).filter (!(fv f).contains ·)).filter (!gs.contains ·)) h fun x hx =>
      hu x ((List.mem_append.1 (List.mem_filter.1 hx).1).imp id fun h => (List.mem_filter.1 h).1)
    exact ⟨.nil, by simp, b2, b1⟩

mutual
theorem fv_all : ∀ (t : Efc.Term ν) {x : ν}, x ∈ Term.fvList [t] → x ∈ Term.allVars t
  | .var y, x, h => by simpa [Term.fvList, Term.allVars] using h
  | .const _, x, h => by simp [Term.fvList] at h
  | .app f ts, x, h => by
    simp only [Term.fvList, List.append_nil] at h; rw [Term.allVars]; exact fv_alls ts h
theorem fv_alls : ∀ (ts : List (Efc.Term ν)) {x : ν}, x ∈ Term.fvList ts → x ∈ Term.allVarsL ts
  | [], x, h => by simp [Term.fvList] at h
  | t :: ts, x, h => by
    rw [Term.allVarsL, List.mem_append]
    by_cases h' : x ∈ Term.fvList ts
    · exact .inr (fv_alls ts h')
    · refine .inl (fv_all t ?_)
      cases t <;> simp_all [Term.fvList]
end

set_option maxHeartbeats 1000000 in
mutual
theorem go : ∀ (f : F ν Unit) {st : Convert.St ν}, Fix V st → (∀ x ∈ F.allVars f, x ∈ V) →
    ∀ {g st'}, Convert.aux f st = .ok (g, st') → Res V st st' (bnd g)
  | .mk f u, st, r, h, g, st', e => by
    rw [Convert.aux] at e
    replace e := OwnVars.bnd e; obtain ⟨f', s1, h1, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    rw [F.allVars] at h; rw [bnd]
    exact goF f r h h1
theorem goF : ∀ (f : Form ν Unit) {st : Convert.St ν}, Fix V st → (∀ x ∈ Form.allVars f, x ∈ V) →
    ∀ {g st'}, Convert.auxF f st = .ok (g, st') → Res V st st' (bndF g)
  | .TT, st, r, h, g, st', e | .FF, st, r, h, g, st', e => by
    rw [Convert.auxF] at e; obtain ⟨rfl, rfl⟩ := pure_ok e; rw [bndF]; exact .none r
  | .eqConst t c, st, r, h, g, st', e | .pred e0 ts, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    replace e := OwnVars.bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1; obtain ⟨rfl, rfl⟩ := pure_ok e
    rw [bndF]; exact .none r
  | .pred' e0 ts k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at h
    replace e := OwnVars.bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := OwnVars.bnd e; obtain ⟨k', s2, h2, e⟩ := e; obtain ⟨rfl, rfl⟩ := pure_ok e
    rw [bndF]; exact go k r h.2 h2
  | .flet e0 t vs k q, st, r, h, g, st', e | .flet' e0 t vs k q, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at h
    replace e := OwnVars.bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    obtain ⟨p1, p2⟩ := params vs [] s1
    obtain ⟨m1, m2, m3, m4⟩ := many (vs.map (·.1)) r h.1.1
    rw [← p1] at m1 m2 m4
    dsimp only at p2 m1 m2 m4
    generalize List.foldl _ (_, []) vs = w at p2 m1 m2 m4 e
    obtain ⟨a, vs'⟩ := w
    dsimp only at p2 m1 m2 m4 e
    simp only [List.map_nil, List.nil_append] at p2
    replace e := OwnVars.bnd e; obtain ⟨⟨k', s2⟩, s3, h2, e⟩ := e
    obtain ⟨l2, rfl⟩ := lift_ok (x := Convert.aux k a) h2
    dsimp only at e
    replace e := OwnVars.bnd e; obtain ⟨_, s4, h3, e⟩ := e
    cases set_ok h3
    replace e := OwnVars.bnd e; obtain ⟨l', s5, h4, e⟩ := e; obtain ⟨rfl, rfl⟩ := pure_ok e
    have hp : Res V s3 a (vs'.map (VarLike.ident ·.1)) := ⟨p2 ▸ m3, fun n hn => m4 n (p2 ▸ hn), m2, m1⟩
    have hk := (go k m1 h.1.2 l2).to (c := { s3 with i := s2.i }) rfl (r.used.trans (go k m1 h.1.2 l2).fix.used.symm)
    have hq := go q hk.fix h.2 h4
    rw [bndF]; exact hp.join (hk.join hq)
  | .agg s op t ys k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at h
    replace e := OwnVars.bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := OwnVars.bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := OwnVars.bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := OwnVars.bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := OwnVars.bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    replace e := OwnVars.bnd e; obtain ⟨s', s5, h4, e⟩ := e; obtain ⟨l4, rfl⟩ := lift_ok h4
    replace e := OwnVars.bnd e; obtain ⟨ys', s5, h5, e⟩ := e; obtain ⟨l5, rfl⟩ := lift_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok e
    have hl := locs (ts := [t]) (gs := ys) (f := k) r fun x hx => hx.elim (fun hx => h.2 x (fv_allVars k x hx)) fun hx =>
      h.1.1.2 x (fv_all t hx)
    rw [bndF]; exact (hl.join (go k hl.fix h.2 h2)).to rfl rfl
  | .top ss op ts ys k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at h
    replace e := OwnVars.bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := OwnVars.bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := OwnVars.bnd e; obtain ⟨a, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    replace e := OwnVars.bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := OwnVars.bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    replace e := OwnVars.bnd e; obtain ⟨s', s5, h4, e⟩ := e; obtain ⟨l4, rfl⟩ := lift_ok h4
    replace e := OwnVars.bnd e; obtain ⟨ys', s5, h5, e⟩ := e; obtain ⟨l5, rfl⟩ := lift_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok e
    have hl := locs (ts := ts) (gs := ys) (f := k) r fun x hx => hx.elim (fun hx => h.2 x (fv_allVars k x hx)) fun hx =>
      h.1.1.2 x (fv_alls ts hx)
    rw [bndF]; exact (hl.join (go k hl.fix h.2 h2)).to rfl rfl
  | .neg k, st, r, h, g, st', e | .prev _ k, st, r, h, g, st', e | .next _ k, st, r, h, g, st', e | .once _ k, st, r, h, g, st', e
  | .eventually _ k, st, r, h, g, st', e | .historically _ k, st, r, h, g, st', e | .always _ k, st, r, h, g, st', e
  | .type k _, st, r, h, g, st', e | .label _ k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars] at h
    replace e := mp e; obtain ⟨k', s1, h1, e⟩ := e; cases e
    rw [bndF]; exact go k r h h1
  | .and _ fs, st, r, h, g, st', e | .or _ fs, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    rw [Form.allVars] at h
    replace e := mp e; obtain ⟨k', s1, h1, e⟩ := e; cases e
    rw [bndF]; exact goL fs r h h1
  | .imp _ k q, st, r, h, g, st', e | .since _ _ k q, st, r, h, g, st', e | .until _ _ k q, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_append, or_imp, forall_and] at h
    replace e := OwnVars.bnd e; obtain ⟨k', s1, h1, e⟩ := e
    replace e := OwnVars.bnd e; obtain ⟨l', s2, h2, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    have hk := go k r h.1 h1
    rw [bndF]; exact hk.join (go q hk.fix h.2 h2)
  | .exists y k, st, r, h, g, st', e | .forall y k, st, r, h, g, st', e => by
    rw [Convert.auxF] at e
    simp only [Form.allVars, List.mem_cons, or_imp, forall_and, forall_eq] at h
    replace e := OwnVars.bnd e; obtain ⟨old, s1, h1, e⟩ := e; obtain ⟨rfl, rfl⟩ := get_ok h1
    dsimp only at e
    replace e := OwnVars.bnd e; obtain ⟨_, s2, h1, e⟩ := e; cases set_ok h1
    replace e := OwnVars.bnd e; obtain ⟨k', s3, h2, e⟩ := e
    replace e := OwnVars.bnd e; obtain ⟨_, s4, h3, e⟩ := e; cases mod_ok h3
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨a1, a2, a3, a4⟩ := fresh_new r h.1
    have hx : Res V s1 (Convert.fresh s1 y).1 [VarLike.ident (Convert.fresh s1 y).2] := ⟨by simp, by simpa using ⟨a1, a2⟩, a3, a4⟩
    rw [bndF, LawVar.rep]; exact (hx.join (go k a4 h.2 h2)).to rfl rfl
theorem goL : ∀ (fs : List (F ν Unit)) {st : Convert.St ν}, Fix V st → (∀ x ∈ F.allVarsL fs, x ∈ V) →
    ∀ {gs st'}, Convert.auxL fs st = .ok (gs, st') → Res V st st' (bndL gs)
  | [], st, r, h, g, st', e => by
    rw [Convert.auxL] at e; obtain ⟨rfl, rfl⟩ := pure_ok e; rw [bndL]; exact .none r
  | f :: fs, st, r, h, g, st', e => by
    rw [Convert.auxL] at e
    simp only [F.allVarsL, List.mem_append, or_imp, forall_and] at h
    replace e := OwnVars.bnd e; obtain ⟨l', s1, h1, e⟩ := e
    replace e := OwnVars.bnd e; obtain ⟨k', s2, h2, e⟩ := e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    have hl := goL fs r h.2 h1
    rw [bndL]; exact (hl.join (go f hl.fix h.1 h2)).swap
end

/-- **After `convertVars` the quantifiers and the parameters of the LETs have different names**, if each name has one type. -/
theorem convertVars_uniq {f g : F ν Unit} (one : ∀ x ∈ F.allVars f, ∀ y ∈ F.allVars f, VarLike.ident x = VarLike.ident y → x = y)
    (e : convertVars f = .ok g) : (bnd g).Nodup := by
  obtain ⟨s, e⟩ := run_ok e
  exact (go (V := F.allVars f) f (st := Convert.start false f) ⟨rfl, one⟩ (fun _ h => h) e).nodup
end

#print axioms convertVars_uniq
end EnfflashVerified.Uniq
