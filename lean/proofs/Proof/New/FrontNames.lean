/-
  **The names that the front end's passes give** (`front_names`): each pass before `pullLets` keeps the names of its input, but
  for `convertLets`, which may add `_k` to the name of a let, and `dropDeadRen`, which may add `_dd`. `E` is what holds of the
  names of events and lets, `L` of those of the lets; so nothing here depends on how other steps make names.
-/
import Proof.New.EnfNames
import Proof.Front.DropDead
import Proof.New.LetOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EnfflashVerified.FrontNames
open Efc EnfflashVerified.EnfNames
open EnfflashVerified.Front (amap_find_set)
open Efc.Enf (except_map_ok)

variable {ν : Type} [VarLike ν] {E L : String → Prop} {A : String → Occ → Prop} {I : Scope → String → Occ → Prop}

mutual
theorem lNames_sub : ∀ f : F ν Unit, ∀ x ∈ lNames f, x ∈ fNames f
  | .mk f _ => by rw [lNames, fNames]; exact lForm_sub f
theorem lForm_sub : ∀ f : Form ν Unit, ∀ x ∈ lForm f, x ∈ formNames f
  | .TT, _, h | .FF, _, h | .eqConst .., _, h | .pred .., _, h => by simp [lForm] at h
  | .pred' _ _ f, x, h => by
    simp only [lForm, formNames, List.mem_cons] at h ⊢; exact h.imp_right (lNames_sub f x)
  | .flet _ _ _ f g, x, h | .flet' _ _ _ f g, x, h => by
    simp only [lForm, formNames, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp_right (Or.imp (lNames_sub f x) (lNames_sub g x))
  | .agg _ _ _ _ f, x, h | .top _ _ _ _ f, x, h | .neg f, x, h | .exists _ f, x, h | .forall _ f, x, h | .prev _ f, x, h
  | .next _ f, x, h | .once _ f, x, h | .eventually _ f, x, h | .historically _ f, x, h | .always _ f, x, h
  | .type f _, x, h | .label _ f, x, h => by simp only [lForm, formNames] at h ⊢; exact lNames_sub f x h
  | .and _ fs, x, h | .or _ fs, x, h => by simp only [lForm, formNames] at h ⊢; exact lNamesL_sub fs x h
  | .imp _ f g, x, h | .since _ _ f g, x, h | .until _ _ f g, x, h => by
    simp only [lForm, formNames, List.mem_append] at h ⊢; exact h.imp (lNames_sub f x) (lNames_sub g x)
theorem lNamesL_sub : ∀ fs : List (F ν Unit), ∀ x ∈ lNamesL fs, x ∈ fNamesL fs
  | [], _, h => by simp [lNamesL] at h
  | f :: fs, x, h => by
    simp only [lNamesL, fNamesL, List.mem_append] at h ⊢; exact h.imp (lNames_sub f x) (lNamesL_sub fs x)
end

mutual
theorem letNames_sub : ∀ f : F ν Unit, ∀ x ∈ F.letNames f, x ∈ lNames f
  | .mk f _ => by rw [lNames, F.letNames]; exact letForm_sub f
theorem letForm_sub : ∀ f : Form ν Unit, ∀ x ∈ Form.letNames f, x ∈ lForm f
  | .TT, _, h | .FF, _, h | .eqConst .., _, h | .pred .., _, h => by simp [Form.letNames] at h
  | .pred' _ _ f, x, h => by
    simp only [lForm, Form.letNames, List.mem_cons] at h ⊢; exact .inr (letNames_sub f x h)
  | .flet _ _ _ f g, x, h | .flet' _ _ _ f g, x, h => by
    simp only [lForm, Form.letNames, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp_right (Or.imp (letNames_sub f x) (letNames_sub g x))
  | .agg _ _ _ _ f, x, h | .top _ _ _ _ f, x, h | .neg f, x, h | .exists _ f, x, h | .forall _ f, x, h | .prev _ f, x, h
  | .next _ f, x, h | .once _ f, x, h | .eventually _ f, x, h | .historically _ f, x, h | .always _ f, x, h
  | .type f _, x, h | .label _ f, x, h => by simp only [lForm, Form.letNames] at h ⊢; exact letNames_sub f x h
  | .and _ fs, x, h | .or _ fs, x, h => by simp only [lForm, Form.letNames] at h ⊢; exact letNamesL_sub fs x h
  | .imp _ f g, x, h | .since _ _ f g, x, h | .until _ _ f g, x, h => by
    simp only [lForm, Form.letNames, List.mem_append] at h ⊢; exact h.imp (letNames_sub f x) (letNames_sub g x)
theorem letNamesL_sub : ∀ fs : List (F ν Unit), ∀ x ∈ F.letNamesL fs, x ∈ lNamesL fs
  | [], _, h => by simp [F.letNamesL] at h
  | f :: fs, x, h => by
    simp only [lNamesL, F.letNamesL, List.mem_append] at h ⊢; exact h.imp (letNames_sub f x) (letNamesL_sub fs x)
end

theorem HasN.mono {E' L' : String → Prop} {f : G ν} (h : HasN E L f) (hE : ∀ x, E x → E' x) (hL : ∀ r, E r → L r → L' r) :
    HasN E' L' f := ⟨fun x hx => hE x (h.1 x hx), fun r hr => hL r (h.1 r (lNames_sub f r hr)) (h.2 r hr)⟩

/-! ### Steps with a state -/

/-- `Q` holds of all results of `x`. -/
def Res {σ α : Type} (Q : α → Prop) (x : StateT σ (Except String) α) : Prop := ∀ s a s', x s = .ok (a, s') → Q a

section
variable {σ α β : Type} {Q : α → Prop} {R : β → Prop}
theorem res_bind {x : StateT σ (Except String) α} {k : α → StateT σ (Except String) β} (hx : Res Q x) (hk : ∀ a, Q a → Res R (k a)) :
    Res R (x >>= k) := by
  intro s r s' h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := except_bind_ok (x := x s) (g := fun p => k p.1 p.2) h
  exact hk a (hx _ _ _ h1) _ _ _ h2
theorem res_pure {a : α} (h : Q a) : Res Q (pure a : StateT σ (Except String) α) := fun s r s' e => by cases e; exact h
theorem res_map {x : StateT σ (Except String) α} {k : α → β} (hx : Res Q x) (hk : ∀ a, Q a → R (k a)) : Res R (k <$> x) := by
  intro s r s' h
  have h : (x s >>= fun p => (.ok (k p.1, p.2) : Except String (β × σ))) = .ok (r, s') := h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := except_bind_ok h
  cases h2; exact hk a (hx _ _ _ h1)
theorem res_true {x : StateT σ (Except String) α} : Res (fun _ => True) x := fun _ _ _ _ => trivial
end

theorem fold_len {σ α β γ : Type} (k : σ → α → σ × β) (g : β → γ) : ∀ (l : List α) (s : σ) (acc : List γ),
    (l.foldl (fun p x => ((k p.1 x).1, p.2 ++ [g (k p.1 x).2])) (s, acc)).2.length = acc.length + l.length
  | [], _, _ => rfl
  | x :: l, s, acc => by rw [List.foldl_cons, fold_len k g l]; simp; omega

mutual
/-- `convertVars` keeps the names and their scopes. -/
theorem cv : ∀ (f : G ν) (s : Scope), Sc I s f → Res (Sc I s) (Convert.aux f)
  | .mk f u, s, h => by rw [Convert.aux]; exact res_bind (cvF f s (sc_mk.1 h)) fun _ h => res_pure (sc_mk.2 h)
theorem cvF : ∀ (f : Form ν Unit) (s : Scope), ScF I s f → Res (ScF I s) (Convert.auxF f)
  | .TT, s, h | .FF, s, h => by rw [Convert.auxF]; exact res_pure h
  | .eqConst .., s, h => by rw [Convert.auxF]; exact res_bind res_true fun _ _ => res_pure h
  | .pred .., s, h => by
    rw [Convert.auxF]; exact res_bind res_true fun _ _ => res_pure (by simpa only [ScF, List.length_map] using h)
  | .pred' _ _ g, s, h => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind (cv g s h.2) fun _ h' => res_pure ⟨by simpa only [List.length_map] using h.1, h'⟩
  | .flet _ _ vs g k, s, h | .flet' _ _ vs g k, s, h => by
    rw [Convert.auxF]
    refine res_bind res_true fun st _ => ?_
    have e := fold_len (fun (a : Convert.St ν) (p : ν × Option Ty) => let r := Convert.fresh a p.1; (r.1, (r.2, p.2))) id vs st []
    rw [List.length_nil, Nat.zero_add] at e
    have h := h
    unfold ScF at h
    rw [← e] at h
    refine res_bind (Q := fun p => Sc I s p.1) ?_ fun p hp => ?_
    · intro s1 a s' e
      obtain ⟨⟨g', s1⟩, h1, h2⟩ := except_bind_ok e
      cases h2; exact cv g s h.2.1 _ _ _ h1
    · exact res_bind res_true fun _ _ => res_bind (cv k _ h.2.2) fun _ h' => res_pure ⟨h.1, hp, h'⟩
  | .agg _ _ _ _ g, s, h | .top _ _ _ _ g, s, h => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind (cv g s h) fun _ h' =>
      res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_pure h'
  | .neg g, s, h | .prev _ g, s, h | .next _ g, s, h | .once _ g, s, h | .eventually _ g, s, h | .historically _ g, s, h | .always _ g, s, h
  | .type g _, s, h | .label _ g, s, h => by rw [Convert.auxF]; exact res_map (cv g s h) fun _ h => h
  | .and _ fs, s, h | .or _ fs, s, h => by rw [Convert.auxF]; exact res_map (cvL fs s h) fun _ h => h
  | .imp _ g k, s, h | .since _ _ g k, s, h | .until _ _ g k, s, h => by
    rw [Convert.auxF]; exact res_bind (cv g s h.1) fun _ h1 => res_bind (cv k s h.2) fun _ h2 => res_pure ⟨h1, h2⟩
  | .exists _ g, s, h | .forall _ g, s, h => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind (cv g s h) fun _ h' => res_bind res_true fun _ _ => res_pure h'
theorem cvL : ∀ (fs : List (G ν)) (s : Scope), ScL I s fs → Res (ScL I s) (Convert.auxL fs)
  | [], _, _ => by rw [Convert.auxL]; exact res_pure trivial
  | f :: fs, s, h => by
    rw [Convert.auxL]
    exact res_bind (cvL fs s h.2) fun _ h1 => res_bind (cv f s h.1) fun _ h2 => res_pure ⟨h2, h1⟩
end

theorem convertVars_sc {f g : G ν} {s : Scope} (h : Sc I s f) (e : convertVars f = .ok g) : Sc I s g := by
  unfold convertVars at e
  obtain ⟨⟨a, s⟩, h1, h2⟩ := except_map_ok (show Except.map Prod.fst _ = _ from e)
  cases h2; exact cv f _ h _ _ _ h1

theorem convertVarsOwn_sc {f g : G ν} {s : Scope} (h : Sc I s f) (e : convertVarsOwn f = .ok g) : Sc I s g := by
  unfold convertVarsOwn at e
  obtain ⟨⟨a, s⟩, h1, h2⟩ := except_map_ok (show Except.map Prod.fst _ = _ from e)
  cases h2; exact cv f _ h _ _ _ h1

theorem convertVars_names {f g : G ν} (h : HasN E L f) (e : convertVars f = .ok g) : HasN E L g :=
  (hasN_sc fun _ => none).2 (convertVars_sc ((hasN_sc _).1 h) e)

theorem convertVarsOwn_names {f g : G ν} (h : HasN E L f) (e : convertVarsOwn f = .ok g) : HasN E L g :=
  (hasN_sc fun _ => none).2 (convertVarsOwn_sc ((hasN_sc _).1 h) e)

/-! ### `convertLets` -/

section
variable {E' L' : String → Prop}

/-- The names that `convertLets` gives the lets in scope. -/
def Env (E' : String → Prop) (v : AMap String) : Prop := ∀ r x, v.find r = some x → E' x

theorem env_set {v : AMap String} (h : Env E' v) {r x : String} (hx : E' x) : Env E' (v.set r x) := by
  intro r' x' e
  rw [amap_find_set] at e
  split at e
  · cases e; exact hx
  · exact h _ _ e

/-- `r`, or `r` with `_k`: what `convertLets` makes of the let `r`. -/
def Dot (r x : String) : Prop := x = r ∨ ∃ k : ℕ, x = s!"{r}_{k}"

section
/-- What `convertLets` needs of a relation between the lets in scope and the names it gives them, so that `J` holds of the result, if `B` does. -/
structure Renames (I : Scope → String → Occ → Prop) (Rel : Scope → AMap String → Prop) (B J : String → Occ → Prop) : Prop where
  use : ∀ {s v r n}, Rel s v → I s r (.use n) → J ((v.find r).getD r) (.use n)
  prime : ∀ {s v r n}, Rel s v → I s r (.prime n) → J ((v.find r).getD r) (.prime n)
  binds : ∀ {s v r n x}, Rel s v → I s r (.binds n) → Dot r x → B x (.binds n) → J x (.binds n) ∧ Rel s (v.set r x) ∧ Rel (s.on r n) (v.set r x)

variable {Rel : Scope → AMap String → Prop} {B J : String → Occ → Prop}

mutual
/-- **`convertLets` keeps the names, but for `_k` after the name of a let.** -/
theorem cl (H : Renames I Rel B J) : ∀ (f : G ν) (v : AMap String) (c : AMap Nat) (s : Scope), Sc I s f → Rel s v →
    HasA (fun _ => True) B ((convertLets v f) c).1 → HasA (fun _ => True) J ((convertLets v f) c).1
  | .mk f u, v, c, s, h, hv, hb => by
    have h := sc_mk.1 h
    have fr : ∀ r (c : AMap Nat), Dot r (match c.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)).1 := fun r c => by
      split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    unfold convertLets at hb ⊢
    cases f with
    | TT | FF | eqConst => exact mkA trivial
    | pred r ts => exact mkA ⟨trivial, H.use hv h⟩
    | pred' r ts g => exact mkA ⟨⟨trivial, H.prime hv h.1⟩, cl H g v c s h.2 hv (unA hb).2⟩
    | flet r e vs g k | flet' r e vs g k =>
      have hb := unA hb
      have h1 := H.binds hv h.1 (fr r c) hb.1.2
      first
        | exact mkA ⟨⟨trivial, h1.1⟩, cl H g _ _ s h.2.1 h1.2.1 hb.2.1, cl H k _ _ _ h.2.2 h1.2.2 hb.2.2⟩
        | exact mkA ⟨⟨trivial, h1.1⟩, cl H g _ _ s h.2.1 h1.2.1 hb.2.1, cl H k _ _ s h.2.2 h1.2.1 hb.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact mkA (cl H g v c s h hv (unA hb))
    | and _ fs | or _ fs => exact mkA (clL H fs v c s h hv (unA hb))
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact mkA ⟨cl H g v c s h.1 hv (unA hb).1, cl H k v _ s h.2 hv (unA hb).2⟩
theorem clL (H : Renames I Rel B J) : ∀ (fs : List (G ν)) (v : AMap String) (c : AMap Nat) (s : Scope), ScL I s fs → Rel s v →
    AllA (fun _ => True) B ((convertLetsL v fs) c).1 → AllA (fun _ => True) J ((convertLetsL v fs) c).1
  | [], v, c, s, _, _, _ => by unfold convertLetsL; exact la_nil
  | f :: fs, v, c, s, h, hv, hb => by
    unfold convertLetsL at hb ⊢
    have hb := la_cons.1 hb
    exact la_cons.2 ⟨cl H f v _ s h.1 hv hb.1, clL H fs v c s h.2 hv hb.2⟩
end
end

/-- The names alone. -/
theorem convertLets_names {f : G ν} (hE : ∀ x, E x → E' x) (hL : ∀ r, E r → L r → ∀ x, Dot r x → E' x ∧ L' x) (h : HasN E L f) :
    HasN E' L' ((convertLets [] f).run' []) := by
  refine (hasN_iff.trans hasA_occ).2 (cl (I := fun _ r o => E r ∧ (o.isLet = true → L r)) (Rel := fun _ v => Env (fun x => E' x ∧ L' x) v)
    (B := fun _ _ => True) { use := ?_, prime := ?_, binds := ?_ } f [] [] (fun _ => none) ((hasN_sc _).1 h) (fun _ _ h => by cases h)
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
  · intro s v r n hv h
    refine ⟨?_, fun h => by cases h⟩
    cases e : v.find r with
    | none => exact hE r h.1
    | some x => exact (hv r x e).1
  · intro s v r n hv h
    cases e : v.find r with
    | none => exact ⟨(hL r h.1 (h.2 rfl) r (.inl rfl)).1, fun _ => (hL r h.1 (h.2 rfl) r (.inl rfl)).2⟩
    | some x => exact ⟨(hv r x e).1, fun _ => (hv r x e).2⟩
  · intro s v r n x hv h hx _
    have h1 := hL r h.1 (h.2 rfl) x hx
    exact ⟨⟨h1.1, fun _ => h1.2⟩, env_set hv h1, env_set hv h1⟩

/-! ### `dropDeadRen` -/

theorem keepOnly_len {α β : Type} : ∀ (k : List Bool) (xs : List α) (ys : List β), xs.length = ys.length → (keepOnly k xs).length = (keepOnly k ys).length
  | [], _, _, _ => by simp [keepOnly]
  | _ :: _, [], [], _ => rfl
  | b :: k, x :: xs, y :: ys, h => by
    have := keepOnly_len k xs ys (by simpa using h)
    cases b <;> simp [keepOnly, this]
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp at h

/-- The number of the parameters that are kept, of `n`. -/
def left (k : List Bool) (n : ℕ) : ℕ := (keepOnly k (List.replicate n ())).length

theorem left_len {α : Type} (k : List Bool) (xs : List α) : (keepOnly k xs).length = left k xs.length := keepOnly_len _ _ _ (by simp)

section
/-- What `dropDeadRen` needs of a relation on the lets in scope, so that `J` holds of the result, if `B` does. -/
structure Drops (A : String → Occ → Prop) (Rel : AMap (String × List Bool) → Prop) (B J : String → Occ → Prop) : Prop where
  keeps : ∀ {r o}, A r o → J r o
  use : ∀ {al r n p}, Rel al → A r (.use n) → al.find r = some p → J p.1 (.use (left p.2 n))
  same : ∀ {al r n k}, Rel al → A r (.binds n) → k.length = n → k.all id = true → B r (.binds n) → Rel (al.set r (r, k))
  drop : ∀ {al r n k}, Rel al → A r (.binds n) → k.length = n → B (ddName r) (.binds (left k n)) →
    J (ddName r) (.binds (left k n)) ∧ Rel (al.set r (ddName r, k))

variable {Rel : AMap (String × List Bool) → Prop} {B J : String → Occ → Prop}

mutual
/-- **`dropDeadRen` keeps the names, but for `_dd` after the name of a let.** -/
theorem dd (H : Drops A Rel B J) : ∀ (f : G ν) (al : AMap (String × List Bool)), HasA E A f → Rel al →
    HasA (fun _ => True) B (dropDeadRen al f) → HasA (fun _ => True) J (dropDeadRen al f)
  | .mk f u, al, h, hv, hb => by
    have h := unA h
    unfold dropDeadRen at hb ⊢
    have hb := unA hb
    cases f with
    | TT | FF | eqConst => exact mkA trivial
    | pred r ts =>
      refine mkA ?_
      dsimp only
      split
      · rename_i r' keep e
        refine ⟨trivial, ?_⟩
        have := H.use hv h.2 e
        rwa [← left_len] at this
      · exact ⟨trivial, H.keeps h.2⟩
    | pred' | flet' => exact HasA.mono (mkA h) fun _ _ _ h => H.keeps h
    | flet r e vs g k =>
      have K : ∀ keep : List Bool, keep.length = vs.length → PartsA (fun _ => True) B (if keep.all id = true
          then Form.flet r e vs (dropDeadRen al g) (dropDeadRen (al.set r (r, keep)) k)
          else Form.flet (ddName r) e (keepOnly keep vs) (dropDeadRen al g) (dropDeadRen (al.set r (ddName r, keep)) k)) →
          PartsA (fun _ => True) J (if keep.all id = true
          then Form.flet r e vs (dropDeadRen al g) (dropDeadRen (al.set r (r, keep)) k)
          else Form.flet (ddName r) e (keepOnly keep vs) (dropDeadRen al g) (dropDeadRen (al.set r (ddName r, keep)) k)) := by
        intro keep hk hb
        by_cases ha : keep.all id = true
        · rw [if_pos ha] at hb ⊢
          exact ⟨⟨trivial, H.keeps h.1.2⟩, dd H g al h.2.1 hv hb.2.1, dd H k _ h.2.2 (H.same hv h.1.2 hk ha hb.1.2) hb.2.2⟩
        · rw [if_neg ha] at hb ⊢
          have hb1 := hb.1.2
          rw [left_len] at hb1
          have h1 := H.drop hv h.1.2 hk hb1
          exact ⟨⟨trivial, by rw [left_len]; exact h1.1⟩, dd H g al h.2.1 hv hb.2.1, dd H k _ h.2.2 h1.2 hb.2.2⟩
      exact mkA (K _ (by split <;> simp) hb)
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact mkA (dd H g al h hv hb)
    | and _ fs | or _ fs => exact mkA (ddL H fs al h hv hb)
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact mkA ⟨dd H g al h.1 hv hb.1, dd H k al h.2 hv hb.2⟩
theorem ddL (H : Drops A Rel B J) : ∀ (fs : List (G ν)) (al : AMap (String × List Bool)), AllA E A fs → Rel al →
    AllA (fun _ => True) B (dropDeadRenL al fs) → AllA (fun _ => True) J (dropDeadRenL al fs)
  | [], _, _, _, _ => by unfold dropDeadRenL; exact la_nil
  | f :: fs, al, h, hv, hb => by
    unfold dropDeadRenL at hb ⊢
    have h := la_cons.1 h; have hb := la_cons.1 hb
    exact la_cons.2 ⟨dd H f al h.1 hv hb.1, ddL H fs al h.2 hv hb.2⟩
end
end

/-- The names alone. -/
theorem dropDead_names {f : G ν} (hE : ∀ x, E x → E' x) (hL : ∀ r, E r → L r → (E' r ∧ L' r) ∧ E' (ddName r) ∧ L' (ddName r)) (h : HasN E L f) :
    HasN E' L' (dropDeadRen [] f) := by
  have S : ∀ {al : AMap (String × List Bool)} {r : String} {x : String × List Bool}, (∀ r x, al.find r = some x → E' x.1) → E' x.1 →
      ∀ r' y, (al.set r x).find r' = some y → E' y.1 := by
    intro al r x hv hx r' y e
    rw [amap_find_set] at e
    split at e
    · cases e; exact hx
    · exact hv _ _ e
  exact (hasN_iff.trans hasA_occ).2 (dd (A := fun r o => E r ∧ (o.isLet = true → L r)) (Rel := fun al => ∀ r x, al.find r = some x → E' x.1) (B := fun _ _ => True)
    { keeps := fun h => ⟨hE _ h.1, fun e => (hL _ h.1 (h.2 e)).1.2⟩
      use := fun hv _ e => ⟨hv _ _ e, fun h => by cases h⟩
      same := fun hv h _ _ _ => S hv (hE _ h.1)
      drop := fun hv h _ _ => ⟨⟨(hL _ h.1 (h.2 rfl)).2.1, fun _ => (hL _ h.1 (h.2 rfl)).2.2⟩, S hv (hL _ h.1 (h.2 rfl)).2.1⟩ }
    f [] (hasA_occ.1 (hasN_iff.1 h)) (fun _ _ h => by cases h) ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
end

/-! ### The passes that keep the names -/

theorem ofConst_namesA {b : Bool} : PartsA E A (ofConst b : Form ν Unit) := by cases b <;> trivial

mutual
/-- `cfold` adds no names. -/
theorem cfA (env : AMap Bool) : ∀ (f : G ν), HasA E A f → HasA E A (cfold env f)
  | .mk f u, h => by unfold cfold; exact mkA (cfFA env f (unA h))
theorem cfFA (env : AMap Bool) : ∀ (f : Form ν Unit), PartsA E A f → PartsA E A (cfoldForm env f)
  | .TT, _ | .FF, _ | .eqConst .., _ => by simp only [cfoldForm]; trivial
  | .pred' .., h | .flet' .., h | .agg .., h | .top .., h => by simpa only [cfoldForm] using h
  | .pred r ts, h => by
    simp only [cfoldForm]
    repeat' split
    all_goals first | exact h | trivial
  | .flet r e vs g k, h => by simp only [cfoldForm]; exact ⟨h.1, cfA env g h.2.1, cfA _ k h.2.2⟩
  | .neg g, h => by
    have h1 := cfA env g h
    simp only [cfoldForm]
    split
    · exact ofConst_namesA
    · exact h1
  | .and _ fs, h | .or _ fs, h => by
    have h1 := cfLA env fs h
    simp only [cfoldForm]
    split
    · trivial
    · split
      · trivial
      · rename_i g e
        exact ofFormA ((h1.sub fun g hg => List.mem_of_mem_filter hg) g (by rw [e]; exact .head _))
      · exact h1.sub fun g hg => List.mem_of_mem_filter hg
  | .exists _ g, h | .forall _ g, h | .once _ g, h | .eventually _ g, h => by
    have h1 := cfA env g h
    simp only [cfoldForm]
    split
    · trivial
    · exact h1
  | .imp _ g k, h => by simp only [cfoldForm]; exact ⟨cfA env g h.1, cfA env k h.2⟩
  | .since _ _ g k, h | .until _ _ g k, h => by
    have h1 := cfA env g h.1; have h2 := cfA env k h.2
    simp only [cfoldForm]
    split
    · trivial
    · exact ⟨h1, h2⟩
  | .prev _ g, h | .next _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [cfoldForm]; exact cfA env g h
theorem cfLA (env : AMap Bool) : ∀ (fs : List (G ν)), AllA E A fs → AllA E A (cfoldList env fs)
  | [], _ => by simp only [cfoldList]; exact la_nil
  | f :: fs, h => by simp only [cfoldList]; rw [la_cons] at h ⊢; exact ⟨cfA env f h.1, cfLA env fs h.2⟩
end

mutual
/-- `acPlain` adds no names. -/
theorem apA : ∀ (f : G ν), HasA E A f → HasA E A (acPlain f)
  | .mk f u, h => by
    unfold acPlain
    split
    · exact gacA _ h
    · exact mkA (apFA f (unA h))
theorem apFA : ∀ (f : Form ν Unit), PartsA E A f → PartsA E A (acPlainForm f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h | .pred' .., h | .flet' .., h | .agg .., h | .top .., h => by
    simpa only [acPlainForm] using h
  | .flet _ _ _ g k, h => by simp only [acPlainForm]; exact ⟨h.1, apA g h.2.1, apA k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [acPlainForm]; exact apLA fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [acPlainForm]; exact ⟨apA g h.1, apA k h.2⟩
  | .neg g, h | .exists _ g, h | .forall _ g, h | .prev _ g, h | .next _ g, h | .once _ g, h | .eventually _ g, h
  | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by simp only [acPlainForm]; exact apA g h
theorem apLA : ∀ (fs : List (G ν)), AllA E A fs → AllA E A (acPlainList fs)
  | [], _ => by simp only [acPlainList]; exact la_nil
  | f :: fs, h => by simp only [acPlainList]; rw [la_cons] at h ⊢; exact ⟨apA f h.1, apLA fs h.2⟩
end

mutual
/-- `unrollLet` adds no names. -/
theorem ulA (hA : ∀ r n k, A r (.binds n) → A r (.use k) → A r (.prime k)) (mo ac : Bool) : ∀ (f : G ν) (v : AMap (Bool × List ν × G ν)), HasA E A f → (∀ r x, v.find r = some x → (∃ n, A r (.binds n)) ∧ HasA E A x.2.2) →
    ∀ g, unrollLet mo v f ac = .ok g → HasA E A g
  | .mk f u, v, h, hv, g, e => by
    have h := unA h
    unfold unrollLet at e
    cases f with
    | TT | FF | eqConst => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mkA h
    | pred r ts =>
      have I : ∀ x : Bool × List ν × G ν, v.find r = some x → ∀ g, (do
          let t ← substOf x.2.1 ts
          let b ← subst t x.2.2
          let y ← pure (Form.pred' r ts b)
          pure (F.mk y u) : Except String (G ν)) = .ok g → HasA E A g := by
        intro x hx g e
        obtain ⟨_, -, e⟩ := except_bind_ok e; obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
        cases e'; cases e; exact mkA ⟨⟨h.1, (hv _ _ hx).1.elim fun n hn => hA _ n _ hn h.2⟩, sbA _ _ (hv _ _ hx).2 _ e1⟩
      dsimp only at e
      split at e
      · cases e; exact mkA h
      · exact I _ ‹_› _ e
      · split at e
        · cases e; exact mkA h
        · exact I _ ‹_› _ e
    | pred' | flet' => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'
    | flet r en vs g k =>
      obtain ⟨g1, e1, e'⟩ := except_bind_ok e
      have h1 := ulA hA mo ac g v h.2.1 hv _ e1
      have h2 : HasA E A (if ac = true then acSimplify g1 else g1) := by split; exacts [gacA _ h1, h1]
      dsimp only at e'
      generalize (if ac = true then acSimplify g1 else g1) = g2 at e' h2
      have hs : ∀ b r' x, (v.set r (b, vs.map (·.1), g2)).find r' = some x → (∃ n, A r' (.binds n)) ∧ HasA E A x.2.2 := by
        intro b r' x e
        rw [amap_find_set] at e
        split at e
        · rename_i hr; cases e; exact ⟨(show r = r' by first | simpa using hr | simpa using hr.symm) ▸ ⟨_, h.1.2⟩, h2⟩
        · exact hv _ _ e
      split at e' <;>
      · obtain ⟨_, e2, e'⟩ := except_bind_ok e'; obtain ⟨_, e3, e'⟩ := except_bind_ok e'; cases e3; cases e'
        exact mkA ⟨h.1, h2, ulA hA mo ac k _ h.2.2 (hs _) _ e2⟩
    | agg _ _ _ _ f | top _ _ _ _ f | neg f | «exists» _ f | «forall» _ f | prev _ f | next _ f | once _ f | eventually _ f
    | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mkA (ulA hA mo ac f v h hv _ e1)
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mkA (ulLA hA mo ac fs v h hv _ e1)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      exact mkA ⟨ulA hA mo ac f v h.1 hv _ e1, ulA hA mo ac k v h.2 hv _ e2⟩
theorem ulLA (hA : ∀ r n k, A r (.binds n) → A r (.use k) → A r (.prime k)) (mo ac : Bool) : ∀ (fs : List (G ν)) (v : AMap (Bool × List ν × G ν)), AllA E A fs →
    (∀ r x, v.find r = some x → (∃ n, A r (.binds n)) ∧ HasA E A x.2.2) → ∀ gs, unrollLetL mo v fs ac = .ok gs → AllA E A gs
  | [], _, _, _, gs, e => by unfold unrollLetL at e; cases e; exact la_nil
  | f :: fs, v, h, hv, gs, e => by
    unfold unrollLetL at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [la_cons] at h ⊢; exact ⟨ulA hA mo ac f v h.1 hv _ e1, ulLA hA mo ac fs v h.2 hv _ e2⟩
end

theorem addQA {f : Form ν Unit} (h : PartsA E A f) : ∀ qs : List (Bool × ν), PartsA E A (addQuants f qs)
  | [] => h
  | (true, _) :: qs | (false, _) :: qs => by unfold addQuants; exact mkA (addQA h qs)

/-- `pushQuants` adds no names. -/
theorem pqA : ∀ (k : ℕ) (f : G ν) (qs : List (Bool × ν)), sizeOf f ≤ k → HasA E A f → HasA E A (pushQuants qs f)
  | 0, .mk f u, qs, hk, _ => by simp at hk
  | k + 1, .mk f u, qs, hk, h => by
    have h := unA h
    have rl : ∀ (g : G ν) qs, sizeOf g ≤ k → HasA E A g → HasA E A (addRelevantQuants qs g) := fun g qs hs hg => by
      unfold addRelevantQuants; exact pqA k g _ hs hg
    have rs : ∀ (fs : List (G ν)) qs, sizeOf fs ≤ k → AllA E A fs → AllA E A (fs.attach.map fun ⟨g, _⟩ => addRelevantQuants qs g) := by
      intro fs qs hs hf g hg
      obtain ⟨⟨g0, h0⟩, -, rfl⟩ := List.mem_map.1 hg
      exact rl g0 qs (by have := List.sizeOf_lt_of_mem h0; omega) (hf g0 h0)
    unfold pushQuants
    cases f with
    | TT | FF | eqConst | pred | pred' => exact mkA (addQA h _)
    | flet _ _ _ g l | flet' _ _ _ g l =>
      simp only [F.mk.sizeOf_spec, Form.flet.sizeOf_spec, Form.flet'.sizeOf_spec] at hk
      exact mkA ⟨h.1, pqA k g _ (by omega) h.2.1, pqA k l _ (by omega) h.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | next _ g | eventually _ g | always _ g =>
      simp only [F.mk.sizeOf_spec, Form.agg.sizeOf_spec, Form.top.sizeOf_spec, Form.next.sizeOf_spec, Form.eventually.sizeOf_spec,
        Form.always.sizeOf_spec] at hk
      refine mkA (addQA ?_ _); exact pqA k g _ (by omega) h
    | neg g | type g _ | label _ g =>
      simp only [F.mk.sizeOf_spec, Form.neg.sizeOf_spec, Form.type.sizeOf_spec, Form.label.sizeOf_spec] at hk
      exact mkA (pqA k g _ (by omega) h)
    | «exists» _ g | «forall» _ g =>
      simp only [F.mk.sizeOf_spec, Form.exists.sizeOf_spec, Form.forall.sizeOf_spec] at hk
      exact mkA (ofFormA (pqA k g _ (by omega) h))
    | prev _ g | once _ g | historically _ g =>
      simp only [F.mk.sizeOf_spec, Form.prev.sizeOf_spec, Form.once.sizeOf_spec, Form.historically.sizeOf_spec] at hk
      refine mkA (addQA ?_ _); exact rl g _ (by omega) h
    | and _ fs | or _ fs =>
      simp only [F.mk.sizeOf_spec, Form.and.sizeOf_spec, Form.or.sizeOf_spec] at hk
      refine mkA (addQA ?_ _); exact rs fs _ (by omega) h
    | imp _ g l =>
      simp only [F.mk.sizeOf_spec, Form.imp.sizeOf_spec] at hk
      refine mkA (addQA ?_ _); exact ⟨rl g _ (by omega) h.1, rl l _ (by omega) h.2⟩
    | since _ _ g l | «until» _ _ g l =>
      simp only [F.mk.sizeOf_spec, Form.since.sizeOf_spec, Form.until.sizeOf_spec] at hk
      refine mkA (addQA ?_ _); exact ⟨pqA k g _ (by omega) h.1, pqA k l _ (by omega) h.2⟩

mutual
/-- `pushInst` adds no names. -/
theorem piA : ∀ (f : G ν), HasA E A f → HasA E A (pushInst f)
  | .mk f u, h => by unfold pushInst; exact mkA (piFA f (unA h))
theorem piFA : ∀ (f : Form ν Unit), PartsA E A f → PartsA E A (pushInstForm f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [pushInstForm] using h
  | .pred' _ _ g, h => by simp only [pushInstForm]; exact ⟨h.1, pqA _ _ _ le_rfl (piA g h.2)⟩
  | .flet _ _ _ g k, h | .flet' _ _ _ g k, h => by simp only [pushInstForm]; exact ⟨h.1, piA g h.2.1, piA k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [pushInstForm]; exact piLA fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [pushInstForm]; exact ⟨piA g h.1, piA k h.2⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h | .neg g, h | .exists _ g, h | .forall _ g, h | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [pushInstForm]; exact piA g h
theorem piLA : ∀ (fs : List (G ν)), AllA E A fs → AllA E A (pushInstList fs)
  | [], _ => by simp only [pushInstList]; exact la_nil
  | f :: fs, h => by simp only [pushInstList]; rw [la_cons] at h ⊢; exact ⟨piA f h.1, piLA fs h.2⟩
end

theorem fsa {f g : G ν} (hf : HasA E A f) (hg : HasA E A g) : HasA E A (fixSA f g) := by
  have O : HasA E A (dummy (.once Interval.full g)) := mkA hg
  have X : HasA E A (dummy (.and .N [dummy (.neg f), dummy (.neg g), dummy (.prev Interval.full (dummy (.once Interval.full g)))])) :=
    mkA (la_cons.2 ⟨mkA hf, la_cons.2 ⟨mkA hg, la_cons.2 ⟨mkA O, la_nil⟩⟩⟩)
  unfold fixSA
  exact mkA (la_cons.2 ⟨O, la_cons.2 ⟨mkA (show HasA E A (dummy (.since ..)) from mkA ⟨mkA (la_cons.2 ⟨mkA hg, la_cons.2 ⟨mkA (show HasA E A _ from mkA X), la_nil⟩⟩), X⟩), la_nil⟩⟩)

mutual
/-- `fixS` adds no names. -/
theorem fsPA : ∀ (f : G ν), HasA E A f → HasA E A (fixS f)
  | .mk f u, h => by
    have h := unA h
    unfold fixS
    cases f with
    | TT | FF | eqConst | pred => exact mkA h
    | pred' _ _ g => exact mkA ⟨h.1, fsPA g h.2⟩
    | flet _ _ _ g k | flet' _ _ _ g k => exact mkA ⟨h.1, fsPA g h.2.1, fsPA k h.2.2⟩
    | since _ _ g k =>
      have h1 := fsPA g h.1; have h2 := fsPA k h.2
      dsimp only
      split
      · exact fsa h1 h2
      · split
        · exact mkA ⟨mkA (la_cons.2 ⟨h1, la_cons.2 ⟨mkA (show HasA E A _ from mkA h2), la_nil⟩⟩), h2⟩
        · exact mkA ⟨h1, h2⟩
    | and _ gs | or _ gs => exact mkA (fsLA gs h)
    | imp _ g k | «until» _ _ g k => exact mkA ⟨fsPA g h.1, fsPA k h.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact mkA (fsPA g h)
theorem fsLA : ∀ (gs : List (G ν)), AllA E A gs → AllA E A (fixSL gs)
  | [], _ => by unfold fixSL; exact la_nil
  | f :: gs, h => by unfold fixSL; rw [la_cons] at h ⊢; exact ⟨fsPA f h.1, fsLA gs h.2⟩
end

mutual
/-- `inl` adds no names. -/
theorem ilA : ∀ (f : G ν), HasA E A f → HasA E A (F.inl f)
  | .mk f u, h => by unfold F.inl; exact mkA (ilFA f (unA h))
theorem ilFA : ∀ (f : Form ν Unit), PartsA E A f → PartsA E A (Form.inl f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [Form.inl] using h
  | .pred' _ _ g, h => by simp only [Form.inl]; exact ofFormA (ilA g h.2)
  | .flet' _ _ _ _ k, h => by simp only [Form.inl]; exact ofFormA (ilA k h.2.2)
  | .flet _ _ _ g k, h => by simp only [Form.inl]; exact ⟨h.1, ilA g h.2.1, ilA k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [Form.inl]; exact ilLA fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [Form.inl]; exact ⟨ilA g h.1, ilA k h.2⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h | .neg g, h | .exists _ g, h | .forall _ g, h | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [Form.inl]; exact ilA g h
theorem ilLA : ∀ (fs : List (G ν)), AllA E A fs → AllA E A (F.inlList fs)
  | [], _ => by unfold F.inlList; exact la_nil
  | f :: fs, h => by unfold F.inlList; rw [la_cons] at h ⊢; exact ⟨ilA f h.1, ilLA fs h.2⟩
end

/-! The same for the names alone -/

theorem cf (env : AMap Bool) (f : G ν) (h : HasN E L f) : HasN E L (cfold env f) := hasN_iff.2 (cfA env f (hasN_iff.1 h))
theorem ap (f : G ν) (h : HasN E L f) : HasN E L (acPlain f) := hasN_iff.2 (apA f (hasN_iff.1 h))
theorem ul (mo ac : Bool) (f : G ν) (v : AMap (Bool × List ν × G ν)) (h : HasN E L f) (hv : ∀ r x, v.find r = some x → L r ∧ HasN E L x.2.2)
    (g : G ν) (e : unrollLet mo v f ac = .ok g) : HasN E L g :=
  hasN_iff.2 (ulA (fun _ _ _ h _ _ => h rfl) mo ac f v (hasN_iff.1 h) (fun r x h => ⟨⟨0, fun _ => (hv r x h).1⟩, hasN_iff.1 (hv r x h).2⟩) g e)
theorem pq (k : ℕ) (f : G ν) (qs : List (Bool × ν)) (hk : sizeOf f ≤ k) (h : HasN E L f) : HasN E L (pushQuants qs f) :=
  hasN_iff.2 (pqA k f qs hk (hasN_iff.1 h))
theorem pi (f : G ν) (h : HasN E L f) : HasN E L (pushInst f) := hasN_iff.2 (piA f (hasN_iff.1 h))
theorem fs (f : G ν) (h : HasN E L f) : HasN E L (fixS f) := hasN_iff.2 (fsPA f (hasN_iff.1 h))
theorem il (f : G ν) (h : HasN E L f) : HasN E L (F.inl f) := hasN_iff.2 (ilA f (hasN_iff.1 h))

/-! ### All of them -/

/-- What the front end's passes make of the let `r`: `r`, or `r` with `_k`, with `_dd` or with both. -/
def Of (r x : String) : Prop := ∃ y, Dot r y ∧ (x = y ∨ x = ddName y)

/-- **The names in the formula that `pullLets` reads**, in the verified mode (`drop = false`): those of the formula, and `Of r` for
    a let `r` of it (`lNames`). Its lets are such ones. -/
theorem front_names {fs : Bool} {f f2 f5 : G ν} (h2 : convertVars (pushNegs true f) = .ok f2)
    (h5 : unrollLet true [] (vsimp false (dropDead false ((convertLets [] f2).run' []))) false = .ok f5) :
    let g := F.inl (fixIf fs (simpIf false (pushQ false f5)))
    (∀ x ∈ fNames g, x ∈ fNames f ∨ ∃ r ∈ lNames f, Of r x) ∧ ∀ x ∈ lNames g, ∃ r ∈ lNames f, Of r x := by
  intro g
  let E1 : String → Prop := fun x => x ∈ fNames f ∨ ∃ r ∈ lNames f, Dot r x
  let L1 : String → Prop := fun x => ∃ r ∈ lNames f, Dot r x
  let L2 : String → Prop := fun x => ∃ r ∈ lNames f, Of r x
  let E2 : String → Prop := fun x => x ∈ fNames f ∨ L2 x
  have a0 : HasN (· ∈ fNames f) (· ∈ lNames f) f := ⟨fun _ h => h, fun _ h => h⟩
  have a2 := convertVars_names (gpn true f a0) h2
  have a3 : HasN E1 L1 ((convertLets [] f2).run' []) :=
    convertLets_names (fun x h => .inl h) (fun r _ hr x h => ⟨.inr ⟨r, hr, h⟩, r, hr, h⟩) a2
  have a4 : HasN E2 L2 (dropDead false ((convertLets [] f2).run' [])) :=
    dropDead_names (fun x h => h.imp_right fun ⟨r, hr, h⟩ => ⟨r, hr, x, h, .inl rfl⟩)
      (fun x _ ⟨r, hr, h⟩ => ⟨⟨.inr ⟨r, hr, x, h, .inl rfl⟩, r, hr, x, h, .inl rfl⟩, .inr ⟨r, hr, x, h, .inr rfl⟩, r, hr, x, h, .inr rfl⟩) a3
  have a5 := ul true false _ [] (ap _ (cf [] _ a4)) (fun _ _ e => by cases e) _ h5
  have a6 : HasN E2 L2 (fixIf fs (simpIf false (pushQ false f5))) := by
    have : HasN E2 L2 (simpIf false (pushQ false f5)) := pi _ (pq _ _ _ le_rfl a5)
    unfold fixIf; split
    · exact FrontNames.fs _ this
    · exact this
  exact il _ a6
end EnfflashVerified.FrontNames
#print axioms EnfflashVerified.FrontNames.front_names
