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

variable {ν : Type} [VarLike ν] {E L : String → Prop} {A : String → Option ℕ → Prop}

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

mutual
/-- `convertVars` keeps the names. -/
theorem cv : ∀ (f : G ν), HasN E L f → Res (HasN E L) (Convert.aux f)
  | .mk f u, h => by rw [Convert.aux]; exact res_bind (cvF f (un h)) fun _ h => res_pure (mk' h)
theorem cvF : ∀ (f : Form ν Unit), PartsN E L f → Res (PartsN E L) (Convert.auxF f)
  | .TT, h | .FF, h => by rw [Convert.auxF]; exact res_pure h
  | .eqConst .., h | .pred .., h => by rw [Convert.auxF]; exact res_bind res_true fun _ _ => res_pure h
  | .pred' _ _ g, h => by rw [Convert.auxF]; exact res_bind res_true fun _ _ => res_bind (cv g h.2) fun _ h' => res_pure ⟨h.1, h'⟩
  | .flet _ _ _ g k, h | .flet' _ _ _ g k, h => by
    rw [Convert.auxF]
    refine res_bind res_true fun st _ => ?_
    refine res_bind (Q := fun p => HasN E L p.1) ?_ fun p hp => ?_
    · intro s a s' e
      obtain ⟨⟨g', s1⟩, h1, h2⟩ := except_bind_ok e
      cases h2; exact cv g h.2.1 _ _ _ h1
    · exact res_bind res_true fun _ _ => res_bind (cv k h.2.2) fun _ h' => res_pure ⟨h.1, hp, h'⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind (cv g h) fun _ h' =>
      res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_pure h'
  | .neg g, h | .prev _ g, h | .next _ g, h | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h
  | .type g _, h | .label _ g, h => by rw [Convert.auxF]; exact res_map (cv g h) fun _ h => h
  | .and _ fs, h | .or _ fs, h => by rw [Convert.auxF]; exact res_map (cvL fs h) fun _ h => h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by
    rw [Convert.auxF]; exact res_bind (cv g h.1) fun _ h1 => res_bind (cv k h.2) fun _ h2 => res_pure ⟨h1, h2⟩
  | .exists _ g, h | .forall _ g, h => by
    rw [Convert.auxF]
    exact res_bind res_true fun _ _ => res_bind res_true fun _ _ => res_bind (cv g h) fun _ h' => res_bind res_true fun _ _ => res_pure h'
theorem cvL : ∀ (fs : List (G ν)), AllN E L fs → Res (AllN E L) (Convert.auxL fs)
  | [], _ => by rw [Convert.auxL]; exact res_pure gl_nil
  | f :: fs, h => by
    rw [Convert.auxL]; rw [gl_cons] at h
    exact res_bind (cvL fs h.2) fun _ h1 => res_bind (cv f h.1) fun _ h2 => res_pure (gl_cons.2 ⟨h2, h1⟩)
end

theorem convertVars_names {f g : G ν} (h : HasN E L f) (e : convertVars f = .ok g) : HasN E L g := by
  unfold convertVars at e
  obtain ⟨⟨a, s⟩, h1, h2⟩ := except_map_ok (show Except.map Prod.fst _ = _ from e)
  cases h2; exact cv f h _ _ _ h1

theorem convertVarsOwn_names {f g : G ν} (h : HasN E L f) (e : convertVarsOwn f = .ok g) : HasN E L g := by
  unfold convertVarsOwn at e
  obtain ⟨⟨a, s⟩, h1, h2⟩ := except_map_ok (show Except.map Prod.fst _ = _ from e)
  cases h2; exact cv f h _ _ _ h1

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

mutual
/-- **`convertLets` keeps the names, but for `_k` after the name of a let.** -/
theorem cl (hE : ∀ x, E x → E' x) (hL : ∀ r, E r → L r → (E' r ∧ L' r) ∧ ∀ k : ℕ, E' s!"{r}_{k}" ∧ L' s!"{r}_{k}") :
    ∀ (f : G ν) (v : AMap String) (s : AMap Nat), HasN E L f → Env (fun x => E' x ∧ L' x) v → HasN E' L' ((convertLets v f) s).1
  | .mk f u, v, s, h, hv => by
    have h := un h
    have R : ∀ r, E r → E' ((v.find r).getD r) := fun r hr => by
      cases e : v.find r with
      | none => exact hE r hr
      | some x => exact (hv r x e).1
    have fr : ∀ r, E r → L r → ∀ s : AMap Nat, (E' (match s.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)).1 ∧
        L' (match s.find r with | some k => (s!"{r}_{k + 1}", k + 1) | none => (r, 0)).1) := fun r h1 h2 s => by
      split
      · exact (hL r h1 h2).2 _
      · exact (hL r h1 h2).1
    unfold convertLets
    cases f with
    | TT | FF | eqConst => exact mk' trivial
    | pred r ts => exact mk' (R r h)
    | pred' r ts g =>
      refine mk' ⟨?_, cl hE hL g v s h.2 hv⟩
      cases e : v.find r with
      | none => exact (hL r h.1.1 h.1.2).1
      | some x => exact hv r x e
    | flet r e vs g k | flet' r e vs g k =>
      have h1 := fr r h.1.1 h.1.2 s
      exact mk' ⟨h1, cl hE hL g _ _ h.2.1 (env_set hv h1), cl hE hL k _ _ h.2.2 (env_set hv h1)⟩
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact mk' (cl hE hL g v s h hv)
    | and _ fs | or _ fs => exact mk' (clL hE hL fs v s h hv)
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact mk' ⟨cl hE hL g v s h.1 hv, cl hE hL k v _ h.2 hv⟩
theorem clL (hE : ∀ x, E x → E' x) (hL : ∀ r, E r → L r → (E' r ∧ L' r) ∧ ∀ k : ℕ, E' s!"{r}_{k}" ∧ L' s!"{r}_{k}") :
    ∀ (fs : List (G ν)) (v : AMap String) (s : AMap Nat), AllN E L fs → Env (fun x => E' x ∧ L' x) v → AllN E' L' ((convertLetsL v fs) s).1
  | [], v, s, _, _ => by unfold convertLetsL; exact gl_nil
  | f :: fs, v, s, h, hv => by
    unfold convertLetsL; rw [gl_cons] at h
    exact gl_cons.2 ⟨cl hE hL f v _ h.1 hv, clL hE hL fs v s h.2 hv⟩
end

/-! ### `dropDeadRen` -/

mutual
/-- **`dropDeadRen` keeps the names, but for `_dd` after the name of a let.** -/
theorem dd (hE : ∀ x, E x → E' x) (hL : ∀ r, E r → L r → (E' r ∧ L' r) ∧ E' (ddName r) ∧ L' (ddName r)) :
    ∀ (f : G ν) (al : AMap (String × List Bool)), HasN E L f → (∀ r x, al.find r = some x → E' x.1) →
      HasN E' L' (dropDeadRen al f)
  | .mk f u, al, h, hv => by
    have h := un h
    have S : ∀ r (x : String × List Bool), E' x.1 → ∀ r' y, (al.set r x).find r' = some y → E' y.1 := by
      intro r x hx r' y e
      rw [amap_find_set] at e
      split at e
      · cases e; exact hx
      · exact hv _ _ e
    unfold dropDeadRen
    cases f with
    | TT | FF | eqConst => exact mk' trivial
    | pred r ts =>
      refine mk' ?_
      dsimp only
      split
      · exact hv _ _ ‹_›
      · exact hE r h
    | pred' | flet' => exact HasN.mono (mk' h) hE fun r h1 h2 => (hL r h1 h2).1.2
    | flet r e vs g k =>
      have h1 := hL r h.1.1 h.1.2
      have K : ∀ keep : List Bool, PartsN E' L' (if keep.all id = true
          then Form.flet r e vs (dropDeadRen al g) (dropDeadRen (al.set r (r, keep)) k)
          else Form.flet (ddName r) e (keepOnly keep vs) (dropDeadRen al g) (dropDeadRen (al.set r (ddName r, keep)) k)) := by
        intro keep
        split
        · exact ⟨h1.1, dd hE hL g al h.2.1 hv, dd hE hL k _ h.2.2 (S r _ h1.1.1)⟩
        · exact ⟨h1.2, dd hE hL g al h.2.1 hv, dd hE hL k _ h.2.2 (S r _ h1.2.1)⟩
      exact mk' (K _)
    | agg _ _ _ _ g | top _ _ _ _ g | neg g | «exists» _ g | «forall» _ g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g =>
      exact mk' (dd hE hL g al h hv)
    | and _ fs | or _ fs => exact mk' (ddL hE hL fs al h hv)
    | imp _ g k | since _ _ g k | «until» _ _ g k =>
      exact mk' ⟨dd hE hL g al h.1 hv, dd hE hL k al h.2 hv⟩
theorem ddL (hE : ∀ x, E x → E' x) (hL : ∀ r, E r → L r → (E' r ∧ L' r) ∧ E' (ddName r) ∧ L' (ddName r)) :
    ∀ (fs : List (G ν)) (al : AMap (String × List Bool)), AllN E L fs → (∀ r x, al.find r = some x → E' x.1) →
      AllN E' L' (dropDeadRenL al fs)
  | [], _, _, _ => by unfold dropDeadRenL; exact gl_nil
  | f :: fs, al, h, hv => by
    unfold dropDeadRenL; rw [gl_cons] at h ⊢
    exact ⟨dd hE hL f al h.1 hv, ddL hE hL fs al h.2 hv⟩
end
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
theorem ulA (hA : ∀ r n, A r (some n) → A r none) (mo ac : Bool) : ∀ (f : G ν) (v : AMap (Bool × List ν × G ν)), HasA E A f → (∀ r x, v.find r = some x → A r none ∧ HasA E A x.2.2) →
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
        cases e'; cases e; exact mkA ⟨⟨h, (hv _ _ hx).1⟩, sbA _ _ (hv _ _ hx).2 _ e1⟩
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
      have hs : ∀ b r' x, (v.set r (b, vs.map (·.1), g2)).find r' = some x → A r' none ∧ HasA E A x.2.2 := by
        intro b r' x e
        rw [amap_find_set] at e
        split at e
        · rename_i hr; cases e; exact ⟨(show r = r' by first | simpa using hr | simpa using hr.symm) ▸ hA _ _ h.1.2, h2⟩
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
theorem ulLA (hA : ∀ r n, A r (some n) → A r none) (mo ac : Bool) : ∀ (fs : List (G ν)) (v : AMap (Bool × List ν × G ν)), AllA E A fs →
    (∀ r x, v.find r = some x → A r none ∧ HasA E A x.2.2) → ∀ gs, unrollLetL mo v fs ac = .ok gs → AllA E A gs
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
  hasN_iff.2 (ulA (fun _ _ h => h) mo ac f v (hasN_iff.1 h) (fun r x h => (hv r x h).imp_right hasN_iff.1) g e)
theorem pq (k : ℕ) (f : G ν) (qs : List (Bool × ν)) (hk : sizeOf f ≤ k) (h : HasN E L f) : HasN E L (pushQuants qs f) :=
  hasN_iff.2 (pqA k f qs hk (hasN_iff.1 h))
theorem pi (f : G ν) (h : HasN E L f) : HasN E L (pushInst f) := hasN_iff.2 (piA f (hasN_iff.1 h))
theorem fs (f : G ν) (h : HasN E L f) : HasN E L (fixS f) := hasN_iff.2 (fsPA f (hasN_iff.1 h))
theorem il (f : G ν) (h : HasN E L f) : HasN E L (F.inl f) := hasN_iff.2 (ilA f (hasN_iff.1 h))

/-! ### All of them -/

/-- `r`, or `r` with `_k`: what `convertLets` makes of the let `r`. -/
def Dot (r x : String) : Prop := x = r ∨ ∃ k : ℕ, x = s!"{r}_{k}"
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
    cl (fun x h => .inl h) (fun r _ hr => ⟨⟨.inr ⟨r, hr, .inl rfl⟩, r, hr, .inl rfl⟩, fun k => ⟨.inr ⟨r, hr, .inr ⟨k, rfl⟩⟩, r, hr, .inr ⟨k, rfl⟩⟩⟩)
      f2 [] [] a2 fun _ _ e => by cases e
  have a4 : HasN E2 L2 (dropDead false ((convertLets [] f2).run' [])) :=
    dd (fun x h => h.imp_right fun ⟨r, hr, h⟩ => ⟨r, hr, x, h, .inl rfl⟩)
      (fun x _ ⟨r, hr, h⟩ => ⟨⟨.inr ⟨r, hr, x, h, .inl rfl⟩, r, hr, x, h, .inl rfl⟩, .inr ⟨r, hr, x, h, .inr rfl⟩, r, hr, x, h, .inr rfl⟩)
      _ [] a3 fun _ _ e => by cases e
  have a5 := ul true false _ [] (ap _ (cf [] _ a4)) (fun _ _ e => by cases e) _ h5
  have a6 : HasN E2 L2 (fixIf fs (simpIf false (pushQ false f5))) := by
    have : HasN E2 L2 (simpIf false (pushQ false f5)) := pi _ (pq _ _ _ le_rfl a5)
    unfold fixIf; split
    · exact FrontNames.fs _ this
    · exact this
  exact il _ a6
end EnfflashVerified.FrontNames
#print axioms EnfflashVerified.FrontNames.front_names
