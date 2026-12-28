import Proof.New.Checks.OwnVars
import Proof.New.TypeNames

/-! **The typing keeps the variables' names** (`typeFormula_own`), so no variable of `typedCopy`'s result has a name of the
compiler (`typedCopy_own`), nor of what the second `convertVars` makes of it (`OwnVars.convertVars_keep`). -/

namespace EnfflashVerified.OwnVars
open Efc FrontNames Front TypeNames Bridge

section
variable {ε α β : Type}
theorem mapM_all {P : β → Prop} {k : α → Except ε β} : ∀ {xs : List α} {ys : List β}, xs.mapM k = .ok ys → (∀ x ∈ xs, ∀ y, k x = .ok y → P y) →
    ∀ y ∈ ys, P y
  | [], ys, e, _ => by cases e; simp
  | x :: xs, ys, e, h => by
    rw [List.mapM_cons] at e
    obtain ⟨y, h1, e⟩ := ok_bind.1 e
    obtain ⟨zs, h3, e⟩ := ok_bind.1 e
    cases e
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h x (by simp) _ h1
    · exact mapM_all h3 (fun x hx => h x (by simp [hx])) z hz
end

open Typing

theorem cvar {c : Ctxt} {x : String} {y : TVar} (h : G x) (e : convertVar c x = .ok y) : G y := by
  unfold convertVar at e
  split at e
  · cases e; exact h
  · split at e
    · cases e; exact h
    · cases e

mutual
theorem cterm {c : Ctxt} : ∀ (t : Efc.Term String) {u : Efc.Term TVar}, (∀ x ∈ Term.allVars t, G x) → convert c t = .ok u → ∀ x ∈ Term.allVars u, G x
  | .var x, u, h, e => by
    rw [convert] at e
    obtain ⟨y, h1, rfl⟩ := Enf.except_map_ok e
    intro z hz; rw [Term.allVars, List.mem_singleton] at hz; subst hz
    exact cvar (h x (by simp [Term.allVars])) h1
  | .const d, u, h, e => by rw [convert] at e; cases e; simp [Term.allVars]
  | .app f ts, u, h, e => by
    rw [convert] at e
    obtain ⟨y, h1, rfl⟩ := Enf.except_map_ok e
    intro z hz; rw [Term.allVars] at hz h; exact cterms ts h h1 z hz
theorem cterms {c : Ctxt} : ∀ (ts : List (Efc.Term String)) {us : List (Efc.Term TVar)}, (∀ x ∈ Term.allVarsL ts, G x) → convertL c ts = .ok us →
    ∀ x ∈ Term.allVarsL us, G x
  | [], u, h, e => by rw [convertL] at e; cases e; simp [Term.allVarsL]
  | t :: ts, u, h, e => by
    rw [convertL] at e
    obtain ⟨a, h1, e⟩ := ok_bind.1 e; obtain ⟨b, h2, e⟩ := ok_bind.1 e; cases e
    rw [Term.allVarsL] at h
    intro z hz; rw [Term.allVarsL] at hz
    exact (List.mem_append.1 hz).elim (cterm t (fun x hx => h x (List.mem_append_left _ hx)) h1 z)
      (cterms ts (fun x hx => h x (List.mem_append_right _ hx)) h2 z)
end

/-- All the variables have good names. -/
abbrev A {ν : Type} [VarLike ν] (l : List ν) : Prop := ∀ x ∈ l, G x

theorem A.app {ν : Type} [VarLike ν] {a b : List ν} : A (a ++ b) ↔ A a ∧ A b := by
  simp only [A, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩, fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
theorem A.cons {ν : Type} [VarLike ν] {x : ν} {b : List ν} : A (x :: b) ↔ G x ∧ A b := by simp [A]
theorem A.zip {s : List String} (h : A s) (ts : List Ty) : A (s.zip ts : List TVar) := fun p hp => h p.1 (List.of_mem_zip hp).1

mutual
theorem tv (sg : Efc.Sig) : ∀ (f : Formula) (lt : LetTypes) (c : Ctxt), A (F.allVars f) → ∀ r, ofFormula sg lt c f = .ok r → A (F.allVars r.2)
  | .mk f u, lt, c, h, r, e => by
    unfold ofFormula at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    rw [F.allVars] at h; show A (F.allVars (Efc.mk _)); rw [Efc.mk, F.allVars]; exact tvF sg f lt c h a e1
theorem tvF (sg : Efc.Sig) : ∀ (f : Form String Unit) (lt : LetTypes) (c : Ctxt), A (Form.allVars f) → ∀ r, ofForm sg lt c f = .ok r →
    A (Form.allVars r.2)
  | .TT, lt, c, h, r, e | .FF, lt, c, h, r, e => by unfold ofForm at e; cases e; simp [A, Form.allVars]
  | .eqConst t _, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars] at h
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars]; exact cterm t h h1
  | .pred p ts, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars] at h
    split at e
    · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
      dsimp only; rw [Form.allVars]; exact cterms ts h h1
    · obtain ⟨x, -, e⟩ := ok_bind.1 e; obtain ⟨q, -, e⟩ := ok_bind.1 e
      dsimp only at e
      split at e
      · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
        dsimp only; rw [Form.allVars]; exact cterms ts h h1
      · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
        dsimp only; rw [Form.allVars, Term.allVars]; exact cterms ts h h1
  | .pred' p ts g, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars, A.app] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars, A.app]; exact ⟨cterms ts h.1 h1, tv sg g lt c h.2 a e1⟩
  | .flet n en vs g k, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars, A.app, A.app] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨vt, -, e⟩ := ok_bind.1 e
    dsimp only at e
    split at e
    · obtain ⟨_, e2, -⟩ := ok_bind.1 e; cases e2
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; obtain ⟨vs', h1, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars, A.app, A.app]
    refine ⟨⟨fun x hx => ?_, tv sg g lt c h.1.2 a e1⟩, tv sg k _ _ h.2 b e2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    refine mapM_all (P := fun p => G p.1) h1 (fun q hq y hy => ?_) p hp
    have hq : G q.1 := h.1.1 _ (List.mem_map_of_mem hq)
    obtain ⟨v, tt⟩ := q
    cases tt with
    | none => obtain ⟨z, h2, hy⟩ := ok_bind.1 hy; cases hy; exact cvar hq h2
    | some tt => cases hy; exact hq
  | .flet' n en vs g k, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars, A.app, A.app] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; obtain ⟨vs', h1, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars, A.app, A.app]
    refine ⟨⟨fun x hx => ?_, tv sg g lt c h.1.2 a e1⟩, tv sg k _ _ h.2 b e2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    refine mapM_all (P := fun p => G p.1) h1 (fun q hq y hy => ?_) p hp
    obtain ⟨z, h2, hy⟩ := ok_bind.1 hy; cases hy; exact cvar (h.1.1 _ (List.mem_map_of_mem hq)) h2
  | .agg s _ t ys g, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars, A.app, A.app, A.cons] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e
    obtain ⟨_, h2, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars, A.app, A.app, A.cons]
    exact ⟨⟨⟨h.1.1.1, cterm t h.1.1.2 h1⟩, mapM_all h2 fun x hx y hy => cvar (h.1.2 x hx) hy⟩, tv sg g lt c h.2 a e1⟩
  | .top ss _ ts ys g, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars, A.app, A.app, A.app] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e
    dsimp only at e
    split at e
    · obtain ⟨_, e2, -⟩ := ok_bind.1 e; cases e2
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; obtain ⟨_, h2, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars, A.app, A.app, A.app]
    exact ⟨⟨⟨A.zip h.1.1.1 _, cterms ts h.1.1.2 h1⟩, mapM_all h2 fun x hx y hy => cvar (h.1.2 x hx) hy⟩, tv sg g lt c h.2 a e1⟩
  | .exists _ g, lt, c, h, r, e | .forall _ g, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars, A.cons] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars, A.cons]; exact ⟨cvar h.1 h1, tv sg g lt c h.2 a e1⟩
  | .neg g, lt, c, h, r, e | .prev _ g, lt, c, h, r, e | .next _ g, lt, c, h, r, e | .once _ g, lt, c, h, r, e
  | .eventually _ g, lt, c, h, r, e | .historically _ g, lt, c, h, r, e | .always _ g, lt, c, h, r, e
  | .type g _, lt, c, h, r, e | .label _ g, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars]; exact tv sg g lt c h a e1
  | .and _ fs, lt, c, h, r, e | .or _ fs, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars]; exact tvL sg fs lt c h a e1
  | .imp _ g k, lt, c, h, r, e | .since _ _ g k, lt, c, h, r, e | .until _ _ g k, lt, c, h, r, e => by
    unfold ofForm at e; rw [Form.allVars, A.app] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [Form.allVars, A.app]; exact ⟨tv sg g lt c h.1 a e1, tv sg k lt _ h.2 b e2⟩
theorem tvL (sg : Efc.Sig) : ∀ (fs : List Formula) (lt : LetTypes) (c : Ctxt), A (F.allVarsL fs) → ∀ r, ofFormulas sg lt c fs = .ok r →
    A (F.allVarsL r.2)
  | [], lt, c, h, r, e => by unfold ofFormulas at e; cases e; simp [A, F.allVarsL]
  | f :: fs, lt, c, h, r, e => by
    unfold ofFormulas at e; rw [F.allVarsL, A.app] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; cases e
    dsimp only; rw [F.allVarsL, A.app]; exact ⟨tv sg f lt c h.1 a e1, tvL sg fs lt _ h.2 b e2⟩
end

theorem typeFormula_own {sg : Efc.Sig} {f : Formula} {g : TyFormula} (h : GF f) (e : typeFormula sg f = .ok g) : GF g := by
  have key : ∀ {c r}, Typing.ofFormula sg [] c f = .ok r → GF r.2 := fun {c r} e1 => tv sg f [] c h r e1
  unfold typeFormula at e
  split at e
  · rename_i e1; cases e; exact key e1
  · split at e
    · cases e
    · split at e
      · rename_i e1; cases e; exact key e1
      · cases e

/-- **No variable of the typed copy has a name of the compiler** (`_start`, `_held`, `_ep…`, `_h0`, …). -/
theorem typedCopy_own {sg : Efc.Sig} {f : Formula} {g : TyFormula} (hf : fv f = []) (hl : LetsClosed f) (e : typedCopy sg f = .ok g) : GF g := by
  unfold typedCopy at e
  split at e
  · rename_i e1; cases e
    obtain ⟨f', h1, h2⟩ := Enf.except_bind_ok e1
    exact typeFormula_own (convertVars_own hf hl h1) h2
  · split at e
    · rename_i e1; cases e
      obtain ⟨f', h1, h2⟩ := Enf.except_bind_ok e1
      exact typeFormula_own (convertVarsOwn_own hf hl h1) h2
    · cases e

#print axioms typedCopy_own

end EnfflashVerified.OwnVars
