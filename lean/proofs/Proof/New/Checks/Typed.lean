import Proof.New.Checks.OwnTyped
import Proof.New.Checks.OneType

/-! **The typing keeps the LETs well-formed** (`typedCopy_keeps`): the typed copy of a closed formula with well-formed LETs is closed, has
well-formed LETs with the same names, and no new name. -/

namespace EnfflashVerified.Typed
open Efc Front Alike OwnVars Passes Bridge Typing

theorem cvar1 {c : Ctxt} {x : String} {y : TVar} (e : convertVar c x = .ok y) : y.1 = x := by
  unfold convertVar at e
  split at e
  · cases e; rfl
  · split at e
    · cases e; rfl
    · cases e

mutual
/-- The names in a term stay. -/
theorem term1 {c : Ctxt} : ∀ (t : Efc.Term String) {u : Efc.Term TVar}, convert c t = .ok u → Term.mapV Prod.fst u = t
  | .var x, u, e => by
    rw [convert] at e; obtain ⟨y, h1, rfl⟩ := Enf.except_map_ok e
    rw [Term.mapV, cvar1 h1]
  | .const d, u, e => by rw [convert] at e; cases e; rw [Term.mapV]
  | .app f ts, u, e => by
    rw [convert] at e; obtain ⟨y, h1, rfl⟩ := Enf.except_map_ok e
    rw [Term.mapV, terms1 ts h1]
theorem terms1 {c : Ctxt} : ∀ (ts : List (Efc.Term String)) {us : List (Efc.Term TVar)}, convertL c ts = .ok us → Term.mapVList Prod.fst us = ts
  | [], u, e => by rw [convertL] at e; cases e; rw [Term.mapVList]
  | t :: ts, u, e => by
    rw [convertL] at e
    obtain ⟨a, h1, e⟩ := ok_bind.1 e; obtain ⟨b, h2, e⟩ := ok_bind.1 e; cases e
    rw [Term.mapVList, term1 t h1, terms1 ts h2]
end

theorem mapM1 {α β γ : Type} {k : α → Except String β} {a : α → γ} {b : β → γ} : ∀ {xs : List α} {ys : List β}, xs.mapM k = .ok ys →
    (∀ x y, k x = .ok y → b y = a x) → ys.map b = xs.map a
  | [], ys, e, _ => by cases e; rfl
  | x :: xs, ys, e, h => by
    rw [List.mapM_cons] at e
    obtain ⟨y, h1, e⟩ := ok_bind.1 e
    obtain ⟨zs, h3, e⟩ := ok_bind.1 e
    cases e
    rw [List.map_cons, List.map_cons, h _ _ h1, mapM1 h3 h]

theorem zip1 : ∀ {s : List String} {ts : List Ty}, s.length = ts.length → (s.zip ts).map Prod.fst = s
  | [], _, _ => rfl
  | a :: s, [], h => by simp at h
  | a :: s, t :: ts, h => by rw [List.zip_cons_cons, List.map_cons, zip1 (by simpa using h)]

/-- What the typing keeps of a formula `f` with well-formed LETs. -/
structure KF (K : List (String × Nat)) (f : Form String Unit) (g : Form TVar Unit) : Prop where
  wl : WLF K (Form.mapV Prod.fst g)
  fv : ∀ x, x ∈ fvForm (Form.mapV Prod.fst g) ↔ x ∈ fvForm f
  lets : Form.letNames (Form.mapV Prod.fst g) = Form.letNames f

theorem KF.same {K f g} (h : WLF K f) (e : Form.mapV Prod.fst g = f) : KF K f g := ⟨e ▸ h, fun x => by rw [e], by rw [e]⟩

set_option maxHeartbeats 1000000 in
mutual
theorem ty (sg : Efc.Sig) : ∀ (f : Formula) (lt : LetTypes) (c : Ctxt) {K}, WL K f → ∀ r, ofFormula sg lt c f = .ok r → Keeps K f (erase r.2)
  | .mk f u, lt, c, K, h, r, e => by
    unfold ofFormula at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    rw [WL] at h
    have k := tyF sg f lt c h a e1
    refine ⟨?_, fun x => ?_, ?_⟩
    · show WL K (F.mapV _ (Efc.mk _)); rw [Efc.mk, F.mapV, WL]; exact k.wl
    · show x ∈ fv (F.mapV _ (Efc.mk _)) ↔ _; rw [Efc.mk, F.mapV, fv, fv]; exact k.fv x
    · show F.letNames (F.mapV _ (Efc.mk _)) = _; rw [Efc.mk, F.mapV, F.letNames, F.letNames]; exact k.lets
theorem tyF (sg : Efc.Sig) : ∀ (f : Form String Unit) (lt : LetTypes) (c : Ctxt) {K}, WLF K f → ∀ r, ofForm sg lt c f = .ok r → KF K f r.2
  | .TT, lt, c, K, h, r, e | .FF, lt, c, K, h, r, e => by unfold ofForm at e; cases e; exact .same h (by rw [Form.mapV])
  | .eqConst t _, lt, c, K, h, r, e => by
    unfold ofForm at e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
    exact .same h (by rw [Form.mapV, term1 t h1])
  | .pred p ts, lt, c, K, h, r, e => by
    unfold ofForm at e
    split at e
    · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
      exact .same h (by rw [Form.mapV, terms1 ts h1])
    · obtain ⟨x, -, e⟩ := ok_bind.1 e; obtain ⟨q, -, e⟩ := ok_bind.1 e
      dsimp only at e
      split at e
      · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
        exact .same h (by rw [Form.mapV, terms1 ts h1])
      · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
        refine ⟨by simp only [Form.mapV, WLF], fun x => ?_, by simp only [Form.mapV, Form.letNames]⟩
        simp only [Form.mapV, Term.mapV, terms1 ts h1, fvForm, Term.fvList, List.append_nil]
  | .pred' .., lt, c, K, h, r, e | .flet' .., lt, c, K, h, r, e => by simp [WLF] at h
  | .flet n en vs g k, lt, c, K, h, r, e => by
    unfold ofForm at e; rw [WLF] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨vt, -, e⟩ := ok_bind.1 e
    dsimp only at e
    split at e
    · obtain ⟨_, e2, -⟩ := ok_bind.1 e; cases e2
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; obtain ⟨vs', h1, e⟩ := ok_bind.1 e; cases e
    have k1 := ty sg g lt c h.2.1 a e1
    have k2 := ty sg k _ _ h.2.2 b e2
    have nm : vs'.map (·.1.1) = vs.map (·.1) := mapM1 h1 fun q y hy => by
      obtain ⟨v, tt⟩ := q
      cases tt with
      | none => obtain ⟨z, h2, hy⟩ := ok_bind.1 hy; cases hy; exact cvar1 h2
      | some tt => cases hy; rfl
    have len : vs'.length = vs.length := by simpa using congrArg List.length nm
    have k1f : ∀ x, x ∈ fv (F.mapV Prod.fst a.2) ↔ x ∈ fv g := k1.fv
    refine ⟨?_, fun x => ?_, ?_⟩
    · simp only [Form.mapV, WLF, Params, List.map_map, List.length_map, len]
      rw [show ((fun p : String × Option Ty => p.1) ∘ fun p : TVar × Option Ty => (p.1.1, p.2)) = fun p => p.1.1 from rfl, nm]
      exact ⟨⟨fun x => (k1f x).trans (h.1.1 x), h.1.2⟩, k1.wl, k2.wl⟩
    · simp only [Form.mapV, fvForm]; exact k2.fv x
    · simp only [Form.mapV, Form.letNames]; rw [show F.letNames (F.mapV Prod.fst a.2) = _ from k1.lets, show F.letNames (F.mapV Prod.fst b.2) = _ from k2.lets]
  | .agg s _ t ys g, lt, c, K, h, r, e => by
    unfold ofForm at e; rw [WLF] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e
    obtain ⟨_, h2, e⟩ := ok_bind.1 e; cases e
    have k1 := ty sg g lt c h a e1
    have hy := mapM1 (a := id) (b := Prod.fst) h2 fun x y hy => cvar1 hy
    rw [List.map_id] at hy
    refine ⟨?_, fun x => ?_, ?_⟩
    · simp only [Form.mapV, WLF]; exact k1.wl
    · simp only [Form.mapV, fvForm, hy]
    · simp only [Form.mapV, Form.letNames]; exact k1.lets
  | .top ss _ ts ys g, lt, c, K, h, r, e => by
    unfold ofForm at e; rw [WLF] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨⟨_, sts⟩, -, e⟩ := ok_bind.1 e
    dsimp only at e
    split at e
    · obtain ⟨_, e2, -⟩ := ok_bind.1 e; cases e2
    rename_i hl
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; obtain ⟨_, h2, e⟩ := ok_bind.1 e; cases e
    have k1 := ty sg g lt c h a e1
    have hy := mapM1 (a := id) (b := Prod.fst) h2 fun x y hy => cvar1 hy
    rw [List.map_id] at hy
    have hz : (ss.zip sts).map Prod.fst = ss := zip1 (by simpa using hl)
    refine ⟨?_, fun x => ?_, ?_⟩
    · simp only [Form.mapV, WLF]; exact k1.wl
    · simp only [Form.mapV, fvForm, hy, hz]
    · simp only [Form.mapV, Form.letNames]; exact k1.lets
  | .exists _ g, lt, c, K, h, r, e | .forall _ g, lt, c, K, h, r, e => by
    unfold ofForm at e; rw [WLF] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, h1, e⟩ := ok_bind.1 e; cases e
    have k1 := ty sg g lt c h a e1
    have kf : ∀ x, x ∈ fv (F.mapV Prod.fst a.2) ↔ x ∈ fv g := k1.fv
    refine ⟨?_, fun x => ?_, ?_⟩
    · simp only [Form.mapV, WLF]; exact k1.wl
    · simp only [Form.mapV, fvForm, cvar1 h1, List.mem_filter, kf]
    · simp only [Form.mapV, Form.letNames]; exact k1.lets
  | .neg g, lt, c, K, h, r, e | .prev _ g, lt, c, K, h, r, e | .next _ g, lt, c, K, h, r, e | .once _ g, lt, c, K, h, r, e
  | .eventually _ g, lt, c, K, h, r, e | .historically _ g, lt, c, K, h, r, e | .always _ g, lt, c, K, h, r, e
  | .type g _, lt, c, K, h, r, e | .label _ g, lt, c, K, h, r, e => by
    unfold ofForm at e; rw [WLF] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    have k1 := ty sg g lt c h a e1
    refine ⟨?_, fun x => ?_, ?_⟩
    · simp only [Form.mapV, WLF]; exact k1.wl
    · simp only [Form.mapV, fvForm]; exact k1.fv x
    · simp only [Form.mapV, Form.letNames]; exact k1.lets
  | .and _ fs, lt, c, K, h, r, e | .or _ fs, lt, c, K, h, r, e => by
    unfold ofForm at e; rw [WLF] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    have k1 := tyL sg fs lt c h a e1
    refine ⟨?_, fun x => ?_, ?_⟩
    · simp only [Form.mapV, WLF]; exact k1.wl
    · simp only [Form.mapV, fvForm, Front.mem_setOfList]; exact k1.fv x
    · simp only [Form.mapV, Form.letNames]; exact k1.lets
  | .imp _ g k, lt, c, K, h, r, e | .since _ _ g k, lt, c, K, h, r, e | .until _ _ g k, lt, c, K, h, r, e => by
    unfold ofForm at e; rw [WLF] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; cases e
    have k1 := ty sg g lt c h.1 a e1
    have k2 := ty sg k lt _ h.2 b e2
    refine ⟨?_, fun x => ?_, ?_⟩
    · simp only [Form.mapV, WLF]; exact ⟨k1.wl, k2.wl⟩
    · simp only [Form.mapV, fvForm, Front.mem_setUnion]; exact or_congr (k1.fv x) (k2.fv x)
    · simp only [Form.mapV, Form.letNames]; rw [show F.letNames (F.mapV Prod.fst a.2) = _ from k1.lets, show F.letNames (F.mapV Prod.fst b.2) = _ from k2.lets]
theorem tyL (sg : Efc.Sig) : ∀ (fs : List Formula) (lt : LetTypes) (c : Ctxt) {K}, WLL K fs → ∀ r, ofFormulas sg lt c fs = .ok r →
    KeepsL K fs (F.mapVList Prod.fst r.2)
  | [], lt, c, K, h, r, e => by unfold ofFormulas at e; cases e; rw [F.mapVList]; exact ⟨h, fun _ => Iff.rfl, rfl⟩
  | f :: fs, lt, c, K, h, r, e => by
    unfold ofFormulas at e; rw [WLL] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; cases e
    have k1 := ty sg f lt c h.1 a e1
    have k2 := tyL sg fs lt _ h.2 b e2
    refine ⟨?_, fun x => ?_, ?_⟩
    · simp only [F.mapVList, WLL]; exact ⟨k1.wl, k2.wl⟩
    · simp only [F.mapVList, fvs, List.mem_append]; exact or_congr (k1.fv x) (k2.fv x)
    · simp only [F.mapVList, F.letNamesL]; rw [show F.letNames (F.mapV Prod.fst a.2) = _ from k1.lets, k2.lets]
end

theorem typeFormula_keeps {sg : Efc.Sig} {f : Formula} {g : TyFormula} (h : WL [] f) (e : typeFormula sg f = .ok g) : Keeps [] f (erase g) := by
  have key : ∀ {c r}, Typing.ofFormula sg [] c f = .ok r → Keeps [] f (erase r.2) := fun {c r} e1 => ty sg f [] c h r e1
  unfold typeFormula at e
  split at e
  · rename_i e1; cases e; exact key e1
  · split at e
    · cases e
    · split at e
      · rename_i e1; cases e; exact key e1
      · cases e

/-- **The typed copy of a closed formula with well-formed LETs** is closed, and has well-formed LETs with the same names, in the same order. -/
theorem typedCopy_keeps {sg : Efc.Sig} {f : Formula} {g : TyFormula} (hf : fv f = []) (hw : WL [] f) (e : typedCopy sg f = .ok g) :
    fv g = [] ∧ WL [] (erase g) ∧ F.letNames g = F.letNames f := by
  have key : ∀ {f'}, F.alpha [] f f' = true → typeFormula sg f' = .ok g → fv g = [] ∧ WL [] (erase g) ∧ F.letNames g = F.letNames f := by
    intro f' a e
    obtain ⟨w, b, l⟩ := al f f' hw a
    have k := typeFormula_keeps w e
    refine ⟨fv_nil' (List.eq_nil_iff_forall_not_mem.2 fun s hs => ?_), k.wl, ?_⟩
    · obtain ⟨x, hx, -⟩ := b.2 s ((k.fv s).1 hs); rw [hf] at hx; cases hx
    · have := k.lets; rw [erase, lets_map] at this; exact this.trans l.symm
  unfold typedCopy at e
  split at e
  · rename_i e1; cases e
    obtain ⟨f', h1, h2⟩ := Enf.except_bind_ok e1
    obtain ⟨f'', h3, a⟩ := convert_first hf hw.lp
    rw [h1] at h3; cases h3; exact key a h2
  · split at e
    · rename_i e1; cases e
      obtain ⟨f', h1, h2⟩ := Enf.except_bind_ok e1
      obtain ⟨f'', h3, a⟩ := convert_first_own hf hw.lp
      rw [h1] at h3; cases h3; exact key a h2
    · cases e

#print axioms typedCopy_keeps
end EnfflashVerified.Typed
