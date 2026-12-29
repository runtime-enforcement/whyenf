/-
  **From the policy to the typed formula, the names stay** (`front0_names`): `resugar`, the first pass, `convertVars` and
  `typeFormula` give no new name, no new let, and only names that are events of the signature or lets.
-/
import Proof.New.FrontNames
import Proof.New.Bridge.Resugar
import Efc.First
import Efc.LetNames

namespace EnfflashVerified.TypeNames
open Efc EnfflashVerified.FrontNames
open EnfflashVerified.EnfNames hiding ofForm
open Efc.Pol (resugar unconj undisj lets names)
open EnfflashVerified.Bridge (ok_bind not_no)

variable {E L : String → Prop}

/-! ### `resugar` -/

/-- `E` holds of the names of `φ`, and `L` of its lets. -/
def Has (E L : String → Prop) (φ : MFOTL) : Prop := (∀ x ∈ names φ, E x) ∧ ∀ x ∈ lets φ, L x

/-- What `Has` says of the parts. -/
def PartsP (E L : String → Prop) : MFOTL → Prop
  | .top | .eq .. => True
  | .pred e _ => E e
  | .letin e _ φ ψ => (E e ∧ L e) ∧ Has E L φ ∧ Has E L ψ
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ | .note _ φ => Has E L φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => Has E L φ ∧ Has E L ψ

theorem pp {φ : MFOTL} (h : Has E L φ) : PartsP E L φ := by
  cases φ <;> simp only [Has, names, lets, PartsP, List.mem_cons, List.mem_append, List.not_mem_nil, or_imp, forall_and, forall_eq,
    false_implies, implies_true, and_true, or_false] at h ⊢ <;> tauto

/-- The formula that `resugar` gives has the names of `φ`. -/
def Rs (E L : String → Prop) (φ : MFOTL) : Prop := Has E L φ → ∀ {f}, resugar φ = .ok f → HasN E L f

macro "smaller" : tactic => `(tactic| first | (simp; done) | (simp; omega))

theorem unconj_names (n : ℕ) (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ ≤ sizeOf φ → Rs E L ψ) (hφ : Has E L φ) {fs} (h : unconj n φ = .ok fs) :
    AllN E L fs := by
  unfold unconj at h
  split at h
  · cases h; exact gl_nil
  · obtain ⟨f₁, h₁, h⟩ := ok_bind.1 h; cases h
    exact gl_cons.2 ⟨ih _ le_rfl hφ h₁, gl_nil⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, fs, h₂, h⟩ := h; cases h
    have p := pp hφ
    exact gl_cons.2 ⟨ih _ (by smaller) p.1 h₁, unconj_names _ _ (fun ψ hψ => ih ψ (hψ.trans (by smaller))) p.2 h₂⟩
  · exact absurd h not_no

theorem undisj_names (n : ℕ) (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ ≤ sizeOf φ → Rs E L ψ) (hφ : Has E L φ) {fs} (h : undisj n φ = .ok fs) :
    AllN E L fs := by
  unfold undisj at h
  split at h
  · cases h; exact gl_nil
  · obtain ⟨f₁, h₁, h⟩ := ok_bind.1 h; cases h
    exact gl_cons.2 ⟨ih _ le_rfl hφ h₁, gl_nil⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, fs, h₂, h⟩ := h; cases h
    have p := pp (pp hφ)
    exact gl_cons.2 ⟨ih _ (by smaller) (pp p.1) h₁, undisj_names _ _ (fun ψ hψ => ih ψ (hψ.trans (by smaller))) (pp p.2) h₂⟩
  · exact absurd h not_no

theorem resugar_step (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ < sizeOf φ → Rs E L ψ) : Rs E L φ := by
  intro hφ f h
  unfold resugar at h
  split at h
  swap; · exact absurd h not_no
  rename_i hint φ
  have p : Has E L φ := pp hφ
  rw [ok_bind] at h; obtain ⟨ws, -, h⟩ := h
  dsimp only at h
  split at h
  · cases h; exact mk' trivial
  · cases h; exact mk' trivial
  · simp only [ok_bind] at h; obtain ⟨t', ht, d, hd, h⟩ := h; cases h; exact mk' trivial
  · simp only [ok_bind] at h; obtain ⟨ts', ht, h⟩ := h; cases h; exact mk' (pp p)
  · split at h
    · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h
    obtain ⟨_, -, tys, hty, _, -, _, -, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    have p := pp p
    exact mk' ⟨p.1, ih _ (by smaller) p.2.1 h₁, ih _ (by smaller) p.2.2 h₂⟩
  · simp only [ok_bind] at h; obtain ⟨op, -, h⟩ := h
    split at h
    · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨_, -, t', ht, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp p) h₁)
  · simp only [ok_bind] at h; obtain ⟨ts', ht, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp p) h₁)
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp p) h₁)
  · split at h
    swap; · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨n, -, _, -, fs, h₁, h⟩ := h; cases h
    exact mk' (unconj_names n _ (fun ψ hψ => ih ψ (hψ.trans_lt (by smaller))) p h₁)
  · split at h
    swap; · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨n, -, _, -, fs, h₁, h⟩ := h; cases h
    exact mk' (undisj_names n _ (fun ψ hψ => ih ψ (hψ.trans_lt (by smaller))) p h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    have p := pp (pp p)
    exact mk' ⟨ih _ (by smaller) p.1 h₁, ih _ (by smaller) (pp p.2) h₂⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp p) h₁)
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp (pp (pp p))) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp p) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp p) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp p).2 h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp p).2 h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp (pp (pp p)).2) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) (pp (pp (pp p)).2) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, _, -, i, hi, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    exact mk' ⟨ih _ (by smaller) (pp p).1 h₁, ih _ (by smaller) (pp p).2 h₂⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, _, -, i, hi, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    exact mk' ⟨ih _ (by smaller) (pp p).1 h₁, ih _ (by smaller) (pp p).2 h₂⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, _, -, _, -, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) p h₁)
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) p h₁)
  · exact absurd h not_no

theorem resugar_names (φ : MFOTL) : Rs E L φ := resugar_step φ fun ψ _ => resugar_names ψ
termination_by sizeOf φ

/-! ### The first pass -/

section
variable {ν μ : Type}

mutual
theorem mv (r : ν → μ) : ∀ f : F ν Unit, HasN E L f → HasN E L (F.mapV r f)
  | .mk f _, h => by rw [F.mapV]; exact gf_mk.2 (gparts.2 (mvF r f (gparts.1 (gf_mk.1 h))))
theorem mvF (r : ν → μ) : ∀ f : Form ν Unit, PartsN E L f → PartsN E L (Form.mapV r f)
  | .TT, _ | .FF, _ | .eqConst .., _ => trivial
  | .pred .., h => h
  | .pred' _ _ f, h => ⟨h.1, mv r f h.2⟩
  | .flet _ _ _ f g, h | .flet' _ _ _ f g, h => ⟨h.1, mv r f h.2.1, mv r g h.2.2⟩
  | .agg _ _ _ _ f, h | .top _ _ _ _ f, h | .neg f, h | .exists _ f, h | .forall _ f, h | .prev _ f, h | .next _ f, h
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h | .type f _, h | .label _ f, h => mv r f h
  | .and _ fs, h | .or _ fs, h => mvL r fs h
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => ⟨mv r f h.1, mv r g h.2⟩
theorem mvL (r : ν → μ) : ∀ fs : List (F ν Unit), AllN E L fs → AllN E L (F.mapVList r fs)
  | [], _ => gl_nil
  | f :: fs, h => by rw [gl_cons] at h; exact gl_cons.2 ⟨mv r f h.1, mvL r fs h.2⟩
end
end

section
variable {ν : Type} [VarLike ν]

theorem alts_names {f : G ν} (h : HasN E L f) : AllN E L (alts f) := by
  unfold alts
  split
  · have h := un h
    exact gl_cons.2 ⟨mk' (show HasN E L _ from h.1), gl_cons.2 ⟨h.2, gl_nil⟩⟩
  · exact un h
  · exact gl_cons.2 ⟨h, gl_nil⟩

theorem mergeImp_names {f g : G ν} (hf : HasN E L f) (hg : HasN E L g) : PartsN E L (mergeImp f g) := by
  have h := alts_names hg
  unfold mergeImp
  split
  · rename_i e; rw [e] at h; exact gl_cons.2 ⟨mk' (show HasN E L _ from hf), h⟩
  · exact ⟨hf, hg⟩

theorem negAlts_names {f : G ν} (h : HasN E L f) : AllN E L (negAlts f) := by
  unfold negAlts
  split
  · exact alts_names (un h)
  · exact gl_cons.2 ⟨mk' (show HasN E L _ from h), gl_nil⟩

theorem flat {k : G ν → List (G ν)} (hk : ∀ f, HasN E L f → AllN E L (k f)) {fs : List (G ν)} (h : AllN E L fs) :
    AllN E L (fs.flatMap k) := fun g hg => by
  obtain ⟨f, hf, hg⟩ := List.mem_flatMap.1 hg; exact hk f (h f hf) g hg

theorem mergeNeg_names {f : G ν} (h : HasN E L f) : PartsN E L (mergeNeg f) := by
  unfold mergeNeg
  split
  · split
    · exact flat (fun _ => negAlts_names) (un h)
    · exact h
  · exact h

mutual
theorem mi : ∀ f : G ν, HasN E L f → HasN E L (mergeImps f)
  | .mk f u, h => by rw [mergeImps]; exact mk' (miF f (un h))
theorem miF : ∀ f : Form ν Unit, PartsN E L f → PartsN E L (mergeImpsF f)
  | .TT, h | .FF, h | .pred .., h | .pred' .., h | .flet' .., h => by simpa only [mergeImpsF] using h
  | .eqConst t d, _ => by
    simp only [mergeImpsF, addEq]
    split <;> simp [PartsN, AllN, HasN, fNames, formNames, lNames, lForm]
  | .imp .N g k, h => by simp only [mergeImpsF]; exact mergeImp_names (mi g h.1) (mi k h.2)
  | .imp .L g k, h | .imp .R g k, h | .imp .LR g k, h | .since _ _ g k, h | .until _ _ g k, h => by
    simp only [mergeImpsF]; exact ⟨mi g h.1, mi k h.2⟩
  | .flet _ _ _ g k, h => by simp only [mergeImpsF]; exact ⟨h.1, mi g h.2.1, mi k h.2.2⟩
  | .neg g, h => by simp only [mergeImpsF]; exact mergeNeg_names (mi g h)
  | .and _ fs, h | .or .L fs, h | .or .R fs, h | .or .LR fs, h => by simp only [mergeImpsF]; exact miL fs h
  | .or .N fs, h => by simp only [mergeImpsF]; exact flat (fun _ => alts_names) (miL fs h)
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h | .exists _ g, h | .forall _ g, h | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [mergeImpsF]; exact mi g h
theorem miL : ∀ fs : List (G ν), AllN E L fs → AllN E L (mergeImpsL fs)
  | [], _ => by rw [mergeImpsL]; exact gl_nil
  | f :: fs, h => by rw [mergeImpsL]; rw [gl_cons] at h ⊢; exact ⟨mi f h.1, miL fs h.2⟩
end
end

theorem firstPass_names (m : Bool) {f : Formula} (h : HasN E L f) : HasN E L (firstPass m f) := by
  have s : ∀ g : Formula, HasN E L g → HasN E L (simpFirst g) := fun g hg => by
    unfold simpFirst; dsimp only; split
    · exact mv _ _ (gac _ (mv _ _ hg))
    · exact hg
  unfold firstPass; dsimp only
  apply s; split
  · exact mi f h
  · exact h

/-! ### The typing -/

theorem found_of {sg : Efc.Sig} {e : String} {x : Efc.SigEntry} {p : Efc.Pred} (h : sg.findExn e = .ok x) (hx : Efc.Sig.unpred x = .ok p) :
    ∃ p, sg.find? e = some (.pred p) := by
  unfold Efc.Sig.findExn at h
  split at h
  · rename_i y hy; cases h
    cases x with
    | func _ => cases hx
    | pred q => exact ⟨q, hy⟩
  · cases h

theorem event_of {sg : Efc.Sig} {e : String} {x : Efc.SigEntry} {p : Efc.Pred} (h : sg.findExn e = .ok x) (hx : Efc.Sig.unpred x = .ok p) :
    e ∈ sg.eventNames := by
  unfold Efc.Sig.findExn at h
  split at h
  swap; · cases h
  rename_i y hy
  cases h
  cases x with
  | func _ => cases hx
  | pred q =>
    refine List.mem_filterMap.2 ⟨(e, .pred q), ?_, rfl⟩
    simp only [Efc.Sig.find?, Option.map_eq_some_iff] at hy
    obtain ⟨⟨k, y⟩, h1, h2⟩ := hy
    have h3 := List.find?_some h1
    have h4 := List.mem_of_find?_eq_some h1
    simp only [beq_iff_eq] at h3
    subst h3; subst h2; exact h4

/-- What the typing gives: every name is a let or an event of the signature. -/
abbrev Known (E L : String → Prop) (sg : Efc.Sig) (x : String) : Prop := E x ∧ (L x ∨ x ∈ sg.eventNames)

/-- What the typing gives for an occurrence: a use of a let has as many arguments as the let has parameters, a name that is not
    a let in scope is an event of the signature, and a let has not the name of one in whose scope it is, but for inlined ones (`P`). -/
def Typed (P : Prop) (E L : String → Prop) (sg : Efc.Sig) (s : Scope) (r : String) (o : Occ) : Prop :=
  (Known E L sg r ∧ (o.isLet = true → L r)) ∧ (∀ n, o = .use n → (∀ k, s r = some k → n = k) ∧ (s r = none → ∃ p, sg.find? r = some (.pred p))) ∧
    (∀ n, o = .binds n → s r = none ∨ P) ∧ ∀ n, o = .prime n → P

/-- The lets in scope are those that the typing knows. -/
def Knows (L : String → Prop) (lt : Typing.LetTypes) (s : Scope) : Prop := ∀ r, s r = (lt.find r).map (·.length) ∧ ((lt.find r).isSome → L r)

theorem convertL_len {c : Ctxt} : ∀ {ts : List (Efc.Term String)} {us}, Typing.convertL c ts = .ok us → us.length = ts.length
  | [], us, h => by unfold Typing.convertL at h; cases h; rfl
  | t :: ts, us, h => by
    unfold Typing.convertL at h
    obtain ⟨_, -, h⟩ := ok_bind.1 h; obtain ⟨_, h1, h⟩ := ok_bind.1 h; cases h
    simp [convertL_len h1]

theorem let_len {sg : Efc.Sig} {c : Ctxt} {p : String} {tts : List TTT} {ts : List (Efc.Term String)} {r} (h : Check.checkTermsTtts sg c p tts ts = .ok r) :
    ts.length = tts.length := by
  unfold Check.checkTermsTtts at h
  split at h
  · rename_i e; simpa using e
  · cases h

theorem typed_let {P : Prop} {sg : Efc.Sig} {s : Scope} {r : String} {o : Occ} (hE : E r) (hL : L r) (ho : o.isLet = true) (hs : s r = none ∨ P)
    (hp : ∀ n, o = .prime n → P) : Typed P E L sg s r o := ⟨⟨⟨hE, .inl hL⟩, fun _ => hL⟩, fun n e => (by rw [e] at ho; cases ho), fun _ _ => hs, hp⟩

open Typing in
mutual
theorem ty {P : Prop} (sg : Efc.Sig) : ∀ (f : Formula) (lt : LetTypes) (c : Ctxt) (s : Scope), (F.hasPrime f = true → P) → HasN E L f → Knows L lt s →
    ∀ r, ofFormula sg lt c f = .ok r → Sc (Typed P E L sg) s r.2
  | .mk f u, lt, c, s, hp, h, hl, r, e => by
    unfold ofFormula at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    exact sc_mk.2 (tyF sg f lt c s (by simpa only [F.hasPrime] using hp) (un h) hl a e1)
theorem tyF {P : Prop} (sg : Efc.Sig) : ∀ (f : Form String Unit) (lt : LetTypes) (c : Ctxt) (s : Scope), (Form.hasPrime f = true → P) → PartsN E L f → Knows L lt s →
    ∀ r, ofForm sg lt c f = .ok r → ScF (Typed P E L sg) s r.2
  | .TT, lt, c, s, hp, h, hl, r, e | .FF, lt, c, s, hp, h, hl, r, e => by unfold ofForm at e; cases e; trivial
  | .eqConst .., lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e; trivial
  | .pred p ts, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    split at e
    · rename_i tts hf
      obtain ⟨_, e1, e⟩ := ok_bind.1 e; obtain ⟨_, e2, e⟩ := ok_bind.1 e; cases e
      refine ⟨⟨⟨h, .inl ((hl p).2 (by rw [hf]; rfl))⟩, fun h => by cases h⟩, fun n hn => ?_, fun n h => (by cases h), fun n h => by cases h⟩
      cases hn
      rw [(hl p).1, hf]
      exact ⟨fun k hk => (by cases hk; rw [convertL_len e2, let_len e1]), fun h => by cases h⟩
    · rename_i hf
      obtain ⟨x, e1, e⟩ := ok_bind.1 e; obtain ⟨q, e2, e⟩ := ok_bind.1 e
      dsimp only at e
      split at e
      · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
        refine ⟨⟨⟨h, .inr (event_of e1 e2)⟩, fun h => by cases h⟩, fun n _ => ?_, fun n h => (by cases h), fun n h => by cases h⟩
        rw [(hl p).1, hf]
        exact ⟨fun k hk => (by cases hk), fun _ => found_of e1 e2⟩
      · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
        trivial
  | .pred' p ts g, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ⟨typed_let h.1.1 h.1.2 rfl (.inr (hp (by simp [Form.hasPrime]))) (fun _ _ => hp (by simp [Form.hasPrime])), ty sg g lt c s (fun h => hp (by simp [Form.hasPrime, h])) h.2 hl a e1⟩
  | .flet n en vs g k, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨vt, e3, e⟩ := ok_bind.1 e
    dsimp only at e
    split at e
    · obtain ⟨_, e2, -⟩ := ok_bind.1 e; cases e2
    rename_i hn
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; obtain ⟨_, e4, e⟩ := ok_bind.1 e; cases e
    refine ⟨typed_let h.1.1 h.1.2 rfl (.inl (by rw [(hl n).1, Option.not_isSome_iff_eq_none.1 hn]; rfl)) (fun _ h => by cases h), ty sg g lt c s (fun h => hp (by simp [Form.hasPrime, h])) h.2.1 hl a e1, ty sg k _ _ _ (fun h => hp (by simp [Form.hasPrime, h])) h.2.2 (fun r => ?_) b e2⟩
    rw [Bridge.mapM_length e4, ← Bridge.mapM_length e3]
    unfold Scope.on
    rw [EnfflashVerified.Front.amap_find_set]
    by_cases hq : r = n
    · subst hq; simpa using h.1.2
    · have hq' : ¬ n = r := fun h => hq h.symm
      simpa only [if_neg hq, if_neg hq', beq_iff_eq] using hl r
  | .flet' n en vs g k, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ⟨typed_let h.1.1 h.1.2 rfl (.inr (hp (by simp [Form.hasPrime]))) (fun _ _ => hp (by simp [Form.hasPrime])), ty sg g lt c s (fun h => hp (by simp [Form.hasPrime, h])) h.2.1 hl a e1, ty sg k lt _ s (fun h => hp (by simp [Form.hasPrime, h])) h.2.2 hl b e2⟩
  | .agg _ _ _ _ g, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ty sg g lt c s (by simpa only [Form.hasPrime] using hp) h hl a e1
  | .top _ _ _ _ g, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e
    dsimp only at e
    split at e
    · obtain ⟨_, e2, -⟩ := ok_bind.1 e; cases e2
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ty sg g lt c s (by simpa only [Form.hasPrime] using hp) h hl a e1
  | .exists _ g, lt, c, s, hp, h, hl, r, e | .forall _ g, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ty sg g lt c s (by simpa only [Form.hasPrime] using hp) h hl a e1
  | .neg g, lt, c, s, hp, h, hl, r, e | .prev _ g, lt, c, s, hp, h, hl, r, e | .next _ g, lt, c, s, hp, h, hl, r, e | .once _ g, lt, c, s, hp, h, hl, r, e
  | .eventually _ g, lt, c, s, hp, h, hl, r, e | .historically _ g, lt, c, s, hp, h, hl, r, e | .always _ g, lt, c, s, hp, h, hl, r, e
  | .type g _, lt, c, s, hp, h, hl, r, e | .label _ g, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    exact ty sg g lt c s (by simpa only [Form.hasPrime] using hp) h hl a e1
  | .and _ fs, lt, c, s, hp, h, hl, r, e | .or _ fs, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    exact tyL sg fs lt c s (by simpa only [Form.hasPrime] using hp) h hl a e1
  | .imp _ g k, lt, c, s, hp, h, hl, r, e | .since _ _ g k, lt, c, s, hp, h, hl, r, e | .until _ _ g k, lt, c, s, hp, h, hl, r, e => by
    unfold ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; cases e
    exact ⟨ty sg g lt c s (fun h => hp (by simp [Form.hasPrime, h])) h.1 hl a e1, ty sg k lt _ s (fun h => hp (by simp [Form.hasPrime, h])) h.2 hl b e2⟩
theorem tyL {P : Prop} (sg : Efc.Sig) : ∀ (fs : List Formula) (lt : LetTypes) (c : Ctxt) (s : Scope), (F.hasPrimeL fs = true → P) → AllN E L fs → Knows L lt s →
    ∀ r, ofFormulas sg lt c fs = .ok r → ScL (Typed P E L sg) s r.2
  | [], lt, c, s, hp, h, hl, r, e => by unfold ofFormulas at e; cases e; trivial
  | f :: fs, lt, c, s, hp, h, hl, r, e => by
    unfold ofFormulas at e; rw [gl_cons] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; cases e
    exact ⟨ty sg f lt c s (fun h => hp (by simp [F.hasPrimeL, h])) h.1 hl a e1, tyL sg fs lt _ s (fun h => hp (by simp [F.hasPrimeL, h])) h.2 hl b e2⟩
end

/-- The scope at the top: no let. -/
def Scope.none : Scope := fun _ => Option.none

theorem typeFormula_sc {P : Prop} {sg : Efc.Sig} {f : Formula} {g : TyFormula} (hp : F.hasPrime f = true → P) (h : HasN E L f) (e : typeFormula sg f = .ok g) :
    Sc (Typed P E L sg) Scope.none g := by
  have key : ∀ {c r}, Typing.ofFormula sg [] c f = .ok r → Sc (Typed P E L sg) Scope.none r.2 := fun {c r} e1 =>
    ty sg f [] c _ hp h (fun _ => ⟨rfl, fun h => by cases h⟩) r e1
  unfold typeFormula at e
  split at e
  · rename_i e1; cases e; exact key e1
  · split at e
    · cases e
    · split at e
      · rename_i e1; cases e; exact key e1
      · cases e

/-- **What the typing gives**, for a typed copy of the policy. -/
theorem typedCopy_sc {P : Prop} {sg : Efc.Sig} {f : Formula} {f0 : TyFormula} (h : HasN E L f) (h1 : typedCopy sg f = .ok f0)
    (hp : ∀ f', convertVars f = .ok f' ∨ convertVarsOwn f = .ok f' → F.hasPrime f' = true → P) : Sc (Typed P E L sg) Scope.none f0 := by
  unfold typedCopy at h1
  split at h1
  · rename_i e; cases h1
    obtain ⟨f', e1, e2⟩ := except_bind_ok e
    exact typeFormula_sc (hp _ (.inl e1)) (convertVars_names h e1) e2
  · split at h1
    · rename_i e; cases h1
      obtain ⟨f', e1, e2⟩ := except_bind_ok e
      exact typeFormula_sc (hp _ (.inr e1)) (convertVarsOwn_names h e1) e2
    · cases h1

/-- **From the policy to the typed formula**: each name is one of the policy, and an event of the signature or a let of the
    policy; each let is one of the policy. -/
theorem front0_names {sg : Efc.Sig} {φ : MFOTL} {f : Formula} {f0 : TyFormula} {m : Bool} (h : resugar φ = .ok f)
    (h1 : typedCopy sg (firstPass m f) = .ok f0) :
    (∀ x ∈ fNames f0, x ∈ names φ ∧ (x ∈ lets φ ∨ x ∈ sg.eventNames)) ∧ ∀ r ∈ lNames f0, r ∈ lets φ :=
  hasN_iff.2 (hasA_occ.2 (sc_mono (A := fun r o => Known (· ∈ names φ) (· ∈ lets φ) sg r ∧ (o.isLet = true → r ∈ lets φ)) (fun _ _ _ h => h.1) f0 _
    (typedCopy_sc (P := True) (firstPass_names m (resugar_names φ ⟨fun _ h => h, fun _ h => h⟩ h)) h1 fun _ _ _ => trivial)))
end EnfflashVerified.TypeNames
#print axioms EnfflashVerified.TypeNames.front0_names
