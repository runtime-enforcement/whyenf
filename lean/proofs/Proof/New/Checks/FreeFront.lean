import Proof.New.NoCircle
import Proof.New.Checks.FreeNames
import Proof.New.TypeNames
import Proof.New.FrontOrder

/-! **The names of the front end's formula and lets** (`front_free`): each is an event of the signature or a let of the front end. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EnfflashVerified.FreeNames
open Efc
open Efc.Pol (resugar unconj undisj lets names)
open EnfflashVerified.Bridge (ok_bind not_no)
open EnfflashVerified.TypeNames (event_of)

/-- The formula that `resugar` gives has the names of `φ`. -/
def Rs (φ : MFOTL) : Prop := ∀ {f : Formula}, resugar φ = .ok f → Fr False (fun _ => True) f

macro "smaller" : tactic => `(tactic| first | (simp; done) | (simp; omega))

theorem unconj_names (n : ℕ) (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ ≤ sizeOf φ → Rs ψ) {fs} (h : unconj n φ = .ok fs) :
    AllF False (fun _ => True) fs := by
  unfold unconj at h
  split at h
  · cases h; exact gl_nil
  · obtain ⟨f₁, h₁, h⟩ := ok_bind.1 h; cases h
    exact gl_cons.2 ⟨ih _ le_rfl h₁, gl_nil⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, fs, h₂, h⟩ := h; cases h
    exact gl_cons.2 ⟨ih _ (by smaller) h₁, unconj_names _ _ (fun ψ hψ => ih ψ (hψ.trans (by smaller))) h₂⟩
  · exact absurd h not_no

theorem undisj_names (n : ℕ) (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ ≤ sizeOf φ → Rs ψ) {fs} (h : undisj n φ = .ok fs) :
    AllF False (fun _ => True) fs := by
  unfold undisj at h
  split at h
  · cases h; exact gl_nil
  · obtain ⟨f₁, h₁, h⟩ := ok_bind.1 h; cases h
    exact gl_cons.2 ⟨ih _ le_rfl h₁, gl_nil⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, fs, h₂, h⟩ := h; cases h
    exact gl_cons.2 ⟨ih _ (by smaller) h₁, undisj_names _ _ (fun ψ hψ => ih ψ (hψ.trans (by smaller))) h₂⟩
  · exact absurd h not_no

theorem resugar_step (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ < sizeOf φ → Rs ψ) : Rs φ := by
  intro f h
  unfold resugar at h
  split at h
  swap; · exact absurd h not_no
  rename_i hint φ
  rw [ok_bind] at h; obtain ⟨ws, -, h⟩ := h
  dsimp only at h
  split at h
  · cases h; exact mk' trivial
  · cases h; exact mk' trivial
  · simp only [ok_bind] at h; obtain ⟨t', ht, d, hd, h⟩ := h; cases h; exact mk' trivial
  · simp only [ok_bind] at h; obtain ⟨ts', ht, h⟩ := h; cases h; exact mk' trivial
  · split at h
    · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h
    obtain ⟨_, -, tys, hty, _, -, _, -, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    exact mk' ⟨trivial, ih _ (by smaller) h₁, (ih _ (by smaller) h₂).mono fun _ _ => .inr trivial⟩
  · simp only [ok_bind] at h; obtain ⟨op, -, h⟩ := h
    split at h
    · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨_, -, t', ht, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨ts', ht, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · split at h
    swap; · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨n, -, _, -, fs, h₁, h⟩ := h; cases h
    exact mk' (unconj_names n _ (fun ψ hψ => ih ψ (hψ.trans_lt (by smaller))) h₁)
  · split at h
    swap; · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨n, -, _, -, fs, h₁, h⟩ := h; cases h
    exact mk' (undisj_names n _ (fun ψ hψ => ih ψ (hψ.trans_lt (by smaller))) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    exact mk' ⟨ih _ (by smaller) h₁, ih _ (by smaller) h₂⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨_, -, _, -, i, hi, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    exact mk' ⟨ih _ (by smaller) h₁, ih _ (by smaller) h₂⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, _, -, i, hi, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    exact mk' ⟨ih _ (by smaller) h₁, ih _ (by smaller) h₂⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, _, -, _, -, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact mk' (ih _ (by smaller) h₁)
  · exact absurd h not_no

theorem resugar_names (φ : MFOTL) : Rs φ := resugar_step φ fun ψ _ => resugar_names ψ
termination_by sizeOf φ

/-! ### The first pass -/

section
variable {ν μ : Type}

mutual
theorem mv {P : Prop} {B : String → Prop} (r : ν → μ) : ∀ f : F ν Unit, Fr P B f → Fr P B (F.mapV r f)
  | .mk f _, h => by rw [F.mapV]; exact gf_mk.2 (gparts.2 (mvF r f (gparts.1 (gf_mk.1 h))))
theorem mvF {P : Prop} {B : String → Prop} (r : ν → μ) : ∀ f : Form ν Unit, PartF P B f → PartF P B (Form.mapV r f)
  | .TT, _ | .FF, _ | .eqConst .., _ => trivial
  | .pred .., h => h
  | .pred' _ _ f, h => ⟨h.1, mv r f h.2⟩
  | .flet _ _ _ f g, h | .flet' _ _ _ f g, h => ⟨h.1, mv r f h.2.1, mv r g h.2.2⟩
  | .agg _ _ _ _ f, h | .top _ _ _ _ f, h | .neg f, h | .exists _ f, h | .forall _ f, h | .prev _ f, h | .next _ f, h
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h | .type f _, h | .label _ f, h => mv r f h
  | .and _ fs, h | .or _ fs, h => mvL r fs h
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => ⟨mv r f h.1, mv r g h.2⟩
theorem mvL {P : Prop} {B : String → Prop} (r : ν → μ) : ∀ fs : List (F ν Unit), AllF P B fs → AllF P B (F.mapVList r fs)
  | [], _ => gl_nil
  | f :: fs, h => by rw [gl_cons] at h; exact gl_cons.2 ⟨mv r f h.1, mvL r fs h.2⟩
end
end

section
variable {ν : Type} [VarLike ν]

theorem alts_names {P : Prop} {B : String → Prop} {f : G ν} (h : Fr P B f) : AllF P B (alts f) := by
  unfold alts
  split
  · have h := un h
    exact gl_cons.2 ⟨mk' (show Fr P B _ from h.1), gl_cons.2 ⟨h.2, gl_nil⟩⟩
  · exact un h
  · exact gl_cons.2 ⟨h, gl_nil⟩

theorem mergeImp_names {P : Prop} {B : String → Prop} {f g : G ν} (hf : Fr P B f) (hg : Fr P B g) : PartF P B (mergeImp f g) := by
  have h := alts_names hg
  unfold mergeImp
  split
  · rename_i e; rw [e] at h; exact gl_cons.2 ⟨mk' (show Fr P B _ from hf), h⟩
  · exact ⟨hf, hg⟩

theorem negAlts_names {P : Prop} {B : String → Prop} {f : G ν} (h : Fr P B f) : AllF P B (negAlts f) := by
  unfold negAlts
  split
  · exact alts_names (un h)
  · exact gl_cons.2 ⟨mk' (show Fr P B _ from h), gl_nil⟩

theorem flat {P : Prop} {B : String → Prop} {k : G ν → List (G ν)} (hk : ∀ f, Fr P B f → AllF P B (k f)) {fs : List (G ν)} (h : AllF P B fs) :
    AllF P B (fs.flatMap k) := fun g hg => by
  obtain ⟨f, hf, hg⟩ := List.mem_flatMap.1 hg; exact hk f (h f hf) g hg

theorem mergeNeg_names {P : Prop} {B : String → Prop} {f : G ν} (h : Fr P B f) : PartF P B (mergeNeg f) := by
  unfold mergeNeg
  split
  · split
    · exact flat (fun _ => negAlts_names) (un h)
    · exact h
  · exact h

mutual
theorem mi {P : Prop} {B : String → Prop} : ∀ f : G ν, Fr P B f → Fr P B (mergeImps f)
  | .mk f u, h => by rw [mergeImps]; exact mk' (miF f (un h))
theorem miF {P : Prop} {B : String → Prop} : ∀ f : Form ν Unit, PartF P B f → PartF P B (mergeImpsF f)
  | .TT, h | .FF, h | .pred .., h | .pred' .., h | .flet' .., h => by simpa only [mergeImpsF] using h
  | .eqConst t d, _ => by
    simp only [mergeImpsF, addEq]
    split <;> simp [PartF, AllF, Fr, fr, frF, F.hasPrime, Form.hasPrime]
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
theorem miL {P : Prop} {B : String → Prop} : ∀ fs : List (G ν), AllF P B fs → AllF P B (mergeImpsL fs)
  | [], _ => by rw [mergeImpsL]; exact gl_nil
  | f :: fs, h => by rw [mergeImpsL]; rw [gl_cons] at h ⊢; exact ⟨mi f h.1, miL fs h.2⟩
end
end

theorem firstPass_names {P : Prop} {B : String → Prop} (m : Bool) {f : Formula} (h : Fr P B f) : Fr P B (firstPass m f) := by
  have s : ∀ g : Formula, Fr P B g → Fr P B (simpFirst g) := fun g hg => by
    unfold simpFirst; dsimp only; split
    · exact mv _ _ (gac _ (mv _ _ hg))
    · exact hg
  unfold firstPass; dsimp only
  apply s; split
  · exact mi f h
  · exact h


theorem firstPass_free {P : Prop} {B : String → Prop} (m : Bool) {f : Formula} (h : Fr P B f) : Fr P B (firstPass m f) := by
  have s : ∀ g : Formula, Fr P B g → Fr P B (simpFirst g) := fun g hg => by
    unfold simpFirst; dsimp only; split
    · exact mv _ _ (gac _ (mv _ _ hg))
    · exact hg
  unfold firstPass; dsimp only
  apply s; split
  · exact mi f h
  · exact h

/-! ### The typing -/

/-- An event of the signature: the entry that is found for the name. -/
def IsEv (sg : Efc.Sig) (x : String) : Prop := ∃ p, sg.find? x = some (.pred p)

theorem isEv_of {sg : Efc.Sig} {e : String} {x : Efc.SigEntry} {p : Efc.Pred} (h : sg.findExn e = .ok x) (hx : Efc.Sig.unpred x = .ok p) :
    IsEv sg e := by
  unfold Efc.Sig.findExn at h
  split at h
  swap; · cases h
  rename_i y hy
  cases h
  cases x with
  | func _ => cases hx
  | pred q => exact ⟨q, hy⟩

/-- A let in scope or an event of the signature. -/
def Kn (B : String → Prop) (sg : Efc.Sig) (x : String) : Prop := B x ∨ IsEv sg x

open Typing in
mutual
theorem ty {P : Prop} (sg : Efc.Sig) {B Z : String → Prop} : ∀ (f : Formula) (lt : LetTypes) (c : Ctxt), Fr P Z f → (∀ r x, lt.find r = some x → B r) →
    ∀ r, ofFormula sg lt c f = .ok r → Fr P (Kn B sg) r.2
  | .mk f u, lt, c, h, hl, r, e => by
    unfold ofFormula at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    exact mk' (tyF sg f lt c (un h) hl a e1)
theorem tyF {P : Prop} (sg : Efc.Sig) {B Z : String → Prop} : ∀ (f : Form String Unit) (lt : LetTypes) (c : Ctxt), PartF P Z f → (∀ r x, lt.find r = some x → B r) →
    ∀ r, Typing.ofForm sg lt c f = .ok r → PartF P (Kn B sg) r.2
  | .TT, lt, c, h, hl, r, e | .FF, lt, c, h, hl, r, e => by unfold Typing.ofForm at e; cases e; trivial
  | .eqConst .., lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e; trivial
  | .pred p ts, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    split at e
    · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
      exact .inl (hl _ _ ‹_›)
    · obtain ⟨x, e1, e⟩ := ok_bind.1 e; obtain ⟨q, e2, e⟩ := ok_bind.1 e
      dsimp only at e
      split at e
      · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
        exact .inr (isEv_of e1 e2)
      · obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
        trivial
  | .pred' p ts g, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ⟨h.1, ty sg g lt c h.2 hl a e1⟩
  | .flet n en vs g k, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨vt, -, e⟩ := ok_bind.1 e
    dsimp only at e
    split at e
    · obtain ⟨_, e2, -⟩ := ok_bind.1 e; cases e2
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    refine ⟨h.1, ty sg g lt c h.2.1 hl a e1, (ty sg (B := Ext n B) k _ _ h.2.2 (fun r x hr => ?_) b e2).mono fun x hx => ?_⟩
    · rw [EnfflashVerified.Front.amap_find_set] at hr
      split at hr
      · rename_i hq; exact .inl (by first | simpa using hq | simpa using hq.symm)
      · exact .inr (hl _ _ hr)
    · rcases hx with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  | .flet' n en vs g k, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ⟨h.1, ty sg g lt c h.2.1 hl a e1, ty sg k lt _ h.2.2 hl b e2⟩
  | .agg _ _ _ _ g, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e
    obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ty sg g lt c h hl a e1
  | .top _ _ _ _ g, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e
    dsimp only at e
    split at e
    · obtain ⟨_, e2, -⟩ := ok_bind.1 e; cases e2
    obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ty sg g lt c h hl a e1
  | .exists _ g, lt, c, h, hl, r, e | .forall _ g, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨_, -, e⟩ := ok_bind.1 e; cases e
    exact ty sg g lt c h hl a e1
  | .neg g, lt, c, h, hl, r, e | .prev _ g, lt, c, h, hl, r, e | .next _ g, lt, c, h, hl, r, e | .once _ g, lt, c, h, hl, r, e
  | .eventually _ g, lt, c, h, hl, r, e | .historically _ g, lt, c, h, hl, r, e | .always _ g, lt, c, h, hl, r, e
  | .type g _, lt, c, h, hl, r, e | .label _ g, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    exact ty sg g lt c h hl a e1
  | .and _ fs, lt, c, h, hl, r, e | .or _ fs, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; cases e
    exact tyL sg fs lt c h hl a e1
  | .imp _ g k, lt, c, h, hl, r, e | .since _ _ g k, lt, c, h, hl, r, e | .until _ _ g k, lt, c, h, hl, r, e => by
    unfold Typing.ofForm at e
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; cases e
    exact ⟨ty sg g lt c h.1 hl a e1, ty sg k lt _ h.2 hl b e2⟩
theorem tyL {P : Prop} (sg : Efc.Sig) {B Z : String → Prop} : ∀ (fs : List Formula) (lt : LetTypes) (c : Ctxt), AllF P Z fs → (∀ r x, lt.find r = some x → B r) →
    ∀ r, ofFormulas sg lt c fs = .ok r → AllF P (Kn B sg) r.2
  | [], lt, c, h, hl, r, e => by unfold ofFormulas at e; cases e; exact gl_nil
  | f :: fs, lt, c, h, hl, r, e => by
    unfold ofFormulas at e; rw [gl_cons] at h
    obtain ⟨a, e1, e⟩ := ok_bind.1 e; obtain ⟨b, e2, e⟩ := ok_bind.1 e; cases e
    exact gl_cons.2 ⟨ty sg f lt c h.1 hl a e1, tyL sg fs lt _ h.2 hl b e2⟩
end


theorem typeFormula_free {P : Prop} {Z : String → Prop} {sg : Efc.Sig} {f : Formula} {g : TyFormula} (h : Fr P Z f) (e : typeFormula sg f = .ok g) :
    Fr P (IsEv sg) g := by
  have key : ∀ {c r}, Typing.ofFormula sg [] c f = .ok r → Fr P (IsEv sg) r.2 := fun {c r} e1 =>
    (ty sg (B := fun _ => False) f [] c h (fun _ _ h => by cases h) r e1).mono fun _ h => h.resolve_left id
  unfold typeFormula at e
  split at e
  · rename_i e1; cases e; exact key e1
  · split at e
    · cases e
    · split at e
      · rename_i e1; cases e; exact key e1
      · cases e

/-- **The free names of the typed formula are events of the signature**, and it has no instances. -/
theorem front0_free {sg : Efc.Sig} {φ : MFOTL} {f : Formula} {f0 : TyFormula} {m : Bool} (h : resugar φ = .ok f)
    (h1 : typedCopy sg (firstPass m f) = .ok f0) : Fr False (IsEv sg) f0 := by
  have hf := firstPass_free m (resugar_names φ h)
  unfold typedCopy at h1
  split at h1
  · rename_i e; cases h1
    obtain ⟨f', e1, e2⟩ := Efc.Enf.except_bind_ok e
    exact typeFormula_free (convertVars_names hf e1) e2
  · split at h1
    · rename_i e; cases h1
      obtain ⟨f', e1, e2⟩ := Efc.Enf.except_bind_ok e
      exact typeFormula_free (convertVarsOwn_names hf e1) e2
    · cases h1

/-! ### The check of `convertLets` -/

section
variable {ν : Type}

mutual
theorem sp {P : Prop} {B : String → Prop} : ∀ (f : F ν Unit), Fr False B f ↔ Fr False B (F.spec f) ∧ F.hasPrime f = false
  | .mk f u => by
    simp only [F.spec, gf_mk, gparts, F.hasPrime]
    have h := spF (P := P) (B := B) f
    exact h
theorem spF {P : Prop} {B : String → Prop} : ∀ (f : Form ν Unit), PartF False B f ↔ PartF False B (Form.spec f) ∧ Form.hasPrime f = false
  | .TT | .FF | .eqConst .. | .pred .. => by simp [Form.spec, PartF, Form.hasPrime]
  | .pred' .. | .flet' .. => by simp [PartF, Form.hasPrime]
  | .flet _ _ _ f g => by
    simp only [Form.spec, PartF, Form.hasPrime, Bool.or_eq_false_iff]; rw [sp (P := P) f, sp (P := P) g]; tauto
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by
    simp only [Form.spec, PartF, Form.hasPrime, Bool.or_eq_false_iff]; rw [sp (P := P) f, sp (P := P) g]; tauto
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f
  | .historically _ f | .always _ f | .type f _ | .label _ f => by
    simp only [Form.spec, PartF, Form.hasPrime]; exact sp (P := P) f
  | .and _ fs | .or _ fs => by simp only [Form.spec, PartF, Form.hasPrime]; exact spL (P := P) fs
theorem spL {P : Prop} {B : String → Prop} : ∀ (fs : List (F ν Unit)), AllF False B fs ↔ AllF False B (F.specList fs) ∧ F.hasPrimeL fs = false
  | [] => by simp [F.specList, AllF, F.hasPrimeL]
  | f :: fs => by
    simp only [F.specList, gl_cons, F.hasPrimeL, Bool.or_eq_false_iff]; rw [sp (P := P) f, spL (P := P) fs]; tauto
end

theorem noprime {B : String → Prop} {f : F ν Unit} (h : Fr False B f) : F.hasPrime f = false := by
  cases e : F.hasPrime f
  · rfl
  · exact (h.1 e).elim

mutual
/-- A formula whose lets `g` renames, under the check `F.scOk`. -/
theorem sc {B : String → Prop} (g : String → String) : ∀ (f : F ν Unit) (K : List String), F.hasPrime f = false → F.scOk g K f = true →
    Fr False (fun x => (∃ k ∈ K, g k = x) ∨ B x) (F.mapE g f) → Fr False (fun x => x ∈ K ∨ B x) f
  | .mk f u, K, hp, h, hf => by
    simp only [F.scOk, F.hasPrime, F.mapE] at h hp hf
    exact gf_mk.2 (gparts.2 (scF g f K hp h (gparts.1 (gf_mk.1 hf))))
theorem scF {B : String → Prop} (g : String → String) : ∀ (f : Form ν Unit) (K : List String), Form.hasPrime f = false → Form.scOk g K f = true →
    PartF False (fun x => (∃ k ∈ K, g k = x) ∨ B x) (Form.mapE g f) → PartF False (fun x => x ∈ K ∨ B x) f
  | .TT, _, _, _, _ | .FF, _, _, _, _ | .eqConst .., _, _, _, _ => trivial
  | .pred e _, K, _, h, hf => by
    simp only [Form.scOk, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
    simp only [Form.mapE, PartF] at hf ⊢
    rcases h with h | ⟨h, h'⟩
    · exact .inl h
    · rw [h] at hf
      rcases hf with ⟨k, hk, e⟩ | hf
      · exact absurd e (h' k hk)
      · exact .inr hf
  | .pred' .., _, hp, _, _ | .flet' .., _, hp, _, _ => by simp [Form.hasPrime] at hp
  | .flet e _ _ a b, K, hp, h, hf => by
    simp only [Form.scOk, Bool.and_eq_true] at h
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp
    simp only [Form.mapE, PartF] at hf ⊢
    refine ⟨trivial, sc g a K hp.1 h.1.2 hf.2.1, (sc (B := B) g b (e :: K) hp.2 h.2 (hf.2.2.mono fun x hx => ?_)).mono fun x hx => ?_⟩
    · rcases hx with rfl | ⟨k, hk, h⟩ | h
      · exact .inl ⟨e, .head _, rfl⟩
      · exact .inl ⟨k, .tail _ hk, h⟩
      · exact .inr h
    · rcases hx with h | h
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr h)
  | .imp _ a b, K, hp, h, hf | .since _ _ a b, K, hp, h, hf | .until _ _ a b, K, hp, h, hf => by
    simp only [Form.scOk, Bool.and_eq_true] at h
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp
    exact ⟨sc g a K hp.1 h.1 hf.1, sc g b K hp.2 h.2 hf.2⟩
  | .agg _ _ _ _ a, K, hp, h, hf | .top _ _ _ _ a, K, hp, h, hf | .neg a, K, hp, h, hf | .exists _ a, K, hp, h, hf | .forall _ a, K, hp, h, hf
  | .prev _ a, K, hp, h, hf | .next _ a, K, hp, h, hf | .once _ a, K, hp, h, hf | .eventually _ a, K, hp, h, hf | .historically _ a, K, hp, h, hf
  | .always _ a, K, hp, h, hf | .type a _, K, hp, h, hf | .label _ a, K, hp, h, hf => by
    simp only [Form.scOk, Form.hasPrime] at h hp; exact sc g a K hp h hf
  | .and _ fs, K, hp, h, hf | .or _ fs, K, hp, h, hf => by
    simp only [Form.scOk, Form.hasPrime] at h hp; exact scL g fs K hp h hf
theorem scL {B : String → Prop} (g : String → String) : ∀ (fs : List (F ν Unit)) (K : List String), F.hasPrimeL fs = false → F.scOkL g K fs = true →
    AllF False (fun x => (∃ k ∈ K, g k = x) ∨ B x) (F.mapEL g fs) → AllF False (fun x => x ∈ K ∨ B x) fs
  | [], _, _, _, _ => gl_nil
  | f :: fs, K, hp, h, hf => by
    simp only [F.scOkL, Bool.and_eq_true] at h; simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    simp only [F.mapEL] at hf; rw [gl_cons] at hf ⊢
    exact ⟨sc g f K hp.1 h.1 hf.1, scL g fs K hp.2 h.2 hf.2⟩
end
end


section
variable {ν μ : Type}
mutual
theorem fr_mapV (r : ν → μ) : ∀ f : F ν Unit, fr (F.mapV r f) = fr f
  | .mk f _ => by rw [F.mapV, fr, fr]; exact frF_mapV r f
theorem frF_mapV (r : ν → μ) : ∀ f : Form ν Unit, frF (Form.mapV r f) = frF f
  | .TT | .FF | .eqConst .. | .pred .. => rfl
  | .flet _ _ _ f g | .flet' _ _ _ f g | .imp _ f g | .since _ _ f g | .until _ _ f g => by
    simp only [Form.mapV, frF, fr_mapV r f, fr_mapV r g]
  | .pred' _ _ f | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f
  | .historically _ f | .always _ f | .type f _ | .label _ f => by simp only [Form.mapV, frF]; exact fr_mapV r f
  | .and _ fs | .or _ fs => by simp only [Form.mapV, frF]; exact frL_mapV r fs
theorem frL_mapV (r : ν → μ) : ∀ fs : List (F ν Unit), frL (F.mapVList r fs) = frL fs
  | [] => rfl
  | f :: fs => by simp only [F.mapVList, frL, fr_mapV r f, frL_mapV r fs]
end

mutual
theorem prime_mapE (g : String → String) : ∀ f : F ν Unit, F.hasPrime (F.mapE g f) = F.hasPrime f
  | .mk f _ => by rw [F.mapE, F.hasPrime, F.hasPrime]; exact primeF_mapE g f
theorem primeF_mapE (g : String → String) : ∀ f : Form ν Unit, Form.hasPrime (Form.mapE g f) = Form.hasPrime f
  | .TT | .FF | .eqConst .. | .pred .. | .pred' .. | .flet' .. => rfl
  | .flet _ _ _ f k | .imp _ f k | .since _ _ f k | .until _ _ f k => by simp only [Form.mapE, Form.hasPrime, prime_mapE g f, prime_mapE g k]
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f
  | .historically _ f | .always _ f | .type f _ | .label _ f => by simp only [Form.mapE, Form.hasPrime]; exact prime_mapE g f
  | .and _ fs | .or _ fs => by simp only [Form.mapE, Form.hasPrime]; exact primeL_mapE g fs
theorem primeL_mapE (g : String → String) : ∀ fs : List (F ν Unit), F.hasPrimeL (F.mapEL g fs) = F.hasPrimeL fs
  | [] => rfl
  | f :: fs => by simp only [F.mapEL, F.hasPrimeL, prime_mapE g f, primeL_mapE g fs]
end

mutual
/-- Without instances, `freeEv` and `fr` are the same. -/
theorem free_eq : ∀ f : F ν Unit, F.hasPrime f = false → F.freeEv f = fr f
  | .mk f _, h => by simp only [F.hasPrime] at h; rw [F.freeEv, fr]; exact freeF_eq f h
theorem freeF_eq : ∀ f : Form ν Unit, Form.hasPrime f = false → Form.freeEv f = frF f
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ => rfl
  | .pred' .., h | .flet' .., h => by simp [Form.hasPrime] at h
  | .flet _ _ _ f k, h | .imp _ f k, h | .since _ _ f k, h | .until _ _ f k, h => by
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at h; simp only [Form.freeEv, frF, free_eq f h.1, free_eq k h.2]
  | .agg _ _ _ _ f, h | .top _ _ _ _ f, h | .neg f, h | .exists _ f, h | .forall _ f, h | .prev _ f, h | .next _ f, h | .once _ f, h
  | .eventually _ f, h | .historically _ f, h | .always _ f, h | .type f _, h | .label _ f, h => by
    simp only [Form.hasPrime] at h; simp only [Form.freeEv, frF]; exact free_eq f h
  | .and _ fs, h | .or _ fs, h => by simp only [Form.hasPrime] at h; simp only [Form.freeEv, frF]; exact freeL_eq fs h
theorem freeL_eq : ∀ fs : List (F ν Unit), F.hasPrimeL fs = false → F.freeEvL fs = frL fs
  | [], _ => rfl
  | f :: fs, h => by simp only [F.hasPrimeL, Bool.or_eq_false_iff] at h; simp only [F.freeEvL, frL, free_eq f h.1, freeL_eq fs h.2]
end
end

/-- **`convertLets` keeps the free names**, if its check passes. -/
theorem letsOk_free {B : String → Prop} {a b : TyFormula} (ha : Fr False B a) (hb : F.hasPrime b = false) (h : letsOk a b = true) : Fr False B b := by
  have ha' : Fr False B (F.spec (erase a)) := ((sp (P := True) _).1 (mv _ _ ha)).1
  have pb : F.hasPrime (F.spec (erase b)) = false := noprime (B := fun _ => True) ((sp (P := True) _).1 (mv _ _ (show Fr False (fun _ => True) b from
    ⟨fun h => (by rw [hb] at h; cases h), fun _ _ => trivial⟩))).1
  suffices hb' : Fr False B (F.spec (erase b)) by
    refine ⟨fun h => (by rw [hb] at h; cases h), fun x hx => ?_⟩
    have h1 : Fr False (fun x => x ∈ fr (erase b)) (erase b) := ⟨fun h => (by
      have := noprime (B := fun _ => True) (mv Prod.fst _ (show Fr False (fun _ => True) b from ⟨fun h => (by rw [hb] at h; cases h), fun _ _ => trivial⟩))
      unfold erase at h; rw [this] at h; cases h), fun _ h => h⟩
    have h2 : Fr False B (erase b) := (sp (P := True) _).2 ⟨hb', noprime h1⟩
    exact h2.2 x (by rw [show fr (erase b) = fr b from fr_mapV _ _]; exact hx)
  unfold letsOk at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ⟨fun h => (by rw [pb] at h; cases h), al _ _ _ (noprime ha') h ▸ ha'.2⟩
  · unfold renOk at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    have h3 := al _ _ _ (noprime ha') h1
    have pm : ∀ (g : String → String), F.hasPrime (F.mapE g (F.spec (erase b))) = false := fun g => by rw [prime_mapE]; exact pb
    refine (sc (B := B) _ _ [] pb h2 ⟨fun h => (by rw [pm] at h; cases h), fun x hx => .inr (ha'.2 x (h3 ▸ hx))⟩).mono fun x hx => hx.resolve_left (by simp)

/-! ### All passes -/

open EnfflashVerified.LetMapOrder (allRead) in
/-- **Every name in the formula and the lets that the front end gives is a free name of the typed formula or a let given.** -/
theorem front_free {B : String → Prop} {fs : Bool} {used : List String} {f : TyFormula} {lf : LFormula TVar} (hf : Fr False B f)
    (h : lformulaChecked fs false f used = .ok lf) {x : String} (hx : allRead lf x) : B x ∨ ∃ d ∈ lf.lets, d.name = x := by
  obtain ⟨hc, hl, -, -⟩ := Front.lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, p2, -, -, -, h5, -, -, -, hpc⟩ := Front.frontChecks_spec hc
  obtain ⟨-, hpr, -, -, hnd, ls, g, n', -, hrun, -, -, -, -⟩ := Front.pullChecks_spec hpc
  obtain ⟨e1, e2⟩ := Front.lformula_spec hl h2 h5 hrun
  have a2 : Fr False B f2 := convertVars_names (gpn true f hf) h2
  have n3 : F.hasPrime ((convertLets [] f2).run' []) = false := noprime (cl f2 [] [] (a2.mono fun _ _ => trivial))
  have a3 := letsOk_free a2 n3 p2
  have a4 : Fr False B (dropDead false ((convertLets [] f2).run' [])) := dd _ [] a3 fun r hr => hr
  have a5 : Fr True B f5 := ul true false _ [] (ap _ (cf [] _ a4.any)) (fun r hr => hr) _ h5
  have a6 : Fr True B (fixIf fs (simpIf false (pushQ false f5))) := by
    have : Fr True B (simpIf false (pushQ false f5)) := pi _ (pq _ _ _ le_rfl a5)
    unfold fixIf; split
    · exact FreeNames.fs _ this
    · exact this
  have a7 := il _ a6
  obtain ⟨n1, I⟩ := FrontOrder.pullLets_inv hrun hpr hnd (fun x hx => List.mem_append_right _ (LetOrder.letNames_fNames _ x hx))
  have key : x ∈ F.freeEv (F.inl (fixIf fs (simpIf false (pushQ false f5)))) ∨ x ∈ LetOrder.lnames ls := by
    rcases hx with hx | ⟨d, hd, hx⟩
    · rw [e2] at hx
      exact I.out x (EnfNames.names_acIf x (FrontOrder.strip_one (P := (· ∈ fNames (acIf false g))) _ (fun _ h => h) x hx))
    · rw [e1] at hd
      obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd
      exact FrontOrder.reads_mem I.reads d0 h0 x (EnfNames.names_acIf (b := false) (f := d0.body) x hx)
  rcases key with h | h
  · rw [free_eq _ hpr] at h; exact .inl (a7.2 x h)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact .inr ⟨_, by rw [e1]; exact List.mem_map_of_mem hd, rfl⟩

#print axioms front0_free
#print axioms front_free
end EnfflashVerified.FreeNames
