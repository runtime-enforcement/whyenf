/-
  **C9: `Total` holds of the formulas that the front end hands to `aux`.** `Sh A f` is syntactic: no side given, no LET, aggregation,
  FORALL, UNTIL or ALWAYS inside, the events and lets satisfy `A`, no variable `_h0`, floats that keep their bits; below an EVENTUALLY
  only what is caused without condition (`Cj`). `total`: then `aux` cannot fail (`AuxAll.Total`), and each formula that is delayed is `HeldAll.Good`.
-/
import Proof.New.Typing.AuxFine
import Proof.New.Typing.ShapeSimp
import Proof.Front.QuantFv
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf AuxAll AuxRules
namespace Shape

mutual
def TOk : TT → Prop
  | .var x => x.1 ≠ "_h0"
  | .const d => Canon.dom d
  | .app _ ts => TsOk ts
def TsOk : List TT → Prop
  | [] => True
  | t :: ts => TOk t ∧ TsOk ts
end

mutual
/-- Causing `f` (`b = true`) or making it false only causes events, without a condition. -/
def Cj (b : Bool) : TF → Prop | .mk f _ => CjF b f
def CjF (b : Bool) : Form TVar Unit → Prop
  | .TT | .pred .. => b = true
  | .FF => b = false
  | .neg f => Cj (!b) f
  | .label _ f => Cj b f
  | .exists _ f => b = true ∧ Cj b f
  | .and _ fs => b = true ∧ CjL b fs
  | .or _ fs => b = false ∧ CjL b fs
  | .imp _ f g => b = false ∧ Cj true f ∧ Cj false g
  | _ => False
def CjL (b : Bool) : List TF → Prop
  | [] => True
  | f :: fs => Cj b f ∧ CjL b fs
end

mutual
def Sh (A : String → Prop) : TF → Prop | .mk f _ => ShF A f
def ShF (A : String → Prop) : Form TVar Unit → Prop
  | .TT | .FF => True
  | .eqConst t d => TOk t ∧ Canon.dom d
  | .pred e ts => A e ∧ TsOk ts
  | .neg f | .label _ f | .once _ f | .prev _ f | .historically _ f | .next _ f => Sh A f
  | .exists x f => x.1 ≠ "_h0" ∧ Sh A f
  | .eventually _ f => Cj true f ∧ Sh A f
  | .and s fs | .or s fs => s = .N ∧ ShL A fs
  | .imp s f g => s = .N ∧ Sh A f ∧ Sh A g
  | .since _ _ f g => Sh A f ∧ Sh A g
  | .always _ f => Sh A f
  | .until s _ f g => s = .N ∧ Sh A f ∧ Sh A g ∧ (f.form = .TT → Cj true g)
  | _ => False
def ShL (A : String → Prop) : List TF → Prop
  | [] => True
  | f :: fs => Sh A f ∧ ShL A fs
end

theorem cj_mk {b f i} : Cj b (.mk f i) ↔ CjF b f := by simp only [Cj]
theorem sh_mk {A f i} : Sh A (.mk f i) ↔ ShF A f := by simp only [Sh]
theorem cjl_iff {b} : ∀ {fs : List TF}, CjL b fs ↔ ∀ f ∈ fs, Cj b f
  | [] => by simp [CjL]
  | f :: fs => by simp [CjL, cjl_iff (fs := fs)]
theorem shl_iff {A} : ∀ {fs : List TF}, ShL A fs ↔ ∀ f ∈ fs, Sh A f
  | [] => by simp [ShL]
  | f :: fs => by simp [ShL, shl_iff (fs := fs)]

/-! ## `subst` keeps it -/

def VOk (v : VMap TVar TT) : Prop := ∀ p ∈ v, TOk p.2
theorem VOk.remove {v x} (h : VOk v) : VOk (VMap.remove v x) := fun p hp => h p (List.mem_filter.1 hp).1

mutual
theorem tok_subst {v} (hv : VOk v) : ∀ t : TT, TOk t → TOk (t.subst v)
  | .var x, h => by
    rw [Efc.Term.subst]
    cases e : VMap.find v x with
    | none => exact h
    | some u =>
      unfold VMap.find at e
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
      exact hv p (List.mem_of_find?_eq_some hp)
  | .const d, h => by rw [Efc.Term.subst]; exact h
  | .app f ts, h => by rw [Efc.Term.subst]; simp only [TOk] at h ⊢; exact toks_subst hv ts h
theorem toks_subst {v} (hv : VOk v) : ∀ ts : List TT, TsOk ts → TsOk (ts.map (·.subst v))
  | [], _ => trivial
  | t :: ts, h => by simp only [TsOk, List.map_cons] at h ⊢; exact ⟨tok_subst hv t h.1, toks_subst hv ts h.2⟩
end

/-- `subst` makes no `⊤`. -/
theorem tt_subst {v : VMap TVar TT} : ∀ {f g : TF}, subst v f = .ok g → g.form = .TT → f.form = .TT
  | .mk f u, g, h, hg => by
    unfold subst at h
    cases f with
    | TT => rfl
    | FF | eqConst | pred => cases h; cases hg
    | neg | prev | once | historically | eventually | always | next | type | label | and | or =>
      obtain ⟨_, e, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, _, rfl⟩ := except_map_ok e
      cases h; cases hg
    | pred' | «exists» | «forall» | flet | flet' =>
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, e, h⟩ := EnfflashVerified.except_bind_ok h
      cases e; cases h; cases hg
    | imp | since | «until» =>
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, e, h⟩ := EnfflashVerified.except_bind_ok h
      cases e; cases h; cases hg
    | agg | top =>
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, e, h⟩ := EnfflashVerified.except_bind_ok h
      cases e; cases h; cases hg

mutual
theorem sh_subst {A} : ∀ (f : TF) {v}, VOk v → Sh A f → ∃ g, subst v f = .ok g ∧ Sh A g ∧ ∀ b, Cj b f → Cj b g
  | .mk f u, v, hv, h => by
    rw [sh_mk] at h
    unfold subst
    cases f with
    | TT | FF => exact ⟨_, rfl, sh_mk.2 h, fun b hb => hb⟩
    | eqConst t d => exact ⟨_, rfl, sh_mk.2 ⟨tok_subst hv t h.1, h.2⟩, fun b hb => (cj_mk.1 hb).elim⟩
    | pred e ts => exact ⟨_, rfl, sh_mk.2 ⟨h.1, toks_subst hv ts h.2⟩, fun b hb => cj_mk.2 (by simpa only [CjF] using cj_mk.1 hb)⟩
    | «exists» x f =>
      obtain ⟨g, h1, h2, h3⟩ := sh_subst f hv.remove h.2
      exact ⟨.mk (.exists x g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 ⟨h.1, h2⟩, fun b hb => cj_mk.2 ⟨(cj_mk.1 hb).1, h3 b (cj_mk.1 hb).2⟩⟩
    | neg f =>
      obtain ⟨g, h1, h2, h3⟩ := sh_subst f hv h
      exact ⟨.mk (.neg g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 h2, fun b hb => cj_mk.2 (h3 _ (cj_mk.1 hb))⟩
    | label s f =>
      obtain ⟨g, h1, h2, h3⟩ := sh_subst f hv h
      exact ⟨.mk (.label s g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 h2, fun b hb => cj_mk.2 (h3 _ (cj_mk.1 hb))⟩
    | once i f =>
      obtain ⟨g, h1, h2, -⟩ := sh_subst f hv h
      exact ⟨.mk (.once i g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 h2, fun b hb => (cj_mk.1 hb).elim⟩
    | prev i f =>
      obtain ⟨g, h1, h2, -⟩ := sh_subst f hv h
      exact ⟨.mk (.prev i g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 h2, fun b hb => (cj_mk.1 hb).elim⟩
    | historically i f =>
      obtain ⟨g, h1, h2, -⟩ := sh_subst f hv h
      exact ⟨.mk (.historically i g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 h2, fun b hb => (cj_mk.1 hb).elim⟩
    | always i f =>
      obtain ⟨g, h1, h2, -⟩ := sh_subst f hv h
      exact ⟨.mk (.always i g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 h2, fun b hb => (cj_mk.1 hb).elim⟩
    | «until» s i f f' =>
      obtain ⟨g, h1, h2, -⟩ := sh_subst f hv h.2.1
      obtain ⟨g', h1', h2', h3'⟩ := sh_subst f' hv h.2.2.1
      refine ⟨.mk (.until s i g g') u, by dsimp only; rw [h1, h1']; rfl, sh_mk.2 ⟨h.1, h2, h2', fun hg => h3' _ (h.2.2.2 (tt_subst h1 hg))⟩, fun b hb => (cj_mk.1 hb).elim⟩
    | next i f =>
      obtain ⟨g, h1, h2, -⟩ := sh_subst f hv h
      exact ⟨.mk (.next i g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 h2, fun b hb => (cj_mk.1 hb).elim⟩
    | eventually i f =>
      obtain ⟨g, h1, h2, h3⟩ := sh_subst f hv h.2
      exact ⟨.mk (.eventually i g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 ⟨h3 _ h.1, h2⟩, fun b hb => (cj_mk.1 hb).elim⟩
    | and s fs =>
      obtain ⟨g, h1, h2, h3⟩ := shl_subst fs hv h.2
      exact ⟨.mk (.and s g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 ⟨h.1, h2⟩, fun b hb => cj_mk.2 ⟨(cj_mk.1 hb).1, h3 b (cj_mk.1 hb).2⟩⟩
    | or s fs =>
      obtain ⟨g, h1, h2, h3⟩ := shl_subst fs hv h.2
      exact ⟨.mk (.or s g) u, by dsimp only; rw [h1]; rfl, sh_mk.2 ⟨h.1, h2⟩, fun b hb => cj_mk.2 ⟨(cj_mk.1 hb).1, h3 b (cj_mk.1 hb).2⟩⟩
    | imp s f f' =>
      obtain ⟨g, h1, h2, h3⟩ := sh_subst f hv h.2.1
      obtain ⟨g', h1', h2', h3'⟩ := sh_subst f' hv h.2.2
      exact ⟨.mk (.imp s g g') u, by dsimp only; rw [h1, h1']; rfl, sh_mk.2 ⟨h.1, h2, h2'⟩, fun b hb =>
        cj_mk.2 ⟨(cj_mk.1 hb).1, h3 _ (cj_mk.1 hb).2.1, h3' _ (cj_mk.1 hb).2.2⟩⟩
    | since s i f f' =>
      obtain ⟨g, h1, h2, -⟩ := sh_subst f hv h.1
      obtain ⟨g', h1', h2', -⟩ := sh_subst f' hv h.2
      exact ⟨.mk (.since s i g g') u, by dsimp only; rw [h1, h1']; rfl, sh_mk.2 ⟨h2, h2'⟩, fun b hb => (cj_mk.1 hb).elim⟩
    | _ => simp only [ShF] at h
theorem shl_subst {A} : ∀ (fs : List TF) {v}, VOk v → ShL A fs → ∃ gs, substList v fs = .ok gs ∧ ShL A gs ∧ ∀ b, CjL b fs → CjL b gs
  | [], v, hv, h => ⟨[], by rw [substList]; rfl, h, fun _ h => h⟩
  | f :: fs, v, hv, h => by
    simp only [ShL] at h
    obtain ⟨g, h1, h2, h3⟩ := sh_subst f hv h.1
    obtain ⟨gs, h1', h2', h3'⟩ := shl_subst fs hv h.2
    exact ⟨g :: gs, by rw [substList, h1, h1']; rfl, ⟨h2, h2'⟩, fun b hb => by simp only [CjL] at hb ⊢; exact ⟨h3 b hb.1, h3' b hb.2⟩⟩
end

/-! ## `Good` -/

mutual
theorem tok_canon : ∀ t : TT, TOk t → Canon.term t
  | .var _, _ => trivial
  | .const _, h => by simpa only [TOk, Canon.term] using h
  | .app _ ts, h => by simp only [TOk, Canon.term] at h ⊢; exact toks_canon ts h
theorem toks_canon : ∀ ts : List TT, TsOk ts → Canon.terms ts
  | [], _ => trivial
  | t :: ts, h => by simp only [TsOk, Canon.terms] at h ⊢; exact ⟨tok_canon t h.1, toks_canon ts h.2⟩
end
theorem toks_vars : ∀ ts : List TT, TsOk ts → ∀ x ∈ Efc.Term.fvList ts, x.1 ≠ "_h0"
  | [], _, x, hx => by simp [Efc.Term.fvList] at hx
  | .var y :: ts, h, x, hx => by
    simp only [TsOk, TOk] at h
    rw [Efc.Term.fvList] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.mem_singleton.1 hx]; exact h.1
    · exact toks_vars ts h.2 x hx
  | .const _ :: ts, h, x, hx => by
    simp only [TsOk] at h
    rw [Efc.Term.fvList] at hx
    exact toks_vars ts h.2 x (by simpa using hx)
  | .app _ us :: ts, h, x, hx => by
    simp only [TsOk, TOk] at h
    rw [Efc.Term.fvList] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact toks_vars us h.1 x hx
    · exact toks_vars ts h.2 x hx

/-- What `HeldAll.Good` asks, for the free variables as a list. -/
def Gd (A : String → Prop) (f : TF) : Prop := CoreKeep.Core f ∧ Canon.form f ∧ (∀ n ∈ fNames f, A n) ∧ ∀ x ∈ fv f, x.1 ≠ "_h0"
def GdL (A : String → Prop) (fs : List TF) : Prop := CoreKeep.CoreL fs ∧ Canon.forms fs ∧ (∀ n ∈ fNamesL fs, A n) ∧ ∀ x ∈ fvs fs, x.1 ≠ "_h0"

theorem un {x : TVar} {l : List TVar} : x ∈ setOfList l ↔ x ∈ l := by simp [setOfList, List.mem_eraseDups, List.mem_mergeSort]

/-- `Sh` without what it says of sides and of EVENTUALLY. -/
def Ws (A : String → Prop) : TF → Prop := ShapeSimp.W (fun e ts => A e ∧ TsOk ts) (fun t d => TOk t ∧ Canon.dom d) fun x => x.1 ≠ "_h0"
def WsL (A : String → Prop) : List TF → Prop := ShapeSimp.WL (fun e ts => A e ∧ TsOk ts) (fun t d => TOk t ∧ Canon.dom d) fun x => x.1 ≠ "_h0"
mutual
theorem ws_of {A} : ∀ f : TF, Sh A f → Ws A f
  | .mk f u, h => by
    rw [sh_mk] at h
    refine ShapeSimp.gf_mk.2 ?_
    cases f with
    | TT | FF => trivial
    | eqConst | pred => exact h
    | neg f | label _ f | once _ f | prev _ f | historically _ f | next _ f | always _ f => exact ws_of f h
    | eventually _ f => exact ws_of f h.2
    | «exists» x f => exact ⟨h.1, ws_of f h.2⟩
    | and _ fs | or _ fs => exact wsL_of fs h.2
    | imp _ f g => exact ⟨ws_of f h.2.1, ws_of g h.2.2⟩
    | since _ _ f g => exact ⟨ws_of f h.1, ws_of g h.2⟩
    | «until» _ _ f g => exact ⟨ws_of f h.2.1, ws_of g h.2.2.1⟩
    | _ => exact h.elim
theorem wsL_of {A} : ∀ fs : List TF, ShL A fs → WsL A fs
  | [], _ => ShapeSimp.gl_nil
  | f :: fs, h => ShapeSimp.gl_cons.2 ⟨ws_of f h.1, wsL_of fs h.2⟩
end

mutual
theorem good_of' {A} : ∀ f : TF, Ws A f → Gd A f
  | .mk f u, h => by
    replace h := ShapeSimp.gf_mk.1 h
    cases f with
    | TT | FF => exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF], by simp only [Canon.form, Canon.frm], by simp [fNames, formNames], by simp [fv, fvForm]⟩
    | eqConst t d =>
      refine ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF], by simp only [Canon.form, Canon.frm]; exact ⟨tok_canon t h.1, h.2⟩, by simp [fNames, formNames], fun x hx => ?_⟩
      rw [fv, fvForm, un] at hx
      exact toks_vars [t] ⟨h.1, trivial⟩ x hx
    | pred e ts =>
      refine ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF], by simp only [Canon.form, Canon.frm]; exact toks_canon ts h.2, fun n hn => ?_, fun x hx => ?_⟩
      · rw [fNames, formNames] at hn; rw [List.mem_singleton.1 hn]; exact h.1
      · rw [fv, fvForm, un] at hx; exact toks_vars ts h.2 x hx
    | neg f | label _ f | once _ f | prev _ f | historically _ f | next _ f | always _ f =>
      obtain ⟨h1, h2, h3, h4⟩ := good_of' f h
      exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF]; exact h1, by simp only [Canon.form, Canon.frm]; exact h2, by rw [fNames, formNames]; exact h3,
        by rw [fv, fvForm]; exact h4⟩
    | eventually _ f =>
      obtain ⟨h1, h2, h3, h4⟩ := good_of' f h
      exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF]; exact h1, by simp only [Canon.form, Canon.frm]; exact h2, by rw [fNames, formNames]; exact h3,
        by rw [fv, fvForm]; exact h4⟩
    | «exists» _ f =>
      obtain ⟨h1, h2, h3, h4⟩ := good_of' f h.2
      exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF]; exact h1, by simp only [Canon.form, Canon.frm]; exact h2, by rw [fNames, formNames]; exact h3,
        fun x hx => by rw [fv, fvForm] at hx; exact h4 x (List.mem_filter.1 hx).1⟩
    | and _ fs | or _ fs =>
      obtain ⟨h1, h2, h3, h4⟩ := goodL_of fs h
      exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF]; exact h1, by simp only [Canon.form, Canon.frm]; exact h2, by rw [fNames, formNames]; exact h3,
        fun x hx => by rw [fv, fvForm, un] at hx; exact h4 x hx⟩
    | imp _ f g =>
      obtain ⟨h1, h2, h3, h4⟩ := good_of' f h.1
      obtain ⟨k1, k2, k3, k4⟩ := good_of' g h.2
      exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF]; exact ⟨h1, k1⟩, by simp only [Canon.form, Canon.frm]; exact ⟨h2, k2⟩,
        fun n hn => by rw [fNames, formNames] at hn; exact (List.mem_append.1 hn).elim (h3 n) (k3 n),
        fun x hx => by rw [fv, fvForm, setUnion, un] at hx; exact (List.mem_append.1 hx).elim (h4 x) (k4 x)⟩
    | since _ _ f g =>
      obtain ⟨h1, h2, h3, h4⟩ := good_of' f h.1
      obtain ⟨k1, k2, k3, k4⟩ := good_of' g h.2
      exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF]; exact ⟨h1, k1⟩, by simp only [Canon.form, Canon.frm]; exact ⟨h2, k2⟩,
        fun n hn => by rw [fNames, formNames] at hn; exact (List.mem_append.1 hn).elim (h3 n) (k3 n),
        fun x hx => by rw [fv, fvForm, setUnion, un] at hx; exact (List.mem_append.1 hx).elim (h4 x) (k4 x)⟩
    | «until» _ _ f g =>
      obtain ⟨h1, h2, h3, h4⟩ := good_of' f h.1
      obtain ⟨k1, k2, k3, k4⟩ := good_of' g h.2
      exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF]; exact ⟨h1, k1⟩, by simp only [Canon.form, Canon.frm]; exact ⟨h2, k2⟩,
        fun n hn => by rw [fNames, formNames] at hn; exact (List.mem_append.1 hn).elim (h3 n) (k3 n),
        fun x hx => by rw [fv, fvForm, setUnion, un] at hx; exact (List.mem_append.1 hx).elim (h4 x) (k4 x)⟩
    | «forall» x f =>
      obtain ⟨h1, h2, h3, h4⟩ := good_of' f h.2
      exact ⟨by simp only [CoreKeep.Core, CoreKeep.CoreF]; exact h1, by simp only [Canon.form, Canon.frm]; exact h2, by rw [fNames, formNames]; exact h3,
        fun y hy => by rw [fv, fvForm] at hy; exact h4 y (List.mem_filter.1 hy).1⟩
    | _ => exact h.elim
theorem goodL_of {A} : ∀ fs : List TF, WsL A fs → GdL A fs
  | [], _ => ⟨by simp only [CoreKeep.CoreL], by simp only [Canon.forms], by simp [fNamesL], by simp [fvs]⟩
  | f :: fs, h => by
    replace h := ShapeSimp.gl_cons.1 h
    obtain ⟨h1, h2, h3, h4⟩ := good_of' f h.1
    obtain ⟨k1, k2, k3, k4⟩ := goodL_of fs h.2
    exact ⟨by simp only [CoreKeep.CoreL]; exact ⟨h1, k1⟩, by simp only [Canon.forms]; exact ⟨h2, k2⟩,
      fun n hn => by rw [fNamesL] at hn; exact (List.mem_append.1 hn).elim (h3 n) (k3 n),
      fun x hx => by rw [fvs] at hx; exact (List.mem_append.1 hx).elim (h4 x) (k4 x)⟩
end

theorem good_of {A} (f : TF) (h : Sh A f) : Gd A f := good_of' f (ws_of f h)
/-- … and of the simplified negation (for ALWAYS made false). -/
theorem good_neg {A} (f : TF) (h : Sh A f) : Gd A (acSimplify (negF f)) := good_of' _ (ShapeSimp.gac _ (ShapeSimp.gf_mk.2 (ws_of f h)))

/-! ## Below an EVENTUALLY: only causing -/

variable {ctx : Ctx} {m : LetMap}
def Cu (cs : List Clause) : Prop := ∀ cl ∈ cs, ∀ e ∈ cl.effects, ∃ r ts, e = Effect.cau r ts

theorem Cu.fix {cs} (h : Cu cs) : Cu (fixC m cs) := by
  have e : fixC m cs = cs.map (EnfflashVerified.renCl m) := EnfflashVerified.fixSols_one m cs _ _
  rw [e]
  intro cl hc e he
  obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  obtain ⟨r, ts, rfl⟩ := h c hc0 e0 he0
  exact ⟨_, _, rfl⟩
theorem cu_one {tr : Trigger} {r ts} : Cu [{ trigger := tr, effects := [.cau r ts], labels := [] }] := by
  intro cl hc e he
  rw [List.mem_singleton.1 hc] at he
  exact ⟨_, _, List.mem_singleton.1 he⟩
theorem cu_nil {tr : Trigger} : Cu [{ trigger := tr, effects := [], labels := [] }] := by
  intro cl hc e he
  rw [List.mem_singleton.1 hc] at he
  cases he

theorem cu_ev {i j held cs cls} (h : Cu cs) (e : evPart i j held false cs = some cls) : Quiet cls := by
  unfold evPart at e
  rw [evCls_one] at e
  obtain ⟨cls', h1, h2⟩ := Option.bind_eq_some_iff.1 e
  split at h2
  · cases h2
    intro cl hc ef he
    obtain ⟨c, hcs, h3⟩ := optM_mem h1 cl hc
    unfold evOne at h3
    split at h3
    · split at h3
      · rename_i es hes
        cases h3
        obtain ⟨e0, he0, h4⟩ := exM_mem hes ef he
        obtain ⟨r, ts, rfl⟩ := h c hcs e0 he0
        cases h4; rfl
      · cases h3
    · cases h3
  · cases h2

local macro "backC" ht:term " at " h:ident : tactic => `(tactic| (unfold replay at $h:ident; simp only [($ht).cau.1, ($ht).cau.2, F.form] at $h:ident))
local macro "backS" ht:term " at " h:ident : tactic => `(tactic| (unfold replay at $h:ident; simp only [($ht).sup.1, ($ht).sup.2, F.form] at $h:ident))

theorem cu_list {t hl} {fs : List TF} {ds : List Deriv} {cs}
    (h : ∀ f ∈ fs, ∀ d cs, replay (At ctx hl) m t f d = some cs → Cu cs)
    (hr : ((fs.zip ds).attach.mapM fun (x : {x // x ∈ fs.zip ds}) => replay (At ctx hl) m t x.1.1 x.1.2) = some cs) : Cu cs.flatten := by
  rw [mapM_attach' (fs.zip ds) fun x => replay (At ctx hl) m t x.1 x.2] at hr
  intro cl hc
  obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 hc
  obtain ⟨x, hx, e⟩ := optM_mem hr c h1
  exact h x.1 (List.of_mem_zip hx).1 x.2 c e cl h2

theorem map_ok' {α β : Type} {g : α → β} {x : Except String α} {b : β} (h : g <$> x = .ok b) : ∃ a, x = .ok a ∧ g a = b := by
  cases x with
  | error => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem size_mem {f : TF} : ∀ {fs : List TF}, f ∈ fs → F.size f < F.sizeL fs + 1
  | [], h => nomatch h
  | g :: fs, h => by
    rw [F.sizeL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := size_mem h; omega

mutual
theorem cj_subst (v) : ∀ (f : TF) {g b}, subst v f = .ok g → Cj b f → Cj b g
  | .mk f u, g, b, e, h => by
    rw [cj_mk] at h
    unfold subst at e
    cases f with
    | TT | FF | pred => cases e; exact cj_mk.2 h
    | neg f =>
      obtain ⟨_, e', e⟩ := EnfflashVerified.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := map_ok' e'; cases e
      exact cj_mk.2 (cj_subst v f e1 h)
    | label _ f =>
      obtain ⟨_, e', e⟩ := EnfflashVerified.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := map_ok' e'; cases e
      exact cj_mk.2 (cj_subst v f e1 h)
    | «exists» x f =>
      obtain ⟨_, e1, e⟩ := EnfflashVerified.except_bind_ok e; obtain ⟨_, e', e⟩ := EnfflashVerified.except_bind_ok e; cases e'; cases e
      exact cj_mk.2 ⟨h.1, cj_subst _ f e1 h.2⟩
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := EnfflashVerified.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := map_ok' e'; cases e
      exact cj_mk.2 ⟨h.1, cjl_subst v fs e1 h.2⟩
    | imp _ f k =>
      obtain ⟨_, e1, e⟩ := EnfflashVerified.except_bind_ok e; obtain ⟨_, e2, e⟩ := EnfflashVerified.except_bind_ok e
      obtain ⟨_, e', e⟩ := EnfflashVerified.except_bind_ok e; cases e'; cases e
      exact cj_mk.2 ⟨h.1, cj_subst v f e1 h.2.1, cj_subst v k e2 h.2.2⟩
    | _ => exact h.elim
theorem cjl_subst (v) : ∀ (fs : List TF) {gs b}, substList v fs = .ok gs → CjL b fs → CjL b gs
  | [], gs, b, e, h => by rw [substList] at e; cases e; exact h
  | f :: fs, gs, b, e, h => by
    rw [substList] at e
    obtain ⟨g1, e1, e⟩ := EnfflashVerified.except_bind_ok e; obtain ⟨g2, e2, e⟩ := EnfflashVerified.except_bind_ok e; cases e
    simp only [CjL] at h ⊢
    exact ⟨cj_subst v f e1 h.1, cjl_subst v fs e2 h.2⟩
end

theorem cj_cu : ∀ (n : Nat) (f : TF), F.size f < n → ∀ b, Cj b f → ∀ t, Pol b t → ∀ hl d cs, replay (At ctx hl) m t f d = some cs → Cu cs
  | 0, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, .mk f u, hn, b, h, t, ht, hl, d, cs, hr => by
    have ih := cj_cu n
    rw [cj_mk] at h
    rw [F.size] at hn
    cases f with
    | TT =>
      cases h
      cases d <;> backC ht at hr <;> first | (cases hr; exact cu_nil.fix) | cases hr
    | FF =>
      cases h
      cases d <;> backS ht at hr <;> first | (cases hr; exact cu_nil.fix) | cases hr
    | pred e ts =>
      cases h
      cases d <;> backC ht at hr <;> try (cases hr; done)
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      split at h0
      · cases h0; exact cu_one.fix
      · split at h0
        · split at h0
          · cases h0; exact cu_one.fix
          · cases h0
        · cases h0
    | neg f =>
      have hs : F.size f < n := by rw [Form.size] at hn; omega
      cases b
      · cases d <;> backS ht at hr <;> try (cases hr; done)
        obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
        exact (ih f hs _ h _ ht.neg _ _ _ h0).fix
      · cases d <;> backC ht at hr <;> try (cases hr; done)
        obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
        exact (ih f hs _ h _ ht.neg _ _ _ h0).fix
    | label s f =>
      have hs : F.size f < n := by rw [Form.size] at hn; omega
      have fin : ∀ {c0 c1}, Cu c1 → (c1.map fun cl => { cl with labels := s :: cl.labels }) = c0 → Cu c0 := by
        rintro _ c1 h1 rfl cl hc
        obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc
        exact h1 c hc0
      cases b
      · cases d <;> backS ht at hr <;> try (cases hr; done)
        obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
        obtain ⟨c1, h9, h8⟩ := Option.map_eq_some_iff.1 h0
        exact (fin (ih f hs _ h _ ht _ _ _ h9) h8).fix
      · cases d <;> backC ht at hr <;> try (cases hr; done)
        obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
        obtain ⟨c1, h9, h8⟩ := Option.map_eq_some_iff.1 h0
        exact (fin (ih f hs _ h _ ht _ _ _ h9) h8).fix
    | «exists» x f =>
      obtain ⟨rfl, h⟩ := h
      have hs : F.size f < n := by rw [Form.size] at hn; omega
      cases d <;> backC ht at hr <;> try (cases hr; done)
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      split at h0
      · rename_i g' hg'
        refine (ih g' (by rw [size_subst _ _ hg']; exact hs) true ?_ _ ht _ _ _ h0).fix
        exact cj_subst _ _ hg' h
      · cases h0
    | and s fs =>
      obtain ⟨rfl, h⟩ := h
      cases d <;> backC ht at hr <;> try (cases hr; done)
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      split at h0
      · obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
        refine (cu_list (fun f hf d cs hr => ih f ?_ _ (cjl_iff.1 h f hf) _ ht _ _ _ hr) h9).fix
        have := size_mem hf; rw [Form.size] at hn; omega
      · cases h0
    | or s fs =>
      obtain ⟨rfl, h⟩ := h
      cases d <;> backS ht at hr <;> try (cases hr; done)
      obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
      split at h0
      · obtain ⟨c1, h9, rfl⟩ := Option.map_eq_some_iff.1 h0
        refine (cu_list (fun f hf d cs hr => ih f ?_ _ (cjl_iff.1 h f hf) _ ht _ _ _ hr) h9).fix
        have := size_mem hf; rw [Form.size] at hn; omega
      · cases h0
    | imp s f g =>
      obtain ⟨rfl, h1, h2⟩ := h
      rw [Form.size] at hn
      cases d with
      | all ds =>
        match ds with
        | [a, a'] =>
          backS ht at hr
          obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
          split at h0
          · rename_i c1 c2 e1 e2
            cases h0
            refine Cu.fix fun cl hc => (List.mem_append.1 hc).elim (ih f (by omega) _ h1 _ ht.neg _ _ _ e1 cl) (ih g (by omega) _ h2 _ ht _ _ _ e2 cl)
          · cases h0
        | [] | [_] | _ :: _ :: _ :: _ => backS ht at hr; cases hr
      | _ => backS ht at hr; cases hr
    | _ => exact h.elim

/-! ## `Total` -/

theorem sh_destruct {A} : ∀ (f : TF), Sh A f → ∀ g ∈ (destructNexts f).2, Sh A g
  | .mk f u, h, g, hg => by
    cases f with
    | next i f =>
      rw [destructNexts] at hg
      rw [sh_mk] at h
      rcases List.mem_cons.1 hg with rfl | hg
      · exact h
      · exact sh_destruct f h g hg
    | _ => simp [destructNexts] at hg
theorem sh_last {A} {f : TF} (h : Sh A f) : Sh A (lastNext f) := by
  unfold lastNext
  cases e : (f :: (destructNexts f).2).getLast? with
  | none => exact h
  | some x =>
    rcases List.mem_cons.1 (List.mem_of_getLast? e) with rfl | hx
    · exact h
    · exact sh_destruct f h x hx

/-- **C9.** `hz`: the compiler's values for bound variables are canonical; for floats this is that `0.0` keeps its bits (Lean cannot decide it,
    `Float` is opaque). It follows from a test that the binary runs: `dummy_ok` in Types.lean. -/
theorem total {A P : String → Prop} (hz : ∀ x : TVar, TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p) :
    ∀ (n : Nat) (f : TF), F.size f < n → Sh A f → Total ctx m (fun _ g => HeldAll.Good P g) f
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, .mk f u, hn, h => by
    have ih := total hz hP hs n
    rw [sh_mk] at h
    rw [F.size] at hn
    cases f with
    | TT => exact .tt
    | FF => exact .ff
    | eqConst => exact .eq
    | pred e ts => exact .pred (hs e h.1)
    | neg f => rw [Form.size] at hn; exact .neg (ih f (by omega) h)
    | label s f => rw [Form.size] at hn; exact .label (ih f (by omega) h)
    | once => exact .once
    | prev => exact .prev
    | historically => exact .historically
    | since => exact .since
    | and s fs =>
      obtain ⟨rfl, h⟩ := h
      rw [Form.size] at hn
      exact .and fun f hf => ih f (by have := size_mem hf; omega) (shl_iff.1 h f hf)
    | or s fs =>
      obtain ⟨rfl, h⟩ := h
      rw [Form.size] at hn
      exact .or fun f hf => ih f (by have := size_mem hf; omega) (shl_iff.1 h f hf)
    | imp s f g =>
      obtain ⟨rfl, h1, h2⟩ := h
      rw [Form.size] at hn
      exact .imp (ih f (by omega) h1) (ih g (by omega) h2)
    | next i f =>
      rw [Form.size] at hn
      exact .next (ih _ (by have := size_lastNext f; omega) (sh_last h))
    | eventually i f =>
      rw [Form.size] at hn
      obtain ⟨h1, h2, h3, h4⟩ := good_of f h.2
      exact .ev (ih f (by omega) h.2) ⟨h1, h2, fun k hk => (hP k (h3 k hk)).1, fun k hk => (hP k (h3 k hk)).2, h4⟩
        fun t ht hl cs d hr held cls hc => cu_ev (cj_cu _ f (Nat.lt_succ_self _) true h.1 t ht hl d cs hr) hc
    | always i f =>
      rw [Form.size] at hn
      obtain ⟨h1, h2, h3, h4⟩ := good_neg f h
      exact .alw (ih f (by omega) h) ⟨h1, h2, fun k hk => (hP k (h3 k hk)).1, fun k hk => (hP k (h3 k hk)).2, h4⟩
    | «until» s i f g =>
      rw [Form.size] at hn
      obtain ⟨rfl, h1, h2, h3⟩ := h
      have a1 := ih f (by omega) h1
      have a2 := ih g (by omega) h2
      exact .until a1 a2 (fun e => ih _ (by simp only [F.size, Form.size]; have : 0 < F.size f := by { cases f; simp [F.size] }; omega) (sh_mk.2 ⟨h3 e, h2⟩))
        (.or fun k hk => by
          rcases List.mem_cons.1 hk with rfl | hk
          · exact a1
          · rw [List.mem_singleton.1 hk]; exact a2)
    | «exists» x f =>
      rw [Form.size] at hn
      have hv : VOk [(x, dummyForVar x)] := by
        intro p hp
        rw [List.mem_singleton.1 hp]; exact hz x
      obtain ⟨g, h1, h2, -⟩ := sh_subst f hv h.2
      exact .ex (ih f (by omega) h.2) h1 (ih g (by rw [size_subst _ _ h1]; omega) h2)
    | _ => simp only [ShF] at h
end Shape
