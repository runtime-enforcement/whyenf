/-
  **The compiler's clauses are those of `Δ`** (D4): `Mat m Δ cs`: each effect of a clause of `cs` is that of a clause of `Δ` (a LET's name is that
  of the request for it), and the trigger has no atoms beyond the condition there. Each step of `replay` keeps this.
-/
import Proof.New.Typing.Atoms
import Proof.New.Typing.TyD
import Proof.New.Typing.ByOf
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Efc Efc.Enf AuxAll AuxRules AtomsOf
namespace GuardKeep

mutual
/-- The atoms of a formula, with those inside an applied LET. -/
def ats : TF → List (String × List TT)
  | .mk f _ => atsF f
def atsF : Form TVar Unit → List (String × List TT)
  | .TT | .FF | .eqConst .. => []
  | .pred e ts => [(e, ts)]
  | .pred' e ts f => (e, ts) :: ats f
  | .flet _ _ _ f g | .flet' _ _ _ f g => ats f ++ ats g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => ats f
  | .and _ fs | .or _ fs => atsL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => ats f ++ ats g
def atsL : List TF → List (String × List TT)
  | [] => []
  | f :: fs => ats f ++ atsL fs
end

mutual
theorem ha_ats {P : String → List TT → Prop} : ∀ f : TF, HA P f ↔ ∀ a ∈ ats f, P a.1 a.2
  | .mk f _ => by rw [HA, ats]; exact ha_atsF f
theorem ha_atsF {P : String → List TT → Prop} : ∀ f : Form TVar Unit, HAo P f ↔ ∀ a ∈ atsF f, P a.1 a.2
  | .TT | .FF | .eqConst .. => by simp [HAo, atsF]
  | .pred e ts => by simp [HAo, atsF]
  | .pred' e ts f => by simp only [HAo, atsF, ha_ats f, List.mem_cons, or_imp, forall_and, forall_eq]
  | .flet _ _ _ f g | .flet' _ _ _ f g => by simp only [HAo, atsF, ha_ats f, ha_ats g, List.mem_append, or_imp, forall_and, true_and]
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => by rw [HAo, atsF]; exact ha_ats f
  | .and _ fs | .or _ fs => by rw [HAo, atsF]; exact ha_atsL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by simp only [HAo, atsF, ha_ats f, ha_ats g, List.mem_append, or_imp, forall_and]
theorem ha_atsL {P : String → List TT → Prop} : ∀ fs : List TF, HAs P fs ↔ ∀ a ∈ atsL fs, P a.1 a.2
  | [] => by simp [HAs, atsL]
  | f :: fs => by simp only [HAs, atsL, ha_ats f, ha_atsL fs, List.mem_append, or_imp, forall_and]
end

/-- `b` is `a`, or `a` with the endings `_pos`, `_neg` that the compiler gives to LETs with two switches. -/
inductive RN (m : LetMap) (a : String) : String → Prop
  | refl : RN m a a
  | step {b} (pol : Bool) : RN m a b → RN m a (fixPredicateNames m pol b)

/-- The atoms of the condition `c`, up to these endings. -/
def AC (m : LetMap) (c : TF) (e : String) (ts : List TT) : Prop := ∃ a, (a, ts) ∈ ats c ∧ RN m a e

/-- The name that is caused or suppressed: the event, or the request for the LET. -/
def Base (m : LetMap) (d : Eff) (n : String) : Prop :=
  (m.find d.e = none ∧ n = d.e) ∨ ((m.find d.e).isSome = true ∧ n = if d.sup then s!"Sup_{d.e}" else s!"Cau_{d.e}")

/-- The effect is `d`. -/
def EM (m : LetMap) : Effect → Eff → Prop
  | .cau r ts, d => d.later = false ∧ ts = d.ts ∧ (d.sup = true → (m.find d.e).isSome = true) ∧ ∃ n, Base m d n ∧ RN m n r
  | .sup r ts, d => d.later = false ∧ ts = d.ts ∧ d.sup = true ∧ m.find d.e = none ∧ RN m d.e r
  | .evCau _ r ts _, d | .nextCau _ r ts, d => d.later = true ∧ ts = d.ts ∧ (d.sup = true → (m.find d.e).isSome = true) ∧ ∃ n, Base m d n ∧ RN m n r
  | .nextSup _ r ts, d => d.later = true ∧ ts = d.ts ∧ d.sup = true ∧ m.find d.e = none ∧ RN m d.e r
  | _, _ => False

/-- **Each effect of the clauses is one of `Δ`, and its trigger has no atoms beyond the condition there.** -/
def Mat (m : LetMap) (Δ : List DC) (cs : List Clause) : Prop :=
  ∀ cl ∈ cs, ∀ e ∈ cl.effects, ∃ d ∈ Δ, EM m e d.eff ∧ TA (AC m d.cond) cl.trigger

variable [AuxRules.CC] {ctx : Ctx} {m : LetMap}

theorem ac_self {c : TF} : HA (AC m c) c := (ha_ats c).2 fun a h => ⟨a.1, h, .refl⟩
theorem ac_sub {c c' : TF} (h : ∀ a ∈ ats c, a ∈ ats c') : ∀ e ts, AC m c e ts → AC m c' e ts := fun _ _ ⟨a, h1, h2⟩ => ⟨a, h _ h1, h2⟩
theorem ta_mono {P P' : String → List TT → Prop} (h : ∀ e ts, P e ts → P' e ts) {t : Trigger} (ht : TA P t) : TA P' t :=
  ⟨ha_mono h _ ht.1, fun g hg => ha_monoL h _ (ht.2 g hg)⟩
theorem ta_tt {P : String → List TT → Prop} {t : Trigger} (h : (t.guards.isEmpty && match t.filter.form with | .TT => true | _ => false) = true) : TA P t := by
  obtain ⟨gs, ⟨f, i⟩⟩ := t
  simp only [Bool.and_eq_true, List.isEmpty_iff, F.form] at h
  obtain ⟨rfl, h⟩ := h
  cases f <;> first | exact ⟨gf_mk.2 (gparts.2 trivial), fun _ h => nomatch h⟩ | cases h

theorem Mat.sub {Δ Δ' cs} (h : Mat m Δ cs) (hs : ∀ d ∈ Δ, d ∈ Δ') : Mat m Δ' cs := fun cl hc e he =>
  let ⟨d, h1, h2⟩ := h cl hc e he; ⟨d, hs d h1, h2⟩
theorem Mat.append {Δ Δ' cs cs'} (h : Mat m Δ cs) (h' : Mat m Δ' cs') : Mat m (Δ ++ Δ') (cs ++ cs') := fun cl hc =>
  (List.mem_append.1 hc).elim (h.sub (fun _ => List.mem_append_left _) cl) (h'.sub (fun _ => List.mem_append_right _) cl)
theorem Mat.label {Δ cs} {s : String} (h : Mat m Δ cs) : Mat m Δ (cs.map fun cl => { cl with labels := s :: cl.labels }) := by
  intro cl hc; obtain ⟨c, h0, rfl⟩ := List.mem_map.1 hc; exact h c h0
theorem mat_nil {Δ} : Mat m Δ [{ trigger := Trigger.make (mkF .TT), effects := [], labels := [] }] := by
  intro cl hc e he; rw [List.mem_singleton.1 hc] at he; cases he

theorem Mat.fix {Δ cs} (h : Mat m Δ cs) : Mat m Δ (fixC m cs) := by
  have e : fixC m cs = cs.map (EnfflashVerified.renCl m) := EnfflashVerified.fixSols_one m cs _ _
  rw [e]
  intro cl hc e he
  obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  obtain ⟨d, h1, h2, h3⟩ := h c hc0 e0 he0
  have hr : ∀ c pol e ts, AC m c e ts → AC m c (fixPredicateNames m pol e) ts := fun c pol e ts ⟨a, h1, h2⟩ => ⟨a, h1, .step pol h2⟩
  refine ⟨d, h1, ?_, ren (hr _) _ _ h3.1, fun g hg => ?_⟩
  · cases e0 with
    | cau | evCau | nextCau => obtain ⟨a, b, c, n, k, l⟩ := h2; exact ⟨a, b, c, n, k, .step _ l⟩
    | sup | nextSup => obtain ⟨a, b, c, k, l⟩ := h2; exact ⟨a, b, c, k, .step _ l⟩
    | _ => exact h2.elim
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
    exact ren (hr _) _ _ (h3.2 g0 hg0 f0 hf0)

theorem ats_and {c : TF} {gs : List TF} : ∀ {a}, a ∈ ats (mkF (.and .N (c :: gs))) ↔ a ∈ ats c ∨ ∃ g ∈ gs, a ∈ ats g := by
  have : ∀ (gs : List TF) a, a ∈ atsL gs ↔ ∃ g ∈ gs, a ∈ ats g := by
    intro gs; induction gs with
    | nil => simp [atsL]
    | cons g gs ih => intro a; simp [atsL, ih]
  intro a
  unfold mkF
  rw [ats, atsF, atsL, List.mem_append, this]

theorem Mat.filter {Δ cs} {l gs : List TF} (h : Mat m Δ cs) (hl : ∀ o ∈ l, o ∈ gs) :
    Mat m (Δ.map (DC.and gs)) (filterCls (fun flt => andN (flt :: l)) cs) := by
  intro cl hc e he
  obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc
  obtain ⟨d, h1, h2, h3⟩ := h c hc0 e he
  have k := ta_mono (ac_sub fun a ha => ats_and.2 (.inl ha)) h3 (P' := AC m (DC.and gs d).cond)
  refine ⟨_, List.mem_map.2 ⟨d, h1, rfl⟩, h2, gac _ (gf_mk.2 (gparts.2 (gl_cons.2 ⟨k.1, fun o ho => ?_⟩))), k.2⟩
  exact ha_mono (ac_sub fun a ha => ats_and.2 (.inr ⟨o, hl o ho, ha⟩)) _ ac_self

theorem Mat.ev {G u D W Δ cs cls i j} {c : Bool} {held : Option Held} (hi : InvC m G u D W cs) (hk : u = .act ∨ u = .free ∧ i.hasZero = true) (h : Mat m Δ cs) (e : evPart i j held c cs = some cls) :
    Mat m (Δ.map DC.put) cls := by
  unfold evPart at e
  rw [evCls_one] at e
  obtain ⟨cls', hs, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  swap; · cases e
  cases e
  intro c hc e he
  obtain ⟨cl, hcl, e1⟩ := optM_mem hs c hc
  have hu : ∀ e ∈ cl.effects, ∃ r ts, e = Effect.cau r ts := by
    rcases hk with rfl | ⟨rfl, -⟩
    · exact (hi.2.2 cl hcl).2.2
    · exact (hi.2 cl hcl).2
  unfold evOne at e1
  split at e1
  swap; · cases e1
  rename_i ht
  split at e1
  swap; · cases e1
  rename_i es hes
  cases e1
  obtain ⟨e0, h0, e2⟩ := exM_mem hes e he
  obtain ⟨d, h1, h2, h3⟩ := h cl hcl e0 h0
  obtain ⟨r, ts, rfl⟩ := hu e0 h0
  cases e2
  refine ⟨_, List.mem_map.2 ⟨d, h1, rfl⟩, ⟨rfl, h2.2⟩, ta_tt ?_⟩
  exact (Bool.and_eq_true_iff.1 ht).1

theorem next_inv {is : List Interval} {cs cls : List Clause} (h : nextCls is cs = some cls) : ∀ c ∈ cls, ∃ cl ∈ cs, nextC is cl = .ok (some c) := by
  obtain ⟨os, hos⟩ := mapM_ok (l := cs) (f := nextC is) fun cl hc => nextC_ok
  have e : nextClauses is true [(cs, .TT, .leaf)] = .ok ([(cs, Constr.TT, Deriv.leaf)].filterMap fun s => (optAll os).map (·, s.2)) :=
    filterMapM_pure fun a ha => by
      obtain rfl := List.mem_singleton.1 ha
      show (cs.mapM (nextC is) >>= _) = _
      rw [hos]; rfl
  have hn : optAll os = some cls := by
    unfold nextCls at h
    rw [e] at h
    cases ho : optAll os <;> rw [ho] at h <;> cases h; rfl
  intro c hc
  obtain ⟨o, ho, e1⟩ := optM_mem (f := id) hn c hc
  obtain ⟨cl, hcl, e2⟩ := exM_mem hos o ho
  cases e1; exact ⟨cl, hcl, e2⟩

theorem Mat.next {G D W Δ cs cls is} (hi : InvC m G .nxt D W cs) (h : Mat m Δ cs) (e : nextCls is cs = some cls) : Mat m (Δ.map DC.put) cls := by
  intro c hc e he
  obtain ⟨cl, hcl, e1⟩ := next_inv ‹_› c hc
  have hu := hi.2.2 cl hcl
  unfold nextC at e1
  split at e1
  swap; · cases e1
  obtain ⟨es, hes, e1⟩ := except_bind_ok e1
  cases e1
  obtain ⟨e0, h0, e2⟩ := exM_mem hes e he
  obtain ⟨d, h1, h2, h3⟩ := h cl hcl e0 h0
  rcases hu with ⟨-, -, hu⟩ | ⟨a, ts, i, ls, -, rfl⟩
  · obtain ⟨r, ts, rfl⟩ := hu e0 h0
    cases e2
    exact ⟨_, List.mem_map.2 ⟨d, h1, rfl⟩, ⟨rfl, h2.2⟩, ta_tt rfl⟩
  · obtain rfl := List.mem_singleton.1 h0
    cases e2
    exact ⟨_, List.mem_map.2 ⟨d, h1, rfl⟩, ⟨rfl, h2.2⟩, ta_tt rfl⟩

theorem Mat.quant {Δ cs cls x} (h21 : quantStep ctx m true = quantStepC ctx m true) (h : Mat m Δ cs) (e : quantCls ctx m true x cs = some cls) : Mat m Δ cls := by
  intro c hc e he
  obtain ⟨cl, hcl, e1⟩ := optM_mem ‹_› c hc
  split at e1
  swap; · cases e1
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨d, h1, h2, h3⟩ := h cl hcl e he
  rw [h21] at ht
  have ht := ta_fold h3 ht
  refine ⟨d, h1, h2, ?_⟩
  change TA _ (guardOwn ctx m true x t)
  unfold guardOwn
  rw [h21]
  split
  · cases e : quantStepC ctx m true x (some t) with
    | none => exact ht
    | some t' => exact ta_step ht e
  · exact ht
end GuardKeep
