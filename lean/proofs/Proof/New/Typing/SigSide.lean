/-
  **The front end's signature and form** (for `side_of`): `sig_of`: the compiler's signature says of the events what the policy's says, and no LET has the name
  of an event; `form_of`: the form of the statement (`Tried`, Accepts.lean) is the compiler's formula and LETs, if these are in normal form.
-/
import Proof.New.Typing.SideOf
import Proof.New.Checks.FrontArs
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
open EnfflashVerified (MFOTL)
open EnfflashVerified.Accept
namespace GuardKeep

/-! ## The signature -/

theorem front_events {ps : Efc.Pol.PSig} {ψ : MFOTL} {s : Efc.Sig} {f : Efc.Formula} (h : Efc.Pol.front ps ψ = .ok (s, f)) : Efc.Pol.sigEvents s = ps.events := by
  unfold Efc.Pol.front at h
  dsimp only at h
  obtain ⟨s0, -, h⟩ := Enf.except_bind_ok h
  generalize Efc.Pol.readable s0 = s1 at h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
  rename_i he
  rw [pure_bind] at h
  have e : s = s1 := by
    clear he
    repeat' first
      | (split at h)
      | (rw [pure_bind] at h)
      | (exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _))
    all_goals first
      | cases h
      | (obtain ⟨g, hg, h⟩ := Enf.except_bind_ok h; cases h; rfl)
  subst e
  exact EnfflashVerified.Bridge.decls_eq (by simpa [bne] using he)

/-- **What the compiler's signature says of the events**, and the LETs of the front end's result have other names. -/
theorem sig_of {ps : Efc.Pol.PSig} {ψ : MFOTL} {f : Efc.Formula} {ctx : Enf.Ctx} (h : Efc.Pol.front ps ψ = .ok (ctx.sg, f)) {m fs : Bool} {f0 : TyFormula} {lf : LFormula TVar}
    (h1 : typedCopy ctx.sg (firstPass m f) = .ok f0) (h3 : lformulaChecked fs false f0 (ctx.sg.usedNames f0) = .ok lf) : SigOf ps ctx lf := by
  have ev := front_events h
  have get : ∀ d ∈ ps.events, ∃ p, ctx.sg.find? d.event = some (.pred p) ∧ d.causable = p.enftype.isCausable ∧ d.suppressable = p.enftype.isSuppressable := fun d hd => by
    obtain ⟨p, hp, -, -, -, -, h4, h5⟩ := EnfflashVerified.Bridge.mem_sigEvents.1 (ev ▸ hd); exact ⟨p, hp, h4, h5⟩
  obtain ⟨evs, φ', hr, hs, -, hev, hno, -, hb⟩ := EnfflashVerified.Checks.front_facts h
  refine ⟨fun e ⟨d, hd, hc, he⟩ => ?_, fun e ⟨d, hd, hc, he⟩ => ?_, fun e he hin => ?_⟩
  · obtain ⟨p, a, b, -⟩ := get d hd; exact ⟨p, he ▸ a, b ▸ hc⟩
  · obtain ⟨p, a, -, b⟩ := get d hd; exact ⟨p, he ▸ a, b ▸ hc⟩
  · have hm : e ∈ evs := by
      rcases he with ⟨d, hd, rfl⟩ | rfl | rfl
      · obtain ⟨p, a, -⟩ := get d hd; exact hev _ ⟨p, a⟩
      · exact hb _ (by simp [Efc.Pol.builtins])
      · exact hb _ (by simp [Efc.Pol.builtins])
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hin
    rcases EnfflashVerified.Checks.front_letsE h3 hr' with ⟨r0, h5, ho⟩ | ⟨a, ha, k, hk, h5⟩
    · have h6 := (EnfflashVerified.TypeNames.front0_names hs h1).2 r0 h5
      have := EnfflashVerified.Checks.of_apart (fun e he => EnfflashVerified.FreshNames.renameLets_apart hr h6 (List.mem_append_left _ hm) he) ho
      exact hno r0 h6 (this ▸ hm)
    · rw [h5] at he
      rcases he with ⟨d, hd, he⟩ | he | he
      · obtain ⟨p, hp, -⟩ := get d hd
        have hu : d.event ∈ ctx.sg.usedNames f0 := List.mem_append_left _ (EnfflashVerified.Checks.isEvent_mem (EnfflashVerified.Checks.isEvent_iff.2 ⟨p, hp⟩))
        refine EnfflashVerified.FreshNames.startAt_new ha hk (.inl rfl) hu ?_
        rw [he, String.append_empty]; rfl
      all_goals
        have := congrArg String.toList he
        simp only [EF.stems, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [String.toList_append] at this

/-! ## The form -/

mutual
theorem noTy_sh {A : String → Prop} : ∀ (f : TF), Shape.Sh A f → NoTy f
  | .mk f u, h => by
    rw [Shape.sh_mk] at h
    rw [NoTy]
    cases f with
    | TT | FF | eqConst | pred => trivial
    | neg f | label _ f | once _ f | prev _ f | historically _ f | next _ f | always _ f | eventually _ f => exact noTy_sh f h
    | «exists» x f => exact noTy_sh f h.2
    | and _ fs | or _ fs => exact noTyL_sh fs h.2
    | imp _ f g | «until» _ _ f g => exact ⟨noTy_sh f h.2.1, noTy_sh g h.2.2⟩
    | since _ _ f g => exact ⟨noTy_sh f h.1, noTy_sh g h.2⟩
    | _ => exact h.elim
theorem noTyL_sh {A : String → Prop} : ∀ (fs : List TF), Shape.ShL A fs → NoTyL fs
  | [], _ => trivial
  | f :: fs, h => ⟨noTy_sh f h.1, noTyL_sh fs h.2⟩
end
theorem noTy_strip : ∀ (f : TF), NoTy (Enf.stripExists f) → NoTy f
  | .mk f i, h => by
    by_cases he : ∃ x g, f = .exists x g
    · obtain ⟨x, g, rfl⟩ := he
      rw [EnfflashVerified.stripExists_ex] at h
      rw [NoTy, NoTyF]; exact noTy_strip g h
    · push_neg at he
      rwa [(EnfflashVerified.stripExists_other f i he).1] at h
theorem noTy_body {A : String → Prop} {f : TF} (h : ShB A f) : NoTy f := by
  unfold ShB at h
  split at h
  all_goals first
    | exact noTy_sh f h
    | (rename_i e
       refine noTy_strip f ?_
       generalize Enf.stripExists f = g at e
       obtain ⟨g, i⟩ := g
       simp only [F.form] at e; subst e
       rw [NoTy, NoTyF]
       first | exact noTy_sh _ h | exact ⟨noTy_sh _ h.1, noTy_sh _ h.2⟩)

/-- **The form of the statement is the front end's.** -/
theorem form_of {val : String → EnfflashVerified.Const} {lf : LFormula TVar} {L : EnfflashVerified.Accept.Form} (hn : Norm val lf) (hf : IsFormula lf.formula L.χ)
    (hl : List.Forall₂ (fun d d' => d'.e = d.name ∧ d'.xs = d.args.map (·.1.1) ∧ IsFormula d.body d'.φ) lf.lets L.lets) :
    Tr lf.formula L.χ ∧ List.Forall₂ IsLet lf.lets L.lets := by
  refine ⟨tr_of (noTy_sh _ hn.shape) hf, ?_⟩
  have hb : ∀ d ∈ lf.lets, NoTy d.body := fun d hd => by
    obtain ⟨pre, post, e⟩ := List.append_of_mem hd
    exact noTy_body (hn.lets pre d post e).1
  generalize lf.lets = ds at hl hb
  generalize L.lets = Ls at hl
  induction hl with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.1, h.2.1, tr_of (hb _ (.head _)) h.2.2⟩ (ih fun d hd => hb d (.tail _ hd))
end GuardKeep
