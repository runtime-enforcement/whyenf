/-
  **A `.now` let's switch and its body** (C4 for `.now` lets): where the switch is past-only,
  its existential closure (`compileLets`' `lift`) and the let's body have the same models on the
  let's parameters, so `LetMeansFor` on one gives it on the other (`now_switch_body_plus`,
  `now_switch_body_minus`). The valuations are made total (`Val.ext`) where the formulas do not
  depend on it, so that the existentials can be put back (`strip_intro`).
-/
import Proof.Compiler.KeptNow
import Proof.Compiler.Normalize
import Proof.Compiler.FvVars

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc EnfflashCore

variable {V : Type} [Vals V]

variable {S : Sem V} {N : Names Efc.TVar V}

/-- **The existentials of a formula put back**: a model of the formula without them is one of the formula. -/
theorem strip_intro : ∀ (f : Enf.TF) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ φ0, formula N (Enf.stripExists f) = some φ0 ∧ ∀ (σ : Draft.Str S.voc) v i,
      φ0.sat σ v i → φ.sat σ v i
  | .mk (.exists x g) u, φ, h => by
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φg, hg, rfl⟩ := h
    obtain ⟨φ0, h0, hs⟩ := strip_intro g hg
    refine ⟨φ0, by rw [stripExists_ex]; exact h0, fun σ v i h0s => ⟨v (N.var x), ?_⟩⟩
    have hupd : Function.update v (N.var x) (v (N.var x)) = v := Function.update_eq_self _ _
    show φg.sat σ (Function.update v (N.var x) (v (N.var x))) i
    rw [hupd]; exact hs σ v i h0s
  | .mk (.TT) u, φ, h | .mk .FF u, φ, h | .mk (.eqConst ..) u, φ, h | .mk (.pred ..) u, φ, h
  | .mk (.pred' ..) u, φ, h | .mk (.flet ..) u, φ, h | .mk (.flet' ..) u, φ, h | .mk (.agg ..) u, φ, h
  | .mk (.top ..) u, φ, h | .mk (.neg ..) u, φ, h | .mk (.and ..) u, φ, h | .mk (.or ..) u, φ, h
  | .mk (.imp ..) u, φ, h | .mk (.forall ..) u, φ, h | .mk (.prev ..) u, φ, h | .mk (.next ..) u, φ, h
  | .mk (.once ..) u, φ, h | .mk (.eventually ..) u, φ, h | .mk (.historically ..) u, φ, h
  | .mk (.always ..) u, φ, h | .mk (.since ..) u, φ, h | .mk (.until ..) u, φ, h | .mk (.type ..) u, φ, h
  | .mk (.label ..) u, φ, h => by
    refine ⟨φ, ?_, fun σ v i hs => hs⟩
    simp only [Enf.stripExists, Efc.allExists, List.getLast?_nil, Option.getD_none]
    exact h

variable (hN : DomOk N)
include hN

/-- **Suppressed `.now` lets: from the switch to the body.** The rows of the let are models of the
    closure of its (past-only) switch `tr`; they are models of its body. -/
theorem now_switch_body_minus {f : Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    (hokf : Ok (S := S) N (Enf.stripExists f)) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {tr : Enf.Trigger} (hn : Enf.normalizeTrigger ctx m vars (Enf.Trigger.make (Enf.stripExists f)) true = .possible [tr])
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr.toFormula true)) = some bsw)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    {σ : Draft.Str S.voc}
    {e : S.voc.ℰ} (hsw : Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) body := by
  have hok0 : TOk (S := S) N (Enf.Trigger.make (Enf.stripExists f)) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, hiff⟩ := normalize_iff hN hok0 hn
  rintro i ds hev
  obtain ⟨v, hv, hs⟩ := hsw i ds hev
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨v', hag, hφ'⟩ := (hsem σ i).1 v hs
  have hT : TS N tr σ v' i := (toF_true_iff hN htok σ v' i).1 ⟨β, hβ, hφ'⟩
  have hxs : ∀ a ∈ args, v' (N.var a.1) = v (N.var a.1) :=
    fun a ha => hag _ (hdisj _ (List.mem_map_of_mem ha))
  obtain ⟨-, φ1, hφ1, hs1⟩ := (hiff σ v' i).1 hT
  obtain ⟨φ0, hφ0, hint⟩ := strip_intro (S := S) (N := N) f hf
  have hg : formula (S := S) N (Enf.Trigger.make (Enf.stripExists f)).filter = formula N (Enf.stripExists f) := rfl
  rw [hg, hφ0, Option.some.injEq] at hφ1; subst hφ1
  refine ⟨v', ?_, hint σ _ i hs1⟩
  rw [← hv, List.map_map, List.map_map]
  exact List.map_congr_left fun a ha => hxs a ha

/-- **Caused `.now` lets: from the switch to the body.** The models of the body are models of the
    closure of the let's switch `tr` on the parameters; if those are rows, so are these. -/
theorem now_switch_body_plus {f : Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    (hokf : Ok (S := S) N (Enf.stripExists f)) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {tr : Enf.Trigger} (hn : Enf.normalizeTrigger ctx m vars (Enf.Trigger.make (Enf.stripExists f)) true = .possible [tr])
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr.toFormula true)) = some bsw)
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists f).1.map N.var)
    {σ : Draft.Str S.voc} {e : S.voc.ℰ}
    (hsw : Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) body := by
  have hok0 : TOk (S := S) N (Enf.Trigger.make (Enf.stripExists f)) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, hiff⟩ := normalize_iff hN hok0 hn
  rintro i ds ⟨v, hv, hbs⟩
  obtain ⟨φ0, hφ0, hs⟩ := strip_sat (S := S) (N := N) f hf
  obtain ⟨v', hag, hs0⟩ := hs σ v i hbs
  have hT0 : TS N (Enf.Trigger.make (Enf.stripExists f)) σ v' i := ⟨.inl rfl, φ0, hφ0, hs0⟩
  have hT := (hiff σ v' i).2 hT0
  obtain ⟨β, hβ, hβs⟩ := (toF_true_iff hN htok σ v' i).2 hT
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  refine hsw i ds ⟨v', ?_, (hsem σ i).2 v' hβs⟩
  rw [← hv, List.map_map, List.map_map]
  exact List.map_congr_left fun a ha => hag _ (hdisjb _ (List.mem_map_of_mem ha))

/-- `now_switch_body_minus` for any trigger with the models of the body (`hni`). -/
theorem now_switch_body_minus_of {f : Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    {tr : Enf.Trigger} (hni : TOk (S := S) N tr ∧ ∀ (σ : Draft.Str S.voc) w i,
      TS (S := S) N tr σ w i ↔ TS N (Enf.Trigger.make (Enf.stripExists f)) σ w i)
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr.toFormula true)) = some bsw)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    {σ : Draft.Str S.voc}
    {e : S.voc.ℰ} (hsw : Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) body := by
  obtain ⟨htok, hiff⟩ := hni
  rintro i ds hev
  obtain ⟨v, hv, hs⟩ := hsw i ds hev
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨v', hag, hφ'⟩ := (hsem σ i).1 v hs
  have hT : TS N tr σ v' i := (toF_true_iff hN htok σ v' i).1 ⟨β, hβ, hφ'⟩
  have hxs : ∀ a ∈ args, v' (N.var a.1) = v (N.var a.1) :=
    fun a ha => hag _ (hdisj _ (List.mem_map_of_mem ha))
  obtain ⟨-, φ1, hφ1, hs1⟩ := (hiff σ v' i).1 hT
  obtain ⟨φ0, hφ0, hint⟩ := strip_intro (S := S) (N := N) f hf
  have hg : formula (S := S) N (Enf.Trigger.make (Enf.stripExists f)).filter = formula N (Enf.stripExists f) := rfl
  rw [hg, hφ0, Option.some.injEq] at hφ1; subst hφ1
  refine ⟨v', ?_, hint σ _ i hs1⟩
  rw [← hv, List.map_map, List.map_map]
  exact List.map_congr_left fun a ha => hxs a ha

/-- `now_switch_body_plus` for any trigger with the models of the body (`hni`). -/
theorem now_switch_body_plus_of {f : Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    {tr : Enf.Trigger} (hni : TOk (S := S) N tr ∧ ∀ (σ : Draft.Str S.voc) w i,
      TS (S := S) N tr σ w i ↔ TS N (Enf.Trigger.make (Enf.stripExists f)) σ w i)
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr.toFormula true)) = some bsw)
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists f).1.map N.var)
    {σ : Draft.Str S.voc} {e : S.voc.ℰ}
    (hsw : Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) body := by
  obtain ⟨htok, hiff⟩ := hni
  rintro i ds ⟨v, hv, hbs⟩
  obtain ⟨φ0, hφ0, hs⟩ := strip_sat (S := S) (N := N) f hf
  obtain ⟨v', hag, hs0⟩ := hs σ v i hbs
  have hT0 : TS N (Enf.Trigger.make (Enf.stripExists f)) σ v' i := ⟨.inl rfl, φ0, hφ0, hs0⟩
  have hT := (hiff σ v' i).2 hT0
  obtain ⟨β, hβ, hβs⟩ := (toF_true_iff hN htok σ v' i).2 hT
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  refine hsw i ds ⟨v', ?_, (hsem σ i).2 v' hβs⟩
  rw [← hv, List.map_map, List.map_map]
  exact List.map_congr_left fun a ha => hag _ (hdisjb _ (List.mem_map_of_mem ha))

end EnfflashVerified
