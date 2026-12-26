/-
  **The switch of a let that reads the future.** Its trigger's filter `tr.filter` reads the
  future; the engine's switch replaces it with `makePastOnly true tr.filter`, which the compiler
  checks equal to `pastUnder false tr.filter`, a past formula that the filter implies
  (`pastUnder_good`). So the switch holds wherever the trigger does (`over_ts`), and the models
  of the let's body are among the switch's (`now_switch_body_plus_over`).
-/
import Proof.Compiler.NowBody
import Proof.Compiler.PastUnderTr

namespace EnfflashVerified
open Paper Efc EnfflashCore

variable {V : Type} [Vals V]

variable {S : Sem V} {N : Names Efc.TVar V}

/-- The trigger with the over-approximated filter holds wherever the trigger does. -/
theorem over_ts (hN : DomOk N) {tr : Enf.Trigger} (htok : TOk (S := S) N tr) {f' b : Enf.TF}
    (hpu : Enf.pastUnder false tr.filter = .ok b) (hbeq : Efc.F.beq f' b = true) (hpl : f'.plain = true) :
    TOk (S := S) N { tr with filter := f' } ∧
      ∀ σ v i, TS (S := S) N tr σ v i → TS (S := S) N { tr with filter := f' } σ v i := by
  have hb : Tr (S := S) N b := pastUnder_tr N false _ _ hpu htok.2.2
  have hfe : formula (S := S) N f' = formula N b := formula_beq hN f' b hbeq hpl
  refine ⟨⟨htok.1, hpl, by rw [Tr, hfe]; exact hb⟩, ?_⟩
  rintro σ v i ⟨hg, φ, hφ, hs⟩
  obtain ⟨φ', hφ'⟩ := hb
  refine ⟨hg, φ', by rw [hfe]; exact hφ', ?_⟩
  exact (pastUnder_good N false _ _ hpu φ φ' hφ hφ' σ v i).2 rfl hs

/-- **A let that reads the future: from its switch to its body.** The models of the body are
    models of the closure of the over-approximated switch `tr'` on the parameters; if those are
    rows, so are these. -/
theorem now_switch_body_plus_over (hN : DomOk N) {f : Enf.TF} {body : UFormula S.voc}
    (hf : formula N f = some body)
    (hokf : Ok (S := S) N (Enf.stripExists f)) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {tr : Enf.Trigger} (hn : Enf.normalizeTrigger ctx m vars (Enf.Trigger.make (Enf.stripExists f)) true = .possible [tr])
    {tr' : Enf.Trigger} (htok' : TOk (S := S) N tr')
    (hTT : ∀ σ v i, TS (S := S) N tr σ v i → TS (S := S) N tr' σ v i)
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr'.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr'.toFormula true)) = some bsw)
    (hfvb : body.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists f).1.map N.var)
    (d : S.voc.𝔻) {σ : Str S.voc.toSignature} {e : S.voc.ℰ}
    (hsw : Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) body := by
  have hok0 : TOk (S := S) N (Enf.Trigger.make (Enf.stripExists f)) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨-, hiff⟩ := normalize_iff hN hok0 hn
  rintro i ds ⟨v, hv, hbs⟩
  have hvs : ∀ y ∈ body.fv, (v y).isSome := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hfvb hy)
    exact args_some hv a ha
  obtain ⟨φ0, hφ0, hs⟩ := strip_sat_total (S := S) (N := N) f hf
  obtain ⟨v', htot, hag, hs0⟩ := hs σ (v.ext d) i (ext_some v d) (sat_ext d hvs hbs)
  have hT0 : TS N (Enf.Trigger.make (Enf.stripExists f)) σ v' i := ⟨.inl rfl, φ0, hφ0, hs0⟩
  have hT := hTT σ v' i ((hiff σ v' i).2 hT0)
  obtain ⟨β, hβ, hβs⟩ := (toF_true_iff hN htok' σ v' i).2 hT
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  refine hsw i ds ⟨v', ?_, (hsem σ i).2 v' (fun z _ => htot _) hβs⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [hag _ (hdisjb _ (List.mem_map_of_mem ha)), ext_of_some d (args_some hv a ha)]

end EnfflashVerified
