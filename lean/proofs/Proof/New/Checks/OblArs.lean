import Proof.New.Recipes
import Proof.New.Checks.ProgArs
import Proof.New.Checks.FrontFits

/-! # The obligations have the lets' numbers of columns (`oblAr_of`), if every use of a let in the front end's formula and lets has them -/

namespace EnfflashVerified.Checks
open Efc Efc.Enf EnfflashVerified.EnfNames EnfflashVerified.NoCircle EnfflashVerified.LetMapOrder
open Efc.EF (reservedName isPrefix)

/-- What holds of the names holds of the occurrences. -/
theorem occ_of {ν ι : Type} {P : String → Prop} {A : String → Occ → Prop} {f : F ν ι} (h : EnfNames.NF P f) (hA : ∀ n o, P n → A n o) : HasA (fun _ => True) A f :=
  HasA.mono (hasN_iff.1 (nf_iff.1 h)) fun _ _ h _ => hA _ _ h

theorem pre_eq {p p' : String} (hp : p = "Cau_" ∨ p = "Sup_") (hp' : p' = "Cau_" ∨ p' = "Sup_") {x x' : String} (h : p ++ x = p' ++ x') :
    p = p' ∧ x = x' := by
  have := congrArg String.toList h
  rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;> simp [String.toList_append] at this <;> exact ⟨rfl, String.ext this⟩

/-- An obligation of the let `x` has as many arguments as `x` has parameters; no name of the map is one of an obligation. -/
def OblNum (lets : List (LetDef TVar)) (m : LetMap) (n : String) (_ : Bool) (ts : List TT) : Prop :=
  m.find n = none ∧ ∀ p x k, p = "Cau_" ∨ p = "Sup_" → n = p ++ x → letAr lets x = some k → ts.length = k

theorem obl_makes {sg : Efc.Sig} {lets : List (LetDef TVar)} {m : LetMap} (hm : ∀ n, reservedName n = true → m.find n = none)
    (hs : ∀ e ∈ sg.eventNames, reservedName e = false) :
    Makes sg m (fun _ => True) (fun n o => ∀ k, letAr lets n = some k → o.num = k) (OblNum lets m) where
  fix pol n c ts h := by rw [fix_plain _ h.1]; exact h
  obl p e ts hp _ _ hA := ⟨hm _ (reserved_app hp e), fun p' x k hp' h hx => by
    obtain ⟨-, rfl⟩ := pre_eq hp hp' h
    exact hA k hx⟩
  ev c e ts et hm' he hk _ _ := ⟨hm', fun p x k hp h _ => by
    obtain ⟨q, hq, -⟩ := sigEv_out (sigEv_of (ok := fun et => if c then Enftype.isCausable et else Enftype.isSuppressable et) he hk)
    have : e ∈ sg.eventNames := by
      obtain ⟨⟨k, en⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hq
      have h3 : k = e := by simpa using List.find?_some h1
      dsimp only at h2; subst h3 h2
      exact List.mem_filterMap.2 ⟨_, List.mem_of_find?_eq_some h1, rfl⟩
    have := hs e this
    rw [h, reserved_app hp x] at this; cases this⟩

theorem trigger_parts {P : String → Prop} {t : Trigger} (h : EnfNames.NF P (EF.triggerFormula t)) : ∀ f ∈ t.guards.flatten ++ [t.filter], EnfNames.NF P f := by
  unfold EF.triggerFormula at h
  split at h
  · rename_i e; rw [e]; simpa using h
  · have h := mk_iff.1 h
    have h1 := (nl_cons.1 h).1
    have h2 := (nl_cons.1 (nl_cons.1 h).2).1
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨g, hg, hf⟩ := List.mem_flatten.1 hf
      exact mk_iff.1 (mk_iff.1 h1 _ (List.mem_map_of_mem hg)) f hf
    · rw [List.mem_singleton.1 hf]; exact h2

section
variable {sg : Efc.Sig} {py : Option String} {lf : LFormula TVar} {t t' : TNFormula} {pg : EF.Program}

/-- **The synthetic declarations of obligations** are of lets of the front end, with their numbers of parameters. -/
theorem synth_ars (hs : ∀ e ∈ sg.eventNames, reservedName e = false)
    (hcf : EF.compileFront sg py lf t = .ok pg) (hv : EF.revalidate sg t true = .ok t')
    (hmain : ∀ c m f d, t.mainReplay = some (c, m, f, d) → f = lf.formula) (hrec : ∀ q ∈ t.letChecks, FromLet lf.lets q.1)
    (hf : Fits lf.lets lf.formula) (hl : ∀ d ∈ lf.lets, Fits lf.lets d.body) :
    ∀ d ∈ EF.syntheticDecls (EF.eventDecls sg) t'.clauses, ∀ p x, p = "Cau_" ∨ p = "Sup_" → x ∈ t'.letNames → d.name = p ++ x →
      letAr lf.lets x = some d.types.length := by
  have hall := Front.compileFront_all hcf
  have hrf := Front.compileFront_recipes hcf hv
  obtain ⟨-, -, -, hcc⟩ := Front.compileFront_spec hcf
  obtain ⟨tnf2, hv2, hcomp, -, -, -, -, -, hmr, -, ⟨b, at', held, m, f, d, hm0, hrep⟩, hord, -, -, -, -, -, -, -, hlc, lcs, hlcs, hdrop⟩ :=
    checked_main hcc
  rw [hv] at hv2; cases hv2
  have hff := hmain _ _ _ _ hm0
  subst hff
  obtain ⟨hres, htr, -, -, -, -, hltr⟩ := compile_reserved hcomp
  have hnd : (lf.lets.map (·.name)).Nodup := by
    have := hall.2.1
    unfold EF.polsFrontOk at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.2
  -- the names of the maps are lets, which have no name of an obligation
  have nores : ∀ x ∈ t'.letNames, reservedName x = false := by
    intro x hx
    unfold EF.reservedOk at hres
    simpa [reservedName] using List.all_eq_true.1 hres x (List.mem_append_right _ hx)
  have keys : ∀ {m : LetMap}, (∀ q ∈ m, q.1 ∈ t'.letNames) → ∀ n, reservedName n = true → m.find n = none := by
    intro m hm n hn
    cases h : m.find n with
    | none => rfl
    | some v =>
      obtain ⟨⟨k, v'⟩, h1, -⟩ := Option.map_eq_some_iff.1 h
      have h3 : k = n := by simpa using List.find?_some h1
      subst h3
      rw [nores k (hm _ (List.mem_of_find?_eq_some h1))] at hn; cases hn
  unfold EF.letsOrdered at hord
  rw [Bool.and_eq_true, hmr, hm0] at hord
  have hmk : ∀ q ∈ m, q.1 ∈ t'.letNames := fun q hq => by simpa using List.all_eq_true.1 hord.1 q hq
  have hpk : ∀ r ∈ t'.letChecks, ∀ p ∈ r.1.parts, ∀ q ∈ p.m, q.1 ∈ t'.letNames := by
    intro r hr p hp q hq
    have h1 := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hord.2 r hr)).2
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1 p hp) q hq
    dsimp only at h2
    split at h2
    · rename_i h3 _; obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.1 h3; exact he ▸ List.getElem_mem hl
    · cases h2
  -- the clauses of the lets
  have letC : ∀ cl ∈ t'.clauses.drop t'.mainCount, (∀ e ∈ cl.effects, ∃ m, EffOf (OblNum lf.lets m) e) ∧
      ∃ d ∈ lf.lets, ∀ g ∈ cl.trigger.guards, ∃ q args, (q = "Cau_" ∨ q = "Sup_") ∧ args.length = d.args.length ∧ g.head? = some (mkF (.pred (q ++ d.name) args)) := by
    intro cl hcl
    rw [hdrop] at hcl
    obtain ⟨r, dv, cs, hr, h1, h2⟩ := checked_let hlcs hcl
    obtain ⟨d, hd, e1, e2, hp⟩ := hrec _ hr
    refine ⟨fun e he => ?_, d, hd, ?_⟩
    · obtain ⟨p, hp', h3⟩ := rebuildLet_of (S := fun p => OblNum lf.lets p.m) (fun p hp' => by
        have M := obl_makes (sg := sg) (lets := lf.lets) (keys (hpk _ (by rw [hlc]; exact hr) p hp')) hs
        exact ⟨M.fix, fun d' => replay_of (ctx := { sg, b := p.b, allowTable := p.allowTable, held := EF.mainHeld t }) M d' p.t p.body (hp p hp' _ _ (hl d hd))⟩) h1 cl h2 e he
      exact ⟨p.m, h3⟩
    · obtain ⟨p, -, d', cs0, -, c0, -, -, h3⟩ := rebuildLet_from h1 cl h2
      rw [h3]
      intro g hg
      refine ⟨if Enftype.isCausable p.t then "Cau_" else "Sup_", r.args.map fun (v, _) => dummyVar v, by split <;> simp, by rw [List.length_map]; exact congrArg List.length e2, ?_⟩
      have : (if Enftype.isCausable p.t then s!"Cau_{r.name}" else s!"Sup_{r.name}") = (if Enftype.isCausable p.t then "Cau_" else "Sup_") ++ d.name := by
        rw [← e1]; split <;> rfl
      rw [← this]
      unfold guardLetClause at hg
      dsimp only at hg
      split at hg
      · rw [List.mem_singleton.1 hg]; rfl
      · obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg; rfl
  -- the effects of all clauses
  have eff : ∀ cl ∈ t'.clauses, ∀ e ∈ cl.effects, ∃ m, EffOf (OblNum lf.lets m) e := by
    intro cl hcl e he
    rw [← List.take_append_drop t'.mainCount t'.clauses, List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · exact ⟨m, replay_of (ctx := { sg, b, allowTable := at', held }) (obl_makes (keys hmk) hs) d .cau _ hf _ hrep cl hcl e he⟩
    · exact (letC cl hcl).1 e he
  -- an obligation that an effect raises is of a let of the front end
  have front : ∀ cl ∈ t'.clauses, ∀ e ∈ cl.effects, ∀ p x, p = "Cau_" ∨ p = "Sup_" → x ∈ t'.letNames → effName e = some (p ++ x) →
      ∃ k, letAr lf.lets x = some k := by
    intro cl hcl e he p x hp hx hn
    have hr : EF.effRuleName? e = some (p ++ x) := by cases e <;> simpa [effName, EF.effRuleName?] using hn
    have : ∃ b, (x, b) ∈ EF.oblPols t' := by
      unfold EF.oblPols
      have hns : ((t'.clauses.flatMap fun c => c.effects.filterMap EF.effRuleName?).map EF.san).contains (EF.san (p ++ x)) = true := by
        rw [List.contains_iff_mem]
        exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨cl, hcl, List.mem_filterMap.2 ⟨e, he, hr⟩⟩)
      rcases hp with rfl | rfl
      · exact ⟨false, List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨true, by simp, by simp only [if_true]; rw [if_pos hns]; rfl⟩⟩⟩
      · exact ⟨true, List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨false, by simp, by simp only [Bool.false_eq_true, if_false]; rw [if_pos hns]; rfl⟩⟩⟩
    obtain ⟨b, hb⟩ := this
    obtain ⟨-, d, hd, rfl⟩ := (recipesFrontOk_spec hrf).1 _ hb
    exact ⟨_, letAr_mem hnd hd⟩
  let P : String → ℕ → Prop := fun n k => ∀ p x, p = "Cau_" ∨ p = "Sup_" → x ∈ t'.letNames → n = p ++ x → letAr lf.lets x = some k
  refine fun d hd => (synth_inv (P := P) ?_ ?_ d hd).2
  · intro cl hcl e he n hn p x hp hx h
    subst h
    obtain ⟨k, hk⟩ := front cl hcl e he p x hp hx hn
    obtain ⟨m, hm⟩ := eff cl hcl e he
    have : ∃ c, EF.effTarget e = some (p ++ x, c) := by
      cases e <;> simp only [effName, Option.some.injEq, reduceCtorEq] at hn <;> (subst hn; exact ⟨_, rfl⟩)
    obtain ⟨c, hc⟩ := this
    rw [hk, (hm _ _ hc).2 p x k hp rfl hk]
  · intro cl hcl f hf
    rw [← List.take_append_drop t'.mainCount t'.clauses, List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · have h1 := List.all_eq_true.1 htr cl hcl
      have h2 : EnfNames.NF (fun n => reservedName n = false) (EF.triggerFormula cl.trigger) := fun n hn => by
        simpa [reservedName] using List.all_eq_true.1 h1 n hn
      exact occ_of (trigger_parts h2 f hf) fun n o h hr => by rw [h] at hr; cases hr
    · obtain ⟨-, d, hd, hg⟩ := letC cl hcl
      have h1 := Bool.and_eq_true_iff.1 (List.all_eq_true.1 hltr cl hcl)
      have plain : ∀ {f : TF}, (∀ n ∈ fNames f, reservedName n = false) → HasA (fun _ => True) (fun n o => reservedName n = true → ∀ k, o = .use k → P n k) f :=
        fun h => occ_of h fun n o h hr => by rw [h] at hr; cases hr
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨g, hg1, hf⟩ := List.mem_flatten.1 hf
        obtain ⟨q, args, hq, ha, hh⟩ := hg g hg1
        cases g with
        | nil => cases hf
        | cons a g =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          rcases List.mem_cons.1 hf with rfl | hf
          · refine mkA ⟨trivial, fun _ k hk p x hp hx h => ?_⟩
            cases hk
            obtain ⟨-, rfl⟩ := pre_eq hq hp h
            rw [letAr_mem hnd hd, ha]
          · refine plain fun n hn => ?_
            have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1.1 _ hg1) n (by
              rw [List.tail_cons]; exact mem_fNamesL.2 ⟨f, hf, hn⟩)
            simpa using h2
      · rw [List.mem_singleton.1 hf]
        exact plain fun n hn => by simpa using List.all_eq_true.1 h1.2 n hn
end

/-! ### `OblAr`, and check 13 -/

open Efc.Pol (renameLets resugar lets names)

/-- An item with the name of an obligation's let has as many columns as the let has parameters. -/
theorem oblAr_of {ps : Efc.Pol.PSig} {ψ : MFOTL} {sg : Efc.Sig} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool} {t : Enf.TNFormula}
    {py : Option String} {o : Fragment.Out} (h0 : Efc.Pol.front ps ψ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) : OblAr sg o := by
  intro items pc known hst e he x hx p hp hn it hit hd
  obtain ⟨hev, -, -⟩ := front_events h0
  obtain ⟨evs, φ1, hr, hs, -, hsub, hnl, -, -⟩ := front_facts h0
  obtain ⟨b1, b2, b3, -, -⟩ := build_parts h
  obtain ⟨m, lf, c1, c3, c4⟩ := front_of hf
  rw [b1] at c3; cases c3
  have hA := policy_apart hr hs c1
  obtain ⟨ctx, -, hty⟩ := types_of c4
  -- the uses of the lets in the front end's formula
  have hT : Sc (TypeNames.Typed False (· ∈ names φ1) (· ∈ lets φ1) sg) TypeNames.Scope.none f0 :=
    TypeNames.typedCopy_sc (TypeNames.firstPass_names m (TypeNames.resugar_names φ1 ⟨fun _ h => h, fun _ h => h⟩ hs)) c1 fun f' h1 =>
      (h1.elim (FreeNames.convertVars_names (FreeNames.firstPass_free m (FreeNames.resugar_names φ1 hs)))
        (FreeNames.convertVarsOwn_names (FreeNames.firstPass_free m (FreeNames.resugar_names φ1 hs)))).1
  have hfit := front_fits hA hT (fun r hr' he => hnl r hr' (hsub r he))
    (fun r hr' q hq e he => EnfflashVerified.FreshNames.renameLets_apart hr ((TypeNames.front0_names hs c1).2 q hq) (List.mem_append_right _ hr') he) b1
  -- the declaration
  obtain ⟨_, _, _, _, _, _, -, -, hd1, -⟩ := compile_decls' (revalidated_ok b2 b3).1
  rw [hd1, List.mem_append] at he
  rcases he with he | he
  · have := hev _ (decl_event he).1
    rw [hn, reserved_app hp x] at this; cases this
  · obtain ⟨-, -, -, -, -, -, ⟨d0, h1⟩, -, hrc⟩ := id ht
    have hm := synth_ars hev b2 b3 (fun c m f d h2 => by
        obtain ⟨st, -, -, ⟨c', m', h3, -⟩, -⟩ := LetMapOrder.types_main hty nf (.head _)
        rw [h1, h3] at h2; cases h2; rfl)
      (fun q hq => by obtain ⟨k, hk⟩ := hrc q hq; exact LetMapOrder.types_recipes hty nf (.head _) _ hk) hfit.1 hfit.2 e he p x hp hx hn
    obtain ⟨d, hd2, rfl, h3⟩ := letAr_of hm
    rw [← h3]
    exact (items_front hr hs hf ht b1 b2 b3 hst (d.name, d.args.length) (List.mem_append_left _ (List.mem_map_of_mem hd2)) it hit hd).symm

/-- **Check 13 of `Fragment.checks`, for what `front` gives**, comes down to its sizes. -/
theorem check13 {ps : Efc.Pol.PSig} {ψ : MFOTL} {sg : Efc.Sig} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool} {t : Enf.TNFormula}
    {py : Option String} {o : Fragment.Out} (h0 : Efc.Pol.front ps ψ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) (hsz : SizesStatic o sg f0 = true) :
    Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf = true := check13_of h0 hf ht h hsz (oblAr_of h0 hf ht h)

#print axioms check13
#print axioms synth_ars
end EnfflashVerified.Checks
