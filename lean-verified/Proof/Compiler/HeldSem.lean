/-
  What a held let means (`Efc.Enf.heldSpec`): where its trigger holds, so does its inner
  formula (`heldSpecMake_sound`), through the reverse of guard pulling (`quantFold_rev`) and
  `pastUnder_sound`.
-/
import Proof.Compiler.Guard
import Proof.Compiler.PastUnder
import Proof.Compiler.FvVars

namespace EnfflashVerified
open Paper Efc Logic


open Efc.Enf in
mutual
theorem pastUnder_plain : ∀ (p : Bool) (f f' : TF), pastUnder p f = .ok f' → f'.plain = true
  | p, .mk g u, f', h => pastUnderForm_plain p g f' h

theorem pastUnderForm_plain : ∀ (p : Bool) (g : Efc.Form Efc.TVar Unit) (f' : TF), pastUnderForm p g = .ok f' →
    f'.plain = true
  | p, .TT, f', h | p, .FF, f', h | p, .eqConst _ _, f', h | p, .pred _ _, f', h => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | p, .neg f, f', h => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simpa [mkF, Efc.F.plain, Efc.Form.plain] using pastUnder_plain (!p) f a ha
  | p, .and s fs, f', h | p, .or s fs, f', h => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simpa [mkF, Efc.F.plain, Efc.Form.plain] using pastUnderList_plain p fs a ha
  | p, .imp s f g, f', h => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [mkF, Efc.F.plain, Efc.Form.plain, pastUnder_plain _ f a ha, pastUnder_plain p g b hb]
  | p, .since s i f g, f', h => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [mkF, Efc.F.plain, Efc.Form.plain, pastUnder_plain p f a ha, pastUnder_plain p g b hb]
  | p, .until s i f g, f', h => by
    simp only [pastUnderForm] at h
    split at h
    · exact pastUnder_plain true g f' (by rename_i hz; obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.1 hz; exact h)
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; split <;> rfl
  | p, .eventually i f, f', h => by
    simp only [pastUnderForm] at h
    split at h
    · exact pastUnder_plain true f f' (by rename_i hz; obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.1 hz; exact h)
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; split <;> rfl
  | p, .next _ _, f', h | p, .always _ _, f', h => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; split <;> rfl
  | p, .exists _ f, f', h | p, .forall _ f, f', h | p, .prev _ f, f', h | p, .once _ f, f', h
  | p, .historically _ f, f', h | p, .label _ f, f', h => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simpa [mkF, Efc.F.plain, Efc.Form.plain] using pastUnder_plain p f a ha
  | p, .pred' _ _ _, f', h | p, .flet _ _ _ _ _, f', h | p, .flet' _ _ _ _ _, f', h
  | p, .agg _ _ _ _ _, f', h | p, .top _ _ _ _ _, f', h | p, .type _ _, f', h => by
    simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h

theorem pastUnderList_plain : ∀ (p : Bool) (fs fs' : List TF), pastUnderList p fs = .ok fs' →
    Efc.F.plainList fs' = true
  | p, [], fs', h => by
    simp only [pastUnderList, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | p, f :: fs, fs', h => by
    simp only [pastUnderList] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [Efc.F.plainList, pastUnder_plain p f a ha, pastUnderList_plain p fs b hb]
end

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- The guards and the filter of a trigger are plain. -/
def TPlain (t : Enf.Trigger) : Prop := (∀ l ∈ t.guards, ∀ g ∈ l, g.plain = true) ∧ t.filter.plain = true

theorem heldSpecMake_sound (hN : DomOk N) {ctx : Enf.Ctx} {m : Enf.LetMap} {window : Efc.Interval} {a : Int}
    {params : List Efc.TVar} {f : Enf.TF} {args : List Enf.TT} {hs : Enf.HeldSpec}
    (h : Enf.heldSpecMake ctx m window a params f args = .ok (some hs)) (hok : Ok (S := S) N f) :
    hs.inner = f ∧ hs.params = params ∧ hs.args = args ∧ hs.window = window ∧ hs.marker = (a == 0) ∧
      TPlain hs.trigger ∧ ∀ (σ : Str S.voc.toSignature) w i, TS (S := S) N hs.trigger σ w i → T N f σ w i := by
  unfold Enf.heldSpecMake at h
  cases hqf : Enf.hasQuant f
  case true => simp [hqf] at h; cases h
  simp only [hqf, Bool.false_eq_true, ↓reduceIte] at h
  generalize hfold : List.foldr (Enf.quantStep ctx m true) (some (Enf.Trigger.make f)) params = r at h
  cases r with
  | none => cases h
  | some t =>
    simp only at h
    generalize hpu : Enf.pastUnder true t.filter = pu at h
    cases pu with
    | error e => cases h
    | ok f' =>
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      have hm : TOk (S := S) N (Enf.Trigger.make f) := ⟨by simp [Enf.Trigger.make, GOk], hok⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨fun l hl g hg => ((quantFold_ok hN params hm hfold).1.1 l hl g hg).1,
        pastUnder_plain true _ _ hpu⟩, fun σ w i hts => ?_⟩
      have hk := quantFold_ok hN params hm hfold
      obtain ⟨⟨_, hokf⟩, -, -⟩ := hk
      obtain ⟨φ, hφ⟩ := hokf.2
      obtain ⟨hg, φ', hφ', hs'⟩ := hts
      have ht : TS (S := S) N t σ w i := ⟨hg, φ, hφ, pastUnder_sound N hpu hφ hφ' σ w i hs'⟩
      exact (quantFold_rev hN params hm hfold σ w i ht).2

theorem evalList_vars : ∀ (xs : List Aeneas.Std.U32) {v w : Val S.voc} {ds : List S.voc.𝔻},
    Term.evalList v (xs.map Paper.Term.var) = some ds → Term.evalList w (xs.map Paper.Term.var) = some ds →
      ∀ x ∈ xs, v x = w x
  | [], _, _, _, _, _, x, hx => by simp at hx
  | y :: ys, v, w, ds, hv, hw, x, hx => by
    simp only [List.map_cons, Term.evalList, Term.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hv hw
    obtain ⟨d, hd, es, hes, rfl⟩ := hv
    obtain ⟨d', hd', es', hes', he⟩ := hw
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hd, hd']
    · exact evalList_vars ys hes hes' x hx

theorem terms_dummy (ps : List Efc.TVar) :
    terms (S := S) N (ps.map Enf.dummyVar) = (ps.map N.var).map Paper.Term.var := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, terms, term, Enf.dummyVar, ih, List.map_map]

/-- **Where the trigger of a held let holds under `w`, its formula holds under `v`**, when the
    excuse's arguments under `v` are the parameters under `w`. -/
theorem heldSpec_sound (hN : DomOk N) (hid : IdentVar N) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {i : Efc.Interval} {f : Enf.TF} {hs : Enf.HeldSpec}
    (h : Enf.heldSpec ctx m i f = .ok (some hs)) (hok : Ok (S := S) N f) :
    (∃ a b, i = .B a b ∧ a.minSeconds ≤ b.minSeconds ∧
      hs.window = .B (.second 0) (.second (b.minSeconds - a.minSeconds)) ∧ hs.marker = (a.minSeconds == 0)) ∧
    TPlain hs.trigger ∧ ∀ (σ : Str S.voc.toSignature) (v w : Val S.voc) j (ds : List S.voc.𝔻),
      Term.evalList v (terms N hs.args) = some ds →
      Term.evalList w (terms N (hs.params.map Enf.dummyVar)) = some ds →
      TS (S := S) N hs.trigger σ w j → T N f σ v j := by
  unfold Enf.heldSpec at h
  cases i with
  | U a0 => cases h
  | B a0 bnd =>
    simp only [Enf.Interval.left] at h
    by_cases hge : bnd.minSeconds ≥ a0.minSeconds
    swap
    · rw [if_neg hge] at h; cases h
    rw [if_pos hge] at h
    generalize hmk : Enf.heldSpecMake ctx m _ _ (Efc.fv f) f _ = r at h
    cases r with
    | error e => cases h
    | ok o =>
      cases o with
      | some hs1 =>
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        obtain ⟨-, hp, ha, hw, hmk', hpl, hsem⟩ := heldSpecMake_sound hN hmk hok
        refine ⟨⟨a0, bnd, rfl, hge, hw, hmk'⟩, hpl, fun σ v w j ds hv hw' hts => ?_⟩
        have hT := hsem σ w j hts
        obtain ⟨φ, hφ, hs'⟩ := hT
        refine ⟨φ, hφ, (Mean.sat_congr φ σ v w j fun y hy => ?_).2 hs'⟩
        obtain ⟨x, hx, rfl⟩ := formula_fvc hid f hφ y hy
        rw [ha, terms_dummy] at hv
        rw [hp, terms_dummy] at hw'
        exact evalList_vars _ hv hw' _ (List.mem_map_of_mem hx)
      | none =>
        simp only [bind, Except.bind] at h
        split at h
        · rename_i r trms hform
          split at h
          · rename_i pd hpd
            split at h
            · rename_i params hparams
              split at h
              · have hokI : Ok (S := S) N (Enf.mkF (.pred r (params.map Enf.dummyVar))) :=
                  ⟨rfl, _, rfl⟩
                obtain ⟨hin, hpar, ha, hw, hmk', hpl, hsem⟩ := heldSpecMake_sound hN h hokI
                refine ⟨⟨a0, bnd, rfl, hge, hw, hmk'⟩, hpl, fun σ v w j ds hv hw' hts => ?_⟩
                obtain ⟨φ, hφ, hsat⟩ := hsem σ w j hts
                simp only [Enf.mkF, formula, form, Option.some.injEq] at hφ
                subst hφ
                obtain ⟨ds', hds', ev, hev, he, hargs⟩ := hsat
                rw [hpar] at hw'
                rw [hw', Option.some.injEq] at hds'
                subst hds'
                rw [ha] at hv
                obtain ⟨fm, fi⟩ := f
                simp only [Efc.F.form] at hform
                subst hform
                exact ⟨_, rfl, ds, hv, ev, hev, he, hargs⟩
              · cases h
            · cases h
          · cases h
        · cases h

theorem list_tvar_beq : ∀ {xs ys : List Efc.TVar}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.cons_beq_cons, Bool.and_eq_true] at h
    rw [tvar_beq h.1, list_tvar_beq h.2]

/-- What `heldOk` checks: the held let of the effect is in `hl`, as `heldSpec` makes it. -/
theorem heldOk_spec {ctx : Enf.Ctx} {m : Enf.LetMap} {hl : List Enf.LetD} {i : Efc.Interval} {f : Enf.TF}
    {h : Enf.Held} (hok : Enf.heldOk ctx m hl i f (some h) = true) :
    ∃ hs, Enf.heldSpec ctx m i f = .ok (some hs) ∧ (h.args == hs.args) = true ∧ h.marker = hs.marker ∧
      (∀ n ∈ Efc.fNames f, EF.reservedName n = false) ∧
      ∃ ld ∈ hl, ld.name = h.name ∧ (hs.body == ld.body) = true ∧ ld.args.map (·.1) = hs.params ∧
        ∃ t, ld.switchPos = some (.once hs.window t) ∧ (hs.trigger == t) = true := by
  simp only [Enf.heldOk] at hok
  split at hok
  · rename_i hs hspec
    simp only [Bool.and_eq_true, List.any_eq_true] at hok
    obtain ⟨⟨⟨ha, hm⟩, hres⟩, ld, hld, ⟨⟨hn, hb⟩, hp⟩, hsw⟩ := hok
    refine ⟨hs, hspec, ha, by simpa using hm, by simpa using hres, ld, hld, by simpa using hn, hb,
      list_tvar_beq hp, ?_⟩
    split at hsw
    · rename_i w t hsp
      simp only [Bool.and_eq_true] at hsw
      rw [hsp, show w = hs.window by simpa using hsw.1]
      exact ⟨t, rfl, hsw.2⟩
    · cases hsw
  · cases hok

theorem zip_all_forall₂ {α : Type} {r : α → α → Bool} :
    ∀ {a b : List α}, a.length = b.length → (a.zip b).all (fun p => r p.1 p.2) = true →
      List.Forall₂ (fun x y => r x y = true) a b
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact .cons h.1 (zip_all_forall₂ (by simpa using hl) h.2)

theorem list_beq_forall₂ : ∀ {l l' : List Enf.TF}, (l == l') = true →
    List.Forall₂ (fun a b => Efc.F.beq a b = true) l l'
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: l, y :: l', h => by
    simp only [List.cons_beq_cons, Bool.and_eq_true] at h
    exact .cons h.1 (list_beq_forall₂ h.2)

section
variable (hN : DomOk N)
include hN

theorem all_beq : ∀ {l l' : List Enf.TF}, (∀ g ∈ l, g.plain = true) →
    List.Forall₂ (fun a b => Efc.F.beq a b = true) l l' →
      ∀ (σ : Str S.voc.toSignature) w i, (∀ g ∈ l, T N g σ w i) ↔ (∀ g ∈ l', T N g σ w i)
  | _, _, _, .nil, _, _, _ => by simp
  | a :: l, b :: l', hok, .cons hab hr, σ, w, i => by
    have he := formula_beq (S := S) hN a b hab (hok a (.head _))
    simp only [List.forall_mem_cons]
    rw [all_beq (fun g hg => hok g (.tail _ hg)) hr σ w i]
    simp only [T, he]

theorem gs_beq : ∀ {gs gs' : List (List Enf.TF)}, (∀ l ∈ gs, ∀ g ∈ l, g.plain = true) →
    List.Forall₂ (fun x y => (x == y) = true) gs gs' →
      ∀ (σ : Str S.voc.toSignature) w i, GS N gs σ w i ↔ GS N gs' σ w i
  | _, _, _, .nil, _, _, _ => by simp [GS]
  | a :: gs, b :: gs', hok, .cons hab hr, σ, w, i => by
    have ih := gs_beq (fun l hl => hok l (.tail _ hl)) hr σ w i
    unfold GS at ih ⊢
    have ha := all_beq hN (hok a (.head _)) (list_beq_forall₂ hab) σ w i
    constructor
    · rintro ⟨l, hl, hs⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · exact ⟨b, .head _, ha.1 hs⟩
      · obtain ⟨l', hl', hs'⟩ := ih.1 ⟨l, hl, hs⟩; exact ⟨l', .tail _ hl', hs'⟩
    · rintro ⟨l, hl, hs⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · exact ⟨a, .head _, ha.2 hs⟩
      · obtain ⟨l', hl', hs'⟩ := ih.2 ⟨l, hl, hs⟩; exact ⟨l', .tail _ hl', hs'⟩

theorem guards_beq {gs gs' : List (List Enf.TF)} (hok : ∀ l ∈ gs, ∀ g ∈ l, g.plain = true) (h : Enf.listBeq gs gs' = true)
    (σ : Str S.voc.toSignature) (w : Val S.voc) (i : ℕ) : GS N gs σ w i ↔ GS N gs' σ w i := by
  unfold Enf.listBeq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact gs_beq hN hok (zip_all_forall₂ (r := fun x y => x == y) h.1 h.2) σ w i

/-- Triggers equal for `==` mean the same. -/
theorem trigger_beq {t t' : Enf.Trigger} (hok : TPlain t) (h : (t == t') = true)
    (σ : Str S.voc.toSignature) (w : Val S.voc) (i : ℕ) : TS N t σ w i ↔ TS N t' σ w i := by
  change (Enf.listBeq t.guards t'.guards && t.filter == t'.filter) = true at h
  simp only [Bool.and_eq_true] at h
  have hf := formula_beq (S := S) hN t.filter t'.filter h.2 hok.2
  have hge : t.guards = [] ↔ t'.guards = [] := by
    have := h.1; unfold Enf.listBeq at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, this.1]
  simp only [TS, T, hf, hge, guards_beq hN hok.1 h.1 σ w i]
/-- **The held let that `heldOk` accepts excuses only where its formula holds**: in `hl` is a let
    named as the excuse, a `once` table over the window `[0, b-a]` of `i = [a,b]`; where its
    trigger holds under `w`, the formula `g` holds under any `v` whose arguments of the excuse are
    the parameters under `w`. -/
theorem heldOk_sound (hid : IdentVar N) {ctx : Enf.Ctx} {m : Enf.LetMap} {hl : List Enf.LetD}
    {i : Efc.Interval} {g : Enf.TF} {h : Enf.Held} (hok : Enf.heldOk ctx m hl i g (some h) = true)
    (hg : Ok (S := S) N g) :
    ∃ ld ∈ hl, ld.name = h.name ∧ ∃ (a b : Span) (t : Enf.Trigger), i = .B a b ∧ a.minSeconds ≤ b.minSeconds ∧
      ld.switchPos = some (.once (.B (.second 0) (.second (b.minSeconds - a.minSeconds))) t) ∧
      h.marker = (a.minSeconds == 0) ∧
      ∀ (σ : Str S.voc.toSignature) (v w : Val S.voc) j (ds : List S.voc.𝔻),
        Term.evalList v (terms N h.args) = some ds →
        Term.evalList w (terms N ((ld.args.map (·.1)).map Enf.dummyVar)) = some ds →
        TS (S := S) N t σ w j → T N g σ v j := by
  obtain ⟨hs, hspec, ha, hm, -, ld, hld, hn, -, hp, t, hsw, ht⟩ := heldOk_spec hok
  obtain ⟨⟨a, b, rfl, hab, hw, hmk⟩, hpl, hsem⟩ := heldSpec_sound hN hid hspec hg
  refine ⟨ld, hld, hn, a, b, t, rfl, hab, by rw [hsw, hw], by rw [hm, hmk], fun σ v w j ds hv hw' hts => ?_⟩
  rw [terms_beq' hN ha] at hv
  rw [hp] at hw'
  exact hsem σ v w j ds hv hw' ((trigger_beq hN hpl ht σ w j).2 hts)
end


theorem heldSpecMake_args {ctx : Enf.Ctx} {m : Enf.LetMap} {window : Efc.Interval} {a : Int}
    {params : List Efc.TVar} {f : Enf.TF} {args : List Enf.TT} {hs : Enf.HeldSpec}
    (h : Enf.heldSpecMake ctx m window a params f args = .ok (some hs)) : hs.args = args := by
  unfold Enf.heldSpecMake at h
  cases hqf : Enf.hasQuant f
  case true => simp [hqf] at h; cases h
  simp only [hqf, Bool.false_eq_true, ↓reduceIte] at h
  generalize List.foldr (Enf.quantStep ctx m true) (some (Enf.Trigger.make f)) params = r at h
  cases r with
  | none => cases h
  | some t =>
    simp only at h
    generalize Enf.pastUnder true t.filter = pu at h
    cases pu with
    | error e => cases h
    | ok f' =>
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h; rfl

theorem fvList_dummy : ∀ xs : List Efc.TVar, Efc.Term.fvList (xs.map Enf.dummyVar) = xs
  | [] => by simp [Efc.Term.fvList]
  | x :: xs => by simp [Efc.Term.fvList, Enf.dummyVar, fvList_dummy xs]

/-- **The free variables of a held formula are those of the held let's arguments.** -/
theorem heldSpec_vars {ctx : Enf.Ctx} {m : Enf.LetMap} {i : Efc.Interval} {f : Enf.TF} {hs : Enf.HeldSpec}
    (h : Enf.heldSpec ctx m i f = .ok (some hs)) : ∀ x ∈ Efc.fv f, x ∈ Efc.Term.fvList hs.args := by
  unfold Enf.heldSpec at h
  cases i with
  | U a0 => cases h
  | B a0 bnd =>
    simp only [Enf.Interval.left] at h
    by_cases hge : bnd.minSeconds ≥ a0.minSeconds
    swap
    · rw [if_neg hge] at h; cases h
    rw [if_pos hge] at h
    generalize hmk : Enf.heldSpecMake ctx m _ _ (Efc.fv f) f _ = r at h
    cases r with
    | error e => cases h
    | ok o =>
      cases o with
      | some hs1 =>
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        rw [heldSpecMake_args hmk, fvList_dummy]
        exact fun x hx => hx
      | none =>
        simp only [bind, Except.bind] at h
        split at h
        · rename_i r trms hform
          split at h
          · split at h
            · split at h
              · rw [heldSpecMake_args h]
                intro x hx
                obtain ⟨fm, fi⟩ := f
                simp only [Efc.F.form] at hform
                subst hform
                exact setOfList_sub (by simpa [Efc.fv, Efc.fvForm] using hx)
              · cases h
            · cases h
          · cases h
        · cases h
