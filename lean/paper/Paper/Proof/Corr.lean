/-
  The EF interpretation of the compiled program is the MFOTL semantics of the
  lets (on histories).
-/
import Paper.Proof.Eval

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
open Draft (NList Ty Col Label GArg Atom Filter Clause Item REv Tables Interpretation window rows Eval)

open Classical

variable {Voc : Vocabulary}

theorem LetItemSpec.pastF {Ξ : RwSetting Voc} {Γ : LetCtx Voc} {colTy : Voc.𝕍 → Ty} {d : LetDef Voc} {it : Item Voc.toNames}
    (h : LetItemSpec Ξ Γ colTy d it) (hb : d.φ.IsLetBody) : d.φ.PastF := by
  cases h with
  | once I φ a hχ ha =>
    rw [letBody_since hb hχ]; exact ⟨trivial, ha.basic.pastF⟩
  | prev I φ a hχ ha => rw [letBody_prev hb hχ]; exact ha.basic.pastF
  | agg ys ω ss gs φ a hχ _ _ ha => rw [letBody_agg hb hχ]; exact ha.basic.pastF
  | since I φl φr a r hχ _ ha hr =>
    rw [letBody_since hb hχ]
    exact ⟨(show (Formula.neg φl).Basic from hr.basic).pastF, ha.basic.pastF⟩
  | filt f _ _ _ _ hf =>
    obtain ⟨ys, hys⟩ := exs_stripExists d.φ
    rw [hys]; exact exs_pastF ys (toFilter_basic hf).pastF
  | plet a _ _ _ _ ha =>
    obtain ⟨ys, hys⟩ := exs_stripExists d.φ
    rw [hys]; exact exs_pastF ys ha.basic.pastF

namespace Setup
variable (U : Setup Voc)

theorem items : ∃ its : List (Item Voc.toNames),
    List.Forall₂ (fun d it => LetItemSpec U.Ξ U.T.Γ U.colTy d it) U.L.lets its := by
  obtain ⟨its, -, h, -, -⟩ := U.compile_spec; exact ⟨its, h⟩

theorem pastF : ∀ d ∈ U.L.lets, d.φ.PastF := by
  obtain ⟨its, h⟩ := U.items
  intro d hd
  obtain ⟨it, -, hit⟩ := forall₂_mem_left h d hd
  exact hit.pastF (U.lets_body d hd)

/-- The let semantics as rows. -/
theorem relOf_let (S₀ : Str Voc) (h₀ : ∀ j, ∀ ev ∈ S₀.D j, ¬ IsLet U.L.lets ev.1)
    {d : LetDef Voc} (hd : d ∈ U.L.lets) (j : ℕ) :
    RelOf (applyLets U.L.lets S₀) j d.e = RowsAt (applyLets U.L.lets S₀) j d.φ d.xs := by
  have hAL := applyLets_spec' U.L.lets U.wf.nodup U.scope_names S₀ h₀ U.L.lets.length le_rfl
  rw [List.take_length] at hAL
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  have hdef := hAL.2.2 k hk hk
  ext r
  simp only [RelOf, RowsAt, Set.mem_setOf_eq]
  exact (hdef j r).trans ⟨fun ⟨v', h1, h2⟩ => ⟨v', h1.symm, h2⟩, fun ⟨v', h1, h2⟩ => ⟨v', h1.symm, h2⟩⟩

theorem applyLets_τ : ∀ (ℒ : List (LetDef Voc)) (S : Str Voc), (applyLets ℒ S).τ = S.τ
  | [], _ => rfl
  | d :: ℒ, S => by
    simp only [applyLets, List.foldl_cons]; rw [← applyLets, applyLets_τ ℒ]; rfl

theorem letCols_vars (colTy : Voc.𝕍 → Ty) (d : LetDef Voc) :
    (letCols colTy d).map Col.var = d.xs := by
  simp [letCols, Function.comp_def]

section hist
variable (H : List (ℕ × Set (REv Voc))) (τ : ℕ) (D : Set (REv Voc))

/-- The let structure of a history with current time-point `(τ, D)`. -/
noncomputable def SA : Str Voc := applyLets U.L.lets (strOf H τ D)

theorem SA_τ (m : ℕ) : (U.SA H τ D).τ m = (strOf H τ D).τ m := by
  have hAL := applyLets_τ U.L.lets (strOf H τ D)
  simp only [SA, hAL]

theorem SA_past {m : ℕ} (hm : m < H.length) :
    PastAgree (applyLets U.L.lets (strOf H 0 ∅)) (U.SA H τ D) m :=
  applyLets_past U.L.lets U.pastF (strOf_past H 0 ∅ τ D hm)

theorem SA_snoc_past :
    PastAgree (applyLets U.L.lets (strOf (H ++ [(τ, D)]) 0 ∅)) (U.SA H τ D) H.length := by
  have := applyLets_past U.L.lets U.pastF (strOf_snoc_past H τ D 0 ∅)
  intro k hk; exact ⟨(this k hk).1.symm, (this k hk).2.symm⟩

theorem rowsAt_past {m j : ℕ} {S S' : Str Voc} (h : PastAgree S S' j) (hm : m ≤ j)
    {φ : Formula Voc} (hφ : φ.PastF) (xs : List Voc.𝕍) : RowsAt S m φ xs = RowsAt S' m φ xs :=
  RowsAt.congr fun v => hφ.sat_congr h m hm v

theorem tabFor_since {d : LetDef Voc} {I : Interval} {φl φr : Formula Voc}
    (hφ : d.φ = .since I φl φr) (hp : d.φ.PastF) :
    TabFor U.L.lets H d = {tr | ∃ m < H.length, tr.1 = (U.SA H τ D).τ m ∧
        tr.2 ∈ RowsAt (U.SA H τ D) m φr d.xs ∧
        ∀ m', m < m' → m' < H.length → tr.2 ∈ RowsAt (U.SA H τ D) m' φl d.xs} ∧
    TabFor U.L.lets (H ++ [(τ, D)]) d = {tr | ∃ m < H.length + 1, tr.1 = (U.SA H τ D).τ m ∧
        tr.2 ∈ RowsAt (U.SA H τ D) m φr d.xs ∧
        ∀ m', m < m' → m' < H.length + 1 → tr.2 ∈ RowsAt (U.SA H τ D) m' φl d.xs} := by
  rw [hφ] at hp
  constructor
  · unfold TabFor; rw [hφ]; simp only
    ext tr; simp only [Set.mem_setOf_eq]
    refine exists_congr fun m => ?_
    constructor
    · rintro ⟨hm, h1, h2, h3⟩
      refine ⟨hm, ?_, (rowsAt_past (U.SA_past H τ D hm) le_rfl hp.2 _) ▸ h2, fun m' a b =>
        (rowsAt_past (U.SA_past H τ D b) le_rfl hp.1 _) ▸ h3 m' a b⟩
      rw [h1, U.SA_τ, strOf_τ_lt _ _ _ hm, strOf_τ_lt _ _ _ hm]
    · rintro ⟨hm, h1, h2, h3⟩
      refine ⟨hm, ?_, (rowsAt_past (U.SA_past H τ D hm) le_rfl hp.2 _).symm ▸ h2, fun m' a b =>
        (rowsAt_past (U.SA_past H τ D b) le_rfl hp.1 _).symm ▸ h3 m' a b⟩
      rw [h1, U.SA_τ, strOf_τ_lt _ _ _ hm, strOf_τ_lt _ _ _ hm]
  · unfold TabFor; rw [hφ]; simp only
    ext tr; simp only [Set.mem_setOf_eq, List.length_append, List.length_singleton]
    refine exists_congr fun m => ?_
    have hP := U.SA_snoc_past H τ D
    constructor
    · rintro ⟨hm, h1, h2, h3⟩
      refine ⟨hm, ?_, (rowsAt_past (m := m) hP (by omega) hp.2 _) ▸ h2, fun m' a b =>
        (rowsAt_past (m := m') hP (by omega) hp.1 _) ▸ h3 m' a b⟩
      rw [h1, ← (hP m (by omega)).1, applyLets_τ]
    · rintro ⟨hm, h1, h2, h3⟩
      refine ⟨hm, ?_, (rowsAt_past (m := m) hP (by omega) hp.2 _).symm ▸ h2, fun m' a b =>
        (rowsAt_past (m := m') hP (by omega) hp.1 _).symm ▸ h3 m' a b⟩
      rw [h1, ← (hP m (by omega)).1, applyLets_τ]

theorem tabFor_prev {d : LetDef Voc} {I : Interval} {φ : Formula Voc}
    (hφ : d.φ = .prev I φ) (hp : d.φ.PastF) :
    TabFor U.L.lets H d = {tr | ∃ m, m + 1 = H.length ∧ tr.1 = (U.SA H τ D).τ m ∧
        tr.2 ∈ RowsAt (U.SA H τ D) m φ d.xs} := by
  rw [hφ] at hp
  unfold TabFor; rw [hφ]; simp only
  ext tr; simp only [Set.mem_setOf_eq]
  refine exists_congr fun m => ?_
  constructor
  · rintro ⟨hm, h1, h2⟩
    refine ⟨hm, ?_, (rowsAt_past (U.SA_past H τ D (m := m) (by omega)) le_rfl (φ := φ) hp _) ▸ h2⟩
    rw [h1, U.SA_τ, strOf_τ_lt _ _ _ (by omega), strOf_τ_lt _ _ _ (by omega)]
  · rintro ⟨hm, h1, h2⟩
    refine ⟨hm, ?_, (rowsAt_past (U.SA_past H τ D (m := m) (by omega)) le_rfl (φ := φ) hp _).symm ▸ h2⟩
    rw [h1, U.SA_τ, strOf_τ_lt _ _ _ (by omega), strOf_τ_lt _ _ _ (by omega)]

end hist

/-- **`Eval` of a compiled let** is the let's semantics at the current time-point,
    provided the interpretation agrees with the semantics on the events the body
    mentions, and the table holds the content after the history (or, for a
    non-lagged table, after the history and the current time-point). -/
theorem eval_corr {d : LetDef Voc} {it : Item Voc.toNames} (hd : d ∈ U.L.lets)
    (hspec : LetItemSpec U.Ξ U.T.Γ U.colTy d it) (H : List (ℕ × Set (REv Voc))) (τ : ℕ)
    (D : Set (REv Voc)) (h₀ : ∀ j, ∀ ev ∈ (strOf H τ D).D j, ¬ IsLet U.L.lets ev.1)
    (hmono : ∀ m ≤ H.length, (strOf H τ D).τ m ≤ τ)
    (R : Interpretation Voc) (T : Tables Voc)
    (hR : ∀ q ∈ d.φ.preds, R q = RelOf (U.SA H τ D) H.length q)
    (hT : T d.e = TabFor U.L.lets H d ∨
      ((∀ I φ, d.φ ≠ .prev I φ) ∧ T d.e = TabFor U.L.lets (H ++ [(τ, D)]) d)) :
    Eval it R T τ = RelOf (U.SA H τ D) H.length d.e := by
  rw [SA, U.relOf_let _ h₀ hd]
  rw [← SA]
  set S := U.SA H τ D
  set j := H.length
  have hb := U.lets_body d hd
  have hfvd := U.wf.fv_let d hd
  have hnd := U.wf.nodup_xs d hd
  have hcl := U.wf.clean.2 d hd
  have hp := U.pastF d hd
  have hSτ : S.τ j = τ := by rw [U.SA_τ, strOf_τ_len]
  have hSmono : ∀ m ≤ j, S.τ m ≤ S.τ j := fun m hm => by rw [hSτ, U.SA_τ]; exact hmono m hm
  have hpreds_strip : (stripExists d.φ).preds ⊆ d.φ.preds := by
    obtain ⟨ys, hys⟩ := exs_stripExists d.φ
    conv_rhs => rw [hys]
    clear hys; induction ys with
    | nil => exact le_rfl
    | cons y ys ih => exact ih
  cases hspec with
  | once I φ a hχ ha =>
    have hφ := letBody_since hb hχ
    have hfvφ : φ.fv = {x | x ∈ d.xs} := by rw [← hfvd, hφ]; simp [Formula.fv]
    have hRφ : ∀ q ∈ φ.preds, R q = RelOf S j q := fun q hq =>
      hR q (by rw [hφ]; exact Set.image_mono Set.subset_union_right hq)
    have hrows : rows R a d.xs = RowsAt S j φ d.xs := by
      rw [rows_guard ha le_rfl hRφ, rows_dom_eq le_rfl fun x hx => by rw [hfvφ]; exact hx]
    simp only [Eval]
    rw [letCols_vars]
    rw [hrows, hφ, ← hSτ]
    have := since_eval S j I .top φ d.xs (by simp [Formula.fv]) hfvφ.le
      hSmono hnd (T d.e) (by
        rcases hT with h | ⟨-, h⟩
        · exact Or.inl (h.trans (U.tabFor_since H τ D hφ hp).1)
        · exact Or.inr (h.trans (U.tabFor_since H τ D hφ hp).2)) ∅
      (by ext r; simp [RowsAt, Formula.sat])
    simpa using this
  | prev I φ a hχ ha =>
    have hφ := letBody_prev hb hχ
    have hfvφ : φ.fv = {x | x ∈ d.xs} := by rw [← hfvd, hφ]; simp [Formula.fv]
    simp only [Eval]
    rw [hφ, ← hSτ]
    exact prev_eval S j I φ d.xs hfvφ.le hSmono hnd (T d.e) (by
      rcases hT with h | ⟨hn, -⟩
      · exact h.trans (U.tabFor_prev H τ D hφ hp)
      · exact absurd hφ (hn I φ))
  | agg ys ω ss gs φ a hχ hxs hnd' ha =>
    have hφ := letBody_agg hb hχ
    obtain ⟨π, ψ, hg, hc⟩ := ha
    have hsem : a.sem R ∅ = {v | v.dom = φ.fv ∧ φ.sat S v.tot j} := by
      rw [clause_sem (N := φ.preds) (fun q hq => hR q (by rw [hφ]; exact hq))
        (GuardClause.preds_sub (a := a) hg) hc, trigSem_guards hg le_rfl]
    rw [hφ]
    have hy := U.wf.agg_arity d hd ys ω ss gs φ hφ
    exact agg_eval S j R T τ φ ys gs d.xs ω ss a none d.e _ hsem (letCols_vars _ _) hxs hnd'
      (by rw [hy]; exact U.wf.agg_len ω)
  | since I φl φr a r hχ hl ha hr =>
    have hφ := letBody_since hb hχ
    have hfvs : (Formula.since I φl φr).fv = {x | x ∈ d.xs} := by rw [← hφ, hfvd]
    have hfvl : φl.fv ⊆ {x | x ∈ d.xs} := by rw [← hfvs]; exact Set.subset_union_left
    have hfvr : φr.fv ⊆ {x | x ∈ d.xs} := by rw [← hfvs]; exact Set.subset_union_right
    have hX : ({x | x ∈ d.xs} ∪ (stripExists d.φ).fv : Set Voc.𝕍) = {x | x ∈ d.xs} := by
      rw [hχ, hfvs, Set.union_self]
    rw [hX] at ha hr
    have hpl : φl.preds ⊆ d.φ.preds := by
      rw [hφ]; exact Set.image_mono Set.subset_union_left
    have hpr : φr.preds ⊆ d.φ.preds := by
      rw [hφ]; exact Set.image_mono Set.subset_union_right
    have hrows : rows R a d.xs = RowsAt S j φr d.xs := by
      rw [rows_guard ha hfvr (fun q hq => hR q (hpr hq)), rows_dom_eq hfvr fun _ hx => hx]
    have hrem : rows R r d.xs = RowsAt S j (.neg φl) d.xs := by
      rw [rows_guard hr hfvl (fun q hq => hR q (hpl hq)), rows_dom_eq (Φ := .neg φl) hfvl fun _ hx => hx]
    simp only [Eval, Option.mem_def, Option.some.injEq, exists_eq_left']
    rw [letCols_vars]
    rw [Set.setOf_mem_eq, hrows, hrem, hφ, ← hSτ]
    simpa only [Option.mem_def, Option.some.injEq] using since_eval S j I φl φr d.xs hfvl hfvr hSmono hnd (T d.e) (by
      rcases hT with h | ⟨-, h⟩
      · exact Or.inl (h.trans (U.tabFor_since H τ D hφ hp).1)
      · exact Or.inr (h.trans (U.tabFor_since H τ D hφ hp).2)) _ rfl
  | filt f _ _ _ _ hf =>
    obtain ⟨ys, hys⟩ := exs_stripExists d.φ
    obtain ⟨h2, h1⟩ := filter_spec (N := (stripExists d.φ).preds)
      (fun q hq => hR q (hpreds_strip hq)) le_rfl hf
    simp only [Eval, if_true, rows, Clause.sem]
    rw [letCols_vars]
    have : {r | ∃ v ∈ {v : Val Voc | v.dom = f.fv ∪ {x | x ∈ d.xs} ∧ f.holds R v}, d.xs.mapM v = some r} =
        {r | ∃ v : Val Voc, v.dom = (stripExists d.φ).fv ∪ {x | x ∈ d.xs} ∧ (stripExists d.φ).sat S v.tot j ∧
          d.xs.mapM v = some r} := by
      ext r; simp only [Set.mem_setOf_eq, h2]
      constructor
      · rintro ⟨v, ⟨a, b⟩, c⟩; exact ⟨v, a, (h1 v (a ▸ Set.subset_union_left)).1 b, c⟩
      · rintro ⟨v, a, b, c⟩; exact ⟨v, ⟨a, (h1 v (a ▸ Set.subset_union_left)).2 b⟩, c⟩
    rw [this, rows_dom_eq (X := (stripExists d.φ).fv ∪ {x | x ∈ d.xs}) Set.subset_union_left fun _ hx => Or.inr hx]
    conv_rhs => rw [hys]
    rw [hys] at hcl
    exact present_rows S j hcl
  | plet a _ _ _ _ ha =>
    obtain ⟨ys, hys⟩ := exs_stripExists d.φ
    simp only [Eval, Bool.false_eq_true, if_false]
    rw [letCols_vars]
    rw [rows_guard ha Set.subset_union_right (fun q hq => hR q (hpreds_strip hq)),
      rows_dom_eq (X := {x | x ∈ d.xs} ∪ (stripExists d.φ).fv) Set.subset_union_right fun _ hx => Or.inl hx]
    conv_rhs => rw [hys]
    rw [hys] at hcl
    exact present_rows S j hcl

end Setup

end Paper
