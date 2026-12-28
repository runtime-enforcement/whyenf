/-
  Bounds on the values produced at one time-point.
-/
import Paper.Proof.Sat
import Paper.Proof.Bind

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
open Draft (Clause Item REv Tables Interpretation window rows Eval)

open Classical

variable {Voc : Vocabulary}

theorem toGArg_var {t : Term Voc} (h : (t.toGArg).isSome) {x : Voc.𝕍} (hx : x ∈ t.vars Voc) :
    t = .var x := by
  cases t with
  | var y => simp [Term.vars] at hx; rw [hx]
  | const => simp [Term.vars] at hx
  | app => simp [Term.toGArg] at h

theorem toClause_binds {π : GDisj Voc} {ψ : Formula Voc} {cl : Clause Voc.toNames} (h : toClause π ψ = some cl) :
    ∀ κ ∈ π, ∀ x ∈ κ.toFormula.fv, κ.Binds x := by
  intro κ hκ x hx
  rw [fv_gconj] at hx
  obtain ⟨γ, hγ, hx⟩ := hx
  unfold toClause at h
  split at h
  · simp at hκ; subst hκ; simp at hγ
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, -⟩ := h
    simp only [GDisj.toEGuards, bind, Option.bind_eq_some_iff] at hg
    obtain ⟨κs, hκs, -⟩ := hg
    obtain ⟨κ', -, hκκ'⟩ := forall₂_mem_left (mapM_forall₂ hκs) κ hκ
    simp only [bind, Option.bind_eq_some_iff] at hκκ'
    obtain ⟨as, has, -⟩ := hκκ'
    obtain ⟨a, -, hγa⟩ := forall₂_mem_left (mapM_forall₂ has) γ hγ
    cases γ with
    | pred q ts =>
      simp only [GAtom.toAtom, Option.map_eq_some_iff] at hγa
      obtain ⟨gs, hgs, -⟩ := hγa
      simp only [GAtom.toFormula, Formula.fv] at hx
      obtain ⟨t, ht, hxt⟩ := hx
      obtain ⟨g', -, hg'⟩ := forall₂_mem_left (mapM_forall₂ hgs) t ht
      rw [toGArg_var (by simp [hg']) hxt] at ht
      exact ⟨_, hγ, Or.inl ⟨q, ts, rfl, ht⟩⟩
    | eq y c =>
      obtain rfl : x = y := by simpa [GAtom.toFormula, Formula.fv, Term.vars] using hx
      exact ⟨_, hγ, Or.inr ⟨c, rfl⟩⟩

namespace Setup
variable (U : Setup Voc)

/-- The enumerable events of `letItem` are base events or guarded lets. -/
theorem letM_GOk {q : Voc.ℰ} (hq : q ∈ letM U.Ξ U.T.Γ) : U.GOk q := by
  rcases hq with hq | hq
  · exact Or.inl fun ⟨d, hd, he⟩ => (U.wf.fresh_let d hd).2.2.1 (he ▸ hq)
  · exact Or.inr hq

/-- The input of one time-point, for termination. -/
structure TIn extends U.PtIn where
  C₀ : Set (REv Voc)
  hC₀ : U.Good C₀
  hDf : D.Finite
  hCf : C₀.Finite
  hTf : {d | ∃ q tr, tr ∈ TablesOf U.L.lets H q ∧ d ∈ tr.2}.Finite

namespace TIn
variable {U} (I : U.TIn)

/-- The base values. -/
def B : Set Voc.𝔻 :=
  {d | ∃ e ∈ I.D ∪ I.C₀, d ∈ e.2} ∪ {d | ∃ q tr, tr ∈ TablesOf U.L.lets I.H q ∧ d ∈ tr.2} ∪
    U.Consts ∪ U.Φ U.Consts

theorem B_finite : I.B.Finite := by
  refine ((Set.Finite.union ?_ I.hTf).union U.Consts_finite).union (U.Φ_finite U.Consts_finite)
  exact ((I.hDf.union I.hCf).biUnion fun e _ => List.finite_toSet e.2).subset
    fun d ⟨e, he, hd⟩ => Set.mem_biUnion he hd

/-- The bound at a position. -/
def WB (q : Pos Voc) : Set Voc.𝔻 := Wb U.O I.B U.Φ (U.Lv q)

theorem B_WB (q : Pos Voc) : I.B ⊆ I.WB q := Wb_base U.O I.B U.Φ _

theorem consts_WB (q : Pos Voc) : U.Consts ⊆ I.WB q :=
  fun d hd => I.B_WB q (Or.inl (Or.inr hd))

theorem WB_mono {q q' : Pos Voc} (h : DFG U.L.lets U.R q q') : I.WB q ⊆ I.WB q' :=
  Wb_mono U.O I.B U.Φ (U.Lv_mono h)

/-- The inputs below a position: the bound one level lower (or the constants). -/
def Low (q : Pos Voc) : Set Voc.𝔻 := if U.Lv q = 0 then U.Consts else Wb U.O I.B U.Φ (U.Lv q - 1)

theorem consts_Low (q : Pos Voc) : U.Consts ⊆ I.Low q := by
  unfold Low; split_ifs
  · exact le_rfl
  · exact fun d hd => Wb_base U.O I.B U.Φ _ (Or.inl (Or.inr hd))

theorem Φ_Low (q : Pos Voc) : U.Φ (I.Low q) ⊆ I.WB q := by
  unfold Low WB; split_ifs with h
  · rw [h]; exact fun d hd => Wb_base U.O I.B U.Φ 0 (Or.inr hd)
  · have : U.Lv q = U.Lv q - 1 + 1 := by omega
    rw [this]; exact Wb_Φ U.O I.B U.Φ _

theorem NS_Low {q q' : Pos Voc} (h : U.NS q q') : I.WB q ⊆ I.Low q' := by
  have hlt := U.Lv_strict h
  unfold Low WB; rw [if_neg (by omega)]
  exact Wb_mono U.O I.B U.Φ (by omega)

/-- Values of the events of the state are bounded. -/
def VB (y : Trip Voc) : Prop := ∀ e ∈ y.2.1 ∪ y.2.2, ∀ k (hk : k < e.2.length), e.2[k] ∈ I.WB (e.1, k)

/-- The rows of `q` are bounded. -/
def RelB (y : Trip Voc) (q : Voc.ℰ) : Prop :=
  ∀ r ∈ RelOf (I.St y) I.H.length q, ∀ k (hk : k < r.length), r[k] ∈ I.WB (q, k)

theorem relOf_base {y : Trip Voc} (hy : U.Good y.2.1) {q : Voc.ℰ} (hq : ¬ IsLet U.L.lets q) :
    RelOf (I.St y) I.H.length q = {r | (q, r) ∈ I.Xof y} := by
  have h₀ := U.good_noLet (I.good_X hy) I.H I.hH I.τ
  have hAL := applyLets_spec' U.L.lets U.wf.nodup U.scope_names _ h₀ U.L.lets.length le_rfl
  rw [List.take_length] at hAL
  obtain ⟨-, hbase, -⟩ := hAL
  ext r
  simp only [RelOf, Set.mem_setOf_eq]
  rw [PtIn.St, Setup.SA, hbase _ (q, r) fun k hk _ he => hq ⟨_, List.getElem_mem hk, he.symm⟩, strOf_D_len]

theorem relB_base {y : Trip Voc} (hy : U.Good y.2.1) (hv : I.VB y) {q : Voc.ℰ}
    (hq : ¬ IsLet U.L.lets q) : I.RelB y q := by
  intro r hr k hk
  rw [I.relOf_base hy hq] at hr
  rcases hr with ⟨hD, -⟩ | hC
  · exact I.B_WB _ (Or.inl (Or.inl (Or.inl ⟨_, Or.inl hD, List.getElem_mem hk⟩)))
  · exact hv _ (Or.inl hC) k hk

/-- A variable bound by a satisfied guard is bounded at its binding position. -/
theorem bind_bound {y : Trip Voc} {κ : GConj Voc} {w : Voc.𝕍 → Voc.𝔻}
    (hs : κ.toFormula.sat (I.St y) w I.H.length) {x : Voc.𝕍} (hb : κ.Binds x)
    (hRB : ∀ q ts, GAtom.pred q ts ∈ κ → I.RelB y q) :
    (∃ q ts k, GAtom.pred q ts ∈ κ ∧ ts[k]? = some (Term.var x) ∧ w x ∈ I.WB (q, k)) ∨
      (∃ c, GAtom.eq x c ∈ κ ∧ w x = Voc.val c) := by
  rcases bind_atom hs hb with ⟨q, ts, k, hq, hk, args, hargs, ha⟩ | h
  · obtain ⟨hk', ha⟩ := List.getElem?_eq_some_iff.1 ha
    exact Or.inl ⟨q, ts, k, hq, hk, ha ▸ hRB q ts hq args hargs k hk'⟩
  · exact Or.inr h

theorem kappa_fv {m : Set Voc.ℰ} {X : Set Voc.𝕍} {Φ : Formula Voc} {π : GDisj Voc} {ψ : Formula Voc}
    (h : Guards m X Φ = some (π, ψ)) (hX : Φ.fv ⊆ X) : ∀ κ ∈ π, κ.toFormula.fv = X := by
  have hg := Guards_spec h
  obtain ⟨hb, -⟩ := lemma_4_2 h
  intro κ hκ
  exact le_antisymm ((hg.fv_sub κ hκ).trans hX) fun x hx => Binds.mem_fv (hb κ hκ x hx)

/-- **Values of compiled let guards.** -/
theorem guard_val {y : Trip Voc} {m : Set Voc.ℰ} {X : Set Voc.𝕍} {Φ : Formula Voc}
    {π : GDisj Voc} {ψ : Formula Voc} (ha : Guards m X Φ = some (π, ψ)) (hX : Φ.fv ⊆ X)
    (hRB : ∀ q ∈ m, q ∈ Φ.preds → I.RelB y q) {v : Val Voc}
    (hv : v ∈ TrigSem (I.St y) I.H.length π ψ)
    {x : Voc.𝕍} (hx : x ∈ X) :
    (∃ q ts k a, (q, ts) ∈ Φ.atoms ∧ q ∈ m ∧ ts[k]? = some (Term.var x) ∧ v x = some a ∧
      a ∈ I.WB (q, k)) ∨ (∃ c ∈ Φ.eqConsts, v x = some c) := by
  have hg := Guards_spec ha
  obtain ⟨hb, -⟩ := lemma_4_2 ha
  have hκX := kappa_fv ha hX
  have hvx : v x = some (v.tot x) := by
    have h := hv; rw [trigSem_guards ha hX] at h
    exact Val.some_tot (show x ∈ v.dom from h.1 ▸ hx)
  by_cases hπ : π = [[]]
  · have : X = ∅ := by rw [← hκX [] (by rw [hπ]; simp)]; simp [GConj.toFormula, Formula.fv]
    rw [this] at hx; exact absurd hx (Set.notMem_empty _)
  · rw [trigSem_ne _ _ hπ] at hv
    obtain ⟨⟨κ, hκ, -, hs⟩, -⟩ := hv
    rcases I.bind_bound hs (hb κ hκ x hx) (fun q ts hq => hRB q (hg.names κ hκ q ts hq)
        ⟨(q, ts), hg.atoms_sub.1 (atom_mem_disj hκ hq), rfl⟩) with
      ⟨q, ts, k, hq, hk, ha'⟩ | ⟨c, hc, hvc⟩
    · exact Or.inl ⟨q, ts, k, _, hg.atoms_sub.1 (atom_mem_disj hκ hq), hg.names κ hκ q ts hq, hk,
        hvx, ha'⟩
    · exact Or.inr ⟨_, hg.eqs κ hκ x c hc, hvc ▸ hvx⟩

theorem dom_trigSem {y : Trip Voc} {m : Set Voc.ℰ} {X : Set Voc.𝕍} {Φ : Formula Voc}
    {π : GDisj Voc} {ψ : Formula Voc} (ha : Guards m X Φ = some (π, ψ)) (hX : Φ.fv ⊆ X)
    {v : Val Voc} (hv : v ∈ TrigSem (I.St y) I.H.length π ψ) : v.dom = X := by
  rw [trigSem_guards ha hX] at hv; exact hv.1

/-- The rows of a compiled let guard are bounded. -/
theorem guard_rows {y : Trip Voc} {d : LetDef Voc} (hd : d ∈ U.L.lets) {X : Set Voc.𝕍}
    {Φ : Formula Voc} {a : Clause Voc.toNames} (ha : GuardClause (letM U.Ξ U.T.Γ) X Φ a) (hX : Φ.fv ⊆ X)
    (hat : Φ.atoms ⊆ d.φ.atoms) (heq : Φ.eqConsts ⊆ d.φ.eqConsts)
    (hRB : ∀ q ∈ letM U.Ξ U.T.Γ, q ∈ Φ.preds → I.RelB y q) :
    ∀ r ∈ rows (fun q => RelOf (I.St y) I.H.length q) a d.xs, ∀ i (hi : i < r.length),
      r[i] ∈ I.WB (d.e, i) := by
  obtain ⟨π, ψ, hg, hc⟩ := ha
  have hsem := clause_sem (N := Set.univ) (R := fun q => RelOf (I.St y) I.H.length q)
    (fun q _ => rfl) (Set.subset_univ _) hc
  rintro r ⟨v, hv, hr⟩ i hi
  rw [hsem] at hv
  rw [mapM_eq_some] at hr
  have hlen : d.xs.length = r.length := by simpa using congrArg List.length hr
  have hxi : v (d.xs[i]'(hlen ▸ hi)) = some r[i] := by
    have := congrArg (fun l => l[i]?) hr
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (hlen ▸ hi), List.getElem?_eq_getElem hi] at this
    simpa using this
  have hdom := I.dom_trigSem hg hX hv
  have hxX : (d.xs[i]'(hlen ▸ hi)) ∈ X := by
    rw [← hdom]; show (v (d.xs[i]'(hlen ▸ hi))).isSome; rw [hxi]; rfl
  rcases I.guard_val hg hX hRB hv hxX with ⟨q, ts, k, a', hq, -, hk, hva, ha'⟩ | ⟨c, hc', hvc⟩
  · rw [hxi] at hva; cases hva
    refine I.WB_mono (Or.inr ⟨d, hd, rfl, _, ?_, ts, hat hq, _, hk, Or.inl rfl⟩) ha'
    exact List.getElem?_eq_getElem (hlen ▸ hi)
  · rw [hxi] at hvc; cases hvc
    exact I.consts_WB _ (Or.inr (Set.mem_biUnion (s := {dl | dl ∈ U.L.lets}) hd (heq hc')))

theorem window_vals {p : Voc.ℰ} {τ : ℕ} {w : Option (ℕ × Option ℕ)} {r : List Voc.𝔻}
    (h : r ∈ window (TablesOf U.L.lets I.H p) τ w) {i : ℕ} (hi : i < r.length) : r[i] ∈ I.B := by
  obtain ⟨τ', -, h1, -⟩ := h
  exact Or.inl (Or.inl (Or.inr ⟨p, (τ', r), h1, List.getElem_mem hi⟩))

/-- The result columns get values of the row. -/
theorem lookup_zip_mem {x : Voc.𝕍} {d : Voc.𝔻} : ∀ {ys : List Voc.𝕍} {w : List Voc.𝔻},
    (ys.zip w).lookup x = some d → d ∈ w
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | y :: ys, a :: w, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_zip_mem h)

theorem atoms_strip (φ : Formula Voc) : (stripExists φ).atoms ⊆ φ.atoms ∧
    (stripExists φ).eqConsts ⊆ φ.eqConsts ∧ (stripExists φ).preds ⊆ φ.preds := by
  induction φ with
  | ex x φ ih => exact ih
  | _ => exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- **The rows of the guarded lets are bounded.** -/
theorem rel_let {y : Trip Voc} (hy : U.Good y.2.1) (hv : I.VB y) :
    ∀ k (hk : k < U.L.lets.length), U.GOk U.L.lets[k].e →
      (∀ q, q ∈ U.L.lets[k].φ.preds → U.GOk q → I.RelB y q) → I.RelB y U.L.lets[k].e := by
  intro k hk hok hRB
  set d := U.L.lets[k] with hdk
  have hd : d ∈ U.L.lets := List.getElem_mem hk
  obtain ⟨its, hits⟩ := U.items
  obtain ⟨it, hit, hspec⟩ := forall₂_mem_left hits d hd
  set R : Interpretation Voc := fun q => RelOf (I.St y) I.H.length q
  have hcorr := U.eval_corr hd hspec I.H I.τ (I.Xof y)
    (U.good_noLet (I.good_X hy) I.H I.hH I.τ) (fun m hm => by
      rcases Nat.lt_or_eq_of_le hm with hm | rfl
      · rw [strOf_τ_lt _ _ _ hm]; exact I.hmono m hm
      · rw [strOf_τ_len]) R (TablesOf U.L.lets I.H) (fun _ _ => rfl)
    (Or.inl (U.tablesOf_let _ hd))
  intro r hr
  change r ∈ RelOf (U.SA I.H I.τ (I.Xof y)) I.H.length d.e at hr
  rw [← hcorr] at hr
  have hm : ∀ Φ : Formula Voc, Φ.preds ⊆ d.φ.preds → ∀ q ∈ letM U.Ξ U.T.Γ, q ∈ Φ.preds → I.RelB y q :=
    fun Φ hΦ q hq hqΦ => hRB q (hΦ hqΦ) (U.letM_GOk hq)
  have hb := U.lets_body d hd
  cases hspec with
  | once J φ a hχ ha =>
    have hφ := letBody_since hb hχ
    have hfvφ : φ.fv ⊆ {x | x ∈ d.xs} := by
      rw [← U.wf.fv_let d hd, hφ]; exact Set.subset_union_right
    have hsub : φ.atoms ⊆ d.φ.atoms := by rw [hφ]; exact Set.subset_union_right
    have hsubq : φ.eqConsts ⊆ d.φ.eqConsts := by rw [hφ]; exact Set.subset_union_right
    simp only [Eval] at hr
    rw [letCols_vars] at hr
    intro i hi
    rcases hr with ⟨hw, -⟩ | ⟨-, hr⟩
    · exact I.B_WB _ (I.window_vals hw hi)
    · exact I.guard_rows hd ha le_rfl hsub hsubq (hm φ (Set.image_mono hsub)) r hr i hi
  | since J φl φr a r' hχ _ ha hr' =>
    have hφ := letBody_since hb hχ
    have hX : (stripExists d.φ).fv ⊆ ({x | x ∈ d.xs} ∪ (stripExists d.φ).fv) := Set.subset_union_right
    have hsub : φr.atoms ⊆ d.φ.atoms := by rw [hφ]; exact Set.subset_union_right
    have hsubq : φr.eqConsts ⊆ d.φ.eqConsts := by rw [hφ]; exact Set.subset_union_right
    have hfvr : φr.fv ⊆ ({x | x ∈ d.xs} ∪ (stripExists d.φ).fv) := by
      rw [hχ]; exact Set.subset_union_right.trans Set.subset_union_right
    simp only [Eval] at hr
    rw [letCols_vars] at hr
    intro i hi
    rcases hr with ⟨hw, -⟩ | ⟨-, hr⟩
    · exact I.B_WB _ (I.window_vals hw hi)
    · exact I.guard_rows hd ha hfvr hsub hsubq (hm φr (Set.image_mono hsub)) r hr i hi
  | prev J φ a hχ ha =>
    simp only [Eval] at hr
    intro i hi
    exact I.B_WB _ (I.window_vals hr hi)
  | plet a _ _ _ _ ha =>
    obtain ⟨h1, h2, h3⟩ := atoms_strip d.φ
    simp only [Eval, Bool.false_eq_true, if_false] at hr
    rw [letCols_vars] at hr
    exact I.guard_rows hd ha Set.subset_union_right h1 h2 (hm _ h3) r hr
  | filt f _ _ _ hΓ _ =>
    exfalso
    obtain ⟨c, s, hΓ⟩ := hΓ
    rcases hok with hn | ⟨c', s', h'⟩
    · exact hn ⟨d, hd, rfl⟩
    · rw [hΓ] at h'; simp at h'
  | agg ys ω ss gs φ a hχ hxs hnd ha =>
    have hφ := letBody_agg hb hχ
    obtain ⟨π, ψ, hg, hc⟩ := ha
    have hsem := clause_sem (N := Set.univ) (R := R) (fun q _ => rfl) (Set.subset_univ _) hc
    have hRBφ := hm φ (by rw [hφ]; exact le_rfl)
    have heqφ : φ.eqConsts ⊆ d.φ.eqConsts := by rw [hφ]; exact le_rfl
    have hatφ : φ.atoms ⊆ d.φ.atoms := by rw [hφ]; exact le_rfl
    have hconst : ∀ c ∈ φ.eqConsts, c ∈ U.Consts :=
      fun c hc' => Or.inr (Set.mem_biUnion (s := {dl | dl ∈ U.L.lets}) hd (heqφ hc'))
    simp only [Eval] at hr
    rw [letCols_vars] at hr
    obtain ⟨u, hu, hfin, M, hM, w, hw, hrow⟩ := hr
    rw [hsem] at hu
    rw [mapM_eq_some] at hrow
    have hdom := I.dom_trigSem hg le_rfl hu
    have hlen : d.xs.length = r.length := by simpa using congrArg List.length hrow
    intro i hi
    have hi' : i < d.xs.length := hlen ▸ hi
    have hxs_i : d.xs[i]? = some d.xs[i] := List.getElem?_eq_getElem hi'
    have hxi : (if d.xs[i] ∈ gs then u d.xs[i] else (ys.zip w).lookup d.xs[i]) = some r[i] := by
      have := congrArg (fun l => l[i]?) hrow
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at this
      simpa using this
    by_cases hig : d.xs[i] ∈ gs
    · rw [if_pos hig] at hxi
      have hxX : d.xs[i] ∈ φ.fv := by
        rw [← hdom]; show (u _).isSome; rw [hxi]; rfl
      rcases I.guard_val hg le_rfl hRBφ hu hxX with ⟨q, ts, k', a', hq, -, hk, hva, ha'⟩ |
          ⟨c, hc', hvc⟩
      · rw [hxi] at hva; cases hva
        exact I.WB_mono (Or.inr ⟨d, hd, rfl, _, hxs_i, ts, hatφ hq, _, hk, Or.inl rfl⟩) ha'
      · rw [hxi] at hvc; cases hvc
        exact I.consts_WB _ (hconst _ hc')
    · -- a result column
      rw [if_neg hig] at hxi
      have hy : d.xs[i] ∈ ys := by
        have : d.xs[i] ∈ gs ++ ys := by rw [← hxs]; exact List.getElem_mem hi'
        exact (List.mem_append.1 this).resolve_left hig
      have hagg : AggResult U.L.lets (d.e, i) :=
        ⟨d, hd, rfl, ys, ω, ss, gs, φ, hφ, _, hy, hxs_i⟩
      refine I.Φ_Low _ (Or.inr ⟨d, hd, ys, ω, ss, gs, φ, hφ, hfin.toFinset, ?_, M, hM, w, hw,
        lookup_zip_mem hxi⟩)
      intro v hv
      rw [Set.Finite.coe_toFinset] at hv
      obtain ⟨hv1, -⟩ := hv
      rw [hsem] at hv1
      refine ⟨I.dom_trigSem hg le_rfl hv1, fun x hx => ?_⟩
      rcases I.guard_val hg le_rfl hRBφ hv1 hx with ⟨q, ts, k', a', hq, -, hk, hva, ha'⟩ |
          ⟨c, hc', hvc⟩
      · refine ⟨a', I.NS_Low (Or.inr ⟨⟨d, hd, rfl, _, hxs_i, ts, hatφ hq, x, hk,
          Or.inr ⟨ys, ω, ss, gs, φ, hφ, hy⟩⟩, Or.inr hagg⟩) ha', hva⟩
      · exact ⟨c, I.consts_Low _ (hconst c hc'), hvc⟩

/-- **All guard-capable relations are bounded.** -/
theorem rel_all {y : Trip Voc} (hy : U.Good y.2.1) (hv : I.VB y) : ∀ q, U.GOk q → I.RelB y q := by
  have key : ∀ k (hk : k < U.L.lets.length), U.GOk U.L.lets[k].e → I.RelB y U.L.lets[k].e := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hok
      refine I.rel_let hy hv k hk hok fun q hq hokq => ?_
      rcases U.scope_names k hk q (by
          rwa [Formula.names_eq_preds (IsLetBody.noLet (U.lets_body _ (List.getElem_mem hk)))])
        with hq' | ⟨k', hk', hk'l, rfl⟩
      · exact I.relB_base hy hv hq'
      · exact ih k' hk' hk'l hokq
  intro q hq
  by_cases hl : IsLet U.L.lets q
  · obtain ⟨d, hd, rfl⟩ := hl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    exact key k hk hq
  · exact I.relB_base hy hv hl

/-- **Where the values of a firing come from.** The valuation of a trigger is defined on the variables of one of its guards
    `κ`, among them those of the effect, and each value is bounded at a position that `κ` reads, or a constant of `κ`. -/
theorem trig_val {y : Trip Voc} (hy : U.Good y.2.1) (hv : I.VB y) {c : EClause Voc} (hc : c ∈ U.R)
    {v : Val Voc} (hvt : v ∈ TrigSem (I.St y) I.H.length c.π c.ψ) :
    ∃ κ ∈ c.π, v.dom = κ.toFormula.fv ∧ Term.varsList c.ε.args ⊆ κ.toFormula.fv ∧
      ∀ x ∈ κ.toFormula.fv, (∃ q ts k a, GAtom.pred q ts ∈ κ ∧ ts[k]? = some (Term.var x) ∧ v x = some a ∧
        a ∈ I.WB (q, k)) ∨ (∃ c', GAtom.eq x c' ∈ κ ∧ v x = some (Voc.val c')) := by
  have hg := (U.R_props c hc).2
  -- the clause is compiled
  obtain ⟨cl, hcl⟩ : ∃ cl, toClause c.π c.ψ = some cl := by
    obtain ⟨rules, -, hrules, -⟩ := U.prog_spec
    obtain ⟨p, -, hp⟩ := forall₂_mem_left hrules c ((U.hrs c).2 hc |> List.mem_mergeSort.2)
    exact hp.2.toClause
  by_cases hπ : c.π = [[]]
  · have h0 := hg [] (by rw [hπ]; simp)
    have hfv0 : (GConj.toFormula ([] : GConj Voc)).fv = ∅ := by simp [GConj.toFormula, Formula.fv]
    rw [hπ, trigSem_top] at hvt
    refine ⟨[], by rw [hπ]; simp, ?_, fun x hx => h0 (Or.inr hx), fun x hx => ?_⟩
    · rw [hvt.1, hfv0]
      exact Set.subset_eq_empty (fun x hx => hfv0 ▸ h0 (Or.inl hx)) rfl
    · rw [hfv0] at hx; exact absurd hx (Set.notMem_empty _)
  · rw [trigSem_ne _ _ hπ] at hvt
    obtain ⟨⟨κ, hκ, hd, hs⟩, -⟩ := hvt
    have hd' : v.dom = κ.toFormula.fv := by
      rw [hd]; exact Set.union_eq_left.2 fun x hx => hg κ hκ (Or.inl hx)
    refine ⟨κ, hκ, hd', fun x hx => hg κ hκ (Or.inr hx), fun x hx => ?_⟩
    have hvx : v x = some (v.tot x) := Val.some_tot (show x ∈ v.dom from hd' ▸ hx)
    rcases I.bind_bound hs (toClause_binds hcl κ hκ x hx) (fun q ts hq =>
        I.rel_all hy hv q (U.R_gnames c hc κ hκ q ts hq)) with ⟨q, ts, k', hq, hk', ha'⟩ | ⟨c', hc', hvc⟩
    · exact Or.inl ⟨q, ts, k', _, hq, hk', hvx, ha'⟩
    · exact Or.inr ⟨c', hc', hvc ▸ hvx⟩

theorem eq_consts {c : EClause Voc} (hc : c ∈ U.R) {κ : GConj Voc} (hκ : κ ∈ c.π) {x : Voc.𝕍} {c' : Voc.𝕂}
    (h : GAtom.eq x c' ∈ κ) : Voc.val c' ∈ U.Consts := by
  refine Or.inl (Set.mem_biUnion hc (Or.inl ?_))
  simp only [EClause.trig, Formula.eqConsts]; exact Or.inl (eq_mem_disj hκ h)

/-- **The effects of a firing are bounded.** -/
theorem rule_bound {y : Trip Voc} (hy : U.Good y.2.1) (hv : I.VB y) {c : EClause Voc} (hc : c ∈ U.R)
    {v : Val Voc} (hvt : v ∈ TrigSem (I.St y) I.H.length c.π c.ψ) {a : List Voc.𝔻}
    (ha : Draft.evalList? v c.ε.args = some a) : ∀ k (hk : k < a.length), a[k] ∈ I.WB (c.ε.name, k) := by
  intro k hk
  have hlen : c.ε.args.length = a.length := by simpa using congrArg List.length (evalList?_some ha).2
  obtain ⟨t, htk⟩ : ∃ t, c.ε.args[k]? = some t := ⟨_, List.getElem?_eq_getElem (hlen ▸ hk)⟩
  obtain ⟨d, hd, hdt⟩ := evalList_get ha htk
  rw [List.getElem?_eq_getElem hk] at hd; cases hd
  have htm : t ∈ c.ε.args := List.mem_of_getElem? htk
  have htc : t.consts ⊆ U.Consts := by
    intro x hx
    exact Or.inl (Set.mem_biUnion hc (Or.inr (Set.mem_biUnion (s := {t | t ∈ c.ε.args}) htm hx)))
  obtain ⟨κ, hκ, -, hargs, hval⟩ := I.trig_val hy hv hc hvt
  -- where the values of the variables of `t` come from
  have hbind : ∀ x ∈ t.vars Voc,
      (∃ q k' a', DFGEdge U.R c t (q, k') (c.ε.name, k) ∧ v x = some a' ∧ a' ∈ I.WB (q, k')) ∨
      (∃ c' ∈ U.Consts, v x = some c') := by
    intro x hx
    rcases hval x (hargs ⟨t, htm, hx⟩) with ⟨q, ts, k', a', hq, hk', hva, ha'⟩ | ⟨c', hc', hvc⟩
    · exact Or.inl ⟨q, k', a', ⟨hc, x, ⟨ts, Or.inl ⟨κ, hκ, hq⟩, hk'⟩, rfl, htk, hx⟩, hva, ha'⟩
    · exact Or.inr ⟨_, eq_consts hc hκ hc', hvc⟩
  by_cases hst : ∀ f ∈ t.funs, Stable U.O f
  · rcases stable_eval U.O v t (U.R_args c hc t htm) hst _ hdt with ⟨x, hx, b, hb, hdb⟩ | ⟨c', hc', hdc⟩
    · have hbW : b ∈ I.WB (c.ε.name, k) := by
        rcases hbind x hx with ⟨q, k', a', he, hva, ha'⟩ | ⟨c', hc', hvc⟩
        · rw [hb] at hva; cases hva; exact I.WB_mono (Or.inl ⟨c, t, he⟩) ha'
        · rw [hb] at hvc; cases hvc; exact I.consts_WB _ hc'
      rcases hdb with rfl | h
      · exact hbW
      · exact Wb_down U.O I.B U.Φ hbW h
    · have hcW := I.consts_WB (c.ε.name, k) (htc hc')
      rcases hdc with rfl | h
      · exact hcW
      · exact Wb_down U.O I.B U.Φ hcW h
  · set v' : Val Voc := fun x => if x ∈ t.vars Voc then v x else none with hv'
    have hag : ∀ x ∈ t.vars Voc, v' x = v x := fun x hx => if_pos hx
    have hrest : v' ∈ ValsIn (t.vars Voc) (I.Low (c.ε.name, k)) := by
      refine ⟨?_, fun x hx => ?_⟩
      · ext x
        show (v' x).isSome ↔ _
        by_cases hx : x ∈ t.vars Voc
        · rw [hag x hx]
          rcases hbind x hx with ⟨q, k', a', -, hva, -⟩ | ⟨c', -, hvc⟩
          · simp [hva, hx]
          · simp [hvc, hx]
        · simp [hv', hx]
      · rw [hag x hx]
        rcases hbind x hx with ⟨q, k', a', he, hva, ha'⟩ | ⟨c', hc', hvc⟩
        · exact ⟨a', I.NS_Low (Or.inl ⟨c, t, he, fun h => hst h.2.2⟩) ha', hva⟩
        · exact ⟨c', I.consts_Low _ hc', hvc⟩
    refine I.Φ_Low _ (Or.inl ⟨c, hc, t, htm, _, hrest, ?_⟩)
    rw [Term.eval?_congr v' v t hag]
    exact hdt

end TIn

end Setup

end Paper
