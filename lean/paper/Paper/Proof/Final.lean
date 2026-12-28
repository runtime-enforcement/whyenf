/-
  The MFOTL part of the proof of Theorem 4.3: if every clause of `R` is
  satisfied on the output, the obligation events mean what they should and
  the let-normal form holds.
-/
import Paper.Proof.Lets

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

open Classical

variable {Voc : Vocabulary}

/-! ## The realization closure -/

theorem realization_structure {Ξ : RwSetting Voc} {T : Typed Voc} {C R : Set (EClause Voc)}
    (hR : R ∈ Realizations Ξ T C) :
    C ⊆ R ∧ (∀ c ∈ R, ∀ p, c.ε.name = Ξ.cauN p → ∃ f ∈ T.CC p, f ⊆ R) ∧
      (∀ c ∈ R, ∀ p, c.ε.name = Ξ.supN p → ∃ g ∈ T.CS p, g ⊆ R) ∧
      ∀ c ∈ R, c ∈ C ∨ (∃ p, ∃ f ∈ T.CC p, c ∈ f) ∨ (∃ p, ∃ g ∈ T.CS p, c ∈ g) := by
  obtain ⟨f, g, ⟨hC, hcl⟩, hmin⟩ := hR
  refine ⟨hC, fun c hc p hp => ⟨f p, (hcl c hc p).1 hp⟩, fun c hc p hp => ⟨g p, (hcl c hc p).2 hp⟩, ?_⟩
  let U : Set (EClause Voc) := C ∪ {c | ∃ p, (∃ c' ∈ R, c'.ε.name = Ξ.cauN p) ∧ c ∈ f p} ∪
    {c | ∃ p, (∃ c' ∈ R, c'.ε.name = Ξ.supN p) ∧ c ∈ g p}
  have hUR : U ⊆ R := by
    rintro c ((hc | ⟨p, ⟨c', hc', hp⟩, hc⟩) | ⟨p, ⟨c', hc', hp⟩, hc⟩)
    · exact hC hc
    · exact ((hcl c' hc' p).1 hp).2 hc
    · exact ((hcl c' hc' p).2 hp).2 hc
  have hU : C ⊆ U ∧ ∀ c ∈ U, ∀ p,
      (c.ε.name = Ξ.cauN p → f p ∈ T.CC p ∧ f p ⊆ U) ∧
      (c.ε.name = Ξ.supN p → g p ∈ T.CS p ∧ g p ⊆ U) := by
    refine ⟨fun c hc => Or.inl (Or.inl hc), fun c hc p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · exact ⟨((hcl c (hUR hc) p).1 hp).1, fun c'' h => Or.inl (Or.inr ⟨p, ⟨c, hUR hc, hp⟩, h⟩)⟩
    · exact ⟨((hcl c (hUR hc) p).2 hp).1, fun c'' h => Or.inr ⟨p, ⟨c, hUR hc, hp⟩, h⟩⟩
  intro c hc
  rcases hmin U hU hc with (hc | ⟨p, ⟨c', hc', hp⟩, hc⟩) | ⟨p, ⟨c', hc', hp⟩, hc⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨p, f p, ((hcl c' hc' p).1 hp).1, hc⟩)
  · exact Or.inr (Or.inr ⟨p, g p, ((hcl c' hc' p).2 hp).1, hc⟩)

/-! ## Valuations from tuples -/

theorem val_of_args : ∀ (xs : List Voc.𝕍) (args : List Voc.𝔻), xs.Nodup → xs.length = args.length →
    ∃ w : Voc.𝕍 → Voc.𝔻, xs.map w = args
  | [], [], _, _ => ⟨fun _ => Classical.arbitrary _, rfl⟩
  | x :: xs, a :: args, hnd, hl => by
    obtain ⟨w, hw⟩ := val_of_args xs args (List.nodup_cons.1 hnd).2 (by simpa using hl)
    have hx : x ∉ xs := (List.nodup_cons.1 hnd).1
    refine ⟨Function.update w x a, ?_⟩
    simp only [List.map_cons, Function.update_self, List.cons.injEq, true_and]
    rw [← hw]; exact List.map_congr_left fun y hy => Function.update_of_ne (fun h => hx (by subst h; exact hy)) _ _
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem Clean_bigAnd_of {G : Set Voc.𝕍} :
    ∀ {φs : List (Formula Voc)}, (∀ φ ∈ φs, φ.Clean G ∧ φ.fv = ∅) → (bigAnd φs).Clean G
  | [], _ => trivial
  | [φ], h => (h φ (by simp)).1
  | φ :: ψ :: φs, h => by
    rw [show bigAnd (φ :: ψ :: φs) = .and φ (bigAnd (ψ :: φs)) from rfl]
    have hrest : ∀ χ ∈ ψ :: φs, χ.Clean G ∧ χ.fv = ∅ := fun χ hχ => h χ (by simp [hχ])
    have hfv : (bigAnd (ψ :: φs)).fv = ∅ := by
      rw [fv_bigAnd]; ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨χ, hχ, hx⟩; rw [(hrest χ hχ).2] at hx; exact hx
    refine ⟨?_, ?_⟩
    · rw [hfv, Set.union_empty]; exact (h φ (by simp)).1
    · rw [(h φ (by simp)).2, Set.union_empty]; exact Clean_bigAnd_of hrest

/-! ## Gated guards -/

theorem sat_gate_disj (S : Str Voc) (w : Voc.𝕍 → Voc.𝔻) (i : ℕ) (γ : GAtom Voc) (π : GDisj Voc) :
    (GDisj.toFormula (π.map (· ++ [γ]))).sat S w i ↔ π.toFormula.sat S w i ∧ γ.toFormula.sat S w i := by
  simp only [sat_disj, sat_conj, List.mem_map]
  constructor
  · rintro ⟨_, ⟨κ, hκ, rfl⟩, h⟩
    exact ⟨⟨κ, hκ, fun a ha => h a (List.mem_append_left _ ha)⟩, h γ (by simp)⟩
  · rintro ⟨⟨κ, hκ, h⟩, hγ⟩
    refine ⟨_, ⟨κ, hκ, rfl⟩, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact h a ha
    · simp at ha; subst ha; exact hγ

theorem fv_gate_disj (γ : GAtom Voc) (π : GDisj Voc) :
    (GDisj.toFormula (π.map (· ++ [γ]))).fv ⊆ π.toFormula.fv ∪ γ.toFormula.fv := by
  rw [fv_gdisj, fv_gdisj]
  rintro y ⟨_, hκ, hy⟩
  simp only [List.mem_map] at hκ
  obtain ⟨κ, hκ, rfl⟩ := hκ
  rw [fv_gconj] at hy
  obtain ⟨a, ha, hy⟩ := hy
  rcases List.mem_append.1 ha with ha | ha
  · exact Or.inl ⟨κ, hκ, by rw [fv_gconj]; exact ⟨a, ha, hy⟩⟩
  · simp at ha; subst ha; exact Or.inr hy

theorem varsList_map_var' (xs : List Voc.𝕍) : Term.varsList (xs.map Term.var) = {y | y ∈ xs} := by
  ext y; simp [Term.varsList, Term.vars]

theorem covers_of_map {w : Val Voc} {xs : List Voc.𝕍} {A : List Voc.𝔻} (h : xs.map w = A.map some) :
    w.Covers {y | y ∈ xs} := by
  intro y hy
  have : w y ∈ A.map some := h ▸ List.mem_map_of_mem hy
  obtain ⟨a, -, ha⟩ := List.mem_map.1 this
  rw [← ha]; rfl

/-- A clause gated by `q(x̄)`, with `q(Ā)` present, holds under `x̄ = Ā`. -/
theorem satRel_gate {S : Str Voc} {dl : ℕ → ℕ} {q : Voc.ℰ} {xs : List Voc.𝕍}
    {A : List Voc.𝔻} {i : ℕ} {c : EClause Voc}
    (hsat : SatRel S dl (fun _ => True) ⟨c.π.map (· ++ [.pred q (xs.map Term.var)]), c.ψ, c.ε⟩ i)
    (hq : (q, A) ∈ S.D i) :
    SatRel S dl (fun w => xs.map w = A) c i := by
  intro w hΘ htr
  have hγ : (GAtom.toFormula (.pred q (xs.map Term.var))).sat S w i := by
    have hA : (xs.map Term.var).map (Term.eval Voc w) = A := by rw [List.map_map, ← hΘ]; exact List.map_congr_left fun x _ => by simp [Term.eval]
    simpa [GAtom.toFormula, Formula.sat, hA] using hq
  refine hsat w trivial ?_
  simp only [EClause.trig, Formula.sat, sat_gate_disj] at htr ⊢
  exact ⟨⟨htr.1, hγ⟩, htr.2⟩

theorem dep_map (xs : List Voc.𝕍) (A : List Voc.𝔻) :
    DepOn (fun w : Voc.𝕍 → Voc.𝔻 => xs.map w = A) {y | y ∈ xs} := by
  intro w w' hw; simp only; rw [List.map_congr_left fun y hy => hw y hy]

/-! ## The setting -/

/-- Everything the MFOTL part of the proof needs. -/
structure FinalSetting (Voc : Vocabulary) where
  Ξ : RwSetting Voc
  φ : Formula Voc
  L : LNF Voc
  valid : L.Valid
  wf : WF Ξ φ L
  T : Typed Voc
  hT : TypeLets Ξ L.lets = some T
  𝒞 : CSet Voc
  hrw : Rw Ξ T.Γ .C (bigAnd L.chis) 𝒞
  C : Set (EClause Voc)
  hC : C ∈ 𝒞
  R : Set (EClause Voc)
  hR : R ∈ Realizations Ξ T C

namespace FinalSetting
variable (F : FinalSetting Voc)

theorem lets_body : ∀ d ∈ F.L.lets, d.φ.IsLetBody := F.valid.1

theorem scope_names : ∀ k (hk : k < F.L.lets.length), ∀ e ∈ F.L.lets[k].φ.names,
    ¬ IsLet F.L.lets e ∨ ∃ k' < k, ∃ hk' : k' < F.L.lets.length, F.L.lets[k'].e = e := by
  intro k hk e he
  rw [Formula.names_eq_preds (IsLetBody.noLet (F.lets_body _ (List.getElem_mem hk)))] at he
  exact F.wf.scope k hk e he

/-- The obligation events of the first `k` lets are sound. -/
def OblUpTo (S : Str Voc) (k : ℕ) : Prop :=
  ∀ k' (hk' : k' < F.L.lets.length), k' < k → ∀ i a,
    ((F.Ξ.cauN F.L.lets[k'].e, a) ∈ S.D i → (F.L.lets[k'].e, a) ∈ S.D i) ∧
    ((F.Ξ.supN F.L.lets[k'].e, a) ∈ S.D i → (F.L.lets[k'].e, a) ∉ S.D i)

theorem oblSem_of_upTo {S : Str Voc} {k : ℕ} (h : F.OblUpTo S k) {Γ : LetCtx Voc}
    (hΓ : ∀ e, (Γ e).isSome → ∃ k' < k, ∃ hk' : k' < F.L.lets.length, F.L.lets[k'].e = e) :
    OblSem F.Ξ Γ S := by
  intro e he i a
  obtain ⟨k', hk'k, hk', rfl⟩ := hΓ e he
  exact h k' hk' hk'k i a

/-- **The obligation events are sound**, given that the clauses of `R` hold and that the events of `σS` have their
    arities. -/
theorem obl_sound (σS : Str Voc) (h₀ : ∀ j, ∀ ev ∈ σS.D j, ¬ IsLet F.L.lets ev.1)
    (harity : ∀ j, ∀ ev ∈ σS.D j, ev.2.length = Voc.ι ev.1) (dl : ℕ → ℕ)
    (hsat : ∀ c ∈ F.R, ∀ i, SatRel (applyLets F.L.lets σS) dl (fun _ => True) c i)
    (hobl : ∀ i, ∀ ev ∈ σS.D i, ∀ p, ev.1 = F.Ξ.cauN p ∨ ev.1 = F.Ξ.supN p →
      ∃ c ∈ F.R, c.ε.name = ev.1) :
    ∀ k ≤ F.L.lets.length, F.OblUpTo (applyLets F.L.lets σS) k := by
  set ℒ := F.L.lets
  set S := applyLets ℒ σS
  have hAL := applyLets_spec' ℒ F.wf.nodup F.scope_names σS h₀ ℒ.length le_rfl
  rw [List.take_length] at hAL
  obtain ⟨-, hbase, hdef⟩ := hAL
  obtain ⟨-, hRcau, hRsup, -⟩ := realization_structure F.hR
  obtain ⟨-, hspec⟩ := typeLets_spec F.lets_body F.wf.nodup F.hT
  intro k
  induction k with
  | zero => intro _ k' _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk k' hk' hk'k i a
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk'k) with hlt | heq
    · exact ih (by omega) k' hk' hlt i a
    subst heq
    set d := ℒ[k'] with hd
    have hdmem : d ∈ ℒ := List.getElem_mem hk'
    obtain ⟨Tk, -, hTk, -, hCC, hCS⟩ := hspec k' hk'
    have hobl' : OblSem F.Ξ Tk.Γ S := F.oblSem_of_upTo (ih (by omega)) hTk
    have hfvd := F.wf.fv_let d hdmem
    have hcl := (F.wf.clean.2 d hdmem)
    -- an obligation event of `S` is one of `σS`, caused by a clause of `R`
    have hσ : ∀ o ∈ ({F.Ξ.cauN d.e, F.Ξ.supN d.e} : Set Voc.ℰ), (o, a) ∈ S.D i → (o, a) ∈ σS.D i := by
      intro o ho h
      rwa [← hbase i (o, a) fun k hk _ h' => (F.wf.obl_fresh d.e o ho).1 ⟨ℒ[k], List.getElem_mem hk, h'.symm⟩]
    have hval : ∀ o ∈ ({F.Ξ.cauN d.e, F.Ξ.supN d.e} : Set Voc.ℰ), (o, a) ∈ S.D i →
        ∃ w : Voc.𝕍 → Voc.𝔻, d.xs.map w = a := by
      intro o ho h
      have hlen : d.xs.length = a.length := by
        rw [F.wf.arity_let d hdmem, harity i (o, a) (hσ o ho h)]
        rcases ho with rfl | rfl
        · exact (F.wf.obl_arity d hdmem).1.symm
        · exact (F.wf.obl_arity d hdmem).2.symm
      exact val_of_args d.xs a (F.wf.nodup_xs d hdmem) hlen
    refine ⟨fun h => ?_, fun h hp => ?_⟩
    · -- `Cau_p(ā)` implies `p(ā)`
      obtain ⟨c', hc', hname⟩ := hobl i _ (hσ _ (Set.mem_insert _ _) h) d.e (Or.inl rfl)
      obtain ⟨f, hf, hfR⟩ := hRcau c' hc' d.e hname
      obtain ⟨body, 𝒞, C₀, hr, hC₀, rfl, -, hclb, -, himp⟩ := hCC f hf
      obtain ⟨w, hw⟩ := hval _ (Set.mem_insert _ _) h
      have hbody := (rw_sound (dl := dl) hobl' hr C₀ hC₀ {y | y ∈ d.xs} _ (dep_map d.xs a)
        (hclb _ hcl) i w hw fun c hc => satRel_gate (hsat _ (hfR ⟨c, hc, rfl⟩) i) h).1 rfl
      exact (hdef k' hk' hk' i a).2 ⟨w, hw.symm, himp _ _ _ hbody⟩
    · -- `Sup_p(ā)` implies `¬p(ā)`
      obtain ⟨c', hc', hname⟩ := hobl i _ (hσ _ (Set.mem_insert_of_mem _ rfl) h) d.e (Or.inr rfl)
      obtain ⟨g, hg, hgR⟩ := hRsup c' hc' d.e hname
      obtain ⟨bs, hbs, rfl, himp⟩ := hCS g hg
      obtain ⟨w, hw⟩ := hval _ (Set.mem_insert_of_mem _ rfl) h
      obtain ⟨w', hw'x, hw's⟩ := (hdef k' hk' hk' i a).1 hp
      refine himp S w i (fun b hb => ?_) ?_
      · obtain ⟨hr, hC, -, hclb, -⟩ := hbs b hb
        exact (rw_sound (dl := dl) hobl' hr b.2.2 hC {y | y ∈ d.xs} _ (dep_map d.xs a)
          (hclb _ hcl) i w hw fun c hc => satRel_gate (hsat _ (hgR ⟨c, ⟨b, hb, hc⟩, rfl⟩) i) h).2 rfl
      · refine (Formula.sat_congr _ S w' w i fun y hy => ?_).1 hw's
        have hy' : y ∈ d.xs := by have := hfvd ▸ hy; exact this
        have h1 : d.xs.map w' = d.xs.map w := hw'x.symm.trans hw.symm
        exact (List.map_inj_left.1 h1) y hy'

/-- **The let-normal form holds on the output**, given that the clauses of `R`
    hold there. -/
theorem lnf_sat (σS : Str Voc) (h₀ : ∀ j, ∀ ev ∈ σS.D j, ¬ IsLet F.L.lets ev.1)
    (harity : ∀ j, ∀ ev ∈ σS.D j, ev.2.length = Voc.ι ev.1) (dl : ℕ → ℕ)
    (hsat : ∀ c ∈ F.R, ∀ i, SatRel (applyLets F.L.lets σS) dl (fun _ => True) c i)
    (hobl : ∀ i, ∀ ev ∈ σS.D i, ∀ p, ev.1 = F.Ξ.cauN p ∨ ev.1 = F.Ξ.supN p →
      ∃ c ∈ F.R, c.ε.name = ev.1) (v : Voc.𝕍 → Voc.𝔻) :
    F.L.toFormula.sat σS v 0 := by
  have hup := F.obl_sound σS h₀ harity dl hsat hobl F.L.lets.length le_rfl
  obtain ⟨hnl, -⟩ := typeLets_spec F.lets_body F.wf.nodup F.hT
  have hOS : OblSem F.Ξ F.T.Γ (applyLets F.L.lets σS) := by
    refine F.oblSem_of_upTo hup fun e he => ?_
    by_contra hc
    have : ¬ IsLet F.L.lets e := by
      rintro ⟨d, hd, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
      exact hc ⟨k, hk, hk, rfl⟩
    rw [(hnl e this).1] at he; simp at he
  obtain ⟨hRC, -⟩ := realization_structure F.hR
  have hfv : (bigAnd F.L.chis).fv = ∅ := by
    rw [fv_bigAnd]; ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨χ, hχ, hx⟩; rw [F.wf.closed χ hχ] at hx; exact hx
  have hcl : (bigAnd F.L.chis).Clean ∅ :=
    Clean_bigAnd_of fun χ hχ => ⟨F.wf.clean.1 χ hχ, F.wf.closed χ hχ⟩
  have hmain : ∀ i, (bigAnd F.L.chis).sat (applyLets F.L.lets σS) v i := by
    intro i
    exact (rw_sound (dl := dl) hOS F.hrw F.C F.hC ∅ (fun _ => True) (fun _ _ _ => Iff.rfl) hcl i
      v trivial fun c hc => hsat c (hRC hc) i).1 rfl
  have := toFormula_sat F.L.lets F.L.chis σS v 0
  rw [show (⟨F.L.lets, F.L.chis⟩ : LNF Voc) = F.L from rfl] at this
  rw [this, LNF.body, sat_bigAnd]
  intro φ' hφ'
  obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hφ'
  simp only [Formula.Always, Formula.always, Formula.eventually, Formula.sat]
  rintro ⟨j, -, -, hj, -⟩
  exact hj ((sat_bigAnd _ _ _ _).1 (hmain j) χ hχ)

end FinalSetting

end Paper
