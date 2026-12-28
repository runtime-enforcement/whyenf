/-
  **The polarities of the lets, and `ChainOk`**: the polarity of a name is what the compiler's
  `letPols` lists for it (`polOf`). The formula returned by the front end occurs as it allows
  (`occ_main`), and so does each let's body with the polarities of its let, outside that let and
  the later ones (`polsFrontOk`, checked by `compileFront`). So `ChainOk` holds for the lets when
  each means what its polarities ask (`chain_of`).
-/
import Proof.Compiler.OccTr
import Proof.Front.CleanLets

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc Logic Classical

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names String V}

/-- The polarity of the name `e`: those `pols` lists for a name with the number `e`. -/
noncomputable def polOf (N : Names String V) (pols : List (String × Bool)) (e : Aeneas.Std.U32) : Logic.Pol :=
  if ∃ x, N.ev x = e ∧ (x, true) ∈ pols then
    (if ∃ x, N.ev x = e ∧ (x, false) ∈ pols then .eq else .pos)
  else if ∃ x, N.ev x = e ∧ (x, false) ∈ pols then .neg else .absent

theorem allow_polOf {pols : List (String × Bool)} {x : String} {q : Bool} (h : (x, q) ∈ pols) :
    Allow (polOf N pols (N.ev x)) q := by
  unfold polOf
  cases q
  · have hf : ∃ y, N.ev y = N.ev x ∧ (y, false) ∈ pols := ⟨x, rfl, h⟩
    split_ifs <;> simp_all [Allow]
  · have ht : ∃ y, N.ev y = N.ev x ∧ (y, true) ∈ pols := ⟨x, rfl, h⟩
    split_ifs <;> simp_all [Allow]

theorem polOf_let {E : Set String} (hev : EvInj N E) (pols : List (String × Bool)) (hPE : ∀ p ∈ pols, p.1 ∈ E)
    {x : String} (hx : x ∈ E) :
    polOf N pols (N.ev x) = if (x, true) ∈ pols then (if (x, false) ∈ pols then .eq else .pos)
      else if (x, false) ∈ pols then .neg else .absent := by
  have e : ∀ q, (∃ y, N.ev y = N.ev x ∧ (y, q) ∈ pols) ↔ (x, q) ∈ pols := fun q =>
    ⟨fun ⟨y, hy, hm⟩ => hev _ (hPE _ hm) _ hx hy ▸ hm, fun hm => ⟨x, rfl, hm⟩⟩
  simp only [polOf, e]

/-- **The formula occurs as `letPols` allows.** -/
theorem occ_main {lf : LFormula TVar} {tnf : Enf.TNFormula}
    (hp : (EF.F.occs true lf.formula).all (EF.letPols tnf).contains = true) (hpl : lf.formula.plain = true)
    {φ' : UFormula S.voc} (hφ' : formula (liftN N) lf.formula = some φ') :
    OccP (polOf N (EF.letPols tnf)) true φ' :=
  formula_occ (N := liftN N) _ lf.formula true hφ' hpl fun rq hr => by
    have := List.all_eq_true.1 hp rq hr
    exact allow_polOf (N := N) (by simpa using this)

/-- **`ChainOk` for the lets**, given that each means what its polarities ask. -/
theorem chain_of {E : Set String} (hev : EvInj N E)
    {pols : List (String × Bool)} (hPE : ∀ p ∈ pols, p.1 ∈ E) (S' : Str S.voc) :
    ∀ {lets : List (LetDef TVar)} {L : List (LetB S.voc)}, (∀ d ∈ lets, d.name ∈ E) → letsB (liftN N) lets = some L →
    EF.occsScoped lets = true → (lets.map (·.name)).Nodup → (∀ d ∈ lets, d.body.plain = true ∨ d.body.aggPlain = true) →
    (∀ d ∈ lets, (fv d.body).all (fun x => (d.args.map (·.1)).contains x) = true) →
    (∀ d ∈ lets, ([true, false].all fun q => !pols.contains (d.name, q) ||
      (EF.F.occs q d.body).all pols.contains) = true) →
    (∀ d ∈ lets, ∀ B, formula (liftN N) d.body = some B →
      ((d.name, true) ∈ pols → LetMeansFor S' .minus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B) ∧
      ((d.name, false) ∈ pols → LetMeansFor S' .plus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B)) →
    ChainOk S' (polOf N pols) L
  | [], L, _, h, _, _, _, _, _, _ => by simp [letsB] at h; subst h; trivial
  | d :: ds, L, hLE, h, hs, hnd, hpl, hfv, hcl, hmean => by
    have hid : ∀ x y : TVar, VarLike.ident x = VarLike.ident y → (liftN N).var x = (liftN N).var y := by
      intro x y e; show N.var x.1 = N.var y.1; rw [show x.1 = y.1 from e]
    simp only [letsB, List.mapM_cons, letB, Option.bind_eq_bind] at h
    cases hb : formula (S := S) (liftN N) d.body with
    | none => simp [hb] at h
    | some B =>
    cases hr : letsB (S := S) (liftN N) ds with
    | none => simp [letsB] at hr; simp [hb, hr] at h
    | some L1 =>
    simp only [letsB] at hr
    simp [hb, hr, pure] at h; subst h
    have hr' : letsB (S := S) (liftN N) ds = some L1 := by simpa [letsB] using hr
    have hs' := hs
    simp only [EF.occsScoped, Bool.and_eq_true] at hs'
    obtain ⟨hsc, hsds⟩ := hs'
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnot : N.ev d.name ∉ L1.map (·.1) := by
      rw [letsB_names hr', List.mem_map]
      rintro ⟨e, he, hee⟩
      exact hnd.1 (List.mem_map.2 ⟨e, he, hev _ (hLE e (.tail _ he)) _ (hLE d (.head _)) hee⟩)
    refine ⟨?_, hnot, chain_of hev hPE S' (fun e he => hLE e (.tail _ he)) hr' hsds hnd.2 (fun e he => hpl e (.tail _ he))
      (fun e he => hfv e (.tail _ he)) (fun e he => hcl e (.tail _ he)) (fun e he => hmean e (.tail _ he))⟩
    unfold LetCond
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := formula_efv hid d.body hb y hy
      have := List.all_eq_true.1 (hfv d (.head _)) z hz
      simp only [List.contains_iff_mem, List.mem_map] at this
      obtain ⟨a, ha, rfl⟩ := this
      exact List.mem_map.2 ⟨a, ha, rfl⟩
    · have hocc : ∀ q, (d.name, q) ∈ pols →
          OccP (outside ((N.ev d.name, d.args.map ((liftN N).var ·.1), B) :: L1) (polOf N pols)) q B := by
        intro q hq
        have hcq : (EF.F.occs q d.body).all pols.contains = true := by
          have := List.all_eq_true.1 (hcl d (.head _)) q (by cases q <;> simp)
          have hq' : pols.contains (d.name, q) = true := by simpa using hq
          simp only [hq', Bool.not_true, Bool.false_or] at this
          exact this
        have hsq : (EF.F.occs q d.body).all (fun rq => (d :: ds).all (·.name != rq.1)) = true :=
          List.all_eq_true.1 hsc q (by cases q <;> simp)
        refine formula_occ_body (N := liftN N) _ d.body q hb (hpl d (.head _)) fun rq hrq => ?_
        have hmem : rq ∈ pols := by have := List.all_eq_true.1 hcq rq hrq; simpa using this
        have hsc1 : ∀ e ∈ d :: ds, e.name ≠ rq.1 := by
          have := List.all_eq_true.1 hsq rq hrq; simpa using this
        show Allow (outside ((N.ev d.name, d.args.map ((liftN N).var ·.1), B) :: L1) (polOf N pols) (N.ev rq.1)) rq.2
        unfold outside
        rw [if_neg]
        · exact allow_polOf hmem
        · rw [List.map_cons, letsB_names hr']
          simp only [List.mem_cons, List.mem_map]
          rintro (hee | ⟨e, he, hee⟩)
          · exact hsc1 d (.head _) (hev _ (hLE d (.head _)) _ (hPE _ hmem) hee.symm)
          · exact hsc1 e (.tail _ he) (hev _ (hLE e (.tail _ he)) _ (hPE _ hmem) hee)
      obtain ⟨hm1, hm2⟩ := hmean d (.head _) B hb
      rw [show (liftN N).ev d.name = N.ev d.name from rfl, polOf_let hev pols hPE (hLE d (.head _))]
      by_cases ht : (d.name, true) ∈ pols <;> by_cases hf : (d.name, false) ∈ pols <;> simp only [ht, hf, if_true, if_false]
      · exact ⟨hocc true ht, hocc false hf, hm1 ht, hm2 hf⟩
      · exact ⟨hocc true ht, hm1 ht⟩
      · exact ⟨hocc false hf, hm2 hf⟩

/-- **What `compileFront` checks.** -/
theorem compileFront_all {sg : Sig} {py : Option String} {lf : LFormula TVar} {tnf : Enf.TNFormula}
    {pg : EF.Program} (h : EF.compileFront sg py lf tnf = .ok pg) :
    EF.linkOk lf tnf = true ∧ EF.polsFrontOk lf tnf = true ∧ EF.letVarsOk sg lf tnf = true ∧
      EF.aggLetsOk sg lf tnf = true ∧ EF.recipesFrontAll sg lf tnf = true ∧ EF.futureAll sg lf tnf = true ∧
      EF.compileChecked sg py tnf true = .ok pg ∧ EF.negAll sg lf tnf pg = true := by
  unfold EF.compileFront at h
  by_cases h1 : EF.linkOk lf tnf = true
  · rw [if_neg (by simp [h1])] at h
    by_cases h2 : EF.polsFrontOk lf tnf = true
    · rw [if_neg (by simp [h2])] at h
      by_cases h3 : EF.letVarsOk sg lf tnf = true
      · rw [if_neg (by simp [h3])] at h
        by_cases h4 : EF.aggLetsOk sg lf tnf = true
        · rw [if_neg (by simp [h4])] at h
          by_cases h5 : EF.recipesFrontAll sg lf tnf = true
          · rw [if_neg (by simp [h5])] at h
            by_cases h6 : EF.futureAll sg lf tnf = true
            · rw [if_neg (by simp [h6])] at h
              simp only [bind, Except.bind, pure, Except.pure] at h
              split at h
              · cases h
              rename_i pg' hpg
              split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              rename_i hng
              cases h
              exact ⟨h1, h2, h3, h4, h5, h6, hpg, by simpa using hng⟩
            · rw [if_pos (by simpa using h6)] at h; cases h
          · rw [if_pos (by simpa using h5)] at h; cases h
        · rw [if_pos (by simpa using h4)] at h; cases h
      · rw [if_pos (by simpa using h3)] at h; cases h
    · rw [if_pos (by simpa using h2)] at h; cases h
  · rw [if_pos (by simpa using h1)] at h; cases h

theorem compileFront_spec {sg : Sig} {py : Option String} {lf : LFormula TVar} {tnf : Enf.TNFormula}
    {pg : EF.Program} (h : EF.compileFront sg py lf tnf = .ok pg) :
    EF.linkOk lf tnf = true ∧ EF.polsFrontOk lf tnf = true ∧ EF.letVarsOk sg lf tnf = true ∧
      EF.compileChecked sg py tnf true = .ok pg :=
  have h' := compileFront_all h
  ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.2.2.2.1⟩

theorem compileFront_recipes {sg : Sig} {py : Option String} {lf : LFormula TVar} {tnf : Enf.TNFormula}
    {pg : EF.Program} (h : EF.compileFront sg py lf tnf = .ok pg) {tnf' : Enf.TNFormula}
    (hrv : EF.revalidate sg tnf true = .ok tnf') : EF.recipesFrontOk lf tnf tnf' = true := by
  have h4 := (compileFront_all h).2.2.2.2.1
  unfold EF.recipesFrontAll at h4
  rw [hrv] at h4
  exact h4

theorem compileFront_future {sg : Sig} {py : Option String} {lf : LFormula TVar} {tnf : Enf.TNFormula}
    {pg : EF.Program} (h : EF.compileFront sg py lf tnf = .ok pg) {tnf' : Enf.TNFormula}
    (hrv : EF.revalidate sg tnf true = .ok tnf') : EF.futureOk lf tnf' = true := by
  have h5 := (compileFront_all h).2.2.2.2.2.1
  unfold EF.futureAll at h5
  rw [hrv] at h5
  exact h5

theorem compileFront_neg {sg : Sig} {py : Option String} {lf : LFormula TVar} {tnf : Enf.TNFormula}
    {pg : EF.Program} (h : EF.compileFront sg py lf tnf = .ok pg) {tnf' : Enf.TNFormula}
    (hrv : EF.revalidate sg tnf true = .ok tnf') : EF.negOk lf tnf' pg = true := by
  have h7 := (compileFront_all h).2.2.2.2.2.2.2
  unfold EF.negAll at h7
  rw [hrv] at h7
  exact h7

/-- **An aggregation let has the switch of its body** (`aggLetsOk`). -/
theorem compileFront_agg {sg : Sig} {py : Option String} {lf : LFormula TVar} {tnf : Enf.TNFormula}
    {pg : EF.Program} (h : EF.compileFront sg py lf tnf = .ok pg) {tnf' : Enf.TNFormula}
    (hrv : EF.revalidate sg tnf true = .ok tnf') {d : LetDef TVar} (hd : d ∈ lf.lets) {tl : Enf.TLet}
    (htl : AMap.find tnf'.letMap d.name = some tl) : EF.aggLetOk d tl = true := by
  have h3 := (compileFront_all h).2.2.2.1
  unfold EF.aggLetsOk at h3
  rw [hrv] at h3
  have := List.all_eq_true.1 h3 d hd
  rw [htl] at this
  exact this

end EnfflashVerified.Front
