/-
  **`validate` and the excuses of the engine.** The engine drops a delayed effect if one of its excuses holds from the
  valuation of the effect. The loader takes the excuses from `validate`: they hold if `validate` fails for some values
  of the variables that the valuation does not have (`excuses_num`). A guard that the loader adds to an excuse
  (`Load.excuseGuards`) changes nothing (`excuseGuards_same`).
-/
import Proof.Named.EfClause
import Proof.Compiler.LoadProg

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M] {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {ord : Efc.AMap (List ℕ)} {Rd : String → Prop} {R : Rels V} {Re : Draft.Interpretation S.voc}

/-- Each name of a guard has a number. -/
theorem guard_named (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause} {params : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord params c cc)
    (hl : liftClause cc = some cl) {κ : List GP} (hκ : κ ∈ (moveAll params c).1) :
    ∀ x ∈ κ.flatMap gpVars, (sf.vars.find x).isSome := by
  simp only [liftClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨G, hG, ef, hef, rfl⟩ := hl
  intro x hx
  rcases hc.guards with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1 κ hκ] at hx; simp at hx
  · obtain ⟨cas, hcas, lo, hi, hi'⟩ := forall₂_mem_left h2 hκ
    obtain ⟨las, hlas, hl⟩ := forall₂_mem_left (liftList_some hG) hcas
    exact (conj_num (M := M) hN hR (fun _ => none) ((moveAll_reads (params := params) hr).1 κ hκ) hi' (liftList_some hl)).2.1 x hx

/-- The names of the variables that have a value. -/
theorem names_of (hN : Nums M S A sf) {E : Draft.Val S.voc} (hE : Numd sf E) : ∃ P, NumsOf sf P E.dom := by
  have hf : {x | ∃ y ∈ E.dom, NumV sf x y}.Finite :=
    Set.Finite.of_finite_image (f := A.var) (Set.toFinite _) fun x ⟨y, _, k, hk, _⟩ x' ⟨y', _, k', hk', _⟩ h =>
      numV_inj hN (numV_ex hN (by simp [hk])) (h ▸ numV_ex hN (by simp [hk']))
  refine ⟨hf.toFinset.toList, fun x hx => ?_, fun y => ?_⟩
  · simp only [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hx
    obtain ⟨y, -, k, hk, -⟩ := hx; simp [hk]
  · simp only [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hE y hy; exact ⟨x, ⟨y, hy, hx⟩, hx⟩
    · rintro ⟨x, ⟨y', hy', k', hk', h1⟩, k, hk, h2⟩
      rw [hk] at hk'; cases hk'; rw [h2] at h1; cases h1; exact hy'

theorem ext_num (hN : Nums M S A sf) {E u : Draft.Val S.voc} (hE : Numd sf E) :
    (∀ y d, E y = some d → u y = some d) ↔ Ext (back (M := M) A sf E) (back A sf u) := by
  constructor
  · intro h x d hx
    have hn : (sf.vars.find x).isSome := by by_contra hn; simp [back, hn] at hx
    rw [back_num hN (numV_ex hN hn)] at hx ⊢
    exact h _ d hx
  · intro h y d hy
    obtain ⟨x, hx⟩ := hE y (by rw [hy]; rfl)
    exact (back_num hN hx).symm.trans (h x d ((back_num hN hx).trans hy))

theorem moves_filterVars (params : List String) (Q : String → Prop) : ∀ (parts : List FE) (acc : List (List GP) × FE),
    (∀ f ∈ parts, ∀ x ∈ feVars f, Q x) → (∀ x ∈ feVars acc.2, Q x) → ∀ x ∈ feVars (parts.foldl (moveS params) acc).2, Q x
  | [], _, _, h => h
  | p :: parts, acc, hp, h => by
    rw [List.foldl_cons]
    refine moves_filterVars params Q parts _ (fun f hf => hp f (.tail _ hf)) ?_
    unfold moveS
    split
    · exact h
    · intro x hx
      have hx : x ∈ feVars acc.2 ∨ x ∈ feVars p := by
        obtain ⟨ks, f⟩ := acc
        cases f with
        | bool b => cases b <;> simpa [addF, feVars] using hx
        | _ => exact List.mem_append.1 hx
      exact hx.elim (h x) (hp p (.head _) x)

theorem moveAll_filterVars {env : List String} {c : EClause} : ∀ x ∈ feVars (moveAll env c).2, x ∈ feVars c.filter :=
  moves_filterVars env _ _ _ (fun f hf x hx => split_vars _ f hf x hx) (by simp [feVars])

/-! ### The guard that the loader adds to an excuse -/

def isAppS : TE → Bool
  | .app .. => true
  | _ => false

def plainVarsS : FE → List String
  | .lookup _ ts => if ts.any isAppS then [] else tesVars ts
  | _ => []

def guardArgsS (used : List String) : ℕ → List TE → List PA
  | _, [] => []
  | j, .var x :: ts => .var x :: guardArgsS used (j + 1) ts
  | j, .lit d :: ts => .lit d :: guardArgsS used (j + 1) ts
  | j, .app .. :: ts => .var (Efc.Load.newName used j) :: guardArgsS used (j + 1) ts

def atomGuardS (used bound : List String) : FE → Option GP
  | .lookup q ts =>
    if ts.any isAppS && ts.any (fun | .var x => !bound.contains x | _ => false) then some (.event q (guardArgsS used 0 ts)) else none
  | _ => none

/-- `Load.excuseGuards` on the syntax of the file. -/
def excuseGuardsS (env used : List String) (f : FE) : List (List GP) :=
  match (split f).findSome? (atomGuardS (env ++ used ++ feVars f) (env ++ (split f).flatMap plainVarsS)) with
  | some g => [[g]]
  | none => []

theorem isApp_te (t : TE) : Efc.Load.isApp (te t) = isAppS t := by cases t <;> rfl

theorem any_tes {p : Efc.EF.TE → Bool} {q : TE → Bool} (h : ∀ t, p (te t) = q t) (ts : List TE) : (tes ts).any p = ts.any q := by
  rw [tes_map, List.any_map]; congr 1; funext t; exact h t

theorem plainVars_fe (f : FE) : Efc.Load.plainVars (fe f) = plainVarsS f := by
  cases f with
  | lookup q ts => simp only [fe, Efc.Load.plainVars, plainVarsS, any_tes isApp_te, tesVars_tes]
  | _ => rfl

theorem guardArgs_tes (used : List String) : ∀ (ts : List TE) (j : ℕ), Efc.Load.guardArgs used j (tes ts) = (guardArgsS used j ts).map pa
  | [], _ => rfl
  | .var x :: ts, j => by simp only [tes, te, Efc.Load.guardArgs, guardArgsS, List.map_cons, guardArgs_tes used ts, pa]
  | .lit x :: ts, j => by simp only [tes, te, Efc.Load.guardArgs, guardArgsS, List.map_cons, guardArgs_tes used ts, pa]
  | .app f us :: ts, j => by simp only [tes, te, Efc.Load.guardArgs, guardArgsS, List.map_cons, guardArgs_tes used ts, pa]

theorem atomGuard_fe (used bound : List String) (f : FE) : Efc.Load.atomGuard used bound (fe f) = (atomGuardS used bound f).map gp := by
  cases f with
  | lookup q ts =>
    simp only [fe, Efc.Load.atomGuard, atomGuardS, any_tes isApp_te]
    rw [any_tes (q := fun | .var x => !bound.contains x | _ => false) fun t => by cases t <;> rfl]
    split
    · simp only [Option.map_some, gp, guardArgs_tes]
    · rfl
  | _ => rfl

theorem excuseGuards_fe (env used : List String) (f : FE) :
    Efc.Load.excuseGuards env used (fe f) = (excuseGuardsS env used f).map (·.map gp) := by
  unfold Efc.Load.excuseGuards excuseGuardsS
  have h1 : ((split f).map fe).flatMap Efc.Load.plainVars = (split f).flatMap plainVarsS := by
    rw [List.flatMap_map]; exact List.flatMap_congr fun g _ => plainVars_fe g
  have h2 : ∀ (u b : List String) (l : List FE), (l.map fe).findSome? (Efc.Load.atomGuard u b) = (l.findSome? (atomGuardS u b)).map gp := by
    intro u b l
    induction l with
    | nil => rfl
    | cons g l ih =>
      rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, atomGuard_fe, ih]
      cases atomGuardS u b g <;> rfl
  rw [split_fe, h1, feVars_fe, h2]
  cases (split f).findSome? (atomGuardS _ _) <;> rfl

theorem newName_length (used : List String) (j : ℕ) : ((Efc.Load.newName used j).toList).length = (used.flatMap (·.toList)).length + (j + 1) := by
  simp [Efc.Load.newName]

theorem newName_new {used : List String} {j : ℕ} : Efc.Load.newName used j ∉ used := by
  intro h
  have h1 := newName_length used j
  have h2 : ∀ (l : List String) (x : String), x ∈ l → x.toList.length ≤ (l.flatMap (·.toList)).length := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons y l ih =>
      rw [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := ih hx; omega
  have := h2 _ _ h
  omega

theorem newName_inj {used : List String} {i j : ℕ} (h : Efc.Load.newName used i = Efc.Load.newName used j) : i = j := by
  have h1 := newName_length used i
  rw [h, newName_length] at h1; omega

/-- The variables of the guard: those of the atom, and new ones. -/
theorem guardArgsS_vars {used : List String} : ∀ (ts : List TE) (k : ℕ) (x : String), x ∈ (guardArgsS used k ts).flatMap paVars →
    x ∈ tesVars ts ∨ ∃ j < ts.length, x = Efc.Load.newName used (k + j)
  | [], _, x, h => by simp [guardArgsS] at h
  | t :: ts, k, x, h => by
    have ih := guardArgsS_vars (used := used) ts (k + 1) x
    have next : x ∈ (guardArgsS used (k + 1) ts).flatMap paVars → x ∈ tesVars (t :: ts) ∨ ∃ j < (t :: ts).length, x = Efc.Load.newName used (k + j) := by
      intro h
      rcases ih h with h | ⟨j, hj, h⟩
      · exact .inl (by simp [tesVars, h])
      · exact .inr ⟨j + 1, by simpa using hj, by rw [h]; congr 1; omega⟩
    cases t with
    | var y =>
      simp only [guardArgsS, List.flatMap_cons, List.mem_append, paVars, List.mem_singleton] at h
      rcases h with rfl | h
      · exact .inl (by simp [tesVars, teVars])
      · exact next h
    | lit d =>
      simp only [guardArgsS, List.flatMap_cons, List.mem_append, paVars, List.not_mem_nil, false_or] at h
      exact next h
    | app f us =>
      simp only [guardArgsS, List.flatMap_cons, List.mem_append, paVars, List.mem_singleton] at h
      rcases h with rfl | h
      · exact .inr ⟨0, by simp, rfl⟩
      · exact next h

/-- The guard's arguments have the atom's values, if the new variables have the values of the functions. -/
theorem guardArgsS_value {used : List String} {v w : Vl M} : ∀ (ts : List TE) (k : ℕ) (r : List V), value v ts = some r →
    (∀ x ∈ tesVars ts, w x = v x) → (∀ j d, r[j]? = some d → w (Efc.Load.newName used (k + j)) = some d) →
    value w ((guardArgsS used k ts).map argTerm) = some r
  | [], _, r, h, _, _ => h
  | t :: ts, k, r, h, hv, hn => by
    rw [value_cons] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 h
    have ih := guardArgsS_value (used := used) ts (k + 1) r' hr' (fun x hx => hv x (by simp [tesVars, hx]))
      fun j d hj => by have := hn (j + 1) d (by simpa using hj); rwa [show k + (j + 1) = k + 1 + j by omega] at this
    cases t with
    | var y =>
      simp only [guardArgsS, List.map_cons, argTerm]
      rw [value_cons, ih, ev_var, hv y (by simp [tesVars, teVars]), ← ev_var v y, hd]; rfl
    | lit y =>
      simp only [guardArgsS, List.map_cons, argTerm]
      rw [value_cons, ih, ev_lit, ← ev_lit v y, hd]; rfl
    | app f us =>
      simp only [guardArgsS, List.map_cons, argTerm]
      rw [value_cons, ih, ev_var, show w (Efc.Load.newName used k) = some d from hn 0 d rfl]; rfl

theorem value_length {v : Vl M} : ∀ (ts : List TE) (r : List V), value v ts = some r → r.length = ts.length
  | [], r, h => by cases h; rfl
  | t :: ts, r, h => by
    rw [value_cons] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 h
    simp [value_length ts r' hr']

theorem excuseGuardsS_cases (env used : List String) (f : FE) : excuseGuardsS env used f = [] ∨
    ∃ q ts, .lookup q ts ∈ split f ∧ excuseGuardsS env used f = [[.event q (guardArgsS (env ++ used ++ feVars f) 0 ts)]] := by
  unfold excuseGuardsS
  split
  · rename_i g h
    obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
    cases p with
    | lookup q ts =>
      simp only [atomGuardS] at h
      split at h
      · cases h; exact .inr ⟨q, ts, hp, rfl⟩
      · cases h
    | _ => cases h
  · exact .inl rfl

/-- **The added guard changes nothing**: from a valuation whose variables are not the new ones, the clause with the guard
    has a solution iff the filter alone has one. -/
theorem excuseGuards_same (env used : List String) (f : FE) {e : Vl M} (he : ∀ x, (e x).isSome → x ∈ env ∨ x ∈ used) :
    (∃ v : Vl M, Ext e v ∧ Meets R ({x | (e x).isSome} ∪ {x | x ∈ feVars f})
      (if (excuseGuardsS env used f).isEmpty then [[]] else excuseGuardsS env used f) v ∧ holds R v f) ↔
    ∃ v : Vl M, Ext e v ∧ {x | (v x).isSome} = {x | (e x).isSome} ∪ {x | x ∈ feVars f} ∧ holds R v f := by
  classical
  rcases excuseGuardsS_cases env used f with h | ⟨q, ts, hq, h⟩
  · rw [h]; simp [Meets]
  rw [h]
  set U := env ++ used ++ feVars f
  have hfv : ∀ x ∈ tesVars ts, x ∈ feVars f := split_vars f _ hq
  have hU : ∀ x, (e x).isSome ∨ x ∈ feVars f → x ∈ U := by
    rintro x (h | h)
    · rcases he x h with h | h <;> simp [U, h]
    · simp [U, h]
  constructor
  · rintro ⟨v, h1, h2, h3⟩
    obtain ⟨κ, hκ, -, hd⟩ := h2
    refine ⟨fun x => if (e x).isSome ∨ x ∈ feVars f then v x else none, fun x d hx => ?_, ?_, ?_⟩
    · simp [hx, h1 x d hx]
    · ext x
      simp only [Set.mem_setOf_eq, Set.mem_union]
      by_cases hx : (e x).isSome ∨ x ∈ feVars f
      · rw [if_pos hx]; exact iff_of_true ((Set.ext_iff.1 hd x).2 (.inl hx)) hx
      · rw [if_neg hx]; exact iff_of_false (by simp) hx
    · exact (holds_congr f fun x hx => by simp [hx]).1 h3
  · rintro ⟨v, h1, h2, h3⟩
    have hvd : ∀ x, (v x).isSome ↔ (e x).isSome ∨ x ∈ feVars f := fun x => Set.ext_iff.1 h2 x
    obtain ⟨r, hr, hvr⟩ := holds_lookup.1 (split_holds f h3 _ hq)
    set zs := guardArgsS U 0 ts
    let w : Vl M := fun x => if (v x).isSome then v x else if h : ∃ j, x = Efc.Load.newName U j ∧ x ∈ gpVars (.event q zs) then r[h.choose]? else none
    have hw1 : ∀ x, (v x).isSome → w x = v x := fun x hx => by simp only [w, if_pos hx]
    have hnew : ∀ j, ¬ (v (Efc.Load.newName U j)).isSome := fun j hj => newName_new (hU _ ((hvd _).1 hj))
    have hw2 : ∀ j, Efc.Load.newName U j ∈ gpVars (.event q zs) → w (Efc.Load.newName U j) = r[j]? := fun j hj => by
      have hex : ∃ i, Efc.Load.newName U j = Efc.Load.newName U i ∧ Efc.Load.newName U j ∈ gpVars (.event q zs) := ⟨j, rfl, hj⟩
      simp only [w, if_neg (hnew j), dif_pos hex]
      rw [← newName_inj hex.choose_spec.1]
    have hvars : ∀ x ∈ gpVars (.event q zs), x ∈ feVars f ∨ ∃ j < ts.length, x = Efc.Load.newName U j := fun x hx => by
      rcases guardArgsS_vars ts 0 x (by simpa [gpVars] using hx) with h | ⟨j, hj, h⟩
      · exact .inl (hfv x h)
      · exact .inr ⟨j, hj, by simpa using h⟩
    have hval : value w (zs.map argTerm) = some r := by
      -- a variable that is not in the guard has any value
      let w' : Vl M := fun x => if h : ∃ j, x = Efc.Load.newName U j then r[h.choose]? else w x
      have := guardArgsS_value (used := U) (v := v) (w := w') ts 0 r hvr
        (fun x hx => by
          have hx1 := hfv x hx
          have : ¬ ∃ j, x = Efc.Load.newName U j := by rintro ⟨j, rfl⟩; exact newName_new (hU _ (.inr hx1))
          simp only [w', dif_neg this]; exact hw1 x ((hvd x).2 (.inr hx1)))
        (fun j d hj => by
          have hex : ∃ i, Efc.Load.newName U (0 + j) = Efc.Load.newName U i := ⟨_, rfl⟩
          simp only [w', dif_pos hex]; rw [← newName_inj hex.choose_spec]; simpa using hj)
      rw [← this]
      refine value_congr _ fun x hx => ?_
      rw [tesVars_args] at hx
      by_cases hex : ∃ j, x = Efc.Load.newName U j
      · simp only [w', dif_pos hex]
        have hx' : Efc.Load.newName U hex.choose ∈ gpVars (.event q zs) := by rw [← hex.choose_spec]; exact hx
        rw [← hw2 _ hx', ← hex.choose_spec]
      · simp only [w', dif_neg hex]
    refine ⟨w, fun x d hx => ?_, ⟨_, List.mem_singleton_self _, ?_, ?_⟩, ?_⟩
    · have := h1 x d hx; rw [hw1 x (by rw [this]; rfl), this]
    · intro γ hγ
      rw [List.mem_singleton.1 hγ]; exact atomHolds_event.2 ⟨r, hr, hval⟩
    · ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, List.mem_singleton, exists_eq_left]
      constructor
      · intro hx
        by_cases hv : (v x).isSome
        · exact .inl ((hvd x).1 hv)
        · simp only [w, if_neg hv] at hx
          split at hx
          · rename_i h; exact .inr h.choose_spec.2
          · simp at hx
      · rintro (hx | hx)
        · rw [hw1 x ((hvd x).2 hx)]; exact (hvd x).2 hx
        · rcases hvars x hx with h | ⟨j, hj, rfl⟩
          · rw [hw1 x ((hvd x).2 (.inr h))]; exact (hvd x).2 (.inr h)
          · rw [hw2 j hx, List.getElem?_eq_getElem (by rw [value_length ts r hvr]; exact hj)]; rfl
    · exact (holds_congr f fun x hx => hw1 x ((hvd x).2 (.inr hx))).2 h3

/-- A clause from the valuation `E`, if `E` has those of its variables that are in `env`. -/
theorem clause_from (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {ps : List (List GP)} {f : FE} {env : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hrc : ∀ n ∈ reads (⟨ps, f⟩ : EClause), Rd n) (hc : ClauseIs' sf ord env ⟨ps, f⟩ cc)
    (hl : liftClause cc = some cl) {E : Draft.Val S.voc} (hEn : Numd sf E)
    (hE : ∀ x ∈ feVars f, x ∈ env → (back (M := M) A sf E x).isSome) :
    satFrom (Voc := S.voc) Re E (clauseBack S cl) ↔ ∃ v : Vl M, Ext (back (M := M) A sf E) v ∧
      Meets R ({x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f}) (if ps.isEmpty then [[]] else ps) v ∧ holds R v f := by
  obtain ⟨P, hP⟩ := names_of hN hEn
  have hEd := ((dom_num hN hP E).1 rfl).2
  -- what the loader's guards and filter say together
  have hm : ∀ v : Vl M, (Meets R ({x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f}) (if ps.isEmpty then [[]] else ps) v ∧ holds R v f) ↔
      ∃ κ ∈ (moveAll env ⟨ps, f⟩).1, (∀ γ ∈ κ, atomHolds R v γ) ∧ holds R v (moveAll env ⟨ps, f⟩).2 ∧
        {x | (v x).isSome} = {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} ∪ {x | ∃ γ ∈ κ, x ∈ gpVars γ} := by
    intro v
    have := moves_meets (R := R) (params := env) (X := {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f}) v
      (split f) (if ps.isEmpty then [[]] else ps, .bool true) (fun g hg x hx => .inr (split_vars f g hg x hx))
    rw [← split_holds_iff] at this
    have h2 : holds R v (.bool true) := holds_bool.2 rfl
    simp only [h2, and_true] at this
    rw [← this]
    constructor
    · rintro ⟨⟨κ, hκ, a, b⟩, c⟩; exact ⟨κ, hκ, a, c, b⟩
    · rintro ⟨κ, hκ, a, c, b⟩; exact ⟨⟨κ, hκ, a, b⟩, c⟩
  -- each variable of `f` has a value in `E` or in the guards
  have hv : ∀ κ ∈ (moveAll env ⟨ps, f⟩).1, ∀ x ∈ feVars f, (back (M := M) A sf E x).isSome ∨ x ∈ κ.flatMap gpVars := by
    intro κ hκ x hx
    obtain ⟨g, hg, hx'⟩ := split_all_vars f x hx
    rcases (moves_vars _ _ κ hκ).2.2 g hg x hx' with h | h
    · exact .inr h
    · rcases List.mem_append.1 (hc.bound κ hκ x h) with h | h
      · exact .inl (hE x hx h)
      · exact .inr h
  have hdom : ∀ κ ∈ (moveAll env ⟨ps, f⟩).1, ({x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} ∪
      {x | ∃ γ ∈ κ, x ∈ gpVars γ} : Set String) = {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ κ.flatMap gpVars} := by
    intro κ hκ
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_flatMap]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact (hv κ hκ x h).imp_right List.mem_flatMap.1
      · exact .inr h
    · rintro (h | h)
      · exact .inl (.inl h)
      · exact .inr h
  have hb : ∀ κ ∈ (moveAll env ⟨ps, f⟩).1, ∀ x ∈ feVars (moveAll env ⟨ps, f⟩).2, x ∈ P ++ κ.flatMap gpVars := by
    intro κ hκ x hx
    rcases List.mem_append.1 (hc.bound κ hκ x hx) with h | h
    · have h1 : x ∈ {x | (back (M := M) A sf E x).isSome} := hE x (moveAll_filterVars x hx) h
      rw [hEd] at h1; exact List.mem_append_left _ h1
    · exact List.mem_append_right _ h
  have hd2 : ∀ κ ∈ (moveAll env ⟨ps, f⟩).1, ({x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} ∪
      {x | ∃ γ ∈ κ, x ∈ gpVars γ} : Set String) = {x | x ∈ P ++ κ.flatMap gpVars} := by
    intro κ hκ
    rw [hdom κ hκ, hEd]; ext x; simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append]
  have hcore := clause_core (M := M) hN hR hrc hc hl hP hb
  unfold satFrom
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨h1, κ, hκ, hat, hf, hd⟩ := (hcore u).1 hu
    exact ⟨back A sf u, (ext_num hN hEn).1 he, (hm _).2 ⟨κ, hκ, hat, hf, by rw [hd2 κ hκ]; exact hd⟩⟩
  · rintro ⟨v, he, hv⟩
    obtain ⟨κ, hκ, hat, hf, hd⟩ := (hm v).1 hv
    rw [hd2 κ hκ] at hd
    obtain ⟨u, hu, rfl⟩ := back_surj hN v fun x hx => by
      have hx : x ∈ {x | (v x).isSome} := hx
      rw [hd] at hx
      exact (List.mem_append.1 hx).elim (hP.1 x) (guard_named hN hR hrc hc hl hκ x)
    exact ⟨u, (hcore u).2 ⟨hu, κ, hκ, hat, hf, hd⟩, (ext_num hN hEn).2 he⟩

/-- **The filter of an excuse**, from the valuation `E`, if `E` has those of its variables that are in `env`, and only
    variables of `env` and `used`. -/
theorem filter_from (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {f : FE} {env used : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads.go f, Rd n) (hc : ClauseIs' sf ord env ⟨excuseGuardsS env used f, f⟩ cc)
    (hl : liftClause cc = some cl) {E : Draft.Val S.voc} (hEn : Numd sf E)
    (hE : ∀ x ∈ feVars f, x ∈ env → (back (M := M) A sf E x).isSome)
    (hU : ∀ x, (back (M := M) A sf E x).isSome → x ∈ env ∨ x ∈ used) :
    satFrom (Voc := S.voc) Re E (clauseBack S cl) ↔ ∃ v : Vl M, Ext (back (M := M) A sf E) v ∧
      {x | (v x).isSome} = {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} ∧ holds R v f := by
  refine (clause_from hN hR (fun n hn => ?_) hc hl hEn hE).trans (excuseGuards_same env used f hU)
  simp only [reads, List.mem_append] at hn
  refine hn.elim (fun hn => hr n ?_) (hr n)
  rcases excuseGuardsS_cases env used f with h | ⟨q, ts, hq, h⟩
  · rw [h] at hn; simp at hn
  · rw [h] at hn; simp at hn; subst hn; exact split_reads f _ hq _ (by simp [reads.go])

/-- More values, for the variables of a set that includes those that have one. -/
theorem ext_dom (v : Vl M) (X : Set String) : ∃ u : Vl M, Ext v u ∧ {x | (u x).isSome} = {x | (v x).isSome} ∪ X := by
  classical
  refine ⟨fun x => if (v x).isSome then v x else if x ∈ X then some (Vals.of (.int 0)) else none, fun x d h => ?_, ?_⟩
  · simp [h]
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    by_cases h : (v x).isSome
    · simp [h]
    · by_cases hx : x ∈ X <;> simp [h, hx]

/-- `validate` holds from the valuation `v`: for all values of its variables that `v` does not have. -/
def HoldsFrom (R : Rels V) (v : Vl M) (φ : FE) : Prop :=
  ∀ u : Vl M, Ext v u → {x | (u x).isSome} = {x | (v x).isSome} ∪ {x | x ∈ feVars φ} → holds R u φ

theorem holdsFrom_and {v : Vl M} {a b : FE} : HoldsFrom R v (.and a b) ↔ HoldsFrom R v a ∧ HoldsFrom R v b := by
  constructor
  · intro h
    refine ⟨fun u hu hd => ?_, fun u hu hd => ?_⟩
    · obtain ⟨w, hw, hwd⟩ := ext_dom u {x | x ∈ feVars b}
      refine (holds_congr a fun x hx => (hw.eq ?_).symm).1 (h w (hu.trans hw) ?_).1
      · have : x ∈ {x | (u x).isSome} := by rw [hd]; exact .inr hx
        exact this
      · rw [hwd, hd, Set.union_assoc]; congr 1; ext x; simp [feVars]
    · obtain ⟨w, hw, hwd⟩ := ext_dom u {x | x ∈ feVars a}
      refine (holds_congr b fun x hx => (hw.eq ?_).symm).1 (h w (hu.trans hw) ?_).2
      · have : x ∈ {x | (u x).isSome} := by rw [hd]; exact .inr hx
        exact this
      · rw [hwd, hd, Set.union_assoc]; congr 1; ext x; simp [feVars, or_comm]
  · rintro ⟨h1, h2⟩ u hu hd
    -- the part of `u` that `v` and the variables of one side have
    have key : ∀ f : FE, (∀ x ∈ feVars f, x ∈ feVars (.and a b)) → HoldsFrom R v f → holds R u f := by
      classical
      intro f hf h
      have hdu : ∀ x, (u x).isSome ↔ (v x).isSome ∨ x ∈ feVars (.and a b) := fun x => by
        have : x ∈ {x | (u x).isSome} ↔ x ∈ ({x | (v x).isSome} ∪ {x | x ∈ feVars (.and a b)} : Set String) := by rw [hd]
        exact this
      refine (holds_congr f fun x hx => ?_).1 (h (fun x => if (v x).isSome ∨ x ∈ feVars f then u x else none) ?_ ?_)
      · simp [hx]
      · intro x d hx; simp [hx, hu x d hx]
      · ext x
        simp only [Set.mem_setOf_eq, Set.mem_union]
        by_cases h3 : (v x).isSome ∨ x ∈ feVars f
        · rw [if_pos h3, hdu]; exact ⟨fun _ => h3, fun _ => h3.imp_right (hf x)⟩
        · simp [if_neg h3, h3]
    exact ⟨key a (fun x hx => by simp [feVars, hx]) h1, key b (fun x hx => by simp [feVars, hx]) h2⟩

/-- `HoldsFrom` looks only at the values of the variables of `φ`. -/
theorem holdsFrom_congr {v w : Vl M} {φ : FE} (h : ∀ x ∈ feVars φ, v x = w x) : HoldsFrom R v φ ↔ HoldsFrom R w φ := by
  have key : ∀ {v w : Vl M}, (∀ x ∈ feVars φ, v x = w x) → HoldsFrom R v φ → HoldsFrom R w φ := by
    classical
    intro v w h hv u hu hd
    refine (holds_congr φ fun x hx => ?_).1 (hv (fun x => if x ∈ feVars φ then u x else v x) (fun x d hx => ?_) ?_)
    · simp [hx]
    · by_cases h3 : x ∈ feVars φ
      · simp only [h3, if_true]; exact hu x d ((h x h3).symm.trans hx)
      · simp only [h3, if_false]; exact hx
    · ext x
      simp only [Set.mem_setOf_eq, Set.mem_union]
      by_cases h3 : x ∈ feVars φ
      · have : x ∈ {x | (u x).isSome} := by rw [hd]; exact .inr h3
        simpa [h3] using this
      · simp [h3]
  exact ⟨key h, key fun x hx => (h x hx).symm⟩

theorem f2_append {α β : Type} {Q : α → β → Prop} : ∀ {l l' : List α} {m : List β}, List.Forall₂ Q (l ++ l') m →
    ∃ m1 m2, List.Forall₂ Q l m1 ∧ List.Forall₂ Q l' m2 ∧ m = m1 ++ m2
  | [], _, m, h => ⟨[], m, .nil, h, rfl⟩
  | _ :: _, _, _, .cons h1 h2 => by
    obtain ⟨m1, m2, a, b, rfl⟩ := f2_append h2; exact ⟨_ :: m1, m2, .cons h1 a, b, rfl⟩

/-- **The excuses hold from a valuation if `validate` does not.** -/
theorem excuses_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {env used : List String} {E : Draft.Val S.voc}
    (hEn : Numd sf E) (hU : ∀ x, (back (M := M) A sf E x).isSome → x ∈ env ∨ x ∈ used) : ∀ (φ : FE) {s t : Load.St} {cs : List Core.Clause} {cls : List (eval.Clause V)},
    LoadProof.Runs (Efc.Load.excuses env used (fe φ)) s cs t → Ok s → s.orders = ord → Le t sf →
    List.Forall₂ (fun a b => liftClause a = some b) cs cls → (∀ n ∈ reads.go φ, Rd n) →
    (∀ x ∈ feVars φ, x ∈ env → (back (M := M) A sf E x).isSome) →
    ((∃ cl ∈ cls, satFrom (Voc := S.voc) Re E (clauseBack S cl)) ↔ ¬ HoldsFrom R (back (M := M) A sf E) φ)
  | .and a b, s, t, cs, cls, h, hok, ho, hle, hl, hr, hE => by
    simp only [fe, Efc.Load.excuses] at h
    obtain ⟨c1, t1, h1, h2⟩ := runs_bind h
    obtain ⟨c2, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h4
    obtain ⟨-, k1, o1⟩ := excuses_step h1 hok
    obtain ⟨l2, -, -⟩ := excuses_step h3 k1
    obtain ⟨d1, d2, e1, e2, rfl⟩ := f2_append hl
    have i1 := excuses_num hN hR hEn hU a h1 hok ho (l2.trans hle) e1 (fun n hn => hr n (by simp [reads.go, hn]))
      (fun x hx => hE x (by simp [feVars, hx]))
    have i2 := excuses_num hN hR hEn hU b h3 k1 (o1.trans ho) hle e2 (fun n hn => hr n (by simp [reads.go, hn]))
      (fun x hx => hE x (by simp [feVars, hx]))
    rw [holdsFrom_and, not_and_or, ← i1, ← i2]
    simp only [List.mem_append, or_and_right, exists_or]
  | .not f, s, t, cs, cls, h, hok, ho, hle, hl, hr, hE => by
    simp only [fe, Efc.Load.excuses] at h
    obtain ⟨⟨cc, rs⟩, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    cases hl with
    | cons hl1 hl2 =>
      cases hl2
      rw [excuseGuards_fe] at h1
      have hc := clause_isN (c := ⟨excuseGuardsS env used f, f⟩) h1 hok hle
      rw [ho] at hc
      simp only [List.mem_singleton, exists_eq_left]
      rw [filter_from (f := f) hN hR hr hc hl1 hEn hE hU]
      simp only [HoldsFrom, holds_not, feVars]
      push_neg
      rfl
  | .bool _, s, t, cs, cls, h, _, _, _, _, _, _ | .lookup .., s, t, cs, cls, h, _, _, _, _, _, _
  | .cmp .., s, t, cs, cls, h, _, _, _, _, _, _ | .or .., s, t, cs, cls, h, _, _, _, _, _, _ => by
    simp only [fe, Efc.Load.excuses] at h; exact (runs_throw h).elim

end EnfflashVerified.Gen.Ef.EfProof
