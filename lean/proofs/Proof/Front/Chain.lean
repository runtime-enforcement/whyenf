/-
  **The front end's chain** (C4): `lformulaChecked` gives lets and a formula whose `□` closure,
  on structures without let events, implies the formula given.
-/
import Proof.Front.PullMain
import Proof.Front.Pass
import Proof.Front.Checked
import Proof.Front.AlphaTr
import Proof.Front.PushNegs
import Proof.Front.FixSince
import Proof.Front.Unroll
import Proof.Front.DropDead
import Proof.Front.AcPlain
import Proof.Front.PushInst
import Proof.Front.LetRename

namespace EnfflashVerified.Front
open Paper Logic Efc

theorem ok_bind' {ε α β : Type} (a : α) (k : α → Except ε β) : (Except.ok a >>= k) = k a := rfl
theorem err_bind_ne {ε α β : Type} (e : ε) (k : α → Except ε β) (b : β) : (Except.error e >>= k) ≠ .ok b := by
  intro h; cases h
theorem throw_bind_ne {α β : Type} (e : String) (k : α → Except String β) (b : β) :
    ((throw e : Except String α) >>= k) ≠ .ok b := by
  intro h; cases h
theorem throw_ne {α : Type} (e : String) (b : α) : (throw e : Except String α) ≠ .ok b := by
  intro h; cases h

/-- What `vsimpChecks` checked. -/
theorem vsimpChecks_spec {m : Bool} {f : TyFormula} (h : vsimpChecks m f = .ok ()) :
    fv f = [] ∧ (m = false → F.vsimpOk f = true ∧ F.vsimpOk (cfold [] f) = true ∧ (F.letNames f).Nodup) := by
  unfold vsimpChecks at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  refine ⟨by simpa [List.isEmpty_iff] using h1, fun hm => ?_⟩
  subst hm
  have h2' : F.vsimpOk f = true ∧ F.vsimpOk (cfold [] f) = true ∧ nodupB (F.letNames f) = true := by
    revert h2; cases F.vsimpOk f <;> cases F.vsimpOk (cfold [] f) <;> cases nodupB (F.letNames f) <;> simp
  exact ⟨h2'.1, h2'.2.1, nodupB_nodup _ h2'.2.2⟩

/-- What `frontChecks` checked. -/
theorem frontChecks_spec {used : List String} {fs m : Bool} {f : TyFormula} (h : frontChecks fs m f used = .ok ()) :
    oneTypeEach f = true ∧ ∃ f2 f5, convertVars (pushNegs true f) = .ok f2 ∧ passOk (pushNegs true f) f2 = true ∧
      letsOk f2 ((convertLets [] f2).run' []) = true ∧
      dropCheck m ((convertLets [] f2).run' []) (dropDead m ((convertLets [] f2).run' [])) = true ∧
      fv (dropDead m ((convertLets [] f2).run' [])) = [] ∧
      (m = false → F.vsimpOk (dropDead m ((convertLets [] f2).run' [])) = true ∧
        F.vsimpOk (cfold [] (dropDead m ((convertLets [] f2).run' []))) = true ∧
        (F.letNames (dropDead m ((convertLets [] f2).run' []))).Nodup) ∧
      unrollLet true [] (vsimp m (dropDead m ((convertLets [] f2).run' []))) m = .ok f5 ∧
      passOk (vsimp m (dropDead m ((convertLets [] f2).run' []))) f5 = true ∧ oneTypeEach f5 = true ∧
      passOk (pushQ m f5) (simpIf m (pushQ m f5)) = true ∧
      pullChecks fs m (simpIf m (pushQ m f5)) used = .ok () := by
  unfold frontChecks at h
  dsimp only at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h0
  refine ⟨by simpa using h0, ?_⟩
  rw [pure_bind] at h
  cases hc : convertVars (pushNegs true f) with
  | error e => rw [hc] at h; exact absurd h (err_bind_ne _ _ _)
  | ok f2 =>
  rw [hc, ok_bind'] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h1
  rw [pure_bind] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h2
  rw [pure_bind] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h3
  rw [pure_bind] at h
  cases hvc : vsimpChecks m (dropDead m ((convertLets [] f2).run' [])) with
  | error e => rw [hvc] at h; exact absurd h (err_bind_ne _ _ _)
  | ok u =>
  rw [hvc, ok_bind'] at h
  obtain ⟨h3a, h3b⟩ := vsimpChecks_spec hvc
  cases hu : unrollLet true [] (vsimp m (dropDead m ((convertLets [] f2).run' []))) m with
  | error e => rw [hu] at h; exact absurd h (err_bind_ne _ _ _)
  | ok f5 =>
  rw [hu, ok_bind'] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h4
  rw [pure_bind] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h5
  rw [pure_bind] at h
  split at h
  · exact absurd h (throw_bind_ne _ _ _)
  rename_i h6
  rw [pure_bind] at h
  simp only [Bool.not_eq_true'] at h1 h2 h3 h4 h5 h6
  exact ⟨f2, f5, rfl, by simpa using h1, by simpa using h2, by simpa using h3, h3a,
    h3b, hu, by simpa using h4, by simpa using h5, by simpa using h6, h⟩

theorem run'_ok {α : Type} {x : PM TVar α} {a : α} {n : Nat} (h : x.run' n = .ok a) : ∃ n', x n = .ok (a, n') := by
  have e : x.run' n = Except.map Prod.fst (x n) := rfl
  rw [e] at h
  cases hx : x n with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; cases h; exact ⟨p.2, rfl⟩

/-- What `pullChecks` checked. -/
theorem pullChecks_spec {used : List String} {fs m : Bool} {f7 : TyFormula} (h : pullChecks fs m f7 used = .ok ()) :
    F.primeOk (F.primeFuns (fixIf fs f7)).eraseDups [] (fixIf fs f7) = true ∧
    F.hasPrime (F.inl (fixIf fs f7)) = false ∧ oneTypeEach (F.inl (fixIf fs f7)) = true ∧
    fv (F.inl (fixIf fs f7)) = [] ∧ (F.letNames (F.inl (fixIf fs f7))).Nodup ∧
    ∃ lets g n', pullLetsF (1000 + 16 * height (F.inl (fixIf fs f7))) true [] (F.inl (fixIf fs f7)) (EF.startAt (used ++ fNames (F.inl (fixIf fs f7)))) =
        .ok ((lets, g), n') ∧
      (pullLets true [] (F.inl (fixIf fs f7))).run' (EF.startAt (used ++ fNames (F.inl (fixIf fs f7)))) = .ok (lets, g) ∧ (lets.map (·.name)).Nodup ∧
      (∀ d ∈ lets, d.name ∉ F.freeEv (F.inl (fixIf fs f7))) ∧ passOk g (acIf m g) = true ∧
      ∀ d ∈ lets, passOk d.body (acIf m d.body) = true := by
  unfold pullChecks at h
  dsimp only at h
  generalize fixIf fs f7 = f8 at h ⊢
  by_cases hq0 : (!nodupB ((F.primeFuns f8).eraseDups.map (·.1))) = true
  · rw [if_pos hq0] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg hq0, pure_bind] at h
  by_cases hq : (!F.primeOk (F.primeFuns f8).eraseDups [] f8) = true
  · rw [if_pos hq] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg hq, pure_bind] at h
  by_cases hq1 : (!(fv f8).isEmpty) = true
  · rw [if_pos hq1] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg hq1, pure_bind] at h
  by_cases hq3 : (F.letNames f8).any (F.freeEv f8).contains = true
  · rw [if_pos hq3] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg hq3, pure_bind] at h
  refine ⟨by simpa using hq, ?_⟩
  generalize F.inl f8 = g7 at h ⊢
  by_cases h0 : F.hasPrime g7 = true
  · rw [if_pos h0] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h0, pure_bind] at h
  by_cases h2 : (!oneTypeEach g7) = true
  · rw [if_pos h2] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h2, pure_bind] at h
  by_cases h3 : (!(fv g7).isEmpty) = true
  · rw [if_pos h3] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h3, pure_bind] at h
  by_cases h4 : (!nodupB (F.letNames g7)) = true
  · rw [if_pos h4] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h4, pure_bind] at h
  cases hp : (pullLets true [] g7).run' (EF.startAt (used ++ fNames g7)) with
  | error e => rw [hp] at h; exact absurd h (err_bind_ne _ _ _)
  | ok r =>
  obtain ⟨lets, g⟩ := r
  rw [hp, ok_bind'] at h
  dsimp only at h
  by_cases h5 : (!nodupB (lets.map (·.name))) = true
  · rw [if_pos h5] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h5, pure_bind] at h
  by_cases h6 : lets.any (fun d => (F.freeEv g7).contains d.name) = true
  · rw [if_pos h6] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h6, pure_bind] at h
  by_cases h7 : (!passOk g (acIf m g)) = true
  · rw [if_pos h7] at h; exact absurd h (throw_bind_ne _ _ _)
  rw [if_neg h7, pure_bind] at h
  by_cases h8 : (!(lets.all fun d => passOk d.body (acIf m d.body))) = true
  · rw [if_pos h8] at h; exact absurd h (throw_ne _ _)
  rw [if_neg h8] at h
  obtain ⟨n', hn⟩ := run'_ok hp
  refine ⟨by simpa using h0, by simpa using h2, ?_, nodupB_nodup _ (by simpa using h4), lets, g, n', hn, rfl,
    ?_, ?_, ?_, ?_⟩
  · simpa [List.isEmpty_iff] using h3
  · exact nodupB_nodup _ (by simpa using h5)
  · intro d hd hm
    exact h6 (List.any_eq_true.2 ⟨d, hd, by simpa using hm⟩)
  · simpa using h7
  · simpa [List.all_eq_true] using h8

theorem pullLetsRun_of {used : List String} {f : TyFormula} {r : List (LetDef TVar) × TyFormula}
    (h : (pullLets true [] f).run' (EF.startAt (used ++ fNames f)) = .ok r) : pullLetsRun used f = .ok r := by
  unfold pullLetsRun; dsimp only; rw [h]

/-- What `lformula` gives, from the formulas `frontChecks` saw. -/
theorem lformula_spec {used : List String} {fs m : Bool} {f : TyFormula} {lf : LFormula TVar} (h : lformula fs m f used = .ok lf)
    {f2 f5 : TyFormula} (h2 : convertVars (pushNegs true f) = .ok f2)
    (h5 : unrollLet true [] (vsimp m (dropDead m ((convertLets [] f2).run' []))) m = .ok f5)
    {lets : List (LetDef TVar)} {g : TyFormula}
    (hp : (pullLets true [] (F.inl (fixIf fs (simpIf m (pushQ m f5))))).run' (EF.startAt (used ++ fNames (F.inl (fixIf fs (simpIf m (pushQ m f5)))))) = .ok (lets, g)) :
    lf.lets = lets.map (fun le => { le with body := acIf m le.body }) ∧ lf.formula = stripAlways (acIf m g) := by
  unfold lformula at h
  simp only [h2, ok_bind'] at h
  simp only [h5, ok_bind'] at h
  simp only [pullLetsRun_of hp, ok_bind'] at h
  have h' := Except.ok.inj h
  subst h'
  exact ⟨rfl, rfl⟩

section
variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

/-- `□` dropped: holding everywhere gives the formula everywhere. -/
theorem stripOne_sat (f : G ν) {φ : UFormula S.voc} (hφ : formula N f = some φ) :
    ∃ φ', formula N (stripOne f) = some φ' ∧ φ'.fv = φ.fv ∧ ∀ σ v, (∀ i, φ'.sat σ v i) → ∀ i, φ.sat σ v i := by
  obtain ⟨fm, info⟩ := f
  cases fm with
  | always itv g =>
    simp only [stripOne, F.form]
    cases hfull : itv.isFull
    · exact ⟨φ, hφ, rfl, fun σ v h => h⟩
    · simp only [if_true]
      simp only [formula, form, Option.bind_eq_bind] at hφ
      cases hI : interval itv with
      | none => simp [hI] at hφ
      | some I =>
        cases hg : formula (S := S) N g with
        | none => simp [hI, hg] at hφ
        | some ψ =>
          simp only [hI, hg, Option.bind_some, Option.some.injEq] at hφ
          subst hφ
          refine ⟨ψ, rfl, by simp [UFormula.alwaysI, UFormula.eventually, UFormula.fv], fun σ v h i => ?_⟩
          simp only [UFormula.alwaysI, UFormula.eventually, UFormula.sat, not_exists, not_and]
          intro j _ _ hn; exact absurd (h j) hn
  | TT | FF | eqConst | pred | pred' | flet | flet' | agg | top | neg | and | or | imp | «exists» | «forall»
  | prev | next | once | eventually | historically | since | «until» | type | label =>
    exact ⟨φ, hφ, rfl, fun σ v h => h⟩

theorem stripList : ∀ {fs : List (G ν)} {φs : List (UFormula S.voc)},
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs →
    ∃ φs', List.Forall₂ (fun f φ => formula N f = some φ) (fs.map stripOne) φs' ∧
      List.Forall₂ (fun φ' φ => ∀ σ v, (∀ i, φ'.sat σ v i) → ∀ i, φ.sat σ v i) φs' φs ∧
      List.Forall₂ (fun φ' φ => φ'.fv = φ.fv) φs' φs
  | [], [], .nil => ⟨[], .nil, .nil, .nil⟩
  | f :: fs, φ :: φs, .cons h hs => by
    obtain ⟨φ', h', hfv, hsat⟩ := stripOne_sat f h
    obtain ⟨φs', hs', hsats, hfvs⟩ := stripList hs
    exact ⟨φ' :: φs', .cons h' hs', .cons hsat hsats, .cons hfv hfvs⟩

theorem forall₂_swap {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ (fun b a => R a b) l' l
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (forall₂_swap hs)

theorem forall₂_conj {σ : Str S.voc.toSignature} {v : Val S.voc} :
    ∀ {φs' φs : List (UFormula S.voc)},
    List.Forall₂ (fun φ' φ => ∀ σ v, (∀ i, φ'.sat σ v i) → ∀ i, φ.sat σ v i) φs' φs →
    (∀ i, ∀ φ' ∈ φs', φ'.sat σ v i) → ∀ φ ∈ φs, ∀ i, φ.sat σ v i
  | [], [], .nil, _ => by simp
  | φ' :: φs', φ :: φs, .cons h hs, hall => by
    intro χ hχ
    rcases List.mem_cons.1 hχ with rfl | hχ
    · exact h σ v fun i => hall i φ' List.mem_cons_self
    · exact forall₂_conj hs (fun i ψ hψ => hall i ψ (List.mem_cons_of_mem _ hψ)) χ hχ

mutual
/-- **The `□` strip**: the stripped formula holding everywhere gives the formula everywhere. -/
theorem stripAlways_sat : ∀ (f : F ν Unit) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ φ', formula N (stripAlways f) = some φ' ∧ φ'.fv = φ.fv ∧ ∀ σ v, (∀ i, φ'.sat σ v i) → ∀ i, φ.sat σ v i
  | .mk (.and s fs) u, φ, hφ => by
    simp only [stripAlways]
    obtain ⟨φs, hφs, rfl⟩ := conj_some (N := N) (S := S) hφ
    obtain ⟨φs', hs', hsat, hfvs⟩ := stripAlwaysL_sat fs hφs
    refine ⟨conjU φs', conj_of N hs', ?_, fun σ v h i => ?_⟩
    · rw [fv_conjU, fv_conjU]
      exact fv_list_eq (forall₂_swap hfvs)
    rw [conjU_sat]
    exact fun χ hχ => forall₂_conj hsat (fun i => (conjU_sat φs' σ v i).1 (h i)) χ hχ i
  | .mk .TT _, _, hφ | .mk .FF _, _, hφ | .mk (.eqConst ..) _, _, hφ | .mk (.pred ..) _, _, hφ
  | .mk (.pred' ..) _, _, hφ | .mk (.flet ..) _, _, hφ | .mk (.flet' ..) _, _, hφ | .mk (.agg ..) _, _, hφ
  | .mk (.top ..) _, _, hφ | .mk (.neg ..) _, _, hφ | .mk (.or ..) _, _, hφ | .mk (.imp ..) _, _, hφ
  | .mk (.exists ..) _, _, hφ | .mk (.forall ..) _, _, hφ | .mk (.prev ..) _, _, hφ | .mk (.next ..) _, _, hφ
  | .mk (.once ..) _, _, hφ | .mk (.eventually ..) _, _, hφ | .mk (.historically ..) _, _, hφ
  | .mk (.always ..) _, _, hφ | .mk (.since ..) _, _, hφ | .mk (.until ..) _, _, hφ | .mk (.type ..) _, _, hφ
  | .mk (.label ..) _, _, hφ => stripOne_sat _ hφ
theorem stripAlwaysL_sat : ∀ (fs : List (F ν Unit)) {φs : List (UFormula S.voc)},
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs →
    ∃ φs', List.Forall₂ (fun f φ => formula N f = some φ) (stripAlwaysL fs) φs' ∧
      List.Forall₂ (fun φ' φ => ∀ σ v, (∀ i, φ'.sat σ v i) → ∀ i, φ.sat σ v i) φs' φs ∧
      List.Forall₂ (fun φ' φ => φ'.fv = φ.fv) φs' φs
  | [], [], .nil => ⟨[], .nil, .nil, .nil⟩
  | f :: fs, φ :: φs, .cons h hs => by
    obtain ⟨φ', h', hfv, hsat⟩ := stripAlways_sat f h
    obtain ⟨φs', hs', hsats, hfvs⟩ := stripAlwaysL_sat fs hs
    exact ⟨φ' :: φs', .cons h' hs', .cons hsat hsats, .cons hfv hfvs⟩
end

end

/-- The variable names `frontStages` lists for the formulas `fs` and the lets `lets`. -/
def stageVars (fs : List TyFormula) (lets : List (LetDef TVar)) (pv : List String) : List String :=
  fs.flatMap (fun h => (F.allVars h).map (·.1) ++ (F.allVars (F.spec (Efc.erase h)) : List String)) ++
    lets.flatMap (·.args.map (·.1.1)) ++ pv

theorem stageVars_mem {fs : List TyFormula} {lets : List (LetDef TVar)} {pv : List String} {h : TyFormula} (hh : h ∈ fs) :
    (∀ x ∈ F.allVars h, x.1 ∈ stageVars fs lets pv) ∧
      ∀ x ∈ (F.allVars (F.spec (Efc.erase h)) : List String), x ∈ stageVars fs lets pv := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨h, hh, ?_⟩))
  · exact List.mem_append_left _ (List.mem_map_of_mem hx)
  · exact List.mem_append_right _ hx

theorem stageVars_args {fs : List TyFormula} {lets : List (LetDef TVar)} {pv : List String} {d : LetDef TVar} (hd : d ∈ lets)
    {p : TVar × Option Efc.Ty} (hp : p ∈ d.args) : p.1.1 ∈ stageVars fs lets pv :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, List.mem_map_of_mem hp⟩))

theorem stageVars_pv {fs : List TyFormula} {lets : List (LetDef TVar)} {pv : List String} {x : String}
    (hx : x ∈ pv) : x ∈ stageVars fs lets pv := List.mem_append_right _ hx

theorem mem_dedupAdj : ∀ (l : List String) (x : String), x ∈ dedupAdj l ↔ x ∈ l
  | [], x => by simp [dedupAdj]
  | [a], x => by simp [dedupAdj]
  | a :: b :: t, x => by
    have ih := mem_dedupAdj (b :: t) x
    by_cases hab : a = b
    · subst hab; rw [dedupAdj, if_pos (by simp), ih]; simp
    · rw [dedupAdj, if_neg (by simpa using hab)]; simp only [List.mem_cons] at ih ⊢; rw [ih]

theorem mem_nubSort (l : List String) (x : String) : x ∈ nubSort l ↔ x ∈ l := by
  unfold nubSort; rw [mem_dedupAdj]; exact (List.mergeSort_perm l _).mem_iff

/-- What `frontNames` lists, in terms of the passes' results. -/
theorem frontNames_eq {used : List String} {fs m : Bool} {f f2 f5 : TyFormula} (h2 : convertVars (pushNegs true f) = .ok f2)
    (h5 : unrollLet true [] (vsimp m (dropDead m ((convertLets [] f2).run' []))) m = .ok f5)
    {lets : List (LetDef TVar)} {g : TyFormula}
    (hp : (pullLets true [] (F.inl (fixIf fs (simpIf m (pushQ m f5))))).run' (EF.startAt (used ++ fNames (F.inl (fixIf fs (simpIf m (pushQ m f5)))))) = .ok (lets, g)) :
    frontNamesAt fs m f used =
      (nubSort (stageVars ([f, pushNegs true f, f2, ((convertLets [] f2).run' []), (dropDead m ((convertLets [] f2).run' [])), cfold [] (dropDead m ((convertLets [] f2).run' [])), vsimp m (dropDead m ((convertLets [] f2).run' [])), f5, pushQ m f5, (simpIf m (pushQ m f5)), (fixIf fs (simpIf m (pushQ m f5))),
        F.inl (fixIf fs (simpIf m (pushQ m f5))), g, acIf m g, stripAlways (acIf m g)] ++ lets.map (·.body) ++ lets.map (acIf m ·.body)) lets (F.primeVars [] (fixIf fs (simpIf m (pushQ m f5))))),
       nubSort (F.freeEv (simpIf m (pushQ m f5)) ++ F.freeEv (fixIf fs (simpIf m (pushQ m f5))) ++ lets.map (·.name) ++ (F.letArs (fixIf fs (simpIf m (pushQ m f5)))).map (·.1) ++
         F.freeEv (F.inl (fixIf fs (simpIf m (pushQ m f5)))) ++ fNames (fixIf fs (simpIf m (pushQ m f5))) ++ (F.letArs (F.spec (erase ((convertLets [] f2).run' []))) ++ F.letArs (F.spec (erase (dropDead m ((convertLets [] f2).run' [])))) ++ F.letArs (dropDead m ((convertLets [] f2).run' []))).map (·.1) ++ fNames (F.spec (erase ((convertLets [] f2).run' []))) ++
         (F.letNames (F.spec (erase ((convertLets [] f2).run' [])))).map ddName ++ fNames (dropDead m ((convertLets [] f2).run' [])))) := by
  unfold frontNamesAt frontStages
  simp only [h2, ok_bind', h5, pullLetsRun_of hp]
  rfl

/-- What `frontLetsAt` lists: the lets of the formula `pullLets` reads, and of the drop. -/
theorem frontLets_eq {used : List String} {fs m : Bool} {f f2 f5 : TyFormula} (h2 : convertVars (pushNegs true f) = .ok f2)
    (h5 : unrollLet true [] (vsimp m (dropDead m ((convertLets [] f2).run' []))) m = .ok f5)
    {lets : List (LetDef TVar)} {g : TyFormula}
    (hp : (pullLets true [] (F.inl (fixIf fs (simpIf m (pushQ m f5))))).run' (EF.startAt (used ++ fNames (F.inl (fixIf fs (simpIf m (pushQ m f5)))))) = .ok (lets, g)) :
    frontLetsAt fs m f used = F.letArs (fixIf fs (simpIf m (pushQ m f5))) ++ (F.letArs (F.spec (erase ((convertLets [] f2).run' []))) ++ F.letArs (F.spec (erase (dropDead m ((convertLets [] f2).run' [])))) ++ F.letArs (dropDead m ((convertLets [] f2).run' []))) := by
  unfold frontLetsAt frontStages
  simp only [h2, ok_bind', h5, pullLetsRun_of hp]
  rfl

/-- What `frontFunsAt` lists: the applications of the formula `pullLets` reads. -/
theorem frontFuns_eq {used : List String} {fs m : Bool} {f f2 f5 : TyFormula} (h2 : convertVars (pushNegs true f) = .ok f2)
    (h5 : unrollLet true [] (vsimp m (dropDead m ((convertLets [] f2).run' []))) m = .ok f5)
    {lets : List (LetDef TVar)} {g : TyFormula}
    (hp : (pullLets true [] (F.inl (fixIf fs (simpIf m (pushQ m f5))))).run' (EF.startAt (used ++ fNames (F.inl (fixIf fs (simpIf m (pushQ m f5)))))) = .ok (lets, g)) :
    frontFunsAt fs m f used = (F.primeFuns (fixIf fs (simpIf m (pushQ m f5)))).eraseDups := by
  unfold frontFunsAt frontStages
  simp only [h2, ok_bind', h5, pullLetsRun_of hp]
  rfl

/-- **The names of what `lformulaChecked` returns are in `frontNames`**: the variables of the
    formula, of the lets' bodies and parameters, and the lets' names. -/
theorem frontNames_lf {used : List String} {fs m : Bool} {f : TyFormula} {lf : LFormula TVar} (h : lformulaChecked fs m f used = .ok lf) :
    (∀ x ∈ F.allVars lf.formula, x.1 ∈ (frontNamesAt fs m f used).1) ∧
    (∀ d ∈ lf.lets, (∀ x ∈ F.allVars d.body, x.1 ∈ (frontNamesAt fs m f used).1) ∧
      ∀ p ∈ d.args, p.1.1 ∈ (frontNamesAt fs m f used).1) ∧
    ∀ d ∈ lf.lets, d.name ∈ (frontNamesAt fs m f used).2 := by
  obtain ⟨hc, hl, -, -⟩ := lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, -, -, -, -, h5, -, -, -, hpc⟩ := frontChecks_spec hc
  obtain ⟨-, -, -, -, -, lets, g, -, -, hrun', -⟩ := pullChecks_spec hpc
  obtain ⟨hlets, hform⟩ := lformula_spec hl h2 h5 hrun'
  rw [frontNames_eq h2 h5 hrun', hlets, hform]
  simp only [mem_nubSort]
  refine ⟨(stageVars_mem (by simp)).1, fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    exact ⟨(stageVars_mem (List.mem_append_right _
        (List.mem_map_of_mem (f := fun d : LetDef TVar => acIf m d.body) hd0))).1,
      fun p hp => stageVars_args hd0 hp⟩
  · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    have : d0.name ∈ lets.map (·.name) := List.mem_map.2 ⟨d0, hd0, rfl⟩
    simp only [List.mem_append]; tauto

/-- The lets `frontLetsAt` lists have names among the event names. -/
theorem front_lets_names {used : List String} {fs m : Bool} {f : TyFormula} {lf : LFormula TVar} (h : lformulaChecked fs m f used = .ok lf)
    {p : String × Nat} (hp : p ∈ frontLetsAt fs m f used) : p.1 ∈ (frontNamesAt fs m f used).2 := by
  obtain ⟨hc, -, -, -⟩ := lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, -, -, -, -, h5, -, -, -, hpc⟩ := frontChecks_spec hc
  obtain ⟨-, -, -, -, -, lets, g, -, -, hrun', -⟩ := pullChecks_spec hpc
  rw [frontLets_eq h2 h5 hrun'] at hp
  rw [frontNames_eq h2 h5 hrun']
  have h1 := List.mem_map_of_mem (f := fun q : String × Nat => q.1) hp
  simp only [mem_nubSort, List.map_append, List.mem_append] at h1 ⊢
  tauto

/-- The lets with `fixSince` or without are among `frontLets`. -/
theorem frontLetsAt_sub {used : List String} {fs m : Bool} {f : TyFormula} : ∀ p ∈ frontLetsAt fs m f used, p ∈ frontLets m f used := by
  cases fs <;> intro p hp <;> simp only [frontLets, List.mem_append] <;> simp [hp]

/-- The applications with `fixSince` or without are among `frontFuns`. -/
theorem frontFunsAt_sub {used : List String} {fs m : Bool} {f : TyFormula} : ∀ p ∈ frontFunsAt fs m f used, p ∈ frontFuns m f used := by
  cases fs <;> intro p hp <;> simp only [frontFuns, List.mem_append] <;> simp [hp]

/-- The names with `fixSince` or without are among `frontNames`. -/
theorem frontNamesAt_sub {used : List String} {fs m : Bool} {f : TyFormula} :
    (∀ x ∈ (frontNamesAt fs m f used).1, x ∈ (frontNames m f used).1) ∧
      ∀ e ∈ (frontNamesAt fs m f used).2, e ∈ (frontNames m f used).2 := by
  cases fs <;> simp only [frontNames, mem_nubSort, List.mem_append]
  · exact ⟨fun x hx => Or.inl (Or.inl hx), fun x hx => Or.inl (Or.inl hx)⟩
  · exact ⟨fun x hx => Or.inl (Or.inr hx), fun x hx => Or.inl (Or.inr hx)⟩

section
variable {V : Type} {S : EnfflashCore.Sem V} {N : Names String V}

theorem extend_equiv {Voc : Vocabulary} (σ : Str Voc.toSignature) (e : Voc.ℰ) (xs : List Voc.𝕍) {B B' : UFormula Voc}
    (h : Equiv B B') : σ.extend e xs B'.fv (fun v j => B'.sat σ v j) = σ.extend e xs B.fv (fun v j => B.sat σ v j) := by
  rw [← h.1]
  congr 1
  funext v j
  exact propext (h.2 σ v j).symm

/-- `acSimplify` on the lets' bodies, checked by `passOk`, keeps the structures they extend. -/
theorem letsB_ac {m : Bool} {X : Set String} (hvar : VarInj N X) (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b) : ∀ {lets : List (LetDef TVar)} {L : List (LetB S.voc)},
    (∀ d ∈ lets, (∀ x ∈ (F.allVars (F.spec (Efc.erase d.body)) : List String), x ∈ X) ∧
      ∀ x ∈ (F.allVars (F.spec (Efc.erase (acIf m d.body))) : List String), x ∈ X) →
    (∀ d ∈ lets, passOk d.body (acIf m d.body) = true) → letsB (liftN N) lets = some L →
    ∃ L', letsB (liftN N) (lets.map fun le => { le with body := acIf m le.body }) = some L' ∧
      L'.map (·.1) = L.map (·.1) ∧ ∀ σ, extL L' σ = extL L σ
  | [], L, _, _, h => by
    simp [letsB] at h; subst h; exact ⟨[], rfl, rfl, fun _ => rfl⟩
  | d :: ds, L, hX, hp, h => by
    simp only [letsB, List.mapM_cons, letB, Option.bind_eq_bind] at h
    cases hb : formula (S := S) (liftN N) d.body with
    | none => simp [hb] at h
    | some B =>
      cases hr : letsB (S := S) (liftN N) ds with
      | none => simp [letsB] at hr; simp [hb, hr] at h
      | some L1 =>
        simp only [letsB] at hr
        simp [hb, hr, pure] at h; subst h
        obtain ⟨B', hB', hq⟩ := pass_equiv hvar hfl (hX d List.mem_cons_self).1 (hX d List.mem_cons_self).2
          (hp d List.mem_cons_self) hb
        obtain ⟨L1', h1', hn1, he1⟩ := letsB_ac hvar hfl (fun d' hd' => hX d' (List.mem_cons_of_mem _ hd'))
          (fun d' hd' => hp d' (List.mem_cons_of_mem _ hd'))
          (by simpa [letsB] using hr)
        refine ⟨((liftN N).ev d.name, d.args.map fun p => (liftN N).var p.1, B') :: L1', ?_, ?_, fun σ => ?_⟩
        · simp only [letsB, List.map_cons, List.mapM_cons, letB, Option.bind_eq_bind, hB']
          simp only [letsB] at h1'
          simp [h1', pure]
        · simp [hn1]
        · simp only [extL]
          rw [he1, extend_equiv σ _ _ hq]

end

theorem formula_pushQ {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] {N : Names ν V} (m : Bool) (f : G ν) :
    formula (S := S) N (pushQ m f) = formula N (pushQuants [] f) := by
  cases m
  · simp only [pushQ, Bool.false_eq_true, if_false]; exact formula_pushInst _
  · simp [pushQ]

section
variable {V : Type} {S : EnfflashCore.Sem V} {N : Names String V}

/-- **C4, the front end**: `lformulaChecked` gives lets `L` and a formula `φ'` such that, on every
    structure without events of the lets' names, `□ (let L in φ')` gives the formula given (typed,
    variables numbered by name) at every time-point. Lifted lets need numbers of the arity of their columns, and
    the functions in instances' arguments the arities they are applied with. -/
theorem front_sound {used : List String} {fs m : Bool} {f : TyFormula} (hvar : VarInj N {x | x ∈ (frontNamesAt fs m f used).1})
    (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b)
    (hev : EvInj N {e | e ∈ (frontNamesAt fs m f used).2}) (hN : DomOk (liftN N))
    {lf : LFormula TVar} (h : lformulaChecked fs m f used = .ok lf) {φ : UFormula S.voc}
    (hφ : formula (liftN N) f = some φ)
    (har : ∀ d ∈ lf.lets, d.enftype = none → S.voc.ι (N.ev d.name) = d.args.length)
    (hinl : ∀ p ∈ frontLetsAt fs m f used, S.voc.ι (N.ev p.1) = p.2)
    (hfun : ∀ p ∈ frontFunsAt fs m f used, S.voc.ιF (N.fn p.1) = p.2) :
    ∃ (L : List (LetB S.voc)) (φ' : UFormula S.voc), letsB (liftN N) lf.lets = some L ∧
      formula (liftN N) lf.formula = some φ' ∧ φ'.fv = ∅ ∧
      ∀ σ0 : Str S.voc.toSignature, NoEv σ0 (lnames L) →
        NoEv σ0 (evs N ((frontLetsAt fs m f used).map (·.1))) →
        (∀ i, (letins L φ').sat σ0 Val.empty i) → ∀ i, φ.sat σ0 Val.empty i := by
  obtain ⟨hc, hl, -, -⟩ := lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, p1, p2, p3, hfv4, hvs, h5, p4, hone5, p6, hpc⟩ := frontChecks_spec hc
  obtain ⟨hpo, hp7, hone7, hfv7, hlnd, lets, g, n', hrun, hrun', hnd, hap, pg, pbodies⟩ := pullChecks_spec hpc
  obtain ⟨hlets, hform⟩ := lformula_spec hl h2 h5 hrun'
  rw [frontNames_eq h2 h5 hrun'] at hvar hev
  simp only [mem_nubSort] at hvar hev
  rw [frontLets_eq h2 h5 hrun'] at hinl ⊢
  rw [frontFuns_eq h2 h5 hrun'] at hfun
  have hid : ∀ x y : TVar, VarLike.ident x = VarLike.ident y → (liftN N).var x = (liftN N).var y := by
    intro x y e; show N.var x.1 = N.var y.1; rw [show x.1 = y.1 from e]
  have M := fun {h : TyFormula} (hh : h ∈ [f, pushNegs true f, f2, ((convertLets [] f2).run' []), (dropDead m ((convertLets [] f2).run' [])), cfold [] (dropDead m ((convertLets [] f2).run' [])), vsimp m (dropDead m ((convertLets [] f2).run' [])), f5,
        pushQ m f5, simpIf m (pushQ m f5), fixIf fs (simpIf m (pushQ m f5)),
        F.inl (fixIf fs (simpIf m (pushQ m f5))), g, acIf m g, stripAlways (acIf m g)] ++
        lets.map (·.body) ++ lets.map (acIf m ·.body)) =>
      stageVars_mem (lets := lets) (pv := F.primeVars [] (fixIf fs (simpIf m (pushQ m f5)))) hh
  obtain ⟨ψ1, e1, q1⟩ := formula_push (N := liftN N) f true hφ
  obtain ⟨ψ2, e2, q2⟩ := pass_equiv hvar hfl (M (by simp)).2 (M (by simp)).2 p1 e1
  obtain ⟨ψ3, e3, f3, q3⟩ := lets_sem hvar hfl p2 (M (by simp)).2 (M (by simp)).2
    (hev.mono fun s hs => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
    (fun p hp => hinl p (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hp)))) e2
  -- the drop of dead parameters: a pass (`passOk`), or the renaming drop (`dropOk`)
  have D4 : ∃ ψ4, formula (liftN N) (dropDead m ((convertLets [] f2).run' [])) = some ψ4 ∧ ψ4.fv = ψ3.fv ∧
      ∀ σ0 : Str S.voc.toSignature, NoEv σ0 (evs N ((F.letArs (F.spec (erase ((convertLets [] f2).run' []))) ++
        F.letArs (F.spec (erase (dropDead m ((convertLets [] f2).run' []))))).map (·.1))) →
      ∀ v : Val S.voc, v.Covers ψ3.fv → ∀ i, (ψ4.sat σ0 v i ↔ ψ3.sat σ0 v i) := by
    have hlE : ∀ a : TyFormula, ∀ n ∈ F.letNames (F.spec (erase a)), n ∈ (F.letArs (F.spec (erase a))).map (·.1) :=
      fun a n hn => by have := letNames_eq (F.spec (erase a)); simp only [lnm] at this; rwa [← this]
    cases m with
    | true =>
      obtain ⟨ψ4, e4, q4⟩ := pass_equiv (a := ((convertLets [] f2).run' [])) (b := dropDead true ((convertLets [] f2).run' []))
        hvar hfl (M (by simp)).2 (M (by simp)).2 (by simpa [dropCheck] using p3) e3
      exact ⟨ψ4, e4, q4.1.symm, fun σ0 _ v _ i => (q4.2 σ0 v i).symm⟩
    | false =>
      obtain ⟨ψ4, e4, hfv, q4⟩ := drop_sem (a := ((convertLets [] f2).run' [])) (b := dropDead false ((convertLets [] f2).run' []))
        hvar hfl (by simpa [dropCheck] using p3) (M (by simp)).2 (M (by simp)).2
        (hev.mono fun s hs => by
          rcases hs with hs | ⟨r, hr, rfl⟩
          · simp only [Set.mem_setOf_eq, List.mem_append] at hs ⊢; tauto
          · have := List.mem_map_of_mem (f := ddName) hr
            simp only [Set.mem_setOf_eq, List.mem_append] at this ⊢; tauto)
        (fun p hp => hinl p (by simp only [List.mem_append] at hp ⊢; tauto))
        (fun p hp => hinl p (by simp only [List.mem_append] at hp ⊢; tauto)) e3
      refine ⟨ψ4, e4, hfv, fun σ0 hno v hv i => q4 σ0 (hno.mono ?_) (hno.mono ?_) v hv i⟩
      · rintro e ⟨n, hn, rfl⟩
        exact ⟨n, by rw [List.map_append]; exact List.mem_append_left _ (hlE _ n hn), rfl⟩
      · rintro e ⟨n, hn, rfl⟩
        exact ⟨n, by rw [List.map_append]; exact List.mem_append_right _ (hlE _ n hn), rfl⟩
  obtain ⟨ψ4, e4, q4f, q4⟩ := D4
  have h4fv : ψ4.fv = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨x, hx, -⟩ := formula_efv (N := liftN N) hid (dropDead m ((convertLets [] f2).run' [])) e4 y hy
    rw [hfv4] at hx; cases hx
  -- the verified mode's simplification: constant folding, then `acSimplify` on the plain parts
  have hln4 : ∀ n ∈ F.letNames (dropDead m ((convertLets [] f2).run' [])), n ∈ (F.letArs (dropDead m ((convertLets [] f2).run' []))).map (·.1) := fun n hn => by
    have := letNames_eq (dropDead m ((convertLets [] f2).run' [])); simp only [lnm] at this; rwa [← this]
  have V : ∃ ψ4c, formula (liftN N) (vsimp m (dropDead m ((convertLets [] f2).run' []))) = some ψ4c ∧ ψ4c.fv ⊆ ψ4.fv ∧
      ∀ σ0 : Str S.voc.toSignature, NoEv σ0 (evs N (F.letNames (dropDead m ((convertLets [] f2).run' [])))) → ∀ v i, (ψ4c.sat σ0 v i ↔ ψ4.sat σ0 v i) := by
    cases m with
    | true => exact ⟨ψ4, by simpa [vsimp] using e4, subset_rfl, fun _ _ _ _ => Iff.rfl⟩
    | false =>
      obtain ⟨hv1, hv2, hnd4⟩ := hvs rfl
      obtain ⟨φ1, e1', s1, q1'⟩ := cfold_sem (N := liftN N) hid hev
        (fun n hn => by simp only [Set.mem_setOf_eq, List.mem_append]; tauto)
        (fun n hn => by
          have := hln4 n hn
          simp only [Set.mem_setOf_eq, List.map_append, List.mem_append]; tauto)
        hnd4 (fun p hp => hinl p (by simp only [List.mem_append]; tauto)) hv1 e4
      obtain ⟨φ2, e2', s2, q2'⟩ := acPlain_sem hid hN hv2 e1'
      exact ⟨φ2, by simpa [vsimp] using e2', s2.trans s1, fun σ0 hno v i => (q2' σ0 v i).trans (q1' σ0 hno v i)⟩
  obtain ⟨ψ4c, e4c, s4c, q4c⟩ := V
  obtain ⟨ψ5, e5, q5⟩ := pass_equiv hvar hfl (M (by simp)).2 (M (by simp)).2 p4 e4c
  obtain ⟨ψ6, e6, q6⟩ := push_top hvar (M (h := f5) (by simp)).1 hone5 e5
  rw [← formula_pushQ m] at e6
  obtain ⟨ψ7, e7, q7⟩ := pass_equiv hvar hfl (M (by simp)).2 (M (by simp)).2 p6 e6
  set f7 := simpIf m (pushQ m f5)
  obtain ⟨ψ8, e8, q8⟩ := formula_fixIf fs e7
  set f8 := fixIf fs f7
  have h8fv : ψ8.fv = ∅ := by
    rw [← q8.1, ← q7.1, ← q6.1, ← q5.1]; exact Set.eq_empty_of_subset_empty (h4fv ▸ s4c)
  have hEN : EvInj N {e | e ∈ F.freeEv f7 ++ F.freeEv f8 ++ lets.map (·.name) ++ (F.letArs f8).map (·.1) ++
      F.freeEv (F.inl f8) ++ fNames f8} := hev.mono fun e he => by
    simp only [Set.mem_setOf_eq, List.mem_append] at he ⊢; tauto
  have hln8 : ∀ n ∈ F.letNames f8, n ∈ (F.letArs f8).map (·.1) := fun n hn => by
    have := letNames_eq f8; simp only [lnm] at this; rwa [← this]
  obtain ⟨ψ9, e9, hfv9, q9⟩ := unroll_sem hfun hEN hvar hfl hpo (fun n hn => List.mem_append_right _ hn)
    (fun n hn => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (hln8 n hn))))
    (fun x hx => stageVars_pv hx) (fun p hp => hinl p (List.mem_append_left _ hp)) e8
  set f9 := F.inl f8
  have M7 := (M (h := f9) (by simp)).1
  have hinjV : ∀ x ∈ {x | x ∈ F.allVars f9}, ∀ y ∈ {x | x ∈ F.allVars f9},
      (liftN N).var x = (liftN N).var y → x = y :=
    fun x hx y hy e => oneType hone7 hx hy (hvar _ (M7 x hx) _ (M7 y hy) e)
  have hev' : EvInj N {e | e ∈ F.freeEv f9 ++ lets.map (·.name) ++ lnm f8} := hEN.mono fun e he => by
    simp only [lnm, Set.mem_setOf_eq, List.mem_append] at he ⊢; tauto
  have hpre : Pre S (liftN N) {x | x ∈ F.allVars f9} {e | e ∈ F.freeEv f9 ++ lets.map (·.name) ++ lnm f8}
      (F.letArs f9) f9 lets :=
    ⟨hp7, hnd, hap, fun d hd hn => by
      have := har { d with body := acIf m d.body } (by rw [hlets]; exact List.mem_map_of_mem hd) hn
      exact this, fun x hx => hx, fun s hs => List.mem_append_left _ (List.mem_append_left _ hs),
      fun d hd => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hd)), List.Sublist.refl _⟩
  have hAr : ∀ p ∈ F.letArs f9, p.1 ∈ {e | e ∈ F.freeEv f9 ++ lets.map (·.name) ++ lnm f8} ∧
      S.voc.ι ((liftN N).ev p.1) = p.2 := fun p hp =>
    have hp := (letArs_inl f8).subset hp
    ⟨List.mem_append_right _ (List.mem_map_of_mem hp), hinl p (List.mem_append_left _ hp)⟩
  have hArd : ((F.letArs f9).map (·.1)).Nodup := by
    have := letNames_eq f9; simp only [lnm] at this; rw [← this]; exact hlnd
  obtain ⟨-, -, good⟩ := pull_sem hid _ hinjV hev' hAr hArd _ f9 _ lets g n' hrun hpre
  obtain ⟨L, ψ, hL, hψ, hfvψ, -, -, hrel⟩ := good ψ9 e9
  obtain ⟨ψa, ea, qa⟩ := pass_equiv hvar hfl (M (by simp)).2 (M (by simp)).2 pg hψ
  obtain ⟨φ', ef, hfvs, hs⟩ := stripAlways_sat (acIf m g) ea
  obtain ⟨L', hL', hnames, hext⟩ := letsB_ac hvar hfl
    (fun d hd => ⟨(M (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hd)))).2,
      (M (List.mem_append_right _ (List.mem_map_of_mem (f := fun d : LetDef TVar => acIf m d.body) hd))).2⟩)
    pbodies hL
  have hfv7' : ψ9.fv = ∅ := Set.eq_empty_of_subset_empty (h8fv ▸ hfv9)
  refine ⟨L', φ', by rw [hlets]; exact hL', by rw [hform]; exact ef,
    by rw [hfvs, ← qa.1, hfvψ, hfv7'], fun σ0 hno hnoA hall i => ?_⟩
  have hnoI : NoEv σ0 (evs N ((F.letArs f8).map (·.1))) := hnoA.mono fun e ⟨n, hn, he⟩ =>
    ⟨n, by rw [List.map_append]; exact List.mem_append_left _ hn, he⟩
  have hnoD : NoEv σ0 (evs N ((F.letArs (F.spec (erase ((convertLets [] f2).run' []))) ++
      F.letArs (F.spec (erase (dropDead m ((convertLets [] f2).run' []))))).map (·.1))) := hnoA.mono fun e ⟨n, hn, he⟩ =>
    ⟨n, by simp only [List.map_append, List.mem_append] at hn ⊢; tauto, he⟩
  have hno4 : NoEv σ0 (evs N (F.letNames (dropDead m ((convertLets [] f2).run' [])))) := hnoA.mono fun e ⟨n, hn, he⟩ =>
    ⟨n, by have := hln4 n hn; simp only [List.map_append, List.mem_append] at this ⊢; tauto, he⟩
  have hno' : NoEv σ0 (lnames L) := by
    intro j ev hev he; apply hno j ev hev
    simp only [lnames, Set.mem_setOf_eq] at he ⊢; rw [hnames]; exact he
  have s1 : ∀ i, φ'.sat (extL L' σ0) Val.empty i := fun i => (letins_sat L' φ' σ0 Val.empty i).1 (hall i)
  have s2 := hs _ _ s1 i
  rw [hext] at s2
  have s3 : ψ.sat (extL L σ0) Val.empty i := (qa.2 _ _ _).2 s2
  have hlnm9 : ∀ e ∈ evs (liftN N) (lnm f9), e ∈ evs N ((F.letArs f8).map (·.1)) := by
    rintro e ⟨n, hn, rfl⟩
    exact ⟨n, by simp only [lnm] at hn; exact ((letArs_inl f8).map Prod.fst).subset hn, rfl⟩
  have hno'' : NoEv σ0 (lnames L ∪ evs (liftN N) (lnm f9)) := fun j ev hev he =>
    he.elim (hno' j ev hev) (fun h => hnoI j ev hev (hlnm9 _ h))
  have s4'' : ψ9.sat σ0 Val.empty i := (hrel σ0 hno'' Val.empty (by rw [hfv7']; intro x hx; cases hx) i).1 s3
  have hnoL : NoEv σ0 (evs N (F.letNames f8)) := fun j ev hev ⟨n, hn, he⟩ =>
    hnoI j ev hev ⟨n, hln8 n hn, he⟩
  have s4' : ψ8.sat σ0 Val.empty i := (q9 σ0 hnoL Val.empty (by rw [h8fv]; intro x hx; cases hx) i).1 s4''
  have s4 : ψ7.sat σ0 Val.empty i := (q8.2 σ0 Val.empty i).2 s4'
  have s5 := (q7.2 σ0 Val.empty i).2 s4
  have s6 := (q6.2 σ0 Val.empty i).2 s5
  have s7c := (q5.2 σ0 Val.empty i).2 s6
  have s7 := (q4c σ0 hno4 Val.empty i).1 s7c
  have h3fv : ψ3.fv = ∅ := by rw [← q4f, h4fv]
  have s8 := (q4 σ0 hnoD Val.empty (by rw [h3fv]; intro x hx; cases hx) i).1 s7
  have s9 := (q3 σ0 (hnoD.mono fun e ⟨n, hn, he⟩ =>
    ⟨n, by rw [List.map_append]; exact List.mem_append_left _ hn, he⟩) Val.empty i).1 s8
  have s10 := (q2.2 σ0 Val.empty i).2 s9
  exact (q1.2 σ0 Val.empty i).1 s10
end

end EnfflashVerified.Front
