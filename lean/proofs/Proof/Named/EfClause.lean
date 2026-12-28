/-
  **Clauses by names and by numbers.** A clause of a file, loaded and lifted to the engine, has the same valuations, with
  the numbers of the variables for their names (`clause_num`, `clause_from`).
-/
import Proof.Named.EfNums

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M] {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {ord : Efc.AMap (List ℕ)} {Rd : String → Prop} {R : Rels V} {Re : Draft.Interpretation S.voc}

/-! ### Domains -/

/-- `Y` are the numbers of the names `L`. -/
def NumsOf (sf : Load.St) (L : List String) (Y : Set U32) : Prop :=
  (∀ x ∈ L, (sf.vars.find x).isSome) ∧ ∀ y, y ∈ Y ↔ ∃ x ∈ L, NumV sf x y

theorem NumsOf.append {L L' : List String} {Y Y' : Set U32} (h : NumsOf sf L Y) (h' : NumsOf sf L' Y') :
    NumsOf sf (L ++ L') (Y ∪ Y') := by
  refine ⟨fun x hx => (List.mem_append.1 hx).elim (h.1 x) (h'.1 x), fun y => ?_⟩
  simp only [Set.mem_union, h.2, h'.2, List.mem_append, or_and_right, exists_or]

theorem numsOf_congr {L L' : List String} {Y : Set U32} (h : NumsOf sf L Y) (he : ∀ x, x ∈ L ↔ x ∈ L') : NumsOf sf L' Y :=
  ⟨fun x hx => h.1 x ((he x).2 hx), fun y => (h.2 y).trans (exists_congr fun x => and_congr_left fun _ => he x)⟩

theorem dom_num (hN : Nums M S A sf) {L : List String} {Y : Set U32} (h : NumsOf sf L Y) (w : Draft.Val S.voc) :
    w.dom = Y ↔ Numd sf w ∧ {x | (back (M := M) A sf w x).isSome} = {x | x ∈ L} := by
  constructor
  · rintro rfl
    refine ⟨fun y hy => ?_, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨x, -, hx⟩ := (h.2 y).1 hy; exact ⟨x, hx⟩
    · have hn : (sf.vars.find x).isSome := by
        by_contra hn; simp [back, hn] at hx
      have hv := numV_ex hN hn
      have hx : (back (M := M) A sf w x).isSome := hx
      rw [back_num hN hv] at hx
      obtain ⟨x', hx', hv'⟩ := (h.2 _).1 hx
      rw [numV_inj hN hv hv']; exact hx'
    · have hv := numV_ex hN (h.1 x hx)
      show (back (M := M) A sf w x).isSome
      rw [back_num hN hv]; exact (h.2 _).2 ⟨x, hx, hv⟩
  · rintro ⟨h1, h2⟩
    ext y
    rw [h.2]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := h1 y hy
      refine ⟨x, ?_, hx⟩
      have : x ∈ {x | (back (M := M) A sf w x).isSome} := by
        show (back (M := M) A sf w x).isSome
        rw [back_num hN hx]; exact hy
      rw [h2] at this; exact this
    · rintro ⟨x, hx, hv⟩
      have : x ∈ {x | (back (M := M) A sf w x).isSome} := by rw [h2]; exact hx
      have : (back (M := M) A sf w x).isSome := this
      rw [back_num hN hv] at this; exact this

/-! ### Atoms -/

theorem args_num (hN : Nums M S A sf) (w : Draft.Val S.voc) : ∀ {zs : List PA} {lo hi : ℕ} {cas : List Core.Arg} {las : List (eval.Arg V)},
    ArgsIs sf lo hi (zs.map pa) cas → List.Forall₂ (fun a b => liftArg a = some b) cas las →
    Draft.evalList? (V := S.voc) w ((las.map (Arg.abs S)).map Draft.GArg.term) = zs.mapM (paVal (back (M := M) A sf w)) ∧
      NumsOf sf (zs.flatMap paVars) {y | ∃ a ∈ las.map (Arg.abs S), y ∈ (Draft.GArg.term (V := S.voc) a).vars S.voc}
  | [], lo, hi, [], las, _, hl => by
    cases hl; exact ⟨rfl, by simp, by simp⟩
  | z :: zs, lo, hi, a :: cas, las, ⟨mid, _, _, ha, has⟩, hl => by
    cases hl with
    | cons h1 h2 =>
      rename_i la las
      obtain ⟨ih1, ih2⟩ := args_num hN w has h2
      have hz : Draft.Term.eval? (V := S.voc) w (Draft.GArg.term (V := S.voc) (Arg.abs S la)) = paVal (back (M := M) A sf w) z ∧
          NumsOf sf (paVars z) ((Draft.GArg.term (V := S.voc) (Arg.abs S la)).vars S.voc) := by
        cases z <;> cases a <;> simp only [pa, ArgIs] at ha
        · rename_i x k
          obtain ⟨y, hy, rfl⟩ := liftArg_var h1
          have hv : NumV sf x y := ⟨k, ha, hy⟩
          refine ⟨(eval?_var (Voc := S.voc) w y).trans (back_num hN hv).symm, by simp [paVars, ha], fun y' => ?_⟩
          simp only [Arg.abs, Draft.GArg.term, Draft.Term.vars, Set.mem_singleton_iff, paVars, List.mem_singleton, exists_eq_left]
          constructor
          · rintro rfl; exact hv
          · rintro ⟨k', hk', hy'⟩
            rw [ha] at hk'; cases hk'; rw [hy] at hy'; exact (Option.some.inj hy').symm
        · subst ha
          simp only [liftArg, Option.some.injEq] at h1; subst h1
          exact ⟨eval?_const (Voc := S.voc) w _, by simp [paVars], by simp [paVars, Arg.abs, Draft.GArg.term, Draft.Term.vars]⟩
      refine ⟨by rw [List.map_cons, List.map_cons, evalList?_cons, hz.1, ih1, List.mapM_cons]; cases paVal (back (M := M) A sf w) z <;> [rfl; (cases zs.mapM (paVal (back (M := M) A sf w)) <;> rfl)], ?_⟩
      have := hz.2.append ih2
      rw [List.flatMap_cons]
      refine ⟨this.1, fun y => ?_⟩
      rw [← this.2]
      simp
  | [], _, _, _ :: _, _, h, _ | _ :: _, _, _, [], _, h, _ => h.elim

theorem ord_mem {α : Type} [Inhabited α] {o : Option (List ℕ)} {args out : List α} (h : OrdList o args out) (a : α) :
    a ∈ out ↔ a ∈ args := by
  cases o with
  | none => obtain rfl : out = args := h; rfl
  | some o =>
    obtain ⟨hl, hm, rfl⟩ := h
    have hp := order_perm hl hm
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have : o.idxOf j < args.length := by rw [← hl]; exact List.idxOf_lt_length_iff.2 (hm j hj)
      rw [getElem!_pos args _ this]; exact List.getElem_mem _
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hio : i < o.length := hl.symm ▸ hi
      refine ⟨o[i], List.mem_range.1 (hp.mem_iff.1 (List.getElem_mem hio)), ?_⟩
      rw [(hp.nodup_iff.2 List.nodup_range).idxOf_getElem i hio, getElem!_pos args _ hi]

/-- The relation that a guard reads. -/
def GpRd (Rd : String → Prop) : GP → Prop
  | .event p _ => Rd p
  | .eqConst .. => True

theorem atom_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) (w : Draft.Val S.voc) {γ : GP} {lo hi : ℕ}
    {ca : Core.Atom} {la : eval.Atom V} (hr : GpRd Rd γ) (h : AtomIs sf ord lo hi (gp γ) ca) (hl : liftAtom ca = some la) :
    (Draft.Atom.holds (V := S.voc) Re w (Atom.abs S la) ↔ atomHolds R (back (M := M) A sf w) γ) ∧ NumsOf sf (gpVars γ) (Draft.Atom.vars (V := S.voc) (Atom.abs S la)) := by
  cases γ <;> cases ca <;> simp only [gp, AtomIs] at h
  · rename_i n zs p cas
    obtain ⟨hn, out, ho, hts⟩ := h
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨q, hq, las, hlas, rfl⟩ := hl
    rw [hN.agree.rel n p hn] at hq; cases hq
    obtain ⟨out', ho', rfl⟩ := ordList_map pa ho
    obtain ⟨h1, h2⟩ := args_num hN w hts (liftList_some hlas)
    constructor
    · simp only [Atom.abs, Draft.Atom.holds, atomHolds_event, h1, value_args]
      constructor
      · rintro ⟨ds, h4, h3⟩
        obtain ⟨r, hr1, hr2⟩ := (ord_mapM ho' _ ds).1 h3
        exact ⟨r, (hR.rel n p hr hn r ds hr2).1 h4, hr1⟩
      · rintro ⟨r, h3, h4⟩
        obtain ⟨ds, hds⟩ : ∃ ds, OrdList (ord.find n) r ds := by
          have hlen : r.length = zs.length := (mapM_get.1 h4).1.symm
          cases hn' : ord.find n with
          | none => exact ⟨r, rfl⟩
          | some o => rw [hn'] at ho'; exact ⟨_, by rw [hlen]; exact ho'.1, by rw [hlen]; exact ho'.2.1, rfl⟩
        exact ⟨ds, (hR.rel n p hr hn r ds hds).2 h3, (ord_mapM ho' _ ds).2 ⟨r, h4, hds⟩⟩
    · refine numsOf_congr h2 fun x => ?_
      simp only [gpVars, List.mem_flatMap, ord_mem ho']
  · rename_i x d k d'
    obtain ⟨hx, rfl⟩ := h
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨y, hy, rfl⟩ := hl
    have hv : NumV sf x y := ⟨k, hx, hy⟩
    refine ⟨?_, by simp [gpVars, hx], fun y' => ?_⟩
    · rw [atomHolds_eq, back_num hN hv]; exact Iff.rfl
    · simp only [Atom.abs, Draft.Atom.vars, Set.mem_singleton_iff, gpVars, List.mem_singleton, exists_eq_left]
      constructor
      · rintro rfl; exact hv
      · rintro ⟨k', hk', hy'⟩
        rw [hx] at hk'; cases hk'; rw [hy] at hy'; exact (Option.some.inj hy').symm

theorem conj_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) (w : Draft.Val S.voc) : ∀ {κ : List GP} {lo hi : ℕ}
    {cas : List Core.Atom} {las : List (eval.Atom V)}, (∀ γ ∈ κ, GpRd Rd γ) → ConjIs sf ord lo hi (κ.map gp) cas →
    List.Forall₂ (fun a b => liftAtom a = some b) cas las →
    ((∀ γ ∈ las.map (Atom.abs S), Draft.Atom.holds (V := S.voc) Re w γ) ↔ ∀ γ ∈ κ, atomHolds R (back (M := M) A sf w) γ) ∧
      NumsOf sf (κ.flatMap gpVars) {y | ∃ γ ∈ las.map (Atom.abs S), y ∈ Draft.Atom.vars (V := S.voc) γ}
  | [], lo, hi, [], las, _, _, hl => by
    cases hl; exact ⟨by simp, by simp, by simp⟩
  | γ :: κ, lo, hi, a :: cas, las, hr, ⟨mid, _, _, ha, has⟩, hl => by
    cases hl with
    | cons h1 h2 =>
      rename_i la las
      obtain ⟨ih1, ih2⟩ := conj_num hN hR w (fun γ h => hr γ (.tail _ h)) has h2
      obtain ⟨a1, a2⟩ := atom_num hN hR w (hr γ (.head _)) ha h1
      refine ⟨by simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, a1, ih1], ?_⟩
      have := a2.append ih2
      rw [List.flatMap_cons]
      refine ⟨this.1, fun y => ?_⟩
      rw [← this.2]
      simp
  | [], _, _, _ :: _, _, _, h, _ | _ :: _, _, _, [], _, _, h, _ => h.elim

/-! ### What the loader gives for a clause -/

structure ClauseIs' (sf : Load.St) (ord : Efc.AMap (List ℕ)) (params : List String) (c : EClause) (cc : Core.Clause) : Prop where
  bound : ∀ κ ∈ (moveAll params c).1, ∀ x ∈ feVars (moveAll params c).2, x ∈ params ++ κ.flatMap gpVars
  guards : ((∀ κ ∈ (moveAll params c).1, κ = []) ∧ cc.guards = []) ∨ ((∀ κ ∈ (moveAll params c).1, κ ≠ []) ∧
    List.Forall₂ (fun κ cas => ∃ lo hi, ConjIs sf ord lo hi (κ.map gp) cas) (moveAll params c).1 cc.guards)
  filter : FilterIs sf ord (fe (moveAll params c).2) cc.filter

theorem conjsIs_f2 : ∀ {ks : List (List GP)} {gs : List (List Core.Atom)}, ConjsIs sf ord (ks.map (·.map gp)) gs →
    List.Forall₂ (fun κ cas => ∃ lo hi, ConjIs sf ord lo hi (κ.map gp) cas) ks gs
  | [], [], _ => .nil
  | _ :: _, _ :: _, ⟨⟨lo, hi, h, _⟩, h'⟩ => .cons ⟨lo, hi, h⟩ (conjsIs_f2 h')
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem moves_ne (params : List String) : ∀ (parts : List FE) (acc : List (List GP) × FE), acc.1 ≠ [] →
    (parts.foldl (moveS params) acc).1 ≠ []
  | [], _, h => h
  | p :: parts, acc, h => by
    rw [List.foldl_cons]
    refine moves_ne params parts _ ?_
    unfold moveS
    split
    · simpa using h
    · exact h

theorem moveAll_ne (params : List String) (c : EClause) : (moveAll params c).1 ≠ [] := by
  refine moves_ne params _ _ ?_
  dsimp only
  split
  · simp
  · rename_i h; simpa using h

theorem clause_isN {c : EClause} {params : List String} {rs : List ℕ} {s t : Load.St} {r : Core.Clause × List ℕ}
    (h : LoadProof.Runs (Efc.Load.clause (ec c) params rs) s r t) (hok : Ok s) (hle : Le t sf) :
    ClauseIs' sf s.orders params c r.1 := by
  obtain ⟨-, h2, h3⟩ := clause_is h hok hle
  have hb : ∀ b ∈ (if ((Efc.Load.guardFilterVariables (ec c) params).patterns.filter (!·.isEmpty)).isEmpty then [params]
      else ((Efc.Load.guardFilterVariables (ec c) params).patterns.filter (!·.isEmpty)).map (params ++ Efc.Load.guardVars ·)),
      ∀ x ∈ Efc.Load.feVars (Efc.Load.guardFilterVariables (ec c) params).filter, x ∈ b := by
    unfold Efc.Load.clause at h
    dsimp only at h
    split at h
    · obtain ⟨u, t1, hu, _⟩ := runs_bind h; exact (runs_throw hu).elim
    obtain ⟨u, t1, hu, h2⟩ := runs_bind h
    obtain ⟨-, rfl⟩ := runs_pure hu
    try dsimp only at h2
    split at h2
    · obtain ⟨u, t2, hu, _⟩ := runs_bind h2; exact (runs_throw hu).elim
    rename_i hn
    intro b hb x hx
    by_contra hx'
    refine hn (Classical.choose (Option.ne_none_iff_exists'.1 ?_)) (Classical.choose_spec (Option.ne_none_iff_exists'.1 ?_))
    all_goals
      intro hnone
      rw [List.findSome?_eq_none_iff] at hnone
      have := hnone b hb
      rw [List.find?_eq_none] at this
      exact this x hx (by simpa using hx')
  have hlen := (clause_is h hok hle).1
  rw [guard_ec] at h2 h3 hb hlen
  simp only [feVars_fe] at hb
  have hne := moveAll_ne params c
  by_cases he : (moveAll params c).1.all (·.isEmpty) = true
  · simp only [he, if_true, List.filter_nil, List.isEmpty_nil, List.mem_singleton, forall_eq] at h2 hb
    have hall : ∀ κ ∈ (moveAll params c).1, κ = [] := fun κ hκ => List.isEmpty_iff.1 (List.all_eq_true.1 he κ hκ)
    exact ⟨fun κ hκ x hx => List.mem_append_left _ (hb x hx), .inl ⟨hall, conjsIs_nil h2⟩, h3⟩
  · simp only [he, Bool.false_eq_true, if_false] at h2 hb hlen
    have hf : ((moveAll params c).1.map (·.map gp)).filter (!·.isEmpty) = (moveAll params c).1.map (·.map gp) := by
      rcases hlen with h | h
      · exfalso
        refine he (List.all_eq_true.2 fun κ hκ => ?_)
        have := List.filter_eq_nil_iff.1 h (κ.map gp) (List.mem_map.2 ⟨κ, hκ, rfl⟩)
        simpa using this
      · exact List.filter_eq_self.2 (List.length_filter_eq_length_iff.1 h)
    rw [hf] at h2 hb
    rw [if_neg (by simpa using hne)] at hb
    refine ⟨fun κ hκ x hx => ?_, .inr ⟨fun κ hκ => ?_, conjsIs_f2 h2⟩, h3⟩
    · have := hb _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨κ, hκ, rfl⟩, rfl⟩) x hx
      rwa [guardVars_gp] at this
    · have := List.filter_eq_self.1 hf (κ.map gp) (List.mem_map.2 ⟨κ, hκ, rfl⟩)
      simpa using this

/-- The loader's step reads no other relation. -/
theorem moves_reads (params : List String) (P : String → Prop) : ∀ (parts : List FE) (acc : List (List GP) × FE),
    (∀ f ∈ parts, ∀ n ∈ reads.go f, P n) → (∀ κ ∈ acc.1, ∀ γ ∈ κ, GpRd P γ) → (∀ n ∈ reads.go acc.2, P n) →
    (∀ κ ∈ (parts.foldl (moveS params) acc).1, ∀ γ ∈ κ, GpRd P γ) ∧ ∀ n ∈ reads.go (parts.foldl (moveS params) acc).2, P n
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | p :: parts, acc, hp, h1, h2 => by
    rw [List.foldl_cons]
    refine moves_reads params P parts _ (fun f hf => hp f (.tail _ hf)) ?_ ?_
    all_goals
      unfold moveS
      split
    · rename_i g hg
      obtain ⟨q, zs, rfl, rfl⟩ := movedS_some hg
      intro κ hκ γ hγ
      obtain ⟨κ0, hκ0, rfl⟩ := List.mem_map.1 hκ
      rcases List.mem_append.1 hγ with hγ | hγ
      · exact h1 κ0 hκ0 γ hγ
      · rw [List.mem_singleton.1 hγ]; exact hp _ (.head _) q (by simp [reads.go])
    · exact h1
    · exact h2
    · intro n hn
      have hn : n ∈ reads.go acc.2 ∨ n ∈ reads.go p := by
        obtain ⟨ks, f⟩ := acc
        cases f with
        | bool b => cases b <;> simpa [addF, reads.go] using hn
        | _ => exact List.mem_append.1 hn
      exact hn.elim (h2 n) (hp p (.head _) n)

theorem split_reads : ∀ (φ : FE), ∀ f ∈ split φ, ∀ n ∈ reads.go f, n ∈ reads.go φ
  | .and a b, f, hf, x, hx => by
    simp only [split, List.mem_append] at hf
    simp only [reads.go, List.mem_append]
    exact hf.imp (fun h => split_reads a f h x hx) (fun h => split_reads b f h x hx)
  | .bool _, f, hf, x, hx | .lookup .., f, hf, x, hx | .cmp .., f, hf, x, hx | .or .., f, hf, x, hx
  | .not _, f, hf, x, hx => by
    simp only [split, List.mem_singleton] at hf; subst hf; exact hx

theorem moveAll_reads {params : List String} {c : EClause} (h : ∀ n ∈ reads c, Rd n) :
    (∀ κ ∈ (moveAll params c).1, ∀ γ ∈ κ, GpRd Rd γ) ∧ ∀ n ∈ reads.go (moveAll params c).2, Rd n := by
  refine moves_reads params Rd _ _ (fun f hf n hn => h n (List.mem_append_right _ (split_reads _ f hf n hn))) ?_ (by simp [reads.go])
  intro κ hκ γ hγ
  dsimp only at hκ
  split at hκ
  · rw [List.mem_singleton.1 hκ] at hγ; cases hγ
  · cases γ with
    | eqConst => trivial
    | event p zs =>
      exact h p (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, List.mem_flatten.2 ⟨κ, hκ, hγ⟩, rfl⟩))

mutual
theorem termIs_teVars : ∀ {e : TE} {ct : Efc.Core.Term}, TermIs sf (te e) ct →
    ∀ n ∈ Efc.Check.termVars ct, ∃ x ∈ teVars e, sf.vars.find x = some n
  | .var x, .var k, h, n, hn => by
    simp only [Efc.Check.termVars, List.mem_singleton] at hn; subst hn; exact ⟨x, by simp [teVars], h⟩
  | .lit _, .const _, _, n, hn => by simp [Efc.Check.termVars] at hn
  | .app _ es, .app _ cts, ⟨_, h⟩, n, hn => by
    simp only [Efc.Check.termVars] at hn; exact termsIs_tesVars h n hn
  | .var _, .const _, h, _, _ | .var _, .app .., h, _, _ | .lit _, .var _, h, _, _
  | .lit _, .app .., h, _, _ | .app .., .var _, h, _, _ | .app .., .const _, h, _, _ => h.elim
theorem termsIs_tesVars : ∀ {es : List TE} {cts : List Efc.Core.Term}, TermIs.TermsIs sf (tes es) cts →
    ∀ n ∈ Efc.Check.termsVars cts, ∃ x ∈ tesVars es, sf.vars.find x = some n
  | [], [], _, n, hn => by simp [Efc.Check.termsVars] at hn
  | _ :: _, ct :: cts, ⟨h1, h2⟩, n, hn => by
    simp only [Efc.Check.termsVars, List.mem_append] at hn
    simp only [tesVars, List.mem_append]
    rcases hn with hn | hn
    · obtain ⟨x, hx, h⟩ := termIs_teVars h1 n hn; exact ⟨x, .inl hx, h⟩
    · obtain ⟨x, hx, h⟩ := termsIs_tesVars h2 n hn; exact ⟨x, .inr hx, h⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim
end

theorem mem_tesVars_iff (x : String) (ts : List TE) : x ∈ tesVars ts ↔ ∃ t ∈ ts, x ∈ teVars t := by
  induction ts with
  | nil => simp [tesVars]
  | cons t ts ih => simp [tesVars, ih]

theorem filterIs_feVars : ∀ (φ : FE) {cf : Core.Filter}, FilterIs sf ord (fe φ) cf →
    ∀ n ∈ Efc.Check.filterVars cf, ∃ x ∈ feVars φ, sf.vars.find x = some n
  | .bool b, cf, h, n, hn => by
    cases b <;> cases cf <;> first | exact h.elim | simp [Efc.Check.filterVars] at hn
  | .lookup q ts, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨_, out, ho, hts⟩ := h
    rw [tes_map] at ho
    obtain ⟨out', ho', rfl⟩ := ordList_map te ho
    rw [← tes_map] at hts
    obtain ⟨x, hx, h⟩ := termsIs_tesVars hts n hn
    obtain ⟨t, ht, hx⟩ := (mem_tesVars_iff x out').1 hx
    exact ⟨x, (mem_tesVars_iff x ts).2 ⟨t, (ord_mem ho' t).1 ht, hx⟩, h⟩
  | .cmp l op r, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    rcases cts with _ | ⟨cl, _ | ⟨cr, _ | ⟨_, _⟩⟩⟩ <;> first | exact h.elim | skip
    obtain ⟨_, h1, h2⟩ := h
    simp only [Efc.Check.filterVars, Efc.Check.termsVars, List.append_nil, List.mem_append] at hn
    simp only [feVars, List.mem_append]
    rcases hn with hn | hn
    · obtain ⟨x, hx, h⟩ := termIs_teVars h1 n hn; exact ⟨x, .inl hx, h⟩
    · obtain ⟨x, hx, h⟩ := termIs_teVars h2 n hn; exact ⟨x, .inr hx, h⟩
  | .and a b, cf, h, n, hn | .or a b, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [Efc.Check.filterVars, List.mem_append] at hn
    simp only [feVars, List.mem_append]
    rcases hn with hn | hn
    · obtain ⟨x, hx, h⟩ := filterIs_feVars a h1 n hn; exact ⟨x, .inl hx, h⟩
    · obtain ⟨x, hx, h⟩ := filterIs_feVars b h2 n hn; exact ⟨x, .inr hx, h⟩
  | .not a, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    exact filterIs_feVars a h n hn

/-! ### The clause -/

/-- **What the clause of the engine says**, for the variables `P` that have values from outside. -/
theorem clause_core (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause} {params : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord params c cc)
    (hl : liftClause cc = some cl) {P : List String} {Y : Set U32} (hY : NumsOf sf P Y)
    (hb : ∀ κ ∈ (moveAll params c).1, ∀ x ∈ feVars (moveAll params c).2, x ∈ P ++ κ.flatMap gpVars) (w : Draft.Val S.voc) :
    w ∈ (clauseBack S cl).sem (V := S.voc) Re Y ↔ Numd sf w ∧ ∃ κ ∈ (moveAll params c).1,
      (∀ γ ∈ κ, atomHolds R (back (M := M) A sf w) γ) ∧ holds R (back (M := M) A sf w) (moveAll params c).2 ∧
        {x | (back (M := M) A sf w x).isSome} = {x | x ∈ P ++ κ.flatMap gpVars} := by
  simp only [liftClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨G, hG, ef, hef, rfl⟩ := hl
  obtain ⟨hr1, hr2⟩ := moveAll_reads (params := params) hr
  have hfil := filter_num hN hR w (moveAll params c).2 hr2 hc.filter hef
  have hfv : ∀ κ ∈ (moveAll params c).1, ∀ y ∈ (Filter.abs S ef).fv (V := S.voc),
      ∃ x ∈ P ++ κ.flatMap gpVars, NumV sf x y := fun κ hκ y hy => by
    obtain ⟨n, hn, hx⟩ := filter_vars (S := S) hef y hy
    obtain ⟨x, hx', h⟩ := filterIs_feVars _ hc.filter n hn
    exact ⟨x, hb κ hκ x hx', n, h, hx⟩
  rcases hc.guards with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hG' : G.val = [] := by
      have := liftList_some hG; rw [h2] at this; exact List.forall₂_nil_left_iff.1 this
    obtain ⟨κ, hκ⟩ := List.exists_mem_of_ne_nil _ (moveAll_ne params c)
    obtain rfl := h1 κ hκ
    have hfv : (Filter.abs S ef).fv (V := S.voc) ∪ Y = Y := Set.union_eq_right.2 fun y hy =>
      (hY.2 y).2 (by simpa using hfv _ hκ y hy)
    unfold clauseBack
    simp only [hG', List.map_nil, Draft.Clause.sem, Set.mem_setOf_eq]
    rw [hfv, dom_num hN hY, hfil]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, [], hκ, by simp, c, by simpa using b⟩
    · rintro ⟨a, κ, hκ, -, c, b⟩
      obtain rfl := h1 κ hκ
      exact ⟨⟨a, by simpa using b⟩, c⟩
  · have hGf := liftList_some hG
    have hco : ConjOk (⟨G, ef⟩ : eval.Clause V) := by
      intro k hk hnil
      obtain ⟨cas, hcas, hl⟩ := forall₂_mem_right hGf hk
      obtain ⟨κ, hκ, lo, hi, hi'⟩ := forall₂_mem_right h2 hcas
      have := liftList_some hl
      rw [hnil] at this
      obtain rfl := List.forall₂_nil_right_iff.1 this
      exact conjIs_ne hi' (by simpa using h1 κ hκ) rfl
    have hne : cc.guards ≠ [] := fun h => by
      rw [h] at h2; exact moveAll_ne params c (List.forall₂_nil_right_iff.1 h2)
    -- the domain that the clause by numbers gives, for a conjunction of the clause by names
    have hdom : ∀ κ ∈ (moveAll params c).1, ∀ Z : Set U32, NumsOf sf (κ.flatMap gpVars) Z →
        (w.dom = Z ∪ (Filter.abs S ef).fv (V := S.voc) ∪ Y ↔
          Numd sf w ∧ {x | (back (M := M) A sf w x).isSome} = {x | x ∈ P ++ κ.flatMap gpVars}) := fun κ hκ Z hZ => by
      have he : Z ∪ (Filter.abs S ef).fv (V := S.voc) ∪ Y = Y ∪ Z := by
        ext y
        constructor
        · rintro ((h | h) | h)
          · exact .inr h
          · exact ((hY.append hZ).2 y).2 (hfv κ hκ y h)
          · exact .inl h
        · exact fun h => h.elim .inr fun h => .inl (.inl h)
      rw [he]; exact dom_num hN (hY.append hZ) w
    rcases clauseBack_eq S hco with ⟨hn, -⟩ | ⟨π, he, hπ⟩
    · rw [show (⟨G, ef⟩ : eval.Clause V).guards.val = G.val from rfl] at hn
      rw [hn] at hGf; exact absurd (List.forall₂_nil_right_iff.1 hGf) hne
    rw [he]
    simp only [Draft.Clause.sem, Set.mem_setOf_eq, Option.mem_def, Option.some.injEq, forall_eq', exists_eq_left', hfil]
    constructor
    · rintro ⟨k, hk, hd, hat, hf⟩
      have hk' : k.toList ∈ π.toList.map Draft.NList.toList := List.mem_map.2 ⟨k, hk, rfl⟩
      rw [hπ] at hk'
      obtain ⟨las, hlas, hkl⟩ := List.mem_map.1 hk'
      obtain ⟨cas, hcas, hl⟩ := forall₂_mem_right hGf hlas
      obtain ⟨κ, hκ, lo, hi, hi'⟩ := forall₂_mem_right h2 hcas
      obtain ⟨c1, c2⟩ := conj_num hN hR w (hr1 κ hκ) hi' (liftList_some hl)
      rw [← hkl] at hd hat
      obtain ⟨d1, d2⟩ := (hdom κ hκ _ c2).1 hd
      exact ⟨d1, κ, hκ, c1.1 hat, hf, d2⟩
    · rintro ⟨hn, κ, hκ, hat, hf, hd⟩
      obtain ⟨cas, hcas, lo, hi, hi'⟩ := forall₂_mem_left h2 hκ
      obtain ⟨las, hlas, hl⟩ := forall₂_mem_left hGf hcas
      have hm : las.val.map (Atom.abs S) ∈ π.toList.map Draft.NList.toList := by rw [hπ]; exact List.mem_map.2 ⟨las, hlas, rfl⟩
      obtain ⟨k, hk, hkl⟩ := List.mem_map.1 hm
      obtain ⟨c1, c2⟩ := conj_num hN hR w (hr1 κ hκ) hi' (liftList_some hl)
      exact ⟨k, hk, by rw [hkl]; exact (hdom κ hκ _ c2).2 ⟨hn, hd⟩, by rw [hkl]; exact c1.2 hat, hf⟩

/-- **A clause has the same valuations by names and by numbers**, with the parameters `params`. -/
theorem clause_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {c : EClause} {params : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads c, Rd n) (hc : ClauseIs' sf ord params c cc)
    (hl : liftClause cc = some cl) {Y : Set U32} (hY : NumsOf sf params Y) (w : Draft.Val S.voc) :
    w ∈ (clauseBack S cl).sem (V := S.voc) Re Y ↔ Numd sf w ∧ back (M := M) A sf w ∈ clause M R {x | x ∈ params} c := by
  rw [moveAll_meets hc.bound]; exact clause_core hN hR hr hc hl hY hc.bound w

end EnfflashVerified.Gen.Ef.EfProof
