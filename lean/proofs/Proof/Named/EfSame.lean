/-
  **The interpretation of a time-point by names and by numbers** (`interp_rel`), from the equations of `EfInterp.lean`.
-/
import Proof.Named.EfInterp

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M] {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {T : Type} {Ev : String → Prop} {items : List SrcItem} {s0 : Load.St} {l : Efc.Core.Loaded}
  {table : ℕ → table.Table V T} {prog : engine.Program V} {kinds : List (eval.Relation V T)}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
variable {R : Rels V} {Re : Draft.Interpretation S.voc} {Rd : String → Prop}

theorem names_inj : ∀ {ds : List SrcItem}, (ds.filterMap nameOf).Nodup → ∀ {d d' : SrcItem} {p : String}, d ∈ ds → d' ∈ ds →
    nameOf d = some p → nameOf d' = some p → d = d'
  | [], _, _, _, _, h, _, _, _ => by cases h
  | e :: ds, hn, d, d', p, h, h', hp, hp' => by
    have hm : ∀ {x : SrcItem}, x ∈ ds → nameOf x = some p → p ∈ ds.filterMap nameOf := fun hx hp =>
      List.mem_filterMap.2 ⟨_, hx, hp⟩
    have hn2 : (ds.filterMap nameOf).Nodup := by
      cases hd : nameOf e with
      | none => rwa [List.filterMap_cons_none hd] at hn
      | some q => rw [List.filterMap_cons_some hd] at hn; exact (List.nodup_cons.1 hn).2
    rcases List.mem_cons.1 h with e1 | k <;> rcases List.mem_cons.1 h' with e2 | k'
    · rw [e1, e2]
    · rw [List.filterMap_cons_some (e1 ▸ hp)] at hn; exact absurd (hm k' hp') (List.nodup_cons.1 hn).1
    · rw [List.filterMap_cons_some (e2 ▸ hp')] at hn; exact absurd (hm k hp) (List.nodup_cons.1 hn).1
    · exact names_inj hn2 k k' hp hp'

theorem cols_name (S : Sem V) (xs : List U32) : (colsBack S xs).map Draft.Col.var = xs := by
  unfold colsBack; rw [List.map_map]; exact List.map_id _

def boundE : Option U64 → ℕ∞
  | none => ⊤
  | some b => b.val

theorem winE_lagged (x : U64) (y : Option U64) : winE (some (x.val, y.map fun x : U64 => x.val)) = (x.val, boundE y) := by
  cases y <;> rfl

theorem terms_len : ∀ {ts : List TE} {cts : List Efc.Core.Term}, TermIs.TermsIs sf (tes ts) cts → cts.length = ts.length
  | [], [], _ => rfl
  | _ :: ts, _ :: cts, h => by rw [List.length_cons, List.length_cons, terms_len h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The filter lets after a definition whose rows are those of its clause. -/
theorem lets_next {lets : List (String × FLet)} (hL : LetsOk M R lets) (hLr : LetsRd Rd lets) {d : SrcItem}
    (hrd : ∀ n ∈ (clausesOf d).flatMap reads, Rd n) {Ts : Draft.Tables (VE M)} {τ : ℕ}
    (hF : ∀ c ∈ clausesOf d, Full c) (hX : ∀ p, nameOf d = some p → R p = Draft.Eval (V := VE M) (di d) R Ts τ) :
    LetsOk M R (nextLets lets d) ∧ LetsRd Rd (nextLets lets d) := by
  unfold nextLets
  cases d with
  | let_ fl p cols c =>
    cases fl with
    | false => exact ⟨hL, hLr⟩
    | true =>
      have hrows : R p = rowsE M R cols c true := (hX p rfl).trans (filterRows_dc (hF c (.head _)) R cols)
      have hre := expand_reads (others := []) (params := cols.map (·.1)) hLr (c := c) fun n hn => hrd n (List.mem_flatMap.2 ⟨c, .head _, hn⟩)
      simp only [expandItem]
      constructor
      · intro q dl hq hne r hr
        rw [List.lookup_cons] at hq
        split at hq
        · rename_i hqp
          have hqp : q = p := by simpa using hqp
          subst hqp
          simp only [Option.some.injEq] at hq; subst hq
          rw [hrows, ← filterRows_expand hL] at hr
          obtain ⟨v, hv, hm⟩ := hr
          simp only [if_true] at hv
          obtain ⟨κ, hκ, hat, -⟩ := hv.1
          have hne : (expand lets (cols.map (·.1)) [] c).patterns ≠ [] := hne
          rw [if_neg (by simpa using hne)] at hκ
          exact ⟨κ, hκ, v, hm, hat⟩
        · exact hL q dl hq hne r hr
      · intro q dl hq κ hκ γ hγ
        rw [List.lookup_cons] at hq
        split at hq
        · simp only [Option.some.injEq] at hq; subst hq
          exact hre.1 κ hκ γ hγ
        · exact hLr q dl hq κ hκ γ hγ
  | table => exact ⟨hL, hLr⟩
  | agg => exact ⟨hL, hLr⟩
  | rule => exact ⟨hL, hLr⟩
  | sec => exact ⟨hL, hLr⟩

section
variable (H : Made M S A Ev items s0 sf l table prog kinds ws)
include H

theorem Made.no_order {d : SrcItem} (hd : d ∈ items) {p : String} (hp : nameOf d = some p)
    (h : ∀ cols op ts gs rs c, d ≠ .agg p cols op ts gs rs c) : sf.orders.find p = none := by
  cases ho : sf.orders.find p with
  | none => rfl
  | some o =>
    obtain ⟨cols, op, ts, gs, rs, c, hi⟩ := H.orders p o ho
    exact absurd (names_inj H.nodup hd hi hp rfl) (h _ _ _ _ _ _)

theorem Made.rows_eq {lets : List (String × FLet)} (hL : LetsOk M R lets) (hLr : LetsRd Rd lets)
    (hR : RelsN M S A sf sf.orders Rd R Re) {c : EClause} (hF : Full c) (hc : ∀ n ∈ reads c, Rd n) {cols : List (String × Efc.Ty)}
    {cc : Core.Clause} {cl : eval.Clause V} (hin : LoadedIn s0 sf (ec (expand lets [] (cols.map (·.1)) c)) [] cc)
    (hl : liftClause cc = some cl) {ks : List ℕ} (hu : ColsIs sf (cols.map (·.1)) ks) {us : alloc.vec.Vec U32}
    (hus : liftList u32 ks = some us) :
    Draft.rows (V := S.voc) Re (clauseBack S cl) ((colsBack S us.val).map Draft.Col.var) = Draft.rows (V := VE M) R (dc c) ((cols.map dcol).map Draft.Col.var) := by
  rw [rows_dc hF, cols_name, rows_num H.nums hR (expand_reads hLr hc).2 (loaded_isN H.ok0 hin) hl (cols_numV hu (liftList_some hus)),
    rows_expand hL]

/-- **A definition has the same rows by names and by numbers**, if this holds of what it reads. -/
theorem Made.item_rel {lets : List (String × FLet)} (hL : LetsOk M R lets) (hLr : LetsRd Rd lets)
    (hR : RelsN M S A sf sf.orders Rd R Re) {d : SrcItem} (hd : d ∈ items) (he : expandItem lets d ∈ expandItems [] items)
    (hrd : ∀ n ∈ (clausesOf d).flatMap reads, Rd n) {Ts : Draft.Tables (VE M)} {𝒮 : Draft.WorkingSet S.voc}
    (hRe : Re = Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮)
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → 𝒮.T (A.rel p) = Ts p)
    {p : String} (hname : nameOf d = some p) :
    ∀ q, sf.numbers.find p = some q → ∀ r out, OrdList (sf.orders.find p) r out →
      (out ∈ Re (A.rel p) ↔ r ∈ Draft.Eval (V := VE M) (di d) R Ts 𝒮.τ) := by
  have hrc : ∀ c ∈ clausesOf d, ∀ n ∈ reads c, Rd n := fun c hc n hn => hrd n (List.mem_flatMap.2 ⟨c, hc, hn⟩)
  have hF := H.full d hd
  cases d with
  | rule => cases hname
  | sec => cases hname
  | table lag p' cols w a r =>
    obtain rfl : p' = p := by simpa [nameOf] using hname
    have hno := H.no_order hd hname (by simp)
    rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
    swap; · exact h.elim
    obtain ⟨dd, hld, heq⟩ := H.def_eqn (tpv := tpv) 𝒮 hdf
    rw [← hRe] at heq
    intro q hq r1 out hrow
    rw [hno] at hrow
    obtain rfl : out = r1 := hrow
    have hset : Re (A.rel p') = Draft.Eval (V := VE M) (di (.table lag p' cols w a r)) R Ts 𝒮.τ := by
      cases df with
      | let_ => exact hof.elim
      | agg => exact hof.elim
      | lagged q' ks x y cc =>
        obtain ⟨rfl, hn, -, -, -, hx, hy⟩ := hof
        cases defLift hld with
        | lagged h1 h2 h3 h4 h5 =>
          rename_i q1 us x1 y1 cl
          rw [H.nums.agree.rel _ _ hn] at h1; cases h1
          simp only [defName] at heq
          rw [heq]
          show Draft.window (V := S.voc) (𝒮.T (A.rel p')) 𝒮.τ (some (x1.val, y1.map fun x : U64 => x.val)) =
            Draft.window (V := VE M) (Ts p') 𝒮.τ w
          rw [window_winE, window_winE, winE_lagged, hT _ _ _ _ _ _ hd]
          have e1 : x1.val = (winE w).1 := by
            rw [u64_some h3, hx]
            rcases w with _ | ⟨a, b⟩ <;> simp [winE]
          have e2 : boundE y1 = (winE w).2 := by
            rcases w with _ | ⟨a, _ | b⟩
            · simp only [Option.map_none, Option.getD_none] at hy; subst hy
              simp only [liftOpt, Option.some.injEq] at h4; subst h4; rfl
            · simp only [Option.map_some, Option.map_none, Option.getD_some] at hy; subst hy
              simp only [liftOpt, Option.some.injEq] at h4; subst h4; rfl
            · simp only [Option.map_some, Option.getD_some, Int.ofNat_eq_natCast, Int.toNat_natCast] at hy; subst hy
              simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
              obtain ⟨b', hb', rfl⟩ := h4
              simp only [winE, boundE, u64_some hb']
          rw [e1, e2]
      | table q' ks cc rm =>
        obtain ⟨rfl, hn, hcs, hin, -, hrm⟩ := hof
        cases defLift hld with
        | table h1 h2 h3 h4 =>
          rename_i q1 us cl r2
          rw [H.nums.agree.rel _ _ hn] at h1; cases h1
          simp only [defName] at heq
          rw [heq]
          have ha := H.rows_eq hL hLr hR (hF a (.head _)) (hrc a (.head _)) hin h3 hcs h2
          have e1 : {x | ∃ c ∈ r2.map (clauseBack S), x ∈ Draft.rows (V := S.voc) Re c ((colsBack S us.val).map Draft.Col.var)} =
              {x | ∃ c ∈ r.map dc, x ∈ Draft.rows (V := VE M) R c ((cols.map dcol).map Draft.Col.var)} := by
            cases r with
            | none =>
              cases rm with
              | some _ => exact hrm.elim
              | none =>
                simp only [liftOpt, Option.some.injEq] at h4; subst h4
                simp
            | some rc =>
              cases rm with
              | none => exact hrm.elim
              | some rr =>
                simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
                obtain ⟨rl, h5, rfl⟩ := h4
                have hm : rc ∈ clausesOf (.table false p' cols w a (some rc)) := .tail _ (Option.mem_toList.2 rfl)
                have := H.rows_eq hL hLr hR (hF rc hm) (hrc rc hm) hrm h5 hcs h2
                simp only [Option.map_some, this, Option.mem_def, Option.some.injEq, exists_eq_left']
          show (Draft.window (V := S.voc) (𝒮.T (A.rel p')) 𝒮.τ (winOf ws (A.rel p')) \ {x | ∃ c ∈ r2.map (clauseBack S), x ∈ Draft.rows (V := S.voc) Re c ((colsBack S us.val).map Draft.Col.var)}) ∪
              {x | (∀ nb ∈ winOf ws (A.rel p'), nb.1 = 0) ∧ x ∈ Draft.rows (V := S.voc) Re (clauseBack S cl) ((colsBack S us.val).map Draft.Col.var)} =
            (Draft.window (V := VE M) (Ts p') 𝒮.τ w \ {x | ∃ c ∈ r.map dc, x ∈ Draft.rows (V := VE M) R c ((cols.map dcol).map Draft.Col.var)}) ∪
              {x | (∀ nb ∈ w, nb.1 = 0) ∧ x ∈ Draft.rows (V := VE M) R (dc a) ((cols.map dcol).map Draft.Col.var)}
          rw [e1, ha, window_winE, window_winE, hT _ _ _ _ _ _ hd, H.wins _ _ _ _ _ hd]
          simp only [winE_zero, H.wins _ _ _ _ _ hd]
    rw [hset]
  | let_ fl p' cols c =>
    obtain rfl : p' = p := by simpa [nameOf] using hname
    have hno := H.no_order hd hname (by simp)
    intro q hq r1 out hrow
    rw [hno] at hrow
    obtain rfl : out = r1 := hrow
    cases fl with
    | false =>
      rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
      swap; · exact absurd h.1 (by simp)
      obtain ⟨dd, hld, heq⟩ := H.def_eqn (tpv := tpv) 𝒮 hdf
      rw [← hRe] at heq
      cases df with
      | table => exact hof.elim
      | lagged => exact hof.elim
      | agg => exact hof.elim
      | let_ q' ks cc =>
        obtain ⟨-, hn, hcs, hin⟩ := hof
        cases defLift hld with
        | let_ h1 h2 h3 =>
          rename_i q1 us cl
          rw [H.nums.agree.rel _ _ hn] at h1; cases h1
          simp only [defName] at heq
          rw [heq]
          show out ∈ Draft.rows (V := S.voc) Re (clauseBack S cl) ((colsBack S us.val).map Draft.Col.var) ↔
            out ∈ Draft.rows (V := VE M) R (dc c) ((cols.map dcol).map Draft.Col.var)
          rw [H.rows_eq hL hLr hR (hF c (.head _)) (hrc c (.head _)) hin h3 hcs h2]
    | true =>
      rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
      · cases df <;> first | exact hof.elim | exact absurd hof.1 (by simp)
      obtain ⟨-, q', args, body, hn, hrel, hin, ks, rfl, hcs⟩ := h
      rcases liftRels_get H.kinds q' with ⟨h1, -⟩ | ⟨rr, k, h1, h2, h3⟩
      · rw [H.rels] at h1
        have : sf.rels.toList[q']? = none := h1
        rw [Array.getElem?_toList, hrel] at this; cases this
      · have h4 : rr = .test (ks.map Core.Arg.var) body := by
          rw [H.rels, Array.getElem?_toList, hrel] at h1; exact (Option.some.inj h1).symm
        subst h4
        simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h3
        obtain ⟨bs, has, cl, hcl, rfl⟩ := h3
        have hq' := H.nums.agree.rel _ _ hn
        have hm : (A.rel p', bs.val, cl) ∈ testsOf kinds := testsOf_mem.2 ⟨bs, rfl, by rw [(u32_some hq').1]; exact h2⟩
        have heq := H.test_eqn (tpv := tpv) 𝒮 hm
        rw [← hRe] at heq
        simp only at heq
        rw [heq]
        obtain ⟨us, hus, hus'⟩ : ∃ us : List U32, List.Forall₂ (fun k u => u32 k = some u) ks us ∧
            (bs.val.map (argCol S)).map Draft.Col.var = us := by
          have := liftList_some has
          clear has hcs hm heq h2 hrel h1 hin
          generalize bs.val = L at this
          induction ks generalizing L with
          | nil => cases this; exact ⟨[], .nil, rfl⟩
          | cons k ks ih =>
            cases this with
            | cons h5 h6 =>
              obtain ⟨us, i1, i2⟩ := ih _ h6
              simp only [liftArg, Option.map_eq_map, Option.map_eq_some_iff] at h5
              obtain ⟨u, hu, rfl⟩ := h5
              exact ⟨u :: us, .cons hu i1, by simp only [List.map_cons, i2]; rfl⟩
        show out ∈ Draft.rows (V := S.voc) Re (clauseBack S cl) ((bs.val.map (argCol S)).map Draft.Col.var)
            {x | x ∈ (bs.val.map (argCol S)).map Draft.Col.var} ↔
          out ∈ Draft.rows (V := VE M) R (dc c) ((cols.map dcol).map Draft.Col.var) {x | x ∈ (cols.map dcol).map Draft.Col.var}
        rw [filterRows_dc (hF c (.head _)), hus', filterRows_num H.nums hR (expand_reads hLr (hrc c (.head _))).2 (loaded_isN H.ok0 hin) hcl (cols_numV hcs hus),
          filterRows_expand hL]
  | agg p' cols op ts gs rs c =>
    obtain rfl : p' = p := by simpa [nameOf] using hname
    -- the definition of the engine, the same for both kinds of operators
    have hag : ∃ results : List (String × Efc.Ty), results.map (·.1) = rs ∧ ∃ df ∈ l.prog.defs, ∃ q' f bs ks vs cc,
        df = .agg q' f bs ks vs cc ∧ sf.numbers.find p' = some q' ∧ l.operators[f]? = some op ∧
        LoadedIn s0 sf (ec c) [] cc ∧ TermIs.TermsIs sf (tes ts) bs ∧ ColsIs sf gs ks ∧
        (∃ o, Efc.Load.aggOrder p' cols gs results = .ok o ∧ sf.orders.find p' = some o) ∧
        sf.rels[q']? = some (.rows cols.length false) := by
      have hpy : (pyResults cols rs).map (·.1) = rs := by
        unfold pyResults; rw [List.map_map]; exact List.map_id _
      obtain ⟨x, hx⟩ := H.defs _ he
      cases op with
      | builtin o =>
        have hx' : ∃ t r, ts = [t] ∧ pyResults cols rs = [r] := by
          simp only [expandItem, defOf] at hx
          split at hx
          · rename_i t r h1; exact ⟨t, r, rfl, h1⟩
          · cases hx
        obtain ⟨t, r, rfl, h1⟩ := hx'
        have hd' : defOf (expandItem lets (.agg p' cols (.builtin o) [t] gs rs c)) = .ok (some (.agg
            ⟨none, p', cols, o, te t, gs, r, ec c, none, firstVars c⟩)) := by
          simp only [expandItem, defOf, h1]; rfl
        obtain ⟨df, hdf, h⟩ := H.agg _ he _ hd'
        cases df <;> first | exact h.elim | skip
        obtain ⟨a1, a2, a3, -, a5, a6, a7, a8⟩ := h
        exact ⟨[r], by rw [← h1, hpy], _, hdf, _, _, _, _, _, _, rfl, a1, a2, a3, a5, a6, a7, a8⟩
      | python f =>
        obtain ⟨df, hdf, h⟩ := H.top _ he _ rfl
        cases df <;> first | exact h.elim | skip
        obtain ⟨a1, a2, a3, -, a5, a6, a7, a8⟩ := h
        exact ⟨_, hpy, _, hdf, _, _, _, _, _, _, rfl, a1, a2, a3, a5, a6, a7, a8⟩
    obtain ⟨results, hrs, df, hdf, q', f, bs, ks, vs, cc, rfl, hn, hop, hin, hts, hgs, ⟨o, ho, hor⟩, hrel⟩ := hag
    obtain ⟨dd, hld, hmem⟩ := H.def_mem (tpv := tpv) hdf
    have heq := interp_def (Voc := S.voc) (H.ordered (tpv := tpv)) 𝒮 hmem
    rw [← hRe] at heq
    intro q hq r1 out hrow
    rw [hor] at hrow
    cases defLift hld with
    | agg h1 h2 h3 h4 h5 h6 =>
      rename_i q1 f' ets us vs' cl
      rw [H.nums.agree.rel _ _ hn] at h1; cases h1
      simp only [defName] at heq hmem
      rw [heq]
      obtain ⟨g1, g2, g3, g4⟩ := H.agg_cols hmem
      have hw : (Efc.Check.width l.rels q').getD 0 = cols.length := by
        unfold Efc.Check.width
        rw [H.rels, Array.getElem?_toList, hrel]; rfl
      have hι := H.arity.1 _ _ _ _ _ _ hdf f' h2
      have hl1 : bs.length = ts.length := terms_len hts
      have hl2 : ks.length = gs.length := (List.Forall₂.length_eq hgs).symm
      rw [hw, hl1, hl2] at hι
      exact agg_num (M := M) H.nums hR (hF c (.head _)) (hrc c (.head _)) (loaded_isN H.ok0 hin) h6 hts h3
        (cols_numV hgs (liftList_some h4)) (H.ops f f' op hop h2) hι (nm := p') hrs ho hrow (A.rel p') g1 g2 g3 g4 𝒮.T Ts 𝒮.τ

/-! ### All definitions -/

theorem Made.rels_go {Ts : Draft.Tables (VE M)} {𝒮 : Draft.WorkingSet S.voc}
    (hRe : Re = Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮)
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → 𝒮.T (A.rel p) = Ts p)
    (hX : ∀ d ∈ items, ∀ p, nameOf d = some p → R p = Draft.Eval (V := VE M) (di d) R Ts 𝒮.τ) :
    ∀ (ds : List SrcItem) (lets : List (String × FLet)), (∀ d ∈ ds, d ∈ items) →
    (∀ d ∈ expandItems lets ds, d ∈ expandItems [] items) → inOrder (ds.filterMap nameOf) ds = true →
    RelsN M S A sf sf.orders (fun n => Known Ev items n ∧ n ∉ ds.filterMap nameOf) R Re → LetsOk M R lets →
    LetsRd (fun n => Known Ev items n ∧ n ∉ ds.filterMap nameOf) lets →
    RelsN M S A sf sf.orders (Known Ev items) R Re ∧
      ∀ x ∈ withLets lets ds, LetsOk M R x.1 ∧ LetsRd (Known Ev items) x.1
  | [], lets, _, _, _, hR, _, _ => ⟨⟨fun n p hn => hR.rel n p ⟨hn, by simp⟩, hR.cmp⟩, by simp [withLets]⟩
  | d :: ds, lets, hds, hes, ho, hR, hL, hLr => by
    obtain ⟨ho1, ho2⟩ := inOrder_cons ho
    have hd := hds d (.head _)
    have hdk : ∀ n ∈ (clausesOf d).flatMap reads, Known Ev items n := H.decl d hd
    have hsub : ∀ n, n ∉ (d :: ds).filterMap nameOf → n ∉ ds.filterMap nameOf := fun n h h1 => h (by
      cases hq : nameOf d with
      | none => rwa [List.filterMap_cons_none hq]
      | some q => rw [List.filterMap_cons_some hq]; exact .tail _ h1)
    -- the names read are done
    have hR' : RelsN M S A sf sf.orders (fun n => Known Ev items n ∧ n ∉ ds.filterMap nameOf) R Re := by
      cases hq : nameOf d with
      | none => rwa [List.filterMap_cons_none hq] at hR
      | some p =>
        have hrd : ∀ n ∈ (clausesOf d).flatMap reads, Known Ev items n ∧ n ∉ (d :: ds).filterMap nameOf := fun n hn => by
          obtain ⟨a, b⟩ := ho1 p hq n hn
          refine ⟨hdk n hn, ?_⟩
          rw [List.filterMap_cons_some hq]
          exact fun h => (List.mem_cons.1 h).elim a b
        have hrel := H.item_rel hL hLr hR hd (hes _ (by simp only [expandItems]; exact .head _)) hrd hRe hT hq
        refine ⟨fun n q hn hnq r out hrow => ?_, hR.cmp⟩
        by_cases hnp : n = p
        · subst hnp
          rw [hrel q hnq r out hrow, hX d hd _ hq]
        · refine hR.rel n q ⟨hn.1, ?_⟩ hnq r out hrow
          rw [List.filterMap_cons_some hq]
          exact fun h => (List.mem_cons.1 h).elim hnp hn.2
    have hR2 : ∀ n ∈ (clausesOf d).flatMap reads, nameOf d ≠ none → Known Ev items n ∧ n ∉ ds.filterMap nameOf := fun n hn h => by
      obtain ⟨p, hq⟩ := Option.ne_none_iff_exists'.1 h
      exact ⟨hdk n hn, (ho1 p hq n hn).2⟩
    have hLr' := hLr.mono fun n h => And.intro h.1 (hsub n h.2)
    have hn : LetsOk M R (nextLets lets d) ∧ LetsRd (fun n => Known Ev items n ∧ n ∉ ds.filterMap nameOf) (nextLets lets d) := by
      by_cases hq : nameOf d = none
      · have : nextLets lets d = lets := by cases d <;> first | rfl | cases hq
        rw [this]; exact ⟨hL, hLr'⟩
      · exact lets_next hL hLr' (fun n hn => hR2 n hn hq) (H.full d hd) (hX d hd)
    obtain ⟨r1, r2⟩ := Made.rels_go hRe hT hX ds (nextLets lets d) (fun e he => hds e (.tail _ he)) (fun e he => hes e (by
      rw [expandItems_eq] at he ⊢
      simp only [withLets, List.map_cons]; exact .tail _ he)) ho2 hR' hn.1 hn.2
    refine ⟨r1, fun x hx => ?_⟩
    simp only [withLets] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hL, hLr.mono fun n h => h.1⟩
    · exact r2 x hx

/-- **The interpretations are the same**, if the events are; and what stands in the filter lets holds. -/
theorem Made.interp_rel {𝒮n : Draft.WorkingSet (VE M)} {𝒮e : Draft.WorkingSet S.voc} (hτ : 𝒮e.τ = 𝒮n.τ)
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → 𝒮e.T (A.rel p) = 𝒮n.T p)
    (hD : ∀ n p, Ev n → sf.numbers.find n = some p → ∀ r, (A.rel n, r) ∈ (𝒮e.D \ 𝒮e.S) ∪ 𝒮e.C ↔ (n, r) ∈ (𝒮n.D \ 𝒮n.S) ∪ 𝒮n.C)
    (hc : ∀ op p, CmpIs sf op p → ∀ a b, (A.cmp op, [a, b]) ∈ (𝒮e.D \ 𝒮e.S) ∪ 𝒮e.C ↔ M.fn (opFn op) [a, b] = Vals.of (.int 1)) :
    RelsN M S A sf sf.orders (Known Ev items) (Draft.Interp (V := VE M) (prg M items) 𝒮n)
        (Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮e) ∧
      ∀ y ∈ withLets [] items, LetsOk M (Draft.Interp (V := VE M) (prg M items) 𝒮n) y.1 ∧ LetsRd (Known Ev items) y.1 := by
  refine H.rels_go (tpv := tpv) (Ts := 𝒮n.T) rfl hT (fun d hd p hp => ?_) items []
    (fun _ h => h) (fun _ h => h) H.order ⟨fun n p hn hp r out hrow => ?_, fun op p h a b => ?_⟩ ?_ ?_
  · rw [hτ]; exact interp_def (Voc := VE M) H.orderedN 𝒮n (defsOf_prg.2 ⟨d, hd, hp, rfl⟩)
  · obtain ⟨hk, hn⟩ := hn
    have he : Ev n := hk.resolve_right hn
    have hno : sf.orders.find n = none := by
      cases ho : sf.orders.find n with
      | none => rfl
      | some o =>
        obtain ⟨cols, op, ts, gs, rs, c, hi⟩ := H.orders n o ho
        exact absurd (List.mem_filterMap.2 ⟨_, hi, (rfl : nameOf (.agg n cols op ts gs rs c) = some n)⟩) hn
    rw [hno] at hrow
    obtain rfl : out = r := hrow
    rw [H.ev_eqn 𝒮e he hp, interp_base (Voc := VE M) 𝒮n (q := n)]
    · exact hD n p he hp out
    · rintro ⟨q, it⟩ hx rfl
      obtain ⟨d, hd, hq, -⟩ := defsOf_prg.1 hx
      exact hn (List.mem_filterMap.2 ⟨d, hd, hq⟩)
  · rw [H.cmp_eqn 𝒮e h]; exact hc op p h a b
  · intro q d h; simp at h
  · intro q d h; simp at h

end

end EnfflashVerified.Gen.Ef.EfProof
