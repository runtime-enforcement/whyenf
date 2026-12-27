/-
  **The interpretation of a time-point by names and by numbers** (`interp_rel`), from the equations of `EfInterp.lean`.
-/
import Proof.Named.EfInterp

namespace EnfflashVerified.Gen.Ef.EfProof
open Paper Named Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {T : Type} {Ev : String → Prop} {items : List SrcItem} {s0 : Load.St} {l : Efc.Core.Loaded}
  {table : ℕ → table.Table V T} {prog : engine.Program V} {kinds : List (eval.Relation V T)}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
variable {R : Rels V} {Re : Interpretation S.voc} {Rd : String → Prop}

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

theorem cols_name (S : Sem V) (xs : List U32) : (colsBack S xs).map Paper.Col.name = xs := by
  unfold colsBack; rw [List.map_map]; exact List.map_id _

def boundE : Option U64 → ℕ∞
  | none => ⊤
  | some b => b.val

theorem lagged_back (win : U32 → ℕ × ℕ∞) (q : U32) (us : alloc.vec.Vec U32) (x : U64) (y : Option U64) (c : eval.Clause V) :
    defBack S win (.Lagged q us x y c) = .table none true q (colsBack S us.val) (some (x.val, boundE y)) (clauseBack S c) none := by
  cases y <;> rfl

theorem terms_len : ∀ {ts : List TE} {cts : List Efc.Core.Term}, TermIs.TermsIs sf (tes ts) cts → cts.length = ts.length
  | [], [], _ => rfl
  | _ :: ts, _ :: cts, h => by rw [List.length_cons, List.length_cons, terms_len h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem xeval_lagged (q : U32) (cols : List (Paper.Col S.voc)) (w : ℕ × ℕ∞) (c : Paper.Clause S.voc) (r : Option (Paper.Clause S.voc))
    (Te : Paper.Tables S.voc) (τ : ℕ) : XEval (.table none true q cols (some w) c r) Re Te τ = window (Te q) τ w.1 w.2 := by
  obtain ⟨a, b⟩ := w; rfl

theorem xeval_table (q : U32) (cols : List (Paper.Col S.voc)) (w : ℕ × ℕ∞) (c : Paper.Clause S.voc) (r : Option (Paper.Clause S.voc))
    (Te : Paper.Tables S.voc) (τ : ℕ) : XEval (.table none false q cols (some w) c r) Re Te τ =
      (window (Te q) τ w.1 w.2 \ {x | ∃ c ∈ r, x ∈ Paper.rows Re c (cols.map Paper.Col.name)}) ∪
        {x | w.1 = 0 ∧ x ∈ Paper.rows Re c (cols.map Paper.Col.name)} := by
  obtain ⟨a, b⟩ := w
  ext x
  cases r <;> by_cases h : a = 0 <;> simp [XEval, Eval, h]

/-- The filter lets after a definition whose rows are those of its clause. -/
theorem lets_next {lets : List (String × FLet)} (hL : LetsOk M R lets) (hLr : LetsRd Rd lets) {d : SrcItem}
    (hrd : ∀ n ∈ (clausesOf d).flatMap reads, Rd n) {Ts : Ef.Tables V} {τ : ℕ}
    (hX : ∀ p X, eval M R Ts τ d = some (p, X) → R p = X) :
    LetsOk M R (nextLets lets d) ∧ LetsRd Rd (nextLets lets d) := by
  unfold nextLets
  cases d with
  | let_ fl p cols c =>
    cases fl with
    | false => exact ⟨hL, hLr⟩
    | true =>
      have hrows : R p = Ef.rows M R cols c true := hX p _ rfl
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
          obtain ⟨κ, hκ, hat, -, -⟩ := hv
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
    (hR : RelsN M S A sf sf.orders Rd R Re) {c : EClause} (hc : ∀ n ∈ reads c, Rd n) {cols : List (String × Efc.Ty)}
    {cc : Core.Clause} {cl : eval.Clause V} (hin : LoadedIn s0 sf (ec (expand lets [] (cols.map (·.1)) c)) [] cc)
    (hl : liftClause cc = some cl) {ks : List ℕ} (hu : ColsIs sf (cols.map (·.1)) ks) {us : alloc.vec.Vec U32}
    (hus : liftList u32 ks = some us) :
    Paper.rows Re (clauseBack S cl) ((colsBack S us.val).map Paper.Col.name) = Ef.rows M R cols c := by
  rw [cols_name, rows_num H.nums hR (expand_reads hLr hc).2 (loaded_isN H.ok0 hin) hl (cols_numV hu (liftList_some hus)),
    rows_expand hL]

/-- **A definition has the same rows by names and by numbers**, if this holds of what it reads. -/
theorem Made.item_rel {lets : List (String × FLet)} (hL : LetsOk M R lets) (hLr : LetsRd Rd lets)
    (hR : RelsN M S A sf sf.orders Rd R Re) {d : SrcItem} (hd : d ∈ items) (he : expandItem lets d ∈ expandItems [] items)
    (hrd : ∀ n ∈ (clausesOf d).flatMap reads, Rd n) {Ts : Ef.Tables V} {Te : Paper.Tables S.voc} {τ : ℕ}
    {D C Sp : Set (REv S.voc)} (hRe : Re = XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩)
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → Te (A.rel p) = Ts p)
    {p : String} {X : Set (List V)} (hX : eval M R Ts τ d = some (p, X)) :
    ∀ q, sf.numbers.find p = some q → ∀ r out, OrdList (sf.orders.find p) r out → (out ∈ Re (A.rel p) ↔ r ∈ X) := by
  have hrc : ∀ c ∈ clausesOf d, ∀ n ∈ reads c, Rd n := fun c hc n hn => hrd n (List.mem_flatMap.2 ⟨c, hc, hn⟩)
  have hname := eval_name hX
  cases d with
  | rule => cases hX
  | sec => cases hX
  | table lag p' cols w a r =>
    obtain rfl : p' = p := by simpa [nameOf] using hname
    have hno := H.no_order hd hname (by simp)
    rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
    swap; · exact h.elim
    obtain ⟨dd, hld, heq⟩ := H.def_eqn (Te := Te) (τ := τ) (D := D) (C := C) (Sp := Sp) (tpv := tpv) hdf
    rw [← hRe] at heq
    intro q hq r1 out hrow
    rw [hno] at hrow
    obtain rfl : out = r1 := hrow
    have hset : Re (A.rel p') = X := by
      cases df with
      | let_ => exact hof.elim
      | agg => exact hof.elim
      | lagged q' ks x y cc =>
        obtain ⟨rfl, hn, -, -, -, hx, hy⟩ := hof
        simp only [eval, Option.some.injEq, Prod.mk.injEq, true_and] at hX
        subst hX
        cases defLift hld with
        | lagged h1 h2 h3 h4 h5 =>
          rename_i q1 us x1 y1 cl
          rw [H.nums.agree.rel _ _ hn] at h1; cases h1
          simp only [defName] at heq
          rw [heq, lagged_back, xeval_lagged, hT _ _ _ _ _ _ hd, ← active_win (S := S)]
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
        simp only [eval, Option.some.injEq, Prod.mk.injEq, true_and] at hX
        subst hX
        cases defLift hld with
        | table h1 h2 h3 h4 =>
          rename_i q1 us cl r2
          rw [H.nums.agree.rel _ _ hn] at h1; cases h1
          simp only [defName, defBack] at heq
          rw [heq]
          rw [xeval_table, hT _ _ _ _ _ _ hd, H.wins _ _ _ _ _ hd, active_win, H.rows_eq hL hLr hR (hrc a (.head _)) hin h3 hcs h2]
          have e1 : {x | ∃ c ∈ r2.map (clauseBack S), x ∈ Paper.rows Re c ((colsBack S us.val).map Paper.Col.name)} =
              {x | ∃ c ∈ r, x ∈ Ef.rows M R cols c} := by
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
                have := H.rows_eq hL hLr hR (hrc rc (.tail _ (Option.mem_toList.2 rfl))) hrm h5 hcs h2
                simp only [Option.map_some, this, Option.mem_def, Option.some.injEq, exists_eq_left']
          rw [e1]
          simp only [winE_zero]
    rw [hset]
  | let_ fl p' cols c =>
    obtain rfl : p' = p := by simpa [nameOf] using hname
    have hno := H.no_order hd hname (by simp)
    intro q hq r1 out hrow
    rw [hno] at hrow
    obtain rfl : out = r1 := hrow
    simp only [eval, Option.some.injEq, Prod.mk.injEq, true_and] at hX
    subst hX
    cases fl with
    | false =>
      rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
      swap; · exact absurd h.1 (by simp)
      obtain ⟨dd, hld, heq⟩ := H.def_eqn (Te := Te) (τ := τ) (D := D) (C := C) (Sp := Sp) (tpv := tpv) hdf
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
          simp only [defName, defBack] at heq
          rw [heq]
          show out ∈ Paper.rows Re (clauseBack S cl) ((colsBack S us.val).map Paper.Col.name) ↔ _
          rw [H.rows_eq hL hLr hR (hrc c (.head _)) hin h3 hcs h2]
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
        have heq := H.test_eqn (Te := Te) (τ := τ) (D := D) (C := C) (Sp := Sp) (tpv := tpv) hm
        rw [← hRe] at heq
        simp only at heq
        rw [heq]
        obtain ⟨us, hus, hus'⟩ : ∃ us : List U32, List.Forall₂ (fun k u => u32 k = some u) ks us ∧
            (bs.val.map (argCol S)).map Paper.Col.name = us := by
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
        show out ∈ filterRows Re (clauseBack S cl) ((bs.val.map (argCol S)).map Paper.Col.name) ↔ _
        rw [hus', filterRows_num H.nums hR (expand_reads hLr (hrc c (.head _))).2 (loaded_isN H.ok0 hin) hcl (cols_numV hcs hus),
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
    obtain ⟨dd, hld, heq⟩ := H.def_eqn (Te := Te) (τ := τ) (D := D) (C := C) (Sp := Sp) (tpv := tpv) hdf
    rw [← hRe] at heq
    intro q hq r1 out hrow
    rw [hor] at hrow
    cases defLift hld with
    | agg h1 h2 h3 h4 h5 h6 =>
      rename_i q1 f' ets us vs' cl
      rw [H.nums.agree.rel _ _ hn] at h1; cases h1
      simp only [defName, defBack] at heq
      rw [heq]
      have hw : (Efc.Check.width l.rels q').getD 0 = cols.length := by
        unfold Efc.Check.width
        rw [H.rels, Array.getElem?_toList, hrel]; rfl
      have hι := H.arity.1 _ _ _ _ _ _ hdf f' h2
      have hl1 : bs.length = ts.length := terms_len hts
      have hl2 : ks.length = gs.length := (List.Forall₂.length_eq hgs).symm
      rw [hw, hl1, hl2] at hι
      have := agg_num (M := M) H.nums hR (hrc c (.head _)) (loaded_isN H.ok0 hin) h6 hts h3 (cols_numV hgs (liftList_some h4))
        (H.ops f f' op hop h2) hι (nm := p') hrs ho hrow (A.rel p') Te Ts τ
      refine Iff.trans this ⟨fun ⟨X', h7, h8⟩ => ?_, fun h => ⟨X, hX, h⟩⟩
      rw [hX] at h7; cases h7; exact h8

/-! ### All definitions -/

theorem Made.rels_go {Ts : Ef.Tables V} {Te : Paper.Tables S.voc} {τ : ℕ}
    {D C Sp : Set (REv S.voc)} (hRe : Re = XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩)
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → Te (A.rel p) = Ts p)
    (hX : ∀ d ∈ items, ∀ p X, eval M R Ts τ d = some (p, X) → R p = X) :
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
        obtain ⟨X, hev⟩ := name_eval (M := M) R Ts τ hq
        have hrel := H.item_rel hL hLr hR hd (hes _ (by simp only [expandItems]; exact .head _)) hrd hRe hT hev
        refine ⟨fun n q hn hnq r out hrow => ?_, hR.cmp⟩
        by_cases hnp : n = p
        · subst hnp
          rw [hrel q hnq r out hrow, hX d hd _ _ hev]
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
      · exact lets_next hL hLr' (fun n hn => hR2 n hn hq) (hX d hd)
    obtain ⟨r1, r2⟩ := Made.rels_go hRe hT hX ds (nextLets lets d) (fun e he => hds e (.tail _ he)) (fun e he => hes e (by
      rw [expandItems_eq] at he ⊢
      simp only [withLets, List.map_cons]; exact .tail _ he)) ho2 hR' hn.1 hn.2
    refine ⟨r1, fun x hx => ?_⟩
    simp only [withLets] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hL, hLr.mono fun n h => h.1⟩
    · exact r2 x hx

/-- **The interpretations are the same**, if the events are; and what stands in the filter lets holds. -/
theorem Made.interp_rel {Ts : Ef.Tables V} {Te : Paper.Tables S.voc} {τ : ℕ} {D : Set (Fact V)} {x : Ef.Acts M}
    {De Ce Se : Set (REv S.voc)}
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → Te (A.rel p) = Ts p)
    (hD : ∀ n p, Ev n → sf.numbers.find n = some p → ∀ r, (A.rel n, r) ∈ (De \ Se) ∪ Ce ↔ (n, r) ∈ (D \ x.2.2) ∪ x.2.1)
    (hc : ∀ op p, CmpIs sf op p → ∀ a b, (A.cmp op, [a, b]) ∈ (De \ Se) ∪ Ce ↔ M.fn (opFn op) [a, b] = Vals.of (.int 1)) :
    RelsN M S A sf sf.orders (Known Ev items) (Ef.interp M items Ts τ D x)
        (XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, De, Ce, Se⟩) ∧
      ∀ y ∈ withLets [] items, LetsOk M (Ef.interp M items Ts τ D x) y.1 ∧ LetsRd (Known Ev items) y.1 := by
  refine H.rels_go (tpv := tpv) (Ts := Ts) rfl hT (fun d hd p X h => foldS_eqns Ts τ items _ H.order H.nodup d hd p X h) items []
    (fun _ h => h) (fun _ h => h) H.order ⟨fun n p hn hp r out hrow => ?_, fun op p h a b => ?_⟩ ?_ ?_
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
    rw [H.ev_eqn he hp, foldS_outside Ts τ items _ n hn]
    exact hD n p he hp out
  · rw [H.cmp_eqn h]; exact hc op p h a b
  · intro q d h; simp at h
  · intro q d h; simp at h

end

end EnfflashVerified.Gen.Ef.EfProof
