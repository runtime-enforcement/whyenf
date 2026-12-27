/-
  **The interpretation of a time-point by names and by numbers** (`interp_rel`): each definition of the file has the rows
  that its number has in the engine's program, if this holds of the events. By induction on the definitions in the order of
  the file: each reads only what stands before it.
-/
import Proof.Named.EfItems
import Proof.ReadProgram
import Proof.Order

namespace EnfflashVerified.Gen.Ef.EfProof
open Paper Named Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {R R' : Rels V}

/-! ### An interpretation looks only at what is read -/

theorem holds_local {v : Vl M} : ∀ φ : FE, (∀ n ∈ reads.go φ, R n = R' n) → (holds R v φ ↔ holds R' v φ)
  | .bool _, _ => Iff.rfl
  | .lookup p ts, h => by simp only [holds]; rw [h p (by simp [reads.go])]
  | .cmp .., _ => Iff.rfl
  | .and a b, h => and_congr (holds_local a fun n hn => h n (by simp [reads.go, hn]))
      (holds_local b fun n hn => h n (by simp [reads.go, hn]))
  | .or a b, h => or_congr (holds_local a fun n hn => h n (by simp [reads.go, hn]))
      (holds_local b fun n hn => h n (by simp [reads.go, hn]))
  | .not a, h => not_congr (holds_local a h)

theorem mem_reads_guard {c : EClause} {κ : List GP} (hκ : κ ∈ c.patterns) {p : String} {zs : List PA} (h : GP.event p zs ∈ κ) :
    p ∈ reads c :=
  List.mem_append_left _ (List.mem_filterMap.2 ⟨_, List.mem_flatten.2 ⟨κ, hκ, h⟩, rfl⟩)

theorem clause_local (xs : Set String) (c : EClause) (h : ∀ n ∈ reads c, R n = R' n) : clause M R xs c = clause M R' xs c := by
  ext v
  simp only [clause, Set.mem_setOf_eq]
  refine exists_congr fun κ => and_congr_right fun hκ => and_congr (forall₂_congr fun γ hγ => ?_)
    (and_congr_left' (holds_local _ fun n hn => h n (List.mem_append_right _ hn)))
  cases γ with
  | eqConst => rfl
  | event p zs =>
    simp only [atomHolds]
    split at hκ
    · rw [List.mem_singleton.1 hκ] at hγ; cases hγ
    · rw [h p (mem_reads_guard hκ hγ)]

theorem rows_local (cols : List (String × Efc.Ty)) (c : EClause) (f : Bool) (h : ∀ n ∈ reads c, R n = R' n) :
    Ef.rows M R cols c f = Ef.rows M R' cols c f := by
  simp only [Ef.rows, clause_local _ c h]

theorem eval_local (T : Ef.Tables V) (τ : ℕ) (d : SrcItem) (h : ∀ n ∈ (clausesOf d).flatMap reads, R n = R' n) :
    eval M R T τ d = eval M R' T τ d := by
  have hc : ∀ c ∈ clausesOf d, ∀ n ∈ reads c, R n = R' n := fun c hc n hn => h n (List.mem_flatMap.2 ⟨c, hc, hn⟩)
  cases d with
  | table l p cols w a r =>
    cases l with
    | true => rfl
    | false =>
      have h1 := rows_local (M := M) cols a false (hc a (.head _))
      have h2 : {x | ∃ c ∈ r, x ∈ Ef.rows M R cols c} = {x | ∃ c ∈ r, x ∈ Ef.rows M R' cols c} := by
        ext x
        refine exists_congr fun c => and_congr_right fun hr => ?_
        rw [rows_local cols c false (hc c (.tail _ (Option.mem_toList.2 hr)))]
      simp only [eval, h1, h2]
  | let_ f p cols c => simp only [eval, rows_local cols c f (hc c (.head _))]
  | agg p cols op ts gs rs c => simp only [eval, clause_local _ c (hc c (.head _))]
  | rule => rfl
  | sec => rfl

theorem eval_name {T : Ef.Tables V} {τ : ℕ} {d : SrcItem} {p : String} {X : Set (List V)}
    (h : eval M R T τ d = some (p, X)) : nameOf d = some p := by
  cases d with
  | table l => cases l <;> simp only [eval, Option.some.injEq, Prod.mk.injEq] at h <;> simp [nameOf, h.1]
  | let_ => simp only [eval, Option.some.injEq, Prod.mk.injEq] at h; simp [nameOf, h.1]
  | agg => simp only [eval, Option.some.injEq, Prod.mk.injEq] at h; simp [nameOf, h.1]
  | rule => cases h
  | sec => cases h

theorem name_eval (R : Rels V) (T : Ef.Tables V) (τ : ℕ) {d : SrcItem} {p : String} (h : nameOf d = some p) :
    ∃ X, eval M R T τ d = some (p, X) := by
  cases d with
  | table l => cases l <;> (simp only [nameOf, Option.some.injEq] at h; subst h; exact ⟨_, rfl⟩)
  | let_ => simp only [nameOf, Option.some.injEq] at h; subst h; exact ⟨_, rfl⟩
  | agg => simp only [nameOf, Option.some.injEq] at h; subst h; exact ⟨_, rfl⟩
  | rule => cases h
  | sec => cases h

/-! ### The interpretation satisfies the equations of the definitions -/

/-- One step of `interp`. -/
def stepS (M : Meaning V) (T : Ef.Tables V) (τ : ℕ) (R : Rels V) (d : SrcItem) : (Rels V) :=
  match eval M R T τ d with
  | some (p, X) => Function.update R p X
  | none => R

theorem interp_fold (P : List SrcItem) (T : Ef.Tables V) (τ : ℕ) (D : Set (Fact V)) (x : Ef.Acts M) :
    Ef.interp M P T τ D x = P.foldl (stepS M T τ) fun p => {r | (p, r) ∈ (D \ x.2.2) ∪ x.2.1} := rfl

theorem foldS_outside (T : Ef.Tables V) (τ : ℕ) : ∀ (ds : List SrcItem) (R0 : Rels V) (n : String),
    n ∉ ds.filterMap nameOf → ds.foldl (stepS M T τ) R0 n = R0 n
  | [], _, _, _ => rfl
  | d :: ds, R0, n, h => by
    have h' : n ∉ ds.filterMap nameOf ∧ nameOf d ≠ some n := by
      cases hd : nameOf d with
      | none => rw [List.filterMap_cons_none hd] at h; exact ⟨h, by simp⟩
      | some p =>
        rw [List.filterMap_cons_some hd] at h
        exact ⟨fun h1 => h (.tail _ h1), fun h1 => h (by rw [Option.some.inj h1]; exact .head _)⟩
    rw [List.foldl_cons, foldS_outside T τ ds _ n h'.1]
    rcases he : eval M R0 T τ d with _ | ⟨p, X⟩
    · have : stepS M T τ R0 d = R0 := by unfold stepS; rw [he]
      rw [this]
    · have : stepS M T τ R0 d = Function.update R0 p X := by unfold stepS; rw [he]
      rw [this]
      exact Function.update_of_ne (fun hp => h'.2 (by rw [eval_name he, hp])) _ _

theorem inOrder_cons {d : SrcItem} {ds : List SrcItem} (h : inOrder ((d :: ds).filterMap nameOf) (d :: ds) = true) :
    (∀ p, nameOf d = some p → ∀ n ∈ (clausesOf d).flatMap reads, n ≠ p ∧ n ∉ ds.filterMap nameOf) ∧
      inOrder (ds.filterMap nameOf) ds = true := by
  cases hd : nameOf d with
  | none =>
    rw [List.filterMap_cons_none hd] at h
    simp only [inOrder, hd] at h
    exact ⟨by simp, h⟩
  | some p =>
    rw [List.filterMap_cons_some hd] at h
    simp only [inOrder, hd, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.erase_cons_head] at h
    refine ⟨fun q hq n hn => ?_, h.2⟩
    cases hq
    have := h.1 n hn
    have : n ∉ p :: ds.filterMap nameOf := by simpa using this
    exact ⟨fun h1 => this (h1 ▸ .head _), fun h1 => this (.tail _ h1)⟩

theorem foldS_eqns (T : Ef.Tables V) (τ : ℕ) : ∀ (ds : List SrcItem) (R0 : Rels V),
    inOrder (ds.filterMap nameOf) ds = true → (ds.filterMap nameOf).Nodup →
    ∀ d ∈ ds, ∀ p X, eval M (ds.foldl (stepS M T τ) R0) T τ d = some (p, X) → ds.foldl (stepS M T τ) R0 p = X
  | [], _, _, _, d, hd, _, _, _ => by cases hd
  | d :: ds, R0, ho, hn, e, he, p, X, hX => by
    obtain ⟨h1, h2⟩ := inOrder_cons ho
    have hn2 : (ds.filterMap nameOf).Nodup := by
      cases hd : nameOf d with
      | none => rwa [List.filterMap_cons_none hd] at hn
      | some q => rw [List.filterMap_cons_some hd] at hn; exact (List.nodup_cons.1 hn).2
    rw [List.foldl_cons] at hX ⊢
    rcases List.mem_cons.1 he with rfl | he
    · have hp := eval_name hX
      have hpn : p ∉ ds.filterMap nameOf := by
        rw [List.filterMap_cons_some hp] at hn; exact (List.nodup_cons.1 hn).1
      rw [foldS_outside T τ ds _ p hpn]
      obtain ⟨X0, hX0⟩ := name_eval (M := M) R0 T τ hp
      have hs : stepS M T τ R0 e = Function.update R0 p X0 := by unfold stepS; rw [hX0]
      have hl : eval M (ds.foldl (stepS M T τ) (stepS M T τ R0 e)) T τ e = eval M R0 T τ e :=
        eval_local T τ e fun n hn => by
          obtain ⟨a, b⟩ := h1 p hp n hn
          rw [foldS_outside T τ ds _ n b, hs, Function.update_of_ne a]
      rw [hl, hX0] at hX
      cases hX
      rw [hs, Function.update_self]
    · exact foldS_eqns T τ ds _ h2 hn2 e he p X hX

/-! ### The program as it is loaded -/

/-- The filter lets after the item `d`. -/
def nextLets (lets : List (String × FLet)) (d : SrcItem) : List (String × FLet) :=
  match expandItem lets d with
  | .let_ true p cols c => (p, ⟨cols.map (·.1), c.patterns⟩) :: lets
  | _ => lets

/-- Each item with the filter lets that stand before it. -/
def withLets (lets : List (String × FLet)) : List SrcItem → List (List (String × FLet) × SrcItem)
  | [] => []
  | d :: ds => (lets, d) :: withLets (nextLets lets d) ds

theorem expandItems_eq : ∀ (lets : List (String × FLet)) (ds : List SrcItem),
    expandItems lets ds = (withLets lets ds).map fun x => expandItem x.1 x.2
  | _, [] => rfl
  | lets, d :: ds => by
    simp only [expandItems, withLets, List.map_cons, ← expandItems_eq _ ds]
    congr 2

theorem withLets_items : ∀ (lets : List (String × FLet)) (ds : List SrcItem), (withLets lets ds).map (·.2) = ds
  | _, [] => rfl
  | lets, d :: ds => by simp only [withLets, List.map_cons, withLets_items _ ds]

/-- What the loader makes of the items `items` of the file, for the names `Ev` of events and built-in relations. -/
structure Made {T : Type} (M : Meaning V) (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (s0 sf : Load.St)
    (l : Efc.Core.Loaded) (table : ℕ → table.Table V T) (prog : engine.Program V) (kinds : List (eval.Relation V T))
    (ws : List (U32 × U64 × Option U64)) : Prop where
  nums : Nums M S A sf
  ok0 : Ok s0
  hok : Efc.Check.ok l = true
  arity : AggArity S l
  prog : liftProgram l.prog = some prog
  kinds : liftRels table l.rels = some kinds
  rels : l.rels = sf.rels.toList
  nodup : (items.filterMap nameOf).Nodup
  order : inOrder (items.filterMap nameOf) items = true
  evs : ∀ n, Ev n → n ∉ items.filterMap nameOf
  decl : ∀ d ∈ items, ∀ n ∈ (clausesOf d).flatMap reads, Ev n ∨ n ∈ items.filterMap nameOf
  load : ∀ d ∈ expandItems [] items, ∀ it, defOf d = .ok (some it) → (∃ df ∈ l.prog.defs, DefOf s0 sf it df) ∨ FilterOf s0 sf it
  agg : ∀ d ∈ expandItems [] items, ∀ a, defOf d = .ok (some (.agg a)) → ∃ df ∈ l.prog.defs, AggOf s0 sf l.operators a df
  top : ∀ d ∈ expandItems [] items, ∀ a, defOf d = .ok (some (.top a)) → ∃ df ∈ l.prog.defs, TopOf s0 sf l.operators a df
  defs : ∀ d ∈ expandItems [] items, ∃ x, defOf d = .ok x
  orders : ∀ n o, sf.orders.find n = some o → ∃ cols op ts gs rs c, SrcItem.agg n cols op ts gs rs c ∈ items
  ops : ∀ f g op, l.operators[f]? = some op → u32 f = some g → ∀ X, S.ωhat g X = M.agg op (S.ι' g).1 (S.ι' g).2 X
  wins : ∀ p cols w a r, SrcItem.table false p cols w a r ∈ items → winOf ws (A.rel p) = winE w
  back : ∀ df ∈ l.prog.defs, ∃ n ∈ items.filterMap nameOf, sf.numbers.find n = some (Efc.Check.defName df)
  evRows : ∀ n p, Ev n → sf.numbers.find n = some p → ∃ w b, l.rels[p]? = some (.rows w b)
  cmps : ∀ op p, CmpIs sf op p → ∃ f, l.rels[p]? = some (.check f)
  tests : ∀ op p f g, CmpIs sf op p → l.rels[p]? = some (.check f) → u32 f = some g →
    ∀ a b, [a, b] ∈ S.test g ↔ M.fn (opFn op) [a, b] = Vals.of (.int 1)
  tabs : ∀ p cols a r, Efc.Core.Def.table p cols a r ∈ l.prog.defs → ∃ n cols' w a' r',
    SrcItem.table false n cols' w a' r' ∈ items ∧ sf.numbers.find n = some p

section
variable {T : Type} {Ev : String → Prop} {items : List SrcItem} {s0 : Load.St} {l : Efc.Core.Loaded}
  {table : ℕ → table.Table V T} {prog : engine.Program V} {kinds : List (eval.Relation V T)}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
variable (H : Made M S A Ev items s0 sf l table prog kinds ws)

/-- The names that clauses may read. -/
def Known (Ev : String → Prop) (items : List SrcItem) (n : String) : Prop := Ev n ∨ n ∈ items.filterMap nameOf

include H

theorem Made.ordered : Ord.Ordered (readback S l prog kinds ws tpv).prog.defs :=
  Ord.ordered_of_defns (fun _ => ∅) 0 _
    ((defsAre S (fun _ => []) table H.hok H.arity H.prog H.kinds (ws := ws) (tpv := tpv)).ordered (fun _ => ∅) 0)

theorem Made.def_eqn {Te : Paper.Tables S.voc} {τ : ℕ} {D C Sp : Set (REv S.voc)} {df : Efc.Core.Def} (h : df ∈ l.prog.defs) :
    ∃ dd, liftDef df = some dd ∧ XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩ (defName dd) =
      XEval (defBack S (winOf ws) dd) (XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩) Te τ := by
  obtain ⟨dd, h1, -, h3⟩ := def_in_readback S table H.hok H.arity H.prog H.kinds (ws := ws) (tpv := tpv) h
  exact ⟨dd, h1, Ord.interp_eqns Te τ _ H.ordered _ (defName dd, defBack S (winOf ws) dd)
    (List.mem_filterMap.2 ⟨_, h3, by rw [defName_back]; rfl⟩)⟩

theorem Made.test_eqn {Te : Paper.Tables S.voc} {τ : ℕ} {D C Sp : Set (REv S.voc)} {t : TestDef V} (h : t ∈ testsOf kinds) :
    XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩ t.1 =
      XEval (testBack S t) (XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩) Te τ := by
  obtain ⟨args, c₀, a', h1, -, -, -⟩ := test_core H.kinds h
  have hi : testBack S t ∈ (readback S l prog kinds ws tpv).prog.items := by
    show _ ∈ (Efc.Check.evalOrder l).filterMap (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val
    exact List.mem_append_left _ (List.mem_filterMap.2 ⟨t.1.val, (orderOk_of (passes H.hok).order).all _ (items_test h1),
      itemOf_test S table H.hok H.arity H.prog H.kinds _ h⟩)
  exact Ord.interp_eqns Te τ _ H.ordered _ (t.1, testBack S t) (List.mem_filterMap.2 ⟨_, hi, by rw [testName_back]; rfl⟩)

/-- A relation that is no definition has the rows of the events. -/
theorem Made.base_eqn {Te : Paper.Tables S.voc} {τ : ℕ} {D C Sp : Set (REv S.voc)} {p : ℕ} {q : U32} (hq : u32 p = some q)
    (h1 : ∀ df ∈ l.prog.defs, Efc.Check.defName df ≠ p) (h2 : ∀ a c, l.rels[p]? ≠ some (.test a c)) :
    XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩ q = {r | (q, r) ∈ (D \ Sp) ∪ C} := by
  rw [Ord.xinterp_fold]
  refine Ord.fold_outside Te τ _ _ q ?_
  rintro ⟨q', it⟩ he rfl
  rcases (defsAre S (fun _ => []) table H.hok H.arity H.prog H.kinds (ws := ws) (tpv := tpv)).sound _ he with
    ⟨d, hd, hn, -⟩ | ⟨t, ht, hn, -⟩
  · obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right (liftProgram_some H.prog).1 hd
    have h3 := (defLift hl).name
    have hn : defName d = q' := hn
    rw [hn] at h3
    exact h1 d₀ hd₀ ((u32_some h3).1.symm.trans (u32_some hq).1)
  · obtain ⟨args, c₀, a', h3, -, -, -⟩ := test_core H.kinds ht
    have hn : t.1 = q' := hn
    rw [hn, (u32_some hq).1] at h3
    exact h2 _ _ h3

theorem Made.num_inj {n n' : String} {p : ℕ} (h : sf.numbers.find n = some p) (h' : sf.numbers.find n' = some p) : n = n' := by
  have a := H.nums.ok.numName n p h
  have b := H.nums.ok.numName n' p h'
  rw [a] at b; exact Option.some.inj b

theorem Made.ev_eqn {Te : Paper.Tables S.voc} {τ : ℕ} {D C Sp : Set (REv S.voc)} {n : String} {p : ℕ} (he : Ev n)
    (hn : sf.numbers.find n = some p) :
    XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩ (A.rel n) = {r | (A.rel n, r) ∈ (D \ Sp) ∪ C} := by
  refine H.base_eqn (H.nums.agree.rel n p hn) (fun df hdf hp => ?_) (fun a c h => ?_)
  · obtain ⟨n', hn', hf⟩ := H.back df hdf
    rw [hp] at hf
    exact H.evs n he (H.num_inj hn hf ▸ hn')
  · obtain ⟨w, b, h'⟩ := H.evRows n p he hn
    rw [h'] at h; cases h

theorem Made.cmp_eqn {Te : Paper.Tables S.voc} {τ : ℕ} {D C Sp : Set (REv S.voc)} {op : Efc.EF.Cmp} {p : ℕ}
    (h : CmpIs sf op p) : XInterp (readback S l prog kinds ws tpv).prog ⟨Te, τ, D, C, Sp⟩ (A.cmp op) =
      {r | (A.cmp op, r) ∈ (D \ Sp) ∪ C} := by
  obtain ⟨f, hf⟩ := H.cmps op p h
  refine H.base_eqn (H.nums.agree.cmp op p h) (fun df hdf hp => ?_) (fun a c h => ?_)
  · have := (passes H.hok).names df hdf
    rw [hp] at this; unfold Efc.Check.width at this; rw [hf] at this; cases this
  · rw [hf] at h; cases h

end

/-! ### What the expanded clauses read -/

/-- The guards of the filter lets read only `Rd`. -/
def LetsRd (Rd : String → Prop) (lets : List (String × FLet)) : Prop :=
  ∀ q d, lets.lookup q = some d → ∀ κ ∈ d.guards, ∀ γ ∈ κ, GpRd Rd γ

theorem steps_reads {Rd : String → Prop} {lets : List (String × FLet)} (hL : LetsRd Rd lets) {given avoid : List String} :
    ∀ (parts : List (FE × Nat)) (ks : List (List GP)), (∀ κ ∈ ks, ∀ γ ∈ κ, GpRd Rd γ) →
    ∀ κ ∈ parts.foldl (expandStep lets given avoid) ks, ∀ γ ∈ κ, GpRd Rd γ
  | [], _, h => h
  | f :: parts, ks, h => by
    rw [List.foldl_cons]
    refine steps_reads hL parts _ ?_
    rcases expandStep_cases lets given avoid ks f with h1 | ⟨bound, pre, new, h1, h2⟩
    · rw [h1]; exact h
    · rw [h2]
      obtain ⟨q, ts, d, zs, -, h3, -, -, -, rfl⟩ := needed_some h1
      intro κ hκ γ hγ
      obtain ⟨κ1, hκ1, hκ⟩ := List.mem_flatMap.1 hκ
      obtain ⟨κ2, hκ2, rfl⟩ := List.mem_map.1 hκ
      rcases List.mem_append.1 hγ with hγ | hγ
      · exact h κ1 hκ1 γ hγ
      · obtain ⟨κ3, hκ3, rfl⟩ := List.mem_map.1 hκ2
        obtain ⟨γ', hγ', hi⟩ := List.mem_filterMap.1 hγ
        have := hL q d h3 κ3 hκ3 γ' hγ'
        cases γ' with
        | event p zs => simp only [instGP, Option.some.injEq] at hi; subst hi; exact this
        | eqConst x v =>
          simp only [instGP] at hi
          split at hi
          · cases hi; trivial
          · cases hi

theorem mem_ite_nil {α : Type} {P : Prop} [Decidable P] {l : List α} {x : α} (h : x ∈ (if P then [] else l)) : x ∈ l := by
  split at h
  · cases h
  · exact h

theorem expand_reads {Rd : String → Prop} {lets : List (String × FLet)} (hL : LetsRd Rd lets) {params others : List String}
    {c : EClause} (h : ∀ n ∈ reads c, Rd n) : (∀ κ ∈ (expand lets params others c).patterns, ∀ γ ∈ κ, GpRd Rd γ) ∧
      ∀ n ∈ reads (expand lets params others c), Rd n := by
  have h1 : ∀ κ ∈ (expand lets params others c).patterns, ∀ γ ∈ κ, GpRd Rd γ := by
    intro κ hκ
    unfold expand at hκ
    dsimp only at hκ
    refine steps_reads hL _ _ ?_ κ (mem_ite_nil hκ)
    intro κ hκ γ hγ
    split at hκ
    · rw [List.mem_singleton.1 hκ] at hγ; cases hγ
    · cases γ with
      | eqConst => trivial
      | event p zs => exact h p (mem_reads_guard hκ hγ)
  refine ⟨h1, fun n hn => ?_⟩
  rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨γ, hγ, hn⟩ := List.mem_filterMap.1 hn
    obtain ⟨κ, hκ, hγ⟩ := List.mem_flatten.1 hγ
    have := h1 κ hκ γ hγ
    cases γ with
    | event p zs => simp only [Option.some.injEq] at hn; subst hn; exact this
    | eqConst => cases hn
  · exact h n (List.mem_append_right _ hn)

theorem LetsRd.mono {Rd Rd' : String → Prop} {lets : List (String × FLet)} (h : LetsRd Rd lets) (h' : ∀ n, Rd n → Rd' n) :
    LetsRd Rd' lets := fun q d hq κ hκ γ hγ => by
  have := h q d hq κ hκ γ hγ
  cases γ with
  | event p => exact h' p this
  | eqConst => trivial

end EnfflashVerified.Gen.Ef.EfProof
