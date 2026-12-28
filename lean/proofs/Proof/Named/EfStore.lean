/-
  **The tables after a time-point, by names and by numbers** (`Made.store_rel`). The enforcer updates the tables one after the
  other; the interpretation does not change meanwhile (`interp_good`), so the order does not matter.
-/
import Proof.Named.EfRules
import EnfflashCore.Commit

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

/-! ### What `Draft.Saturate` does to the tables -/

section
variable {Voc : Draft.Vocabulary} (P : Draft.Program Voc.toNames)

/-- The tables after a time-point, when `T^○` was `TN`. -/
def commitN (T TN : Draft.Tables Voc) (τ : ℕ) (D C S : Set (Draft.REv Voc)) : Draft.Tables Voc :=
  let T := P.items.foldl (updTable P τ D C S) T
  P.items.foldl (putLagged (P.items.foldl (updNext P τ D C S T) TN)) T

theorem updNext_any (τ : ℕ) (D C S : Set (Draft.REv Voc)) (T : Draft.Tables Voc) (p : Voc.ℰ) : ∀ (its : List (Draft.Item Voc.toNames))
    (N N' : Draft.Tables Voc), (N p = N' p ∨ ∃ ℓ cols w c r, Draft.Item.table ℓ true p cols w c r ∈ its) →
    its.foldl (updNext P τ D C S T) N p = its.foldl (updNext P τ D C S T) N' p
  | [], _, _, h => h.elim id fun ⟨_, _, _, _, _, h⟩ => by cases h
  | it :: its, N, N', h => by
    classical
    rw [List.foldl_cons, List.foldl_cons]
    refine updNext_any τ D C S T p its _ _ ?_
    have hstep : N p = N' p → updNext P τ D C S T N it p = updNext P τ D C S T N' it p := fun e => by
      clear h
      cases it with
      | table ℓ lag q cols w c r =>
        cases lag with
        | false => exact e
        | true =>
          by_cases hq : p = q
          · subst hq; simp only [updNext, Function.update_self]
          · simp only [updNext, Function.update_of_ne hq]; exact e
      | _ => exact e
    rcases h with h | ⟨ℓ, cols, w, c, r, h⟩
    · exact .inl (hstep h)
    · rcases List.mem_cons.1 h with rfl | h
      · left; simp only [updNext, Function.update_self]
      · exact .inr ⟨ℓ, cols, w, c, r, h⟩

theorem putLagged_any {TN TN' : Draft.Tables Voc} : ∀ (its : List (Draft.Item Voc.toNames)) (T : Draft.Tables Voc),
    (∀ ℓ p cols w c r, Draft.Item.table ℓ true p cols w c r ∈ its → TN p = TN' p) →
    its.foldl (putLagged TN) T = its.foldl (putLagged TN') T
  | [], _, _ => rfl
  | it :: its, T, h => by
    rw [List.foldl_cons, List.foldl_cons, putLagged_any its _ fun ℓ p cols w c r hm => h ℓ p cols w c r (.tail _ hm)]
    congr 1
    cases it with
    | table ℓ lag q cols w c r =>
      cases lag with
      | false => rfl
      | true => simp only [putLagged, h _ _ _ _ _ _ (.head _)]
    | _ => rfl

/-- What `T^○` was does not matter. -/
theorem commitN_eq (X : Ext.XProgram Voc) (hX : X.prog = P) (T TN : Draft.Tables Voc) (τ : ℕ) (D C S : Set (Draft.REv Voc)) :
    commitN P T TN τ D C S = Ext.commit X T τ D C S := by
  subst hX
  exact putLagged_any _ _ fun ℓ p cols w c r hm => updNext_any _ _ _ _ _ _ p _ _ _ (.inr ⟨ℓ, cols, w, c, r, hm⟩)

/-- `Draft.Saturate`, with the names of its steps. -/
theorem saturate_eq (TP : ℕ → Set (Draft.REv Voc)) (last : Bool) (n : ℕ) (𝒮 : Draft.WorkingSet Voc) (TN : Draft.Tables Voc)
    (Ω : Set (Draft.Obligation Voc)) : Draft.Saturate P TP last n 𝒮 TN Ω =
      ((Draft.sections P.items none).foldlM (secN P last n 𝒮.T 𝒮.τ (𝒮.D ∪ TP n)) (Ω, 𝒮.C, 𝒮.S)).map
        fun x => (commitN P 𝒮.T TN 𝒮.τ (𝒮.D ∪ TP n) x.2.1 x.2.2, x.2.1, x.2.2, x.1) := by
  have h1 : ∀ C S, updTable P 𝒮.τ (𝒮.D ∪ TP n) C S = fun T (d : Draft.Item Voc.toNames) => match d with
      | .table _ false p cols _ a r =>
        let R := Draft.Interp P ⟨T, 𝒮.τ, 𝒮.D ∪ TP n, C, S⟩
        let xs := cols.map Draft.Col.var
        Function.update T p ((T p \ {e | ∃ c ∈ r, e.2 ∈ Draft.rows R c xs}) ∪ {e | e.1 = 𝒮.τ ∧ e.2 ∈ Draft.rows R a xs})
      | _ => T := fun C S => by
    funext T d
    cases d with
    | table _ b => cases b <;> rfl
    | _ => rfl
  have h2 : ∀ C S T, updNext P 𝒮.τ (𝒮.D ∪ TP n) C S T = fun TN (d : Draft.Item Voc.toNames) => match d with
      | .table _ true p cols _ c _ =>
        Function.update TN p {e : ℕ × List Voc.𝔻 | e.1 = 𝒮.τ ∧ e.2 ∈ Draft.rows (Draft.Interp P ⟨T, 𝒮.τ, 𝒮.D ∪ TP n, C, S⟩) c (cols.map Draft.Col.var)}
      | _ => TN := fun C S T => by
    funext TN d
    cases d with
    | table _ b => cases b <;> rfl
    | _ => rfl
  have h3 : ∀ TN, putLagged TN = fun T' (d : Draft.Item Voc.toNames) => match d with
      | .table _ true p _ _ _ _ => Function.update T' p (TN p)
      | _ => T' := fun TN => by
    funext T' d
    cases d with
    | table _ b => cases b <;> rfl
    | _ => rfl
  unfold Draft.Saturate commitN
  simp only [h1, h2, h3]
  rfl

end

variable {M : Meaning V} [NamesOf M] {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {T : Type} {Ev : String → Prop} {items : List SrcItem} {s0 : Load.St} {l : Efc.Core.Loaded}
  {table : ℕ → table.Table V T} {prog : engine.Program V} {kinds : List (eval.Relation V T)}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

/-! ### The tables by names and by numbers -/

/-- The tables by names and by numbers. -/
def TablesIs (S : Sem V) (A : EFNames V) (items : List SrcItem) (Ts : Tables V) (Te : Draft.Tables S.voc) : Prop :=
  ∀ lag p cols w a r, SrcItem.table lag p cols w a r ∈ items → Te (A.rel p) = Ts p

section
variable (H : Made M S A Ev items s0 sf l table prog kinds ws)
include H

omit H in
theorem in_withLets {d : SrcItem} (hd : d ∈ items) : ∃ lets, (lets, d) ∈ withLets [] items := by
  rw [← withLets_items [] items] at hd
  obtain ⟨⟨lets, d'⟩, h, rfl⟩ := List.mem_map.1 hd
  exact ⟨lets, h⟩

omit H in
theorem in_expandItems {d : SrcItem} {lets : List (String × FLet)} (h : (lets, d) ∈ withLets [] items) :
    expandItem lets d ∈ expandItems [] items := by
  rw [expandItems_eq]; exact List.mem_map.2 ⟨_, h, rfl⟩

/-- The table of the engine for a table of the file. -/
theorem Made.table_in {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv) {lag : Bool} {p : String}
    {cols : List (String × Efc.Ty)} {w : Option (ℕ × Option ℕ)} {a : EClause} {r : Option EClause}
    (hd : SrcItem.table lag p cols w a r ∈ items) :
    ∃ cols' w' cl rm, Draft.Item.table none lag (A.rel p) cols' w' cl rm ∈ X.prog.items ∧ (lag = false → winE w' = winE w) ∧
      ∀ {R : Rels V} {Re : Draft.Interpretation S.voc}, RelsN M S A sf sf.orders (Known Ev items) R Re →
        (∀ y ∈ withLets [] items, LetsOk M R y.1 ∧ LetsRd (Known Ev items) y.1) →
        Draft.rows (V := S.voc) Re cl (cols'.map Draft.Col.var) = Draft.rows (V := VE M) R (dc a) ((cols.map dcol).map Draft.Col.var) ∧
        (lag = false → {x | ∃ c ∈ rm, x ∈ Draft.rows (V := S.voc) Re c (cols'.map Draft.Col.var)} = {x | ∃ c ∈ r.map dc, x ∈ Draft.rows (V := VE M) R c ((cols.map dcol).map Draft.Col.var)}) := by
  subst hX
  obtain ⟨lets, hl⟩ := in_withLets hd
  have he := in_expandItems hl
  have hrc : ∀ c ∈ clausesOf (.table lag p cols w a r), ∀ n ∈ reads c, Known Ev items n := fun c hc n hn =>
    H.decl _ hd n (List.mem_flatMap.2 ⟨c, hc, hn⟩)
  rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
  swap; · exact h.elim
  obtain ⟨dd, hld, -, hin⟩ := def_in_readback S table H.hok H.arity H.prog H.kinds (ws := ws) (tpv := tpv) hdf
  cases df with
  | let_ => exact hof.elim
  | agg => exact hof.elim
  | lagged q' ks x y cc =>
    obtain ⟨rfl, hn, hcs, hcc, -, -, -⟩ := hof
    cases defLift hld with
    | lagged h1 h2 h3 h4 h5 =>
      rename_i q1 us x1 y1 cl
      rw [H.nums.agree.rel _ _ hn] at h1; cases h1
      simp only [defBack] at hin
      exact ⟨_, _, _, _, hin, by simp, fun hR hLs => ⟨H.rows_eq (hLs _ hl).1 (hLs _ hl).2 hR (H.full _ hd a (.head _)) (hrc a (.head _)) hcc h5 hcs h2, by simp⟩⟩
  | table q' ks cc rr =>
    obtain ⟨rfl, hn, hcs, hcc, -, hrm⟩ := hof
    cases defLift hld with
    | table h1 h2 h3 h4 =>
      rename_i q1 us cl r2
      rw [H.nums.agree.rel _ _ hn] at h1; cases h1
      simp only [defBack] at hin
      refine ⟨_, _, _, _, hin, fun _ => by rw [H.wins _ _ _ _ _ hd], fun hR hLs => ?_⟩
      obtain ⟨hL, hLr⟩ := hLs _ hl
      refine ⟨H.rows_eq hL hLr hR (H.full _ hd a (.head _)) (hrc a (.head _)) hcc h3 hcs h2, fun _ => ?_⟩
      cases r with
      | none =>
        cases rr with
        | some _ => exact hrm.elim
        | none =>
          simp only [liftOpt, Option.some.injEq] at h4; subst h4
          simp
      | some rc =>
        cases rr with
        | none => exact hrm.elim
        | some rr =>
          simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
          obtain ⟨rl, h5, rfl⟩ := h4
          have hm : rc ∈ clausesOf (.table false p cols w a (some rc)) := .tail _ (Option.mem_toList.2 rfl)
          have := H.rows_eq hL hLr hR (H.full _ hd rc hm) (hrc rc hm) hrm h5 hcs h2
          simp only [Option.map_some, this, Option.mem_def, Option.some.injEq, exists_eq_left']

/-- **The tables after a time-point are the same.** -/
theorem Made.store_rel {Ts TN : Draft.Tables (VE M)} {Te : Draft.Tables S.voc} {τ : ℕ} {D : Set (Fact V)} {De : Set (Draft.REv S.voc)}
    {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv) {Cs Ss : Set (Fact V)} {Ce Se : Set (Draft.REv S.voc)}
    (hT : TablesIs S A items Ts Te) (hD : EventsIs M S A Ev sf D De) (h1 : FactsIs S A Ev sf Cs Ce) (h2 : FactsIs S A Ev sf Ss Se) :
    TablesIs S A items (commitN (Voc := VE M) (prg M items) Ts TN τ D Cs Ss) (Ext.commit X Te τ De Ce Se) := by
  obtain ⟨hR, hLs⟩ := H.interp_same (τ := τ) hX hT hD h1 h2
  have hO : ∀ Te τ, Ordered ((defsOf X.prog).map fun d => itemDefn Te τ d.1 d.2) := by subst hX; exact H.ordered
  intro lag p cols w a r hd
  obtain ⟨cols', w', cl, rm, hin, -, hrows⟩ := H.table_in hX hd
  obtain ⟨r1, r2⟩ := hrows hR hLs
  let Xn : Ext.XProgram (VE M) := ⟨prg M items, fun _ => 0, fun _ _ _ => False, fun _ => ∅, fun _ => ∅⟩
  rw [commitN_eq (Voc := VE M) (prg M items) Xn rfl]
  have e1 := commit_spec (Voc := VE M) (prg M items) H.orderedN Xn rfl Ts τ D Cs Ss (p, di (.table lag p cols w a r))
    (defsOf_prg.2 ⟨_, hd, rfl, rfl⟩)
  have e2 := commit_spec (Voc := S.voc) X.prog hO X rfl Te τ De Ce Se (A.rel p, _) (mem_defs'.2 ⟨hin, rfl⟩)
  simp only at e1 e2
  rw [e1, e2]
  cases lag with
  | true =>
    show {x : ℕ × List V | x.1 = τ ∧ x.2 ∈ Draft.rows (V := S.voc) _ cl (cols'.map Draft.Col.var)} =
      {x : ℕ × List V | x.1 = τ ∧ x.2 ∈ Draft.rows (V := VE M) _ (dc a) ((cols.map dcol).map Draft.Col.var)}
    rw [r1]
  | false =>
    show updated (Te (A.rel p)) τ {x | ∃ c ∈ rm, x ∈ Draft.rows (V := S.voc) _ c (cols'.map Draft.Col.var)} (Draft.rows (V := S.voc) _ cl (cols'.map Draft.Col.var)) =
      updated (Ts p) τ {x | ∃ c ∈ r.map dc, x ∈ Draft.rows (V := VE M) _ c ((cols.map dcol).map Draft.Col.var)} (Draft.rows (V := VE M) _ (dc a) ((cols.map dcol).map Draft.Col.var))
    rw [r1, r2 rfl, hT _ _ _ _ _ _ hd]

end

end EnfflashVerified.Gen.Ef.EfProof
