/-
  **The rules by names and by numbers**: a rule does the same to the obligations and events of both (`Made.update_rel`), and so
  do a pass over a section, a section, and all sections (`Made.sections_rel`).
-/
import Proof.Named.EfSame
import Proof.Named.EfValidate
import Proof.ReadRules

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M] {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {T : Type} {Ev : String → Prop} {items : List SrcItem} {s0 : Load.St} {l : Efc.Core.Loaded}
  {table : ℕ → table.Table V T} {prog : engine.Program V} {kinds : List (eval.Relation V T)}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

/-! ### Events -/

/-- An event of the program, with a number. -/
def EvN (Ev : String → Prop) (sf : Load.St) (n : String) : Prop := Ev n ∧ ∃ p, sf.numbers.find n = some p

/-- The event `e` with its number. -/
def num (S : Sem V) (A : EFNames V) (e : Fact V) : Draft.REv S.voc := (A.rel e.1, e.2)

/-- `Ce` is `Cs` with numbers. -/
structure FactsIs (S : Sem V) (A : EFNames V) (Ev : String → Prop) (sf : Load.St) (Cs : Set (Fact V)) (Ce : Set (Draft.REv S.voc)) : Prop where
  ev : ∀ e ∈ Cs, EvN Ev sf e.1
  eq : Ce = num S A '' Cs

/-- The events of the log: `D` with numbers, and the comparisons. -/
structure EventsIs (M : Meaning V) (S : Sem V) (A : EFNames V) (Ev : String → Prop) (sf : Load.St) (D : Set (Fact V))
    (De : Set (Draft.REv S.voc)) : Prop where
  ev : ∀ n, EvN Ev sf n → ∀ r, (A.rel n, r) ∈ De ↔ (n, r) ∈ D
  cmp : ∀ op p, CmpIs sf op p → ∀ a b, (A.cmp op, [a, b]) ∈ De ↔ M.fn (opFn op) [a, b] = Vals.of (.int 1)

/-! ### Obligations -/

/-- What a time-point has done so far, by names: the obligations, and the events caused and suppressed. -/
abbrev ActsN (M : Meaning V) [NamesOf M] := Set (Draft.Obligation (VE M)) × Set (Draft.REv (VE M)) × Set (Draft.REv (VE M))

section
variable {Voc : Draft.Vocabulary}

/-- `Draft.Update`, on what a time-point has done so far. -/
def updN (P : Draft.Program Voc.toNames) (last : Bool) (n : ℕ) (T : Draft.Tables Voc) (τ : ℕ) (D : Set (Draft.REv Voc))
    (x : Set (Draft.Obligation Voc) × Set (Draft.REv Voc) × Set (Draft.REv Voc)) (r : Draft.Item Voc.toNames) :
    Set (Draft.Obligation Voc) × Set (Draft.REv Voc) × Set (Draft.REv Voc) :=
  Draft.Update P last n r x.1 ⟨T, τ, D, x.2.1, x.2.2⟩

/-- A section, by names. -/
noncomputable def secN (P : Draft.Program Voc.toNames) (last : Bool) (n : ℕ) (T : Draft.Tables Voc) (τ : ℕ) (D : Set (Draft.REv Voc))
    (x : Set (Draft.Obligation Voc) × Set (Draft.REv Voc) × Set (Draft.REv Voc)) (s : Draft.SecKind × List (Draft.Item Voc.toNames)) :
    Option (Set (Draft.Obligation Voc) × Set (Draft.REv Voc) × Set (Draft.REv Voc)) :=
  match s.1 with
  | .once => some (s.2.foldl (updN P last n T τ D) x)
  | .fixpoint => Draft.repeatUntilUnchanged (s.2.foldl (updN P last n T τ D)) x

/-- An effect takes place. -/
def nowN (α : Draft.Sign) (E : Set (Draft.REv Voc)) (x : Set (Draft.Obligation Voc) × Set (Draft.REv Voc) × Set (Draft.REv Voc)) :
    Set (Draft.Obligation Voc) × Set (Draft.REv Voc) × Set (Draft.REv Voc) :=
  match α with
  | .plus => (x.1, x.2.1 ∪ E, x.2.2)
  | .minus => (x.1, x.2.1, x.2.2 ∪ E)

theorem updN_rule (P : Draft.Program Voc.toNames) (last : Bool) (n : ℕ) (T : Draft.Tables Voc) (τ : ℕ) (D : Set (Draft.REv Voc))
    (x : Set (Draft.Obligation Voc) × Set (Draft.REv Voc) × Set (Draft.REv Voc)) (lb : Option Draft.Label) (α : Draft.Sign) (p : Voc.ℰ)
    (ts : List (Draft.Term Voc.toNames)) (delay next : Option ℕ) (c : Draft.Clause Voc.toNames) (φ : Draft.Filter Voc.toNames)
    {𝒱 : Set (Draft.Val Voc)} (h𝒱 : c.sem (Draft.Interp P ⟨T, τ, D, x.2.1, x.2.2⟩) ∅ = 𝒱) :
    updN P last n T τ D x (.rule lb α p ts delay next c φ) =
      match delay, next with
      | some N, _ => if last = true ∧ N = 0 then nowN α {e | ∃ v ∈ 𝒱, ∃ a, Draft.evalList? v ts = some a ∧ e = (p, a)} x
          else (x.1 ∪ {o | ∃ v ∈ 𝒱, ∃ a, Draft.evalList? v ts = some a ∧ o = ⟨(p, a), α, φ, v, (.ts, τ + N)⟩}, x.2)
      | none, some N => (x.1 ∪ {o | ∃ v ∈ 𝒱, ∃ a, Draft.evalList? v ts = some a ∧ o = ⟨(p, a), α, φ, v, (.tp, n + N)⟩}, x.2)
      | none, none => nowN α {e | ∃ v ∈ 𝒱, ∃ a, Draft.evalList? v ts = some a ∧ e = (p, a)} x := by
  subst h𝒱
  cases delay <;> cases next <;> cases α <;> rfl

end

/-- The obligation `o` by names and `e` by numbers are the same one. -/
structure DutyIs (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (X : Ext.XProgram S.voc) (o : Draft.Obligation (VE M)) (e : Ext.Duty S.voc × (Draft.DKind × ℕ)) : Prop where
  ev : EvN Ev sf o.e.1
  event : e.1.event = num S A o.e
  sign : e.1.sign = o.sign
  due : e.2 = o.due
  excuse : ∃ φ : FE, o.validate = df φ ∧ (∀ Rs Re, RelsN M S A sf sf.orders (Known Ev items) Rs Re →
    (X.applies e.1.excuse Re e.1.val ↔ ¬ HoldsFrom Rs o.val φ)) ∧ ∀ n, o.due = (.tp, n) → φ = .bool true

structure DutiesIs (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (X : Ext.XProgram S.voc) (Ωs : Set (Draft.Obligation (VE M))) (Ωe : Ext.Duties S.voc) : Prop where
  fwd : ∀ o ∈ Ωs, ∃ e ∈ Ωe, DutyIs M S A Ev items sf X o e
  bwd : ∀ e ∈ Ωe, ∃ o ∈ Ωs, DutyIs M S A Ev items sf X o e

structure ActsIs (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (X : Ext.XProgram S.voc) (x : ActsN M) (y : Ext.Acts S.voc) : Prop where
  duties : DutiesIs M S A Ev items sf X x.1 y.1
  caused : FactsIs S A Ev sf x.2.1 y.2.1
  suppressed : FactsIs S A Ev sf x.2.2 y.2.2

/-! ### Rules -/

/-- The rule `it` of the engine is the rule `d` of the file. -/
inductive RuleIn (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (X : Ext.XProgram S.voc) : SrcItem → Draft.Item S.voc.toNames → Prop
  | mk {cause : Bool} {p : String} {ts : List TE} {delay next : Option ℕ} {c : EClause} {φ : FE} {lb : Option Draft.Label}
      {cts : List Efc.Core.Term} {ets : eval.Terms V} {lets : List (String × FLet)} {cc : Core.Clause} {cl : eval.Clause V}
      (hp : EvN Ev sf p) (hts : TermIs.TermsIs sf (tes ts) cts) (hl : liftTerms cts = some ets)
      (hlets : (lets, SrcItem.rule cause p ts delay next c φ) ∈ withLets [] items)
      (hc : ClauseIs' sf sf.orders [] (expand lets [] (tesVars ts ++ feVars φ) c) cc) (hcl : liftClause cc = some cl)
      (hrd : ∀ n ∈ reads c, Known Ev items n)
      (hall : ∀ x ∈ feVars φ, (∀ κ ∈ (expand lets [] (tesVars ts ++ feVars φ) c).patterns, x ∈ κ.flatMap gpVars) ∨
        ∀ κ ∈ (expand lets [] (tesVars ts ++ feVars φ) c).patterns, x ∉ κ.flatMap gpVars)
      (hx : ∀ Rs Re w, RelsN M S A sf sf.orders (Known Ev items) Rs Re → Numd sf w →
        (∀ x ∈ feVars φ, x ∈ (expand lets [] (tesVars ts ++ feVars φ) c).patterns.flatMap (·.flatMap gpVars) →
          (EfProof.back (M := M) A sf w x).isSome) →
        (∀ x, (EfProof.back (M := M) A sf w x).isSome → x ∈ (expand lets [] (tesVars ts ++ feVars φ) c).patterns.flatMap (·.flatMap gpVars) ∨
          x ∈ feVars (expand lets [] (tesVars ts ++ feVars φ) c).filter) →
        (X.applies (X.excuse (.rule lb (signOf cause) (A.rel p) (Terms.abs S ets) delay next (clauseBack S cl) .tt)) Re w ↔
          ¬ HoldsFrom Rs (EfProof.back (M := M) A sf w) φ))
      (hnext : delay = none → next ≠ none → φ = .bool true) :
      RuleIn M S A Ev items sf X (.rule cause p ts delay next c φ)
        (.rule lb (signOf cause) (A.rel p) (Terms.abs S ets) delay next (clauseBack S cl) .tt)

section
variable (H : Made M S A Ev items s0 sf l table prog kinds ws)
include H

theorem Made.rel_inj {n n' : String} (h : EvN Ev sf n) (h' : EvN Ev sf n') (he : A.rel n = A.rel n') : n = n' := by
  obtain ⟨-, p, hp⟩ := h
  obtain ⟨-, p', hp'⟩ := h'
  have a := (u32_some (H.nums.agree.rel n p hp)).1
  have b := (u32_some (H.nums.agree.rel n' p' hp')).1
  rw [he, b] at a
  subst a
  exact H.num_inj hp hp'

theorem Made.fact_mem {Cs : Set (Fact V)} {Ce : Set (Draft.REv S.voc)} (h : FactsIs S A Ev sf Cs Ce) {n : String} (hn : EvN Ev sf n)
    (r : List V) : (A.rel n, r) ∈ Ce ↔ (n, r) ∈ Cs := by
  rw [h.eq]
  constructor
  · rintro ⟨⟨n', r'⟩, h1, h2⟩
    simp only [num, Prod.mk.injEq] at h2
    obtain ⟨h2, rfl⟩ := h2
    rwa [← H.rel_inj (h.ev _ h1) hn h2]
  · intro h1; exact ⟨_, h1, rfl⟩

theorem Made.cmp_ne {op : Efc.EF.Cmp} {p : ℕ} (h : CmpIs sf op p) {n : String} (hn : EvN Ev sf n) : A.cmp op ≠ A.rel n := by
  intro he
  obtain ⟨he', q, hq⟩ := hn
  have a := (u32_some (H.nums.agree.rel n q hq)).1
  have b := (u32_some (H.nums.agree.cmp op p h)).1
  rw [← he, b] at a; subst a
  obtain ⟨w, b, h1⟩ := H.evRows n _ he' hq
  obtain ⟨f, h2⟩ := H.cmps op _ h
  rw [h1] at h2; cases h2

theorem Made.fact_cmp {Cs : Set (Fact V)} {Ce : Set (Draft.REv S.voc)} (h : FactsIs S A Ev sf Cs Ce) {op : Efc.EF.Cmp} {p : ℕ}
    (hc : CmpIs sf op p) (r : List V) : (A.cmp op, r) ∉ Ce := by
  rw [h.eq]
  rintro ⟨e, h1, h2⟩
  simp only [num, Prod.mk.injEq] at h2
  exact H.cmp_ne hc (h.ev _ h1) h2.1.symm

theorem Made.fact_inj {Cs Cs' : Set (Fact V)} {Ce : Set (Draft.REv S.voc)} (h : FactsIs S A Ev sf Cs Ce) (h' : FactsIs S A Ev sf Cs' Ce) :
    Cs = Cs' := by
  ext ⟨n, r⟩
  constructor
  · intro h1; exact (H.fact_mem h' (h.ev _ h1) r).1 ((H.fact_mem h (h.ev _ h1) r).2 h1)
  · intro h1; exact (H.fact_mem h (h'.ev _ h1) r).1 ((H.fact_mem h' (h'.ev _ h1) r).2 h1)

omit H in
theorem FactsIs.union {Cs Cs' : Set (Fact V)} {Ce Ce' : Set (Draft.REv S.voc)} (h : FactsIs S A Ev sf Cs Ce) (h' : FactsIs S A Ev sf Cs' Ce') :
    FactsIs S A Ev sf (Cs ∪ Cs') (Ce ∪ Ce') :=
  ⟨fun e he => he.elim (h.ev e) (h'.ev e), by rw [h.eq, h'.eq, Set.image_union]⟩

/-- The interpretations of a time-point are the same, for the same events. -/
theorem Made.interp_same {Ts : Draft.Tables (VE M)} {Te : Draft.Tables S.voc} {τ : ℕ} {D : Set (Fact V)} {De : Set (Draft.REv S.voc)}
    {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv) {Cs Ss : Set (Fact V)} {Ce Se : Set (Draft.REv S.voc)}
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → Te (A.rel p) = Ts p) (hD : EventsIs M S A Ev sf D De)
    (h1 : FactsIs S A Ev sf Cs Ce) (h2 : FactsIs S A Ev sf Ss Se) :
    RelsN M S A sf sf.orders (Known Ev items) (Draft.Interp (V := VE M) (prg M items) ⟨Ts, τ, D, Cs, Ss⟩)
        (Draft.Interp (V := S.voc) X.prog ⟨Te, τ, De, Ce, Se⟩) ∧
      ∀ y ∈ withLets [] items, LetsOk M (Draft.Interp (V := VE M) (prg M items) ⟨Ts, τ, D, Cs, Ss⟩) y.1 ∧ LetsRd (Known Ev items) y.1 := by
  subst hX
  refine H.interp_rel (𝒮n := ⟨Ts, τ, D, Cs, Ss⟩) (𝒮e := ⟨Te, τ, De, Ce, Se⟩) (tpv := tpv) rfl hT (fun n p hn hp r => ?_) fun op p hc a b => ?_
  · have hN : EvN Ev sf n := ⟨hn, p, hp⟩
    simp only [Set.mem_union, Set.mem_diff, hD.ev n hN r, H.fact_mem h1 hN r, H.fact_mem h2 hN r]
  · simp only [Set.mem_union, Set.mem_diff, H.fact_cmp h1 hc, H.fact_cmp h2 hc, not_false_iff, and_true, or_false,
      hD.cmp op p hc a b]

/-- The valuations of a trigger, by names and by numbers. -/
theorem Made.trigger_rel {R : Rels V} {Re : Draft.Interpretation S.voc} (hR : RelsN M S A sf sf.orders (Known Ev items) R Re)
    {lets : List (String × FLet)} (hL : LetsOk M R lets) (hLr : LetsRd (Known Ev items) lets) {c : EClause} {others : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hrd : ∀ n ∈ reads c, Known Ev items n)
    (hc : ClauseIs' sf sf.orders [] (expand lets [] others c) cc) (hcl : liftClause cc = some cl) :
    (∀ v ∈ clause M R ∅ c, ∃ w ∈ (clauseBack S cl).sem (V := S.voc) Re ∅, Numd sf w ∧ EfProof.back (M := M) A sf w ∈ clause M R ∅ (expand lets [] others c) ∧
      ∀ x ∈ others, v x = EfProof.back A sf w x) ∧
    ∀ w ∈ (clauseBack S cl).sem (V := S.voc) Re ∅, Numd sf w ∧ EfProof.back (M := M) A sf w ∈ clause M R ∅ (expand lets [] others c) ∧
      ∃ v ∈ clause M R ∅ c, ∀ x ∈ others, v x = EfProof.back A sf w x := by
  have hr := (expand_reads hLr (params := []) (others := others) hrd).2
  constructor
  · intro v hv
    rw [empty_params] at hv
    obtain ⟨u, hu, -, ha⟩ := expand_up' (others := others) hL hv
    rw [← empty_params] at hu
    obtain ⟨w, hw, hn, rfl⟩ := clause_ex H.nums hR hr hc hcl numsOf_nil (empty_params ▸ hu)
    exact ⟨w, hw, hn, hu, fun x hx => ha x (by simp [hx])⟩
  · intro w hw
    obtain ⟨hn, hu'⟩ := (clause_num (M := M) H.nums hR hr hc hcl numsOf_nil w).1 hw
    have hu := hu'
    rw [← empty_params] at hu
    obtain ⟨v, hv, -, ha⟩ := expand_down hu'
    rw [← empty_params] at hv
    exact ⟨hn, hu, v, hv, fun x hx => ha x (by simp [hx])⟩

omit H in
/-- The variables of a valuation of a clause are those of its guards and its filter. -/
theorem clause_names {R : Rels V} {c : EClause} {v : Vl M} (h : v ∈ clause M R ∅ c) :
    ∀ x, (v x).isSome → x ∈ c.patterns.flatMap (·.flatMap gpVars) ∨ x ∈ feVars c.filter := by
  intro x hx
  obtain ⟨κ, hκ, -, hdom⟩ := h.1
  rcases (Set.ext_iff.1 hdom x).1 hx with (h1 | h1) | ⟨γ, hγ, h1⟩
  · exact h1.elim
  · exact .inr h1
  · split at hκ
    · rw [List.mem_singleton.1 hκ] at hγ; cases hγ
    · exact .inl (List.mem_flatMap.2 ⟨κ, hκ, List.mem_flatMap.2 ⟨γ, hγ, h1⟩⟩)

/-- **A rule does the same by names and by numbers.** -/
theorem Made.update_rel {Ts : Draft.Tables (VE M)} {Te : Draft.Tables S.voc} {τ n : ℕ} {last : Bool} {D : Set (Fact V)} {De : Set (Draft.REv S.voc)}
    {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv)
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → Te (A.rel p) = Ts p) (hD : EventsIs M S A Ev sf D De)
    {d : SrcItem} {it : Draft.Item S.voc.toNames} (hd : RuleIn M S A Ev items sf X d it) {x : ActsN M} {y : Ext.Acts S.voc}
    (h : ActsIs M S A Ev items sf X x y) :
    ActsIs M S A Ev items sf X (updN (prg M items) last n Ts τ D x (di d)) (Ext.Update X last n Te τ De it y) := by
  obtain ⟨hR, hLs⟩ := H.interp_same (τ := τ) hX hT hD h.caused h.suppressed
  cases hd with
  | mk hp hts hl hlets hc hcl hrd hall hx hnext =>
    rename_i cause p ts delay next c φ lb cts ets lets cc cl
    obtain ⟨hL, hLr⟩ := hLs _ hlets
    obtain ⟨k1, k2⟩ := H.trigger_rel hR hL hLr hrd hc hcl
    have hF : Full c := by
      have hm := List.mem_map_of_mem (f := (·.2)) hlets
      rw [withLets_items] at hm
      exact H.full _ hm c (.head _)
    set R := Draft.Interp (V := VE M) (prg M items) ⟨Ts, τ, D, x.2.1, x.2.2⟩ with hRd
    set Re := Draft.Interp (V := S.voc) X.prog ⟨Te, τ, De, y.2.1, y.2.2⟩
    -- the events
    have hval : ∀ (w : Draft.Val S.voc) (v : Vl M), (∀ x ∈ tesVars ts ++ feVars φ, v x = EfProof.back A sf w x) →
        Draft.evalList? (V := S.voc) w (Terms.abs S ets) = value v ts := fun w v ha => by
      rw [evals_num (M := M) H.nums w hts hl]
      exact (value_congr ts fun x hx => ha x (by simp [hx])).symm
    have hA : FactsIs S A Ev sf {e | ∃ v ∈ clause M R ∅ c, ∃ r, value v ts = some r ∧ e = (p, r)}
        {e | ∃ v ∈ (clauseBack S cl).sem (V := S.voc) Re ∅, ∃ a, Draft.evalList? (V := S.voc) v (Terms.abs S ets) = some a ∧ e = (A.rel p, a)} := by
      refine ⟨?_, ?_⟩
      · rintro e ⟨v, -, r, -, rfl⟩; exact hp
      · ext e
        constructor
        · rintro ⟨w, hw, a, ha, rfl⟩
          obtain ⟨-, -, v, hv, hvw⟩ := k2 w hw
          exact ⟨(p, a), ⟨v, hv, a, by rw [← hval w v hvw]; exact ha, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨v, hv, r, hr, rfl⟩, rfl⟩
          obtain ⟨w, hw, -, -, hvw⟩ := k1 v hv
          exact ⟨w, hw, r, by rw [hval w v hvw]; exact hr, rfl⟩
    have hnow : ActsIs M S A Ev items sf X
        (nowN (Voc := VE M) (if cause then .plus else .minus) {e | ∃ v ∈ clause M R ∅ c, ∃ r, value v ts = some r ∧ e = (p, r)} x)
        (Ext.happen (signOf cause) {e | ∃ v ∈ (clauseBack S cl).sem (V := S.voc) Re ∅, ∃ a, Draft.evalList? (V := S.voc) v (Terms.abs S ets) = some a ∧
          e = (A.rel p, a)} y) := by
      cases cause
      · exact ⟨h.duties, h.caused, h.suppressed.union hA⟩
      · exact ⟨h.duties, h.caused.union hA, h.suppressed⟩
    -- the obligations
    have hduty : ∀ (k : Draft.DKind × ℕ), (∀ m, k = (.tp, m) → φ = .bool true) → ∀ v w a, w ∈ (clauseBack S cl).sem (V := S.voc) Re ∅ → Numd sf w →
        EfProof.back (M := M) A sf w ∈ clause M R ∅ (expand lets [] (tesVars ts ++ feVars φ) c) →
        (∀ x ∈ tesVars ts ++ feVars φ, v x = EfProof.back A sf w x) →
        DutyIs M S A Ev items sf X ⟨(p, a), if cause then .plus else .minus, df φ, v, k⟩ (⟨(A.rel p, a), signOf cause,
          X.excuse (.rule lb (signOf cause) (A.rel p) (Terms.abs S ets) delay next (clauseBack S cl) .tt), w⟩, k) := by
      intro k hk v w a hw hn hb ha
      refine ⟨hp, rfl, by cases cause <;> rfl, rfl, φ, rfl, fun Rs Re' hRR => ?_, hk⟩
      rw [holdsFrom_congr (w := EfProof.back A sf w) fun x hx => ha x (by simp [hx])]
      refine hx Rs Re' w hRR hn (fun x hx1 hx2 => ?_) (clause_names hb)
      obtain ⟨κ, hκ, -, hdom⟩ := hb.1
      obtain ⟨κ0, hκ0, hx0⟩ := List.mem_flatMap.1 hx2
      have hne : (expand lets [] (tesVars ts ++ feVars φ) c).patterns ≠ [] := List.ne_nil_of_mem hκ0
      rw [if_neg (by simpa using hne)] at hκ
      rcases hall x hx1 with h1 | h1
      · obtain ⟨γ, hγ, hxγ⟩ := List.mem_flatMap.1 (h1 κ hκ)
        exact (Set.ext_iff.1 hdom x).2 (.inr ⟨γ, hγ, hxγ⟩)
      · exact absurd hx0 (h1 κ0 hκ0)
    have hlater : ∀ (k : Draft.DKind × ℕ), (∀ m, k = (.tp, m) → φ = .bool true) → ActsIs M S A Ev items sf X
        (x.1 ∪ {o | ∃ v ∈ clause M R ∅ c, ∃ r, value v ts = some r ∧ o = ⟨(p, r), if cause then .plus else .minus, df φ, v, k⟩}, x.2)
        (y.1 ∪ {o | ∃ d ∈ {o : Ext.Duty S.voc | ∃ v ∈ (clauseBack S cl).sem (V := S.voc) Re ∅, ∃ a, Draft.evalList? (V := S.voc) v (Terms.abs S ets) = some a ∧
          o = ⟨(A.rel p, a), signOf cause, X.excuse (.rule lb (signOf cause) (A.rel p) (Terms.abs S ets) delay next (clauseBack S cl) .tt), v⟩},
            o = (d, k)}, y.2) := by
      intro k hk
      refine ⟨⟨?_, ?_⟩, h.caused, h.suppressed⟩
      · rintro o (ho | ⟨v, hv, r, hr, rfl⟩)
        · obtain ⟨e, he, hoe⟩ := h.duties.fwd o ho; exact ⟨e, .inl he, hoe⟩
        · obtain ⟨w, hw, hn, hb, hvw⟩ := k1 v hv
          exact ⟨_, .inr ⟨_, ⟨w, hw, r, by rw [hval w v hvw]; exact hr, rfl⟩, rfl⟩, hduty k hk v w r hw hn hb hvw⟩
      · rintro e (he | ⟨_, ⟨w, hw, a, ha, rfl⟩, rfl⟩)
        · obtain ⟨o, ho, hoe⟩ := h.duties.bwd e he; exact ⟨o, .inl ho, hoe⟩
        · obtain ⟨hn, hb, v, hv, hvw⟩ := k2 w hw
          exact ⟨_, .inr ⟨v, hv, a, by rw [← hval w v hvw]; exact ha, rfl⟩, hduty k hk v w a hw hn hb hvw⟩
    show ActsIs M S A Ev items sf X (updN (Voc := VE M) (prg M items) last n Ts τ D x
      (.rule none (if cause then .plus else .minus) p (ts.map dt) delay next (dc c) (df φ))) _
    rw [updN_rule (Voc := VE M) (prg M items) last n Ts τ D x none _ p (ts.map dt) delay next (dc c) (df φ) (clause_dc R ∅ hF)]
    cases delay with
    | some N =>
      by_cases hN : last = true ∧ N = 0
      · simp only [Ext.Update, if_pos hN]; exact hnow
      · simp only [Ext.Update, if_neg hN]; exact hlater (.ts, τ + N) (fun m hm => by cases hm)
    | none =>
      cases next with
      | some N => exact hlater (.tp, n + N) fun _ _ => hnext rfl (by simp)
      | none => exact hnow

end

/-! ### Passes -/

section
variable {Voc : Draft.Vocabulary} (P : Draft.Program Voc.toNames)

/-- What a rule adds to the obligations, and what it does to the events, do not depend on the obligations. -/
theorem updN_duties (last : Bool) (n : ℕ) (T : Draft.Tables Voc) (τ : ℕ) (D : Set (Draft.REv Voc)) (r : Draft.Item Voc.toNames)
    (E : Set (Draft.REv Voc) × Set (Draft.REv Voc)) :
    ∃ (N : Set (Draft.Obligation Voc)) (E' : _), ∀ Ω, updN P last n T τ D (Ω, E) r = (Ω ∪ N, E') := by
  cases r with
  | rule lb α p ts delay next c φ =>
    simp only [updN_rule P last n T τ D _ lb α p ts delay next c φ rfl]
    cases delay with
    | some N =>
      by_cases hN : last = true ∧ N = 0
      · simp only [if_pos hN]
        cases α
        · exact ⟨∅, _, fun Ω => by simp only [nowN, Set.union_empty]; rfl⟩
        · exact ⟨∅, _, fun Ω => by simp only [nowN, Set.union_empty]; rfl⟩
      · simp only [if_neg hN]
        exact ⟨_, _, fun Ω => rfl⟩
    | none =>
      cases next with
      | some N => exact ⟨_, _, fun Ω => rfl⟩
      | none =>
        cases α
        · exact ⟨∅, _, fun Ω => by simp only [nowN, Set.union_empty]; rfl⟩
        · exact ⟨∅, _, fun Ω => by simp only [nowN, Set.union_empty]; rfl⟩
  | table => exact ⟨∅, E, fun Ω => by rw [Set.union_empty]; rfl⟩
  | let_ => exact ⟨∅, E, fun Ω => by rw [Set.union_empty]; rfl⟩
  | agg => exact ⟨∅, E, fun Ω => by rw [Set.union_empty]; rfl⟩
  | sec => exact ⟨∅, E, fun Ω => by rw [Set.union_empty]; rfl⟩

theorem passN_duties (last : Bool) (n : ℕ) (T : Draft.Tables Voc) (τ : ℕ) (D : Set (Draft.REv Voc)) : ∀ (rs : List (Draft.Item Voc.toNames))
    (E : Set (Draft.REv Voc) × Set (Draft.REv Voc)),
    ∃ (N : Set (Draft.Obligation Voc)) (E' : _), ∀ Ω, rs.foldl (updN P last n T τ D) (Ω, E) = (Ω ∪ N, E')
  | [], E => ⟨∅, E, fun Ω => by simp⟩
  | r :: rs, E => by
    obtain ⟨N1, E1, h1⟩ := updN_duties P last n T τ D r E
    obtain ⟨N2, E2, h2⟩ := passN_duties last n T τ D rs E1
    exact ⟨N1 ∪ N2, E2, fun Ω => by rw [List.foldl_cons, h1, h2, Set.union_assoc]⟩

theorem passN_stable (last : Bool) (n : ℕ) (T : Draft.Tables Voc) (τ : ℕ) (D : Set (Draft.REv Voc)) (rs : List (Draft.Item Voc.toNames))
    (x : Set (Draft.Obligation Voc) × Set (Draft.REv Voc) × Set (Draft.REv Voc)) (h : (rs.foldl (updN P last n T τ D) x).2 = x.2) :
    rs.foldl (updN P last n T τ D) (rs.foldl (updN P last n T τ D) x) = rs.foldl (updN P last n T τ D) x := by
  obtain ⟨Ω, E⟩ := x
  obtain ⟨N, E', hN⟩ := passN_duties P last n T τ D rs E
  rw [hN] at h ⊢
  have h : E' = E := h
  subst h
  rw [hN, Set.union_assoc, Set.union_self]

end

/-! ### Repetition -/

theorem stays {α : Type} {f : α → α} {x : α} {k : ℕ} (h : f^[k + 1] x = f^[k] x) : ∀ j, f^[k + j] x = f^[k] x
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', stays h j]
    exact (Function.iterate_succ_apply' f k x).symm.trans h

/-- Two repetitions are related if the steps are, and each stops when the part `s` (or `t`) is unchanged. -/
theorem repeat_rel {α β γ δ : Type} (Rl : α → β → Prop) {f : α → α} {g : β → β} (s : α → γ) (t : β → δ)
    (hfg : ∀ x y, Rl x y → Rl (f x) (g y))
    (hst : ∀ x y x' y', Rl x y → Rl x' y' → (s x = s x' ↔ t y = t y'))
    (hf : ∀ x, s (f x) = s x → f (f x) = f x) (hg : ∀ y, t (g y) = t y → g (g y) = g y) {x : α} {y : β} (h : Rl x y) :
    Option.Rel Rl (Draft.repeatUntilUnchanged f x) (Draft.repeatUntilUnchanged g y) := by
  classical
  have hk : ∀ k, Rl (f^[k] x) (g^[k] y) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hfg _ _ ih
  have hiff : (∃ k, f^[k + 1] x = f^[k] x) ↔ ∃ k, g^[k + 1] y = g^[k] y := by
    constructor
    · rintro ⟨k, h1⟩
      have h2 := (hst _ _ _ _ (hk (k + 1)) (hk k)).1 (by rw [h1])
      rw [Function.iterate_succ_apply'] at h2
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hg _ h2
    · rintro ⟨k, h1⟩
      have h2 := (hst _ _ _ _ (hk (k + 1)) (hk k)).2 (by rw [h1])
      rw [Function.iterate_succ_apply'] at h2
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hf _ h2
  unfold Draft.repeatUntilUnchanged
  by_cases hs : ∃ k, f^[k + 1] x = f^[k] x
  · have he := hiff.1 hs
    rw [dif_pos hs, dif_pos he]
    refine .some ?_
    have a := stays (Nat.find_spec hs) (Nat.find he + 1)
    have b := stays (Nat.find_spec he) (Nat.find hs + 1)
    rw [Nat.find_spec hs, Nat.find_spec he, ← a, ← b, show Nat.find he + (Nat.find hs + 1) = Nat.find hs + (Nat.find he + 1) by omega]
    exact hk _
  · rw [dif_neg hs, dif_neg fun he => hs (hiff.2 he)]
    exact .none

section
variable (H : Made M S A Ev items s0 sf l table prog kinds ws)
include H

theorem Made.pass_rel {Ts : Draft.Tables (VE M)} {Te : Draft.Tables S.voc} {τ n : ℕ} {last : Bool} {D : Set (Fact V)} {De : Set (Draft.REv S.voc)}
    {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv)
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → Te (A.rel p) = Ts p) (hD : EventsIs M S A Ev sf D De) :
    ∀ {rs : List SrcItem} {rs' : List (Draft.Item S.voc.toNames)}, List.Forall₂ (RuleIn M S A Ev items sf X) rs rs' →
      ∀ (x : ActsN M) (y : Ext.Acts S.voc), ActsIs M S A Ev items sf X x y →
      ActsIs M S A Ev items sf X ((rs.map di).foldl (updN (prg M items) last n Ts τ D) x) (Ext.pass X last n rs' Te τ De y) := by
  intro rs rs' hrs
  induction hrs with
  | nil => exact fun x y h => h
  | cons h1 _ ih =>
    intro x y h
    have h3 := H.update_rel (τ := τ) (n := n) (last := last) hX hT hD h1 h
    rw [List.map_cons, List.foldl_cons]
    exact ih _ _ h3

theorem Made.acts_same {X : Ext.XProgram S.voc} {x x' : ActsN M} {y y' : Ext.Acts S.voc} (h : ActsIs M S A Ev items sf X x y)
    (h' : ActsIs M S A Ev items sf X x' y') : x.2 = x'.2 ↔ y.2 = y'.2 := by
  constructor
  · intro he
    refine Prod.ext ?_ ?_
    · rw [h.caused.eq, h'.caused.eq, he]
    · rw [h.suppressed.eq, h'.suppressed.eq, he]
  · intro he
    exact Prod.ext (H.fact_inj h.caused (he ▸ h'.caused)) (H.fact_inj h.suppressed (he ▸ h'.suppressed))

/-- A section of the file and one of the engine. -/
def SecIn (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (X : Ext.XProgram S.voc) (s : Draft.SecKind × List (Draft.Item (VE M).toNames)) (s' : Draft.SecKind × List (Draft.Item S.voc.toNames)) : Prop :=
  s'.1 = s.1 ∧ ∃ rs, s.2 = rs.map di ∧ List.Forall₂ (RuleIn M S A Ev items sf X) rs s'.2

omit H in
theorem rel_bind {α β γ δ : Type*} {Rl : α → β → Prop} {Rl' : γ → δ → Prop} {a : Option α} {b : Option β} {f : α → Option γ} {g : β → Option δ}
    (h : Option.Rel Rl a b) (hf : ∀ x y, Rl x y → Option.Rel Rl' (f x) (g y)) : Option.Rel Rl' (a.bind f) (b.bind g) := by
  cases h with
  | none => exact .none
  | some h => exact hf _ _ h

/-- **The sections do the same by names and by numbers.** -/
theorem Made.sections_rel {Ts : Draft.Tables (VE M)} {Te : Draft.Tables S.voc} {τ n : ℕ} {last : Bool} {D : Set (Fact V)} {De : Set (Draft.REv S.voc)}
    {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv)
    (hT : ∀ l p cols w a r, SrcItem.table l p cols w a r ∈ items → Te (A.rel p) = Ts p) (hD : EventsIs M S A Ev sf D De) :
    ∀ {ss : List (Draft.SecKind × List (Draft.Item (VE M).toNames))} {ss' : List (Draft.SecKind × List (Draft.Item S.voc.toNames))},
      List.Forall₂ (SecIn M S A Ev items sf X) ss ss' →
      ∀ {x : ActsN M} {y : Ext.Acts S.voc}, ActsIs M S A Ev items sf X x y →
      Option.Rel (ActsIs M S A Ev items sf X)
        (ss.foldlM (secN (Voc := VE M) (prg M items) last n Ts τ D) x)
        (Ext.runSections X last n Te τ De ss' y)
  | [], [], _, _, _, h => .some h
  | (k, rs) :: ss, (k', rs') :: ss', .cons ⟨h1, rs0, h0, h2⟩ h3, x, y, h => by
    simp only at h0 h1; subst h0; subst h1
    have hp : ∀ x y, ActsIs M S A Ev items sf X x y → ActsIs M S A Ev items sf X
        ((rs0.map di).foldl (updN (prg M items) last n Ts τ D) x) (Ext.pass X last n rs' Te τ De y) := fun x y h =>
      H.pass_rel hX hT hD h2 x y h
    have hone : Option.Rel (ActsIs M S A Ev items sf X)
        (secN (Voc := VE M) (prg M items) last n Ts τ D x (k', rs0.map di))
        (Ext.runSection X last n (k', rs') Te τ De y) := by
      cases k' with
      | once => exact .some (hp x y h)
      | fixpoint =>
        exact repeat_rel (ActsIs M S A Ev items sf X) (·.2) (·.2) hp (fun _ _ _ _ a b => H.acts_same a b)
          (fun x hx => passN_stable (prg M items) last n Ts τ D _ x hx) (fun y hy => Ext.pass_stable X last n rs' Te τ De y hy) h
    rw [List.foldlM_cons]
    exact rel_bind hone fun x y hxy => Made.sections_rel hX hT hD h3 hxy

end

end EnfflashVerified.Gen.Ef.EfProof
