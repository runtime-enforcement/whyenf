/-
  **The sections of a file that the tool accepts**: each rule of the program that the engine runs is the rule of the file at
  the same place (`secs_in`).
-/
import Proof.Named.EfMade

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

/-! ### Which rule of the engine comes from which of the file -/

def isRuleS : SrcItem → Bool
  | .rule .. => true
  | _ => false

def isSec : SrcItem → Bool
  | .sec _ => true
  | _ => false

/-- The sections of a file: whether each is a `fixpoint`, and what follows it up to the next one. -/
def secsS : List SrcItem → List (Bool × List SrcItem)
  | [] => []
  | .sec fix :: ds => (fix, ds.takeWhile fun | .sec _ => false | _ => true) :: secsS ds
  | _ :: ds => secsS ds

theorem takeWhile_sec (ds : List SrcItem) : (ds.takeWhile fun | .sec _ => false | _ => true) = ds.takeWhile (!isSec ·) := by
  congr 1; funext d; cases d <;> rfl

theorem takeWhile_is {f : SrcItem → Bool} (hf : ∀ d, f d = !isSec d) (ds : List SrcItem) : ds.takeWhile f = ds.takeWhile (!isSec ·) := by
  rw [show f = (!isSec ·) from funext hf]

section
variable {M : Meaning V} [NamesOf M]

/-- `once` or `fixpoint`. -/
def kindOf (fix : Bool) : Draft.SecKind := if fix then .fixpoint else .once

theorem sections_some (ds : List SrcItem) : ∀ (k : Draft.SecKind) (acc : List (Draft.Item (VE M).toNames)),
    Draft.sections (V := VE M) (ds.map di) (some (k, acc)) =
      (k, acc ++ ((ds.takeWhile (!isSec ·)).filter isRuleS).map di) :: Draft.sections (V := VE M) (ds.map di) none := by
  induction ds with
  | nil => intro k acc; simp [Draft.sections]
  | cons d ds ih =>
    intro k acc
    cases d with
    | sec fix => simp [di, Draft.sections, isSec]
    | rule cause p ts delay next c φ =>
      simp only [List.map_cons, di, Draft.sections, Draft.Item.isRule, if_true, Option.map_some, Option.map_none]
      rw [ih]
      simp [isSec, isRuleS, di]
    | _ =>
      simp only [List.map_cons, di, Draft.sections, Draft.Item.isRule, Bool.false_eq_true, if_false]
      rw [ih]
      simp [isSec, isRuleS]

/-- The sections of the program by names: the rules of those of the file. -/
theorem sections_di : ∀ ds : List SrcItem, Draft.sections (V := VE M) (ds.map di) none =
    (secsS ds).map fun s => (kindOf s.1, (s.2.filter isRuleS).map di)
  | [] => rfl
  | d :: ds => by
    have ih := sections_di ds
    cases d with
    | sec fix =>
      simp only [List.map_cons, di, Draft.sections, secsS, takeWhile_sec]
      rw [sections_some, ih]; rfl
    | rule => simpa [di, Draft.sections, Draft.Item.isRule, secsS] using ih
    | _ => simpa [di, Draft.sections, Draft.Item.isRule, secsS] using ih

end

theorem isSec_expand (lets : List (String × FLet)) (d : SrcItem) : isSec (expandItem lets d) = isSec d := by
  cases d with
  | let_ f => cases f <;> rfl
  | _ => rfl

theorem ruleOf_some (lets : List (String × FLet)) (d : SrcItem) : (ruleOf (expandItem lets d)).isSome = isRuleS d := by
  cases d with
  | let_ f => cases f <;> rfl
  | _ => rfl

/-- The rules after `ds` starts, up to the next section. -/
theorem rules_aux {Q : ℕ → Efc.Core.Rule → Prop} {Q' : SrcItem → Efc.Core.Rule → Prop} {rules : Array Efc.EF.RuleDef} :
    ∀ (ds : List (List (String × FLet) × SrcItem)) (k : ℕ),
    (∀ i rd, ((ds.map fun x => expandItem x.1 x.2).filterMap ruleOf)[i]? = some rd → rules[k + i]? = some rd) →
    (∀ x ∈ ds, ∀ rd i cr, ruleOf (expandItem x.1 x.2) = some rd → rules[i]? = some rd → Q i cr → Q' x.2 cr) →
    ∀ {ls}, List.Forall₂ Q (List.range' k
      ((((ds.map fun x => expandItem x.1 x.2).takeWhile (!isSec ·)).filterMap ruleOf).length)) ls →
    List.Forall₂ Q' (((ds.map (·.2)).takeWhile (!isSec ·)).filter isRuleS) ls
  | [], _, _, _, ls, h => by cases h; exact .nil
  | (lets, d) :: ds, k, hi, hQ, ls, h => by
    simp only [List.map_cons, List.takeWhile_cons, isSec_expand] at h ⊢
    cases hs : isSec d with
    | true => simp only [hs, Bool.not_true, Bool.false_eq_true, if_false, List.filterMap_nil, List.length_nil, List.range'_zero] at h
              cases h; exact .nil
    | false =>
      simp only [hs, Bool.not_false, if_true] at h ⊢
      have hr := ruleOf_some lets d
      cases hd : ruleOf (expandItem lets d) with
      | none =>
        rw [hd] at hr
        rw [List.filterMap_cons_none hd] at h
        rw [List.filter_cons_of_neg (by simp [← hr])]
        exact rules_aux ds k (fun i rd h1 => hi i rd (by rw [List.map_cons, List.filterMap_cons_none hd]; exact h1))
          (fun x hx => hQ x (.tail _ hx)) h
      | some rd =>
        rw [hd] at hr
        rw [List.filterMap_cons_some hd, List.length_cons, List.range'_succ] at h
        rw [List.filter_cons_of_pos (by simp [← hr])]
        cases h with
        | cons h1 h2 =>
          refine .cons (hQ _ (.head _) rd k _ hd ?_ h1) (rules_aux ds (k + 1) (fun i rd h1 => ?_) (fun x hx => hQ x (.tail _ hx)) h2)
          · exact hi 0 rd (by rw [List.map_cons, List.filterMap_cons_some hd]; rfl)
          · have := hi (i + 1) rd (by rw [List.map_cons, List.filterMap_cons_some hd]; exact h1)
            rwa [show k + (i + 1) = k + 1 + i by omega] at this

theorem secs_aux {Q : ℕ → Efc.Core.Rule → Prop} {Q' : SrcItem → Efc.Core.Rule → Prop} {rules : Array Efc.EF.RuleDef} :
    ∀ (ds : List (List (String × FLet) × SrcItem)) (k : ℕ),
    (∀ i rd, ((ds.map fun x => expandItem x.1 x.2).filterMap ruleOf)[i]? = some rd → rules[k + i]? = some rd) →
    (∀ x ∈ ds, ∀ rd i cr, ruleOf (expandItem x.1 x.2) = some rd → rules[i]? = some rd → Q i cr → Q' x.2 cr) →
    ∀ {ls : List Efc.Core.Section},
    List.Forall₂ (fun (sd : Bool × List ℕ) (sec : Efc.Core.Section) => sec.fixpoint = sd.1 ∧ List.Forall₂ Q sd.2 sec.rules)
      (sectionsOf k (ds.map fun x => expandItem x.1 x.2)) ls →
    List.Forall₂ (fun (s : Bool × List SrcItem) (sec : Efc.Core.Section) => sec.fixpoint = s.1 ∧
      List.Forall₂ Q' (s.2.filter isRuleS) sec.rules) (secsS (ds.map (·.2))) ls
  | [], _, _, _, ls, h => by cases h; exact .nil
  | (lets, d) :: ds, k, hi, hQ, ls, h => by
    have hn : ruleOf (expandItem lets d) = none →
        ∀ i rd, ((ds.map fun x => expandItem x.1 x.2).filterMap ruleOf)[i]? = some rd → rules[k + i]? = some rd :=
      fun hd i rd h1 => hi i rd (by rw [List.map_cons, List.filterMap_cons_none hd]; exact h1)
    have hQ1 := fun x hx => hQ x (.tail _ hx)
    cases d with
    | sec fix =>
      simp only [List.map_cons, expandItem, sectionsOf, takeWhile_sec] at h
      simp only [List.map_cons, secsS, takeWhile_sec]
      cases h with
      | cons h1 h2 =>
        obtain ⟨h0, h1⟩ := h1
        dsimp only at h0 h1
        rw [takeWhile_is] at h1
        swap
        · intro d; cases d <;> rfl
        refine .cons ⟨h0, ?_⟩ (secs_aux ds k (hn rfl) hQ1 h2)
        dsimp only
        rw [takeWhile_is]
        swap
        · intro d; cases d <;> rfl
        exact rules_aux ds k (hn rfl) hQ1 h1
    | rule cause p ts delay next c φ =>
      simp only [List.map_cons, expandItem, sectionsOf] at h
      simp only [List.map_cons, secsS]
      refine secs_aux ds (k + 1) (fun i rd h1 => ?_) hQ1 h
      have := hi (i + 1) rd (by rw [List.map_cons, List.filterMap_cons_some (by rfl)]; exact h1)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    | let_ f =>
      cases f <;> exact secs_aux ds k (hn rfl) hQ1 h
    | table => exact secs_aux ds k (hn rfl) hQ1 h
    | agg => exact secs_aux ds k (hn rfl) hQ1 h

theorem forall₂_comp {α β γ : Type} {P : α → β → Prop} {Q : β → γ → Prop} {R : α → γ → Prop} (h : ∀ a b c, P a b → Q b c → R a c) :
    ∀ {l1 : List α} {l2 : List β} {l3 : List γ}, List.Forall₂ P l1 l2 → List.Forall₂ Q l2 l3 → List.Forall₂ R l1 l3
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons a b, .cons c d => .cons (h _ _ _ a c) (forall₂_comp h b d)

/-! ### Excuses -/

theorem f2_flatMap {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {f : α → List γ} {g : β → List δ} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, R a b → List.Forall₂ Q (f a) (g b)) →
      List.Forall₂ Q (l.flatMap f) (l'.flatMap g)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hs, H => by
    simp only [List.flatMap_cons]
    exact List.rel_append (H _ _ h) (f2_flatMap hs H)

section
variable {T : Type} (S : Sem V) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V T)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

/-- The excuse of the rule number `k`. -/
theorem excuse_eq (hp : liftProgram l.prog = some prog) {k : ℕ} {cr : Efc.Core.Rule} {er : engine.Rule V}
    (hk : (Efc.Check.rules l.prog)[k]? = some cr) (hl : liftRule cr = some er) :
    (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when := by
  obtain ⟨_, hsecs, _⟩ := liftProgram_some hp
  have hf : List.Forall₂ (fun r₀ r => liftRule r₀ = some r) (Efc.Check.rules l.prog) (allRules prog) := by
    unfold Efc.Check.rules allRules
    exact f2_flatMap hsecs fun s₀ s h => by
      simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨rs, hrs, rfl⟩ := h
      exact liftList_some hrs
  have ha : (allRules prog)[k]? = some er := by
    rcases forall₂_getElem? hf k with ⟨h1, -⟩ | ⟨a, b, h1, h2, h3⟩
    · rw [hk] at h1; cases h1
    · rw [hk] at h1; cases h1; rw [hl] at h3; cases h3; exact h2
  show ((((allRules prog)[(label k).id.length]?).map (whenExcuse ·.when)).getD 0) = _
  rw [label_length, ha]; rfl

/-- A clause holds from `E` in the engine and read back, if `E` or the guards bind the filter. -/
theorem satFrom_back {c : eval.Clause V} (h : ConjOk c) (RI : Draft.Interpretation S.voc) (E : Draft.Val S.voc)
    (hb : Bound S {x | E x ≠ none} c) : Sat RI E c ↔ satFrom (Voc := S.voc) RI E (clauseBack S c) := by
  rcases clauseBack_eq S h with ⟨hn, he⟩ | ⟨π, he, hπ⟩
  · rw [he]; exact sat_filter RI E c hn hb
  · rw [he]; exact sat_guarded RI E c π hπ hb

/-- When an excuse applies, in the clauses read back. -/
theorem applies_iff (hok : Efc.Check.ok l = true) (hp : liftProgram l.prog = some prog) {e : ℕ} {cs : List Core.Clause}
    (he : l.prog.excuses[e]? = some cs) : ∃ cls, List.Forall₂ (fun a b => liftClause a = some b) cs cls ∧
      ∀ (RI : Draft.Interpretation S.voc) (E : Draft.Val S.voc), (∀ cl ∈ cls, Bound S {x | E x ≠ none} cl) →
        ((readback S l prog kinds ws tpv).applies e RI E ↔ ∃ cl ∈ cls, satFrom (Voc := S.voc) RI E (clauseBack S cl)) := by
  rcases forall₂_getElem? (liftProgram_excuses hp) e with ⟨h1, -⟩ | ⟨cs1, cs', h1, h2, h3⟩
  · rw [he] at h1; cases h1
  rw [he] at h1; cases h1
  have hf := liftList_some h3
  refine ⟨cs'.val, hf, fun RI E hb => ?_⟩
  show (∃ c ∈ ((prog.excuses.val[e]?).map (·.val)).getD [], Sat RI E c) ↔ _
  rw [h2]
  simp only [Option.map_some, Option.getD_some]
  refine exists_congr fun cl => and_congr_right fun hcl => ?_
  obtain ⟨c, hc, hlc⟩ := forall₂_mem_right hf hcl
  exact satFrom_back S (conjOk_lift hlc ((passes hok).conjExcuses cs (List.mem_of_getElem? he) c hc)) RI E (hb cl hcl)

/-- **The excuse `0` (of rules without one) never applies.** -/
theorem no_excuse (hp : liftProgram l.prog = some prog) (h0 : l.prog.excuses[0]? = some []) {RI : Draft.Interpretation S.voc}
    {E : Draft.Val S.voc} : ¬ (readback S l prog kinds ws tpv).applies 0 RI E := by
  rintro ⟨c, hc, -⟩
  rcases forall₂_getElem? (liftProgram_excuses hp) 0 with ⟨h1, -⟩ | ⟨cs, cs', h1, h2, h3⟩
  · rw [h0] at h1; cases h1
  · rw [h0] at h1; cases h1
    have hf := liftList_some h3
    rw [List.forall₂_nil_left_iff] at hf
    simp only [h2, Option.map_some, Option.getD_some, hf] at hc
    cases hc

/-! ### The rules of the engine's program, in its sections -/

/-- A rule of the compiler's program and the rule read back from it. -/
def RuleFrom (l : Efc.Core.Loaded) (r₀ : Efc.Core.Rule) (it : Draft.Item S.voc.toNames) : Prop :=
  ∃ k r', liftRule r₀ = some r' ∧ it = ruleBack S k r' ∧ (Efc.Check.rules l.prog)[k]? = some r₀

def SecFrom (l : Efc.Core.Loaded) (s₀ : Efc.Core.Section) (s' : Draft.SecKind × List (Draft.Item S.voc.toNames)) : Prop :=
  s'.1 = kindOf s₀.fixpoint ∧ List.Forall₂ (RuleFrom S l) s₀.rules s'.2

theorem rules_from : ∀ {rs₀ : List Efc.Core.Rule} {rs : List (engine.Rule V)} (k : ℕ),
    List.Forall₂ (fun r₀ r => liftRule r₀ = some r) rs₀ rs →
    (∀ j r₀, rs₀[j]? = some r₀ → (Efc.Check.rules l.prog)[k + j]? = some r₀) →
    List.Forall₂ (RuleFrom S l) rs₀ ((rs.zipIdx k).map fun (r, i) => ruleBack S i r)
  | [], [], _, .nil, _ => .nil
  | r₀ :: rs₀, r :: rs, k, .cons h hs, hidx => by
    rw [List.zipIdx_cons, List.map_cons]
    refine .cons ⟨k, r, h, rfl, by simpa using hidx 0 r₀ rfl⟩ (rules_from (k + 1) hs fun j r₁ hj => ?_)
    have := hidx (j + 1) r₁ (by simpa using hj)
    rwa [show k + (j + 1) = k + 1 + j by omega] at this

theorem secs_from : ∀ {ss₀ : List Efc.Core.Section} {ss : List (engine.Section V)} (k : ℕ),
    List.Forall₂ (fun s₀ s => liftSection s₀ = some s) ss₀ ss →
    (∀ j r₀, (ss₀.flatMap (·.rules))[j]? = some r₀ → (Efc.Check.rules l.prog)[k + j]? = some r₀) →
    List.Forall₂ (SecFrom S l) ss₀ (Draft.sections (secItems S k ss) none)
  | [], [], _, .nil, _ => .nil
  | s₀ :: ss₀, s :: ss, k, .cons h hs, hidx => by
    rw [sectionsAux_secItems]
    simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨rs, hrs, rfl⟩ := h
    have hf := liftList_some hrs
    refine .cons ⟨rfl, rules_from S k hf fun j r₀ hj => hidx j r₀ ?_⟩
      (secs_from (k + rs.val.length) hs fun j r₀ hj => ?_)
    · rw [List.flatMap_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj
    · have hlen : s₀.rules.length = rs.val.length := hf.length_eq
      have := hidx (s₀.rules.length + j) r₀ (by
        rw [List.flatMap_cons, List.getElem?_append_right (by omega)]; simpa using hj)
      rwa [hlen, show k + (rs.val.length + j) = k + rs.val.length + j by omega] at this

theorem sections_from (hp : liftProgram l.prog = some prog) :
    List.Forall₂ (SecFrom S l) l.prog.sections (Draft.sections (readback S l prog kinds ws tpv).prog.items none) := by
  obtain ⟨_, hsecs, _⟩ := liftProgram_some hp
  have hsec : Draft.sections (readback S l prog kinds ws tpv).prog.items none =
      Draft.sections (secItems S 0 prog.sections.val) none := by
    show Draft.sections (_ ++ _) none = _
    refine sectionsAux_nonsec _ _ fun it hit => ?_
    obtain ⟨p, _, hi⟩ := List.mem_filterMap.1 hit
    rcases itemOf_cases S hi with ⟨d, _, _, rfl⟩ | ⟨t, _, _, rfl⟩
    · cases d <;> exact ⟨rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, fun _ h => by cases h⟩
  rw [hsec]
  exact secs_from S 0 hsecs fun j r₀ hj => by simpa [Efc.Check.rules] using hj

end

theorem envVars_ec (c : EClause) : (ec c).patterns.flatMap Efc.Load.guardVars = c.patterns.flatMap (·.flatMap gpVars) := by
  simp only [ec, List.flatMap_map, guardVars_gp]

theorem holdsFrom_true {M : Meaning V} [NamesOf M] (R : Rels V) (v : Vl M) : HoldsFrom R v (.bool true) := fun _ _ _ => by simp [holds, df, Draft.Filter.holds]

section
variable {M : Meaning V} [NamesOf M] {s : Source} {l : Efc.Core.Loaded} {T : Type} {table : ℕ → table.Table V T} {prog : engine.Program V}
  {kinds : List (eval.Relation V T)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V} {S : Sem V} {A : EFNames V}
  {s0 sf : Load.St}

/-- A rule of the engine is the rule of the file that it comes from. -/
theorem rule_in (F : Facts s l) (H : Made M S A (EvOf s l) s.items s0 sf l table prog kinds ws) (hst : Step s0 sf)
    (h0 : l.prog.excuses[0]? = some []) {lets : List (String × FLet)} {d : SrcItem} (hd : (lets, d) ∈ withLets [] s.items)
    {rd : Efc.EF.RuleDef} (hrd : ruleOf (expandItem lets d) = some rd) {cr : Efc.Core.Rule}
    (h : RuleOf s0 sf l.prog.excuses rd cr) (hnow : cr.when = .now → rd.validate = none) {it : Draft.Item S.voc.toNames}
    (hc : RuleFrom S l cr it) : RuleIn M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv) d it := by
  have hds : d ∈ s.items := by rw [← withLets_items [] s.items]; exact List.mem_map.2 ⟨_, hd, rfl⟩
  have hex : expandItem lets d ∈ expandItems [] s.items := by rw [expandItems_eq]; exact List.mem_map.2 ⟨_, hd, rfl⟩
  cases d with
  | rule cause p ts delay next c φ =>
    simp only [expandItem, ruleOf, Option.some.injEq] at hrd
    subst hrd
    have hval := F.validate _ hex
    simp only [expandItem, validateOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      Bool.not_eq_true'] at hval
    obtain ⟨hv1, hv2⟩ := hval
    obtain ⟨hpe, hφ⟩ := F.rule hds
    obtain ⟨k, er, hl, rfl, hk⟩ := hc
    have hxe := excuse_eq S H.prog (kinds := kinds) (ws := ws) (tpv := tpv) hk hl
    obtain ⟨htr, ⟨hn, -⟩, hca, hargs, e, hw, hx⟩ := h
    obtain ⟨ca, ev, args, wh, trig⟩ := cr
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨ev', hev, ets, hets, ew, hew, cl, hcl, rfl⟩ := hl
    have hrel : A.rel p = ev' := by
      have := H.nums.agree.rel p ev hn
      rw [hev] at this; exact (Option.some.inj this).symm
    have hts : TermIs.TermsIs sf (tes ts) args := by
      obtain ⟨s1, t1, hr, h01, h1f⟩ := hargs
      have hok1 := (h01 H.ok0).2.1
      exact LoadProof.mapM_term_is hr hok1 (h1f (mapM_step (fun _ _ _ _ h => term_step h) hr hok1).2.1).1
    have hsign : signOf ca = signOf cause := by rw [show ca = _ from hca]; cases cause <;> rfl
    have hbool : (match φ with | .bool true => none | φ => some (fe φ)) = none → φ = .bool true := by
      intro h; split at h
      · rfl
      · cases h
    -- the time
    have hwh : whenBack ew = (delay, next) := by
      cases wh with
      | now =>
        cases hew
        obtain ⟨h1, h2⟩ := hw
        cases delay with
        | none => cases next with
          | none => rfl
          | some n => cases h2
        | some n => cases h1
      | delay n x =>
        simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hew
        obtain ⟨n', hn', x', hx', rfl⟩ := hew
        obtain ⟨-, d, h1, h2, h3⟩ := hw
        dsimp only at h1 h2
        subst h2
        cases delay with
        | none => cases h1
        | some m => cases h1; simp [whenBack, u64_some hn', h3]
      | next n x =>
        simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hew
        obtain ⟨n', hn', x', hx', rfl⟩ := hew
        obtain ⟨-, h1, h2⟩ := hw
        dsimp only at h1 h2
        subst h2
        cases delay with
        | none => simp [whenBack, u64_some hn']
        | some m => cases h1
    have hwe : whenExcuse ew = e ∨ φ = .bool true := by
      cases wh with
      | now => exact .inr (hbool (hnow rfl))
      | delay n x =>
        simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hew
        obtain ⟨n', hn', x', hx', rfl⟩ := hew
        exact .inl ((usize_some hx').trans hw.1)
      | next n x =>
        simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hew
        obtain ⟨n', hn', x', hx', rfl⟩ := hew
        exact .inl ((usize_some hx').trans hw.1)
    have hzero : φ = .bool true → whenExcuse ew = 0 := by
      rintro rfl
      have he : e = 0 := hx
      cases wh with
      | now => cases hew; rfl
      | delay n x =>
        simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hew
        obtain ⟨n', hn', x', hx', rfl⟩ := hew
        exact ((usize_some hx').trans hw.1).trans he
      | next n x =>
        simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hew
        obtain ⟨n', hn', x', hx', rfl⟩ := hew
        exact ((usize_some hx').trans hw.1).trans he
    simp only [ruleBack, hwh, ← hrel, hsign] at hxe ⊢
    refine .mk ⟨mem_eventNames.2 (.inl hpe), ev, hn⟩ hts hets hd (loaded_isN H.ok0 htr) hcl
      (fun n hn' => F.reads hds (by simpa [clausesOf] using hn')) (fun x hx' => ?_) (fun Rs Re w hR hw' hdom hnames => ?_) (fun h1 h2 => ?_)
    · rcases hv2 x hx' with h | h
      · exact .inl h
      · exact .inr fun κ hκ hm => by have := h κ hκ; rw [List.contains_iff_mem.2 hm] at this; cases this
    · rw [hxe]
      by_cases hφt : φ = .bool true
      · rw [hzero hφt]
        subst hφt
        exact iff_of_false (no_excuse S H.prog h0) fun h => h (holdsFrom_true _ _)
      · have he := hwe.resolve_right hφt
        simp only [ExcuseIs] at hx
        obtain ⟨-, cs, hcs, ⟨s1, t1, hr, h01, h1f⟩, -⟩ := hx
        obtain ⟨-, hok1, ho1⟩ := h01 H.ok0
        obtain ⟨-, hokt, hot⟩ := excuses_step hr hok1
        obtain ⟨hle, -, hof⟩ := h1f hokt
        obtain ⟨cls, hcls, happ⟩ := applies_iff S H.hok H.prog (kinds := kinds) (ws := ws) (tpv := tpv) hcs
        have hbd : ∀ cl ∈ cls, Bound S {y | w y ≠ none} cl := by
          intro cl hcl
          obtain ⟨c0, hc0, hlc⟩ := forall₂_mem_right hcls hcl
          have hb := excuses_binds (sf := sf) hr hok1 hle c0 hc0
          refine bound_lift S hlc hb fun n hn y hy => ?_
          obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.1 hn
          obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
          have hx2 : x ∈ feVars φ := by rw [← feVars_fe]; simpa using hx2
          have := hdom x hx2 (by rw [← envVars_ec]; exact hx1)
          unfold EfProof.back at this
          rw [hxn] at this
          have hy' := H.nums.agree.var x n hxn
          rw [hy] at hy'; cases hy'
          simpa [Option.isSome_iff_ne_none] using this
        rw [he, happ Re w hbd]
        refine excuses_num H.nums hR hw' (fun x hx => ?_) φ hr hok1 (by rw [hof, hot]) hle hcls hφ fun x hx1 hx2 => hdom x hx1 ?_
        · rw [envVars_ec, show (ec _).filter = fe _ from rfl, feVars_fe]; exact hnames x hx
        · rw [← envVars_ec]; exact hx2
    · by_contra hne
      split at hv1
      · exact hne rfl
      · rw [h1] at hv1; cases hv1
  | let_ f => cases f <;> cases hrd
  | _ => cases hrd

/-- **The sections of the engine's program are those of the file.** -/
theorem secs_in (F : Facts s l) (H : Made M S A (EvOf s l) s.items s0 sf l table prog kinds ws) (hst : Step s0 sf)
    {pg : Efc.EF.Program} (hC : Converted s pg)
    (hs : SecsOf s0 sf l.prog.excuses pg.rules.toArray pg.sections.flatten l.prog.sections) (h0 : l.prog.excuses[0]? = some []) :
    List.Forall₂ (SecIn M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv)) (Draft.sections (prg M s.items).items none)
      (Draft.sections (readback S l prog kinds ws tpv).prog.items none) := by
  rw [show Draft.sections (prg M s.items).items none = _ from sections_di s.items, List.forall₂_map_left_iff]
  rw [hC.secs, expandItems_eq] at hs
  have h1 := secs_aux (rules := pg.rules.toArray) (withLets [] s.items) 0 (fun i rd h => by
      rw [Nat.zero_add, hC.rules, expandItems_eq]; simpa using h)
    (Q' := fun d cr => ∃ lets, (lets, d) ∈ withLets [] s.items ∧ ∃ rd, ruleOf (expandItem lets d) = some rd ∧
      RuleOf s0 sf l.prog.excuses rd cr ∧ (cr.when = .now → rd.validate = none))
    (fun x hx rd i cr h1 h2 ⟨rd', h3, h4, h5⟩ => by
      rw [h2] at h3; cases h3; exact ⟨x.1, hx, rd, h1, h4, h5⟩) hs
  rw [withLets_items] at h1
  refine forall₂_comp ?_ h1 (sections_from S H.prog)
  rintro ⟨fix, rs⟩ sec ⟨k, its⟩ ⟨h2, h3⟩ ⟨h4, h5⟩
  refine ⟨by rw [h4, h2], _, rfl, forall₂_comp ?_ h3 h5⟩
  rintro d cr it ⟨lets, hd, rd, hrd, hr, hn⟩ hc
  exact rule_in F H hst h0 hd hrd hr hn hc

end

end EnfflashVerified.Gen.Ef.EfProof
