/-
  From the rules to the clauses of the logic: a rule that holds across time-points
  (`RuleSat`) satisfies its clause (`SatRel`) on the structure of the run (`Mean.outStr`): the
  trigger is the formula of its clause (`clauseF`), the effect its event, now, `N` time-points
  later, or at the time-point at the time `τ + N` (`dlI`); a deferred effect is excused by
  `ξ` (`bridge_rule`).
-/
import Proof.Dl
import Proof.Logic.Main

namespace EnfflashVerified.Trace
open Paper EnfflashCore EnfflashCore.Ext Logic

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ))

/-- The structure of the run: the times of its time-points, and at each the rows of every name
    in the interpretation of the rules. -/
noncomputable abbrev OS : Str Voc.toSignature :=
  Mean.outStr X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall)

open Classical in
theorem foldl_update_ne {β : Type} (f : Voc.ℰ × β → Interpretation Voc → Set (List Voc.𝔻)) (p : Voc.ℰ) :
    ∀ (defs : List (Voc.ℰ × β)) (R : Interpretation Voc), (∀ d ∈ defs, d.1 ≠ p) →
      (defs.foldl (fun R d => Function.update R d.1 (f d R)) R) p = R p
  | [], _, _ => rfl
  | d :: ds, R, h => by
    simp only [List.foldl_cons]
    rw [foldl_update_ne f p ds _ fun d' hd' => h d' (List.mem_cons_of_mem _ hd')]
    exact Function.update_of_ne (h d List.mem_cons_self).symm _ _

open Classical in
theorem xinterp_event (P : Program Voc) (ws : WorkingSet Voc) {p : Voc.ℰ} (hp : ∀ d ∈ P.defs, d.1 ≠ p) :
    XInterp P ws p = {r | (p, r) ∈ (ws.D \ ws.S) ∪ ws.C} :=
  foldl_update_ne (fun d R => XEval d.2 R ws.T ws.τ) p P.defs _ hp

/-- The logic clause of a rule, with the excuse `ξ` of its deferred effect. -/
noncomputable def ruleClause (α : Sign) (p : Voc.ℰ) (ts : List (Term Voc)) (dl nx : Option ℕ)
    (c : Clause Voc) (ξ : UFormula Voc) : LClause Voc :=
  ⟨Mean.clauseF c, match dl, nx with
    | none, none => .now α p ts
    | none, some N => .nexts α N p ts ξ
    | some N, _ => .ev α N p ts ξ⟩

/-- What the bridge needs of a rule: its trigger binds `V`, which has the variables of its
    arguments, which then evaluate; its event is not a let; caused events have their arity; and
    an excuse means `ξ` on the structure `SX`. -/
structure RuleOk (r : Item Voc) (α : Sign) (p : Voc.ℰ) (ts : List (Term Voc)) (dl nx : Option ℕ)
    (c : Clause Voc) (V : Set Voc.𝕍) (ξ : UFormula Voc) (SX : Str Voc.toSignature) : Prop where
  binds : Mean.ABinds c V
  args : Term.varsList ts ⊆ V
  evals : ∀ v : Val Voc, v.Covers V → (Term.evalList v ts).isSome
  notDef : ∀ d ∈ X.prog.defs, d.1 ≠ p
  arity : α = .plus → ∀ j a, (p, a) ∈ CI X Cau Sup hρ hall j → a.length = Voc.ι p
  /-- The excuse depends only on the variables of the trigger. -/
  exfv : ∀ (v w : Val Voc) j, (∀ y ∈ V, v y = w y) → ξ.sat SX v j → ξ.sat SX w j
  exNext : ∀ N, dl = none → nx = some N → ∀ j v, v.Covers V → (Mean.clauseF c).sat (OS X Cau Sup hρ hall) v j →
    X.applies (X.excuse r)
    (tablesAt X (TI X Cau Sup hρ hall (j + N)) (τI X Cau Sup hρ hall (j + N))) v →
      ξ.sat SX v j
  exDelay : ∀ N, dl = some N → ∀ j n v, v.Covers V → (Mean.clauseF c).sat (OS X Cau Sup hρ hall) v j → j < n →
    AtTime X Cau Sup hρ hall n (τI X Cau Sup hρ hall j + N) →
    X.applies (X.excuse r) (tablesAt X (TI X Cau Sup hρ hall n) (τI X Cau Sup hρ hall j + N)) v →
      ξ.sat SX v j

variable {X Cau Sup hρ hall}

theorem signed_done (hcons : ∀ j, ∀ e ∈ NI X Cau Sup hρ hall j, e ∉ CI X Cau Sup hρ hall j)
    {p : Voc.ℰ} (hnd : ∀ d ∈ X.prog.defs, d.1 ≠ p) {α : Sign} {a : List Voc.𝔻} {j : ℕ}
    (hd : (p, a) ∈ doneAt X Cau Sup hρ hall j α) (har : α = .plus → a.length = Voc.ι p)
    {ts : List (Term Voc)} {v : Val Voc} (hts : Term.evalList v ts = some a) :
    Signed α p ts (OS X Cau Sup hρ hall) v j := by
  have hRI : Mean.RI X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall)
      (NI X Cau Sup hρ hall) j p = {r | (p, r) ∈ (DI X Cau Sup hρ hall j \ NI X Cau Sup hρ hall j) ∪
        CI X Cau Sup hρ hall j} := xinterp_event X.prog _ hnd
  cases α with
  | plus =>
    refine ⟨a, hts, ⟨p, a, har rfl⟩, ?_, rfl, rfl⟩
    show a ∈ Mean.RI X _ _ _ _ j p
    rw [hRI]; exact .inr hd
  | minus =>
    rintro ⟨ds, hds, ev, hev, he, ha⟩
    rw [hts] at hds; cases hds
    change ev.args ∈ Mean.RI X _ _ _ _ j ev.e at hev
    rw [he, hRI] at hev
    rw [ha] at hev
    rcases hev with ⟨_, hn⟩ | hc
    · exact hn hd
    · exact hcons j _ hd hc

open Classical in
/-- **A rule that holds across time-points satisfies its clause** on the structure of the run. -/
theorem bridge_rule (hA : Mean.Arity X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall)
      (NI X Cau Sup hρ hall))
    (hcons : ∀ j, ∀ e ∈ NI X Cau Sup hρ hall j, e ∉ CI X Cau Sup hρ hall j)
    {ℓ : Option Label} {α : Sign} {p : Voc.ℰ} {ts : List (Term Voc)} {dl nx : Option ℕ} {c : Clause Voc}
    {V : Set Voc.𝕍} {ξ : UFormula Voc} {SX : Str Voc.toSignature}
    (hok : RuleOk X Cau Sup hρ hall (.rule ℓ α p ts dl nx c) α p ts dl nx c V ξ SX)
    (hτ : SX.τ = (OS X Cau Sup hρ hall).τ)
    (hsig : ∀ m w, Signed α p ts (OS X Cau Sup hρ hall) w m → Signed α p ts SX w m)
    (hRS : ∀ j, RuleSat X Cau Sup hρ hall j (.rule ℓ α p ts dl nx c)) (Θ : Val Voc → Prop) (j : ℕ) :
    ∀ w : Val Voc, w.Covers (ruleClause α p ts dl nx c ξ).vars → Θ w →
      (ruleClause α p ts dl nx c ξ).trig.sat (OS X Cau Sup hρ hall) w j →
      (ruleClause α p ts dl nx c ξ).eff.Holds SX (dlI X Cau Sup hρ hall) w j := by
  intro w hw _ htr
  have hfv := Mean.fv_clauseF c V hok.binds
  have hwV : w.Covers V := fun y hy => hw y (.inl (by simp only [ruleClause, hfv]; exact hy))
  let w' : Val Voc := fun y => if y ∈ V then w y else none
  have hagree : ∀ y ∈ V, w' y = w y := fun y hy => by simp [w', hy]
  have hdom : w'.dom = V := by
    ext y; simp only [Val.dom, Set.mem_setOf_eq, w']
    split_ifs with hy
    · exact ⟨fun _ => hy, fun _ => hwV y hy⟩
    · simp [hy]
  have hcov' : w'.Covers V := fun y hy => by rw [hagree y hy]; exact hwV y hy
  have hsat' : (Mean.clauseF c).sat (OS X Cau Sup hρ hall) w' j :=
    (Mean.sat_congr _ _ w' w j fun y hy => hagree y (by rw [hfv] at hy; exact hy)).2 htr
  have hmem := (Mean.clause_sem_iff (Mean.rowsAt_out hA j) c V hok.binds w').2 ⟨hdom, hsat'⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hok.evals w' fun y hy => by rw [hagree y hy]; exact hwV y hy)
  have hts : Term.evalList w ts = some a := by
    rw [← ha]; exact (Term.evalList_congr w w' ts fun y hy => (hagree y (hok.args hy)).symm)
  have hξ : ∀ i, ξ.sat SX w' i → ξ.sat SX w i := fun i h =>
    hok.exfv w' w i hagree h
  have har : ∀ m, (p, a) ∈ doneAt X Cau Sup hρ hall m α → α = .plus → a.length = Voc.ι p :=
    fun m hd h => hok.arity h m a (by subst h; exact hd)
  have hRS' := hRS j w' hmem a ha
  cases dl with
  | none =>
    cases nx with
    | none =>
      exact hsig _ _ (signed_done hcons hok.notDef hRS' (har j hRS') hts)
    | some N =>
      simp only [ruleClause, LEff.Holds]
      rw [hτ]
      exact ⟨hRS'.1, hRS'.2.elim (fun hx => .inl (hξ j (hok.exNext N rfl rfl j w' hcov' hsat' hx)))
        fun hd => .inr (hsig _ _ (signed_done hcons hok.notDef hd (har _ hd) hts))⟩
  | some N =>
    simp only [ruleClause, LEff.Holds]
    rw [hτ, show (OS X Cau Sup hρ hall).τ = τI X Cau Sup hρ hall from rfl]
    rcases hRS' with ⟨hl, hN, hd⟩ | ⟨n, hjn, hat, hx | ⟨hl, hτ', hd⟩⟩
    · subst hN
      have hdl : dlI X Cau Sup hρ hall (τI X Cau Sup hρ hall j + 0) = j := by
        simpa using dl_eq X Cau Sup hρ hall (last_atTime X Cau Sup hρ hall hl) hl rfl
      refine .inr ?_
      rw [hdl]
      exact ⟨le_rfl, by simp, hsig _ _ (signed_done hcons hok.notDef hd (har _ hd) hts)⟩
    · exact .inl (hξ j (hok.exDelay N rfl j n w' hcov' hsat' hjn hat hx))
    · refine .inr ?_
      have hdl := dl_eq X Cau Sup hρ hall hat hl hτ'
      rw [hdl]
      exact ⟨hjn.le, hτ', hsig _ _ (signed_done hcons hok.notDef hd (har _ hd) hts)⟩

end EnfflashVerified.Trace
