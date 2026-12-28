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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp Col Sign DKind Term Val Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext Logic

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ))

/-- The structure of the run: the times of its time-points, and at each the rows of every name
    in the interpretation of the rules. -/
noncomputable abbrev OS : Str Voc :=
  Mean.outStr X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall)

open Classical in
theorem xinterp_event (P : Program Voc.toNames) (ws : WorkingSet Voc) {p : Voc.ℰ} (hp : ∀ d ∈ (defsOf P), d.1 ≠ p) :
    Interp P ws p = {r | (p, r) ∈ (ws.D \ ws.S) ∪ ws.C} := by
  rw [show ws = ⟨ws.T, ws.τ, ws.D, ws.C, ws.S⟩ from rfl, Ord.interp_fold, Ord.fold_outside _ _ _ _ _ hp]; rfl

/-- The logic clause of a rule, with the excuse `ξ` of its deferred effect. -/
noncomputable def ruleClause (α : Sign) (p : Voc.ℰ) (ts : List (Term Voc.toNames)) (dl nx : Option ℕ)
    (c : Clause Voc.toNames) (ξ : UFormula Voc) : LClause Voc :=
  ⟨Mean.clauseF c, match dl, nx with
    | none, none => .now α p ts
    | none, some N => .nexts α N p ts ξ
    | some N, _ => .ev α N p ts ξ⟩

/-- What the bridge needs of a rule: its trigger binds `V`, which has the variables of its
    arguments; its event is not a let; and
    an excuse means `ξ` on the structure `SX`. -/
structure RuleOk (r : Item Voc.toNames) (α : Sign) (p : Voc.ℰ) (ts : List (Term Voc.toNames)) (dl nx : Option ℕ)
    (c : Clause Voc.toNames) (V : Set Voc.𝕍) (ξ : UFormula Voc) (SX : Str Voc) : Prop where
  binds : Mean.ABinds c V
  args : Term.varsList ts ⊆ V
  notDef : ∀ d ∈ defsOf X.prog, d.1 ≠ p
  /-- The excuse depends only on the variables of the trigger. -/
  exfv : ∀ (v w : Voc.𝕍 → Voc.𝔻) j, (∀ y ∈ V, v y = w y) → ξ.sat SX v j → ξ.sat SX w j
  exNext : ∀ N, dl = none → nx = some N → ∀ j (v : Val Voc), v.Covers V → (Mean.clauseF c).sat (OS X Cau Sup hρ hall) v.tot j →
    X.applies (X.excuse r)
    (tablesAt X (TI X Cau Sup hρ hall (j + N)) (τI X Cau Sup hρ hall (j + N))) v →
      ξ.sat SX v.tot j
  exDelay : ∀ N, dl = some N → ∀ j n (v : Val Voc), v.Covers V → (Mean.clauseF c).sat (OS X Cau Sup hρ hall) v.tot j → j < n →
    AtTime X Cau Sup hρ hall n (τI X Cau Sup hρ hall j + N) →
    X.applies (X.excuse r) (tablesAt X (TI X Cau Sup hρ hall n) (τI X Cau Sup hρ hall j + N)) v →
      ξ.sat SX v.tot j

variable {X Cau Sup hρ hall}

theorem signed_done (hcons : ∀ j, ∀ e ∈ NI X Cau Sup hρ hall j, e ∉ CI X Cau Sup hρ hall j)
    {p : Voc.ℰ} (hnd : ∀ d ∈ defsOf X.prog, d.1 ≠ p) {α : Sign} {a : List Voc.𝔻} {j : ℕ}
    (hd : (p, a) ∈ doneAt X Cau Sup hρ hall j α)
    {ts : List (Term Voc.toNames)} {v : Voc.𝕍 → Voc.𝔻} (hts : ts.map (Term.eval Voc v) = a) :
    Signed α p ts (OS X Cau Sup hρ hall) v j := by
  have hRI : Mean.RI X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall)
      (NI X Cau Sup hρ hall) j p = {r | (p, r) ∈ (DI X Cau Sup hρ hall j \ NI X Cau Sup hρ hall j) ∪
        CI X Cau Sup hρ hall j} := xinterp_event X.prog _ hnd
  subst hts
  cases α with
  | plus =>
    show ts.map (Term.eval Voc v) ∈ Mean.RI X _ _ _ _ j p
    rw [hRI]; exact .inr hd
  | minus =>
    show ts.map (Term.eval Voc v) ∉ Mean.RI X _ _ _ _ j p
    rw [hRI]
    rintro (⟨_, hn⟩ | hc)
    · exact hn hd
    · exact hcons j _ hd hc

open Classical in
/-- **A rule that holds across time-points satisfies its clause** on the structure of the run. -/
theorem bridge_rule
    (hcons : ∀ j, ∀ e ∈ NI X Cau Sup hρ hall j, e ∉ CI X Cau Sup hρ hall j)
    {ℓ : Option Label} {α : Sign} {p : Voc.ℰ} {ts : List (Term Voc.toNames)} {dl nx : Option ℕ} {c : Clause Voc.toNames}
    {vf : _} {V : Set Voc.𝕍} {ξ : UFormula Voc} {SX : Str Voc}
    (hok : RuleOk X Cau Sup hρ hall (.rule ℓ α p ts dl nx c vf) α p ts dl nx c V ξ SX)
    (hτ : SX.τ = (OS X Cau Sup hρ hall).τ)
    (hsig : ∀ m w, Signed α p ts (OS X Cau Sup hρ hall) w m → Signed α p ts SX w m)
    (hRS : ∀ j, RuleSat X Cau Sup hρ hall j (.rule ℓ α p ts dl nx c vf)) (Θ : (Voc.𝕍 → Voc.𝔻) → Prop) (j : ℕ) :
    ∀ w : Voc.𝕍 → Voc.𝔻, Θ w →
      (ruleClause α p ts dl nx c ξ).trig.sat (OS X Cau Sup hρ hall) w j →
      (ruleClause α p ts dl nx c ξ).eff.Holds SX (dlI X Cau Sup hρ hall) w j := by
  intro w _ htr
  have hfv := Mean.fv_clauseF c V hok.binds
  let w' : Val Voc := fun y => if y ∈ V then some (w y) else none
  have hagree : ∀ y ∈ V, w'.tot y = w y := fun y hy => Draft.Val.tot_eq (by simp [w', hy])
  have hdom : w'.dom = V := by
    ext y; simp only [Draft.Val.dom, Set.mem_setOf_eq, w']
    split_ifs with hy <;> simp [hy]
  have hcov' : w'.Covers V := fun y hy => by simp [w', hy]
  have hsat' : (Mean.clauseF c).sat (OS X Cau Sup hρ hall) w'.tot j :=
    (Mean.sat_congr _ _ w'.tot w j fun y hy => hagree y (by rw [hfv] at hy; exact hy)).2 htr
  have hmem := (Mean.clause_sem_iff (Mean.rowsAt_out j) c V hok.binds w').2 ⟨hdom, hsat'⟩
  have ha : evalList? w' ts = some (ts.map (Term.eval Voc w)) := by
    rw [Draft.evalList?_eq w' w ts fun y hy => by simp [w', hok.args hy]]
  have hξ : ∀ i, ξ.sat SX w'.tot i → ξ.sat SX w i := fun i h => hok.exfv w'.tot w i hagree h
  have hRS' := hRS j w' hmem _ ha
  cases dl with
  | none =>
    cases nx with
    | none =>
      exact hsig _ _ (signed_done hcons hok.notDef hRS' rfl)
    | some N =>
      simp only [ruleClause, LEff.Holds]
      rw [hτ]
      exact ⟨hRS'.1, hRS'.2.elim (fun hx => .inl (hξ j (hok.exNext N rfl rfl j w' hcov' hsat' hx)))
        fun hd => .inr (hsig _ _ (signed_done hcons hok.notDef hd rfl))⟩
  | some N =>
    simp only [ruleClause, LEff.Holds]
    rw [hτ, show (OS X Cau Sup hρ hall).τ = τI X Cau Sup hρ hall from rfl]
    rcases hRS' with ⟨hl, hN, hd⟩ | ⟨n, hjn, hat, hx | ⟨hl, hτ', hd⟩⟩
    · subst hN
      have hdl : dlI X Cau Sup hρ hall (τI X Cau Sup hρ hall j + 0) = j := by
        simpa using dl_eq X Cau Sup hρ hall (last_atTime X Cau Sup hρ hall hl) hl rfl
      refine .inr ?_
      rw [hdl]
      exact ⟨le_rfl, by simp, hsig _ _ (signed_done hcons hok.notDef hd rfl)⟩
    · exact .inl (hξ j (hok.exDelay N rfl j n w' hcov' hsat' hjn hat hx))
    · refine .inr ?_
      have hdl := dl_eq X Cau Sup hρ hall hat hl hτ'
      rw [hdl]
      exact ⟨hjn.le, hτ', hsig _ _ (signed_done hcons hok.notDef hd rfl)⟩

end EnfflashVerified.Trace
