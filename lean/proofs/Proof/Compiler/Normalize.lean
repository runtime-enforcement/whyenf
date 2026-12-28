/-
  `normalizeTrigger` with `p = true` keeps the meaning of the trigger: each step pulls a guard
  (`pullGuard_ok`, `pullGuard_rev`), and quantified triggers are refused.
-/
import Proof.Compiler.Guard

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

theorem normalize_fold (hN : DomOk N) (ctx : Enf.Ctx) (m : Enf.LetMap) {t : Enf.Trigger} (h : TOk (S := S) N t) :
    ∀ (xs : List Efc.TVar) {t' : Enf.Trigger},
      xs.foldr (fun x v => match v with
        | .possible [t] =>
          if Enf.hasQuant t.filter || t.guards.any (·.any Enf.hasQuant) then .impossible (.rule "quantified trigger") else
          match Enf.pullGuard ctx m x true t with
          | none => .impossible (.rule "not guarded")
          | some t => .possible [t]
        | other => other) (Enf.Verdict.possible [t]) = .possible [t'] →
      TOk (S := S) N t' ∧ ∀ (σ : Draft.Str S.voc) w i, TS (S := S) N t' σ w i ↔ TS N t σ w i
  | [], t', hf => by
    simp only [List.foldr_nil, Enf.Verdict.possible.injEq, List.cons.injEq, and_true] at hf
    subst hf; exact ⟨h, fun _ _ _ => Iff.rfl⟩
  | x :: xs, t', hf => by
    simp only [List.foldr_cons] at hf
    generalize hr : xs.foldr _ (Enf.Verdict.possible [t]) = r at hf
    match r, hf with
    | .possible [t1], hf =>
      obtain ⟨hok1, hiff1⟩ := normalize_fold hN ctx m h xs hr
      simp only at hf
      by_cases hq : (Enf.hasQuant t1.filter || t1.guards.any (·.any Enf.hasQuant)) = true
      · rw [if_pos hq] at hf; cases hf
      · rw [if_neg hq] at hf
        cases hp : Enf.pullGuard ctx m x true t1 with
        | none => rw [hp] at hf; cases hf
        | some t2 =>
          rw [hp] at hf
          simp only [Enf.Verdict.possible.injEq, List.cons.injEq, and_true] at hf
          subst hf
          have hq1 : Enf.hasQuant t1.filter = false := by
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hq; exact hq.1
          have k := pullGuard_ok hN hok1 hq1 hp
          exact ⟨k.1, fun σ w i => ⟨fun hs => (hiff1 σ w i).1 (pullGuard_rev hN hok1 hq1 hp σ w i hs),
            fun hs => k.2.2 σ w i ((hiff1 σ w i).2 hs)⟩⟩
    | .impossible _, hf => cases hf
    | .possible [], hf => cases hf
    | .possible (_ :: _ :: _), hf => cases hf

/-- **`normalizeTrigger` keeps the meaning of the trigger** (with `p = true`). -/
theorem normalize_iff (hN : DomOk N) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {t t' : Enf.Trigger} (h : TOk (S := S) N t) (hn : Enf.normalizeTrigger ctx m vars t true = .possible [t']) :
    TOk (S := S) N t' ∧ ∀ (σ : Draft.Str S.voc) w i, TS (S := S) N t' σ w i ↔ TS N t σ w i :=
  normalize_fold hN ctx m h _ hn

end EnfflashVerified
