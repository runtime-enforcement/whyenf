/- **No `disj` in the constraints of a LET** (`typeLet`), for D4. -/
import Proof.New.Typing.PlainAll
import Proof.New.Typing.Fold
import Proof.Compiler.Load
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf EnfflashVerified.LetMapOrder EnfflashVerified.LoadProof
namespace PlainAll
open Sat (Plain PlainL plainL_iff simp_plain)

theorem pv_replay {ctx : Ctx} {m : LetMap} {t : Enftype} {f : TF} {v w : Sols} (h : PV v) (e : replaySols ctx m t f v = .ok w) : PV w := by
  unfold replaySols at e
  cases v with
  | impossible _ => cases e; exact pv_imp
  | possible ss =>
    dsimp only at e
    cases hp : f.plain with
    | false => rw [hp] at e; cases e
    | true =>
      rw [hp] at e
      obtain ⟨ss', h1, e⟩ := except_bind_ok (x := ss.mapM _) e
      cases e
      refine pv_pos (mapM_all (P := fun s : Sol => Plain s.2.1) (fun s hs b hb => ?_) h1)
      obtain ⟨cs, c, d⟩ := s
      split at hb
      · split at hb
        · cases hb
        · cases hb; exact (h _ rfl _ hs : Plain (cs, c, d).2.1)
      · cases hb
theorem pv_setE {e : String} {args : List TT} {t : Enftype} {v : Sols} (h : PV v) :
    PV (v.map (·.map fun (s : Sol) => (s.1.map (guardLetClause e args t), Constr.acSimplify (.conj [s.2.1, .geq e t, .leq e t]), s.2.2))) := by
  cases v with
  | impossible _ => exact pv_imp
  | possible ss =>
    refine pv_pos fun s hs => ?_
    obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs
    refine simp_plain _ ?_
    simp only [Plain, PlainL, and_true]
    exact h _ rfl _ h0
theorem pv_merge {a b : Sols} (h : PV a) (h' : PV b) : PV (Verdict.conj mergeClausesConstr a b) := by
  cases a <;> cases b <;> first | exact pv_imp | skip
  refine pv_pos fun s hs => ?_
  obtain ⟨ss, h1, rfl⟩ := List.mem_map.1 hs
  exact simp_plain _ (plain_tensor (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h _ rfl
    · exact h' _ rfl) h1)

variable {ctx : Ctx} {m : LetMap}
theorem auxSols_plain (hm : PM m) {ld : LetD} : Post T (fun r => PV r.1 ∧ PV r.2.1) (typeLetAuxSols ctx m ld) := by
  unfold typeLetAuxSols
  refine post_bind (aux_plain hm _ _ _ (Nat.le_refl _)) fun a ha => ?_
  refine post_bind (post_get.weak) fun _ _ => ?_
  refine post_bind (post_lift fun b hb => pv_replay ha hb) fun b hb => ?_
  refine post_bind (aux_plain hm _ _ _ (Nat.le_refl _)) fun c hc => ?_
  refine post_bind (post_get.weak) fun _ _ => ?_
  refine post_bind (post_lift fun d hd => pv_replay hc hd) fun d hd => ?_
  exact post_pure ⟨pv_setE (pv_fix hb), pv_setE (pv_fix hd)⟩
theorem letAux_plain (hm : PM m) {ld : LetD} {t : Trigger} : Post T (fun r => PV r.1 ∧ PV r.2.1) (typeLetAux ctx m ld t) := by
  unfold typeLetAux
  refine post_bind (auxSols_plain hm) fun a ha => ?_
  refine post_bind tt fun _ _ => ?_
  refine post_bind tt fun _ _ => ?_
  exact post_pure ha

theorem pm_set (hm : PM m) {n : String} {d : LetD} (h : PV d.cauSols) (h' : PV d.supSols) : PM (m.set n d) := fun e x hx => by
  by_cases q : e = n
  · subst q; rw [find_set_self] at hx; cases hx; exact ⟨h, h'⟩
  · rw [find_set_ne _ _ _ _ q] at hx; exact hm e x hx

theorem let_plain (hm : PM m) {errs : List Err} {ld : LetD} (hc : PV ld.cauSols) (hs : PV ld.supSols) :
    Post T (fun r => PM r.1) (typeLet ctx m errs ld) := by
  unfold typeLet
  dsimp only
  split
  · split
    · exact post_pure hm
    · exact post_pure hm
    · exact post_pure hm
    · rename_i i f g hg tf tg ef eg
      refine post_bind (letAux_plain hm) fun a ha => ?_
      refine post_bind (letAux_plain hm) fun b hb => ?_
      refine post_bind tt fun _ _ => ?_
      refine post_bind tt fun _ _ => ?_
      refine post_bind tt fun _ _ => ?_
      refine post_pure (pm_set hm ?_ ?_)
      · dsimp only; split
        · exact pv_filter hb.1
        · exact pv_imp
      · dsimp only; split
        · exact pv_filter (pv_merge ha.2 hb.2)
        · exact pv_filter ha.2
    · exact post_pure hm
  · split
    · exact post_pure hm
    · refine post_bind (letAux_plain hm) fun a ha => ?_
      refine post_bind tt fun _ _ => ?_
      refine post_bind tt fun _ _ => ?_
      refine post_pure (pm_set hm ?_ hs)
      dsimp only; split
      · exact ha.1
      · exact pv_imp
    · exact post_pure hm
  · split
    · exact post_pure hm
    · refine post_bind (letAux_plain hm) fun a ha => ?_
      refine post_bind tt fun _ _ => ?_
      exact post_pure (pm_set hm hc hs)
    · exact post_pure hm
  · split
    · exact post_pure hm
    · refine post_bind (letAux_plain hm) fun a ha => ?_
      refine post_bind tt fun _ _ => ?_
      exact post_pure (pm_set hm hc hs)
    · exact post_pure hm
  · split
    · exact post_pure hm
    · refine post_bind (letAux_plain hm) fun a ha => ?_
      refine post_bind tt fun _ _ => ?_
      exact post_pure (pm_set hm hc hs)
    · exact post_pure hm
  · split
    · refine post_bind tt fun _ _ => ?_
      split
      · refine post_bind tt fun _ _ => ?_
        exact post_pure (pm_set hm hc hs)
      · exact post_pure (pm_set hm hc hs)
    · refine post_bind tt fun _ _ => ?_
      refine post_bind (letAux_plain hm) fun a ha => ?_
      refine post_bind tt fun _ _ => ?_
      refine post_bind tt fun _ _ => ?_
      exact post_pure (pm_set hm ha.1 ha.2)
    · exact post_pure hm

theorem ps_tag {n : String} {ss : List Sol} (h : PS ss) : PS (tagOptions n ss) := by
  unfold tagOptions
  split
  · exact h
  · exact h
  · intro s hs
    obtain ⟨⟨⟨cs, c, d⟩, i⟩, h0, rfl⟩ := List.mem_map.1 hs
    refine simp_plain _ ?_
    simp only [Plain, PlainL, and_true]
    exact (h _ (List.of_mem_zip h0).1 : Plain (cs, c, d).2.1)
end PlainAll
