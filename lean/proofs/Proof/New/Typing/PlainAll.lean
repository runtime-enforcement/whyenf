/-
  **No solution of the typing has a `disj` in its constraint** (for D4): `aux`, then `typeLet`.
-/
import Proof.New.Typing.Solve3
import Proof.New.Typing.State
import Proof.New.Typing.RuleClauses
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
open Efc Efc.Enf EnfflashVerified.LetMapOrder
namespace PlainAll
open Sat (Plain PlainL plainL_iff simp_plain)

def PS (ss : List Sol) : Prop := ∀ s ∈ ss, Plain s.2.1
def PV (v : Sols) : Prop := ∀ ss, v = .possible ss → PS ss
def PVs (vs : List Sols) : Prop := ∀ v ∈ vs, PV v
def PM (m : LetMap) : Prop := ∀ e d, m.find e = some d → PV d.cauSols ∧ PV d.supSols

theorem pv_imp {e : Err} : PV (.impossible e) := fun _ h => nomatch h
theorem pv_pos {ss : List Sol} (h : PS ss) : PV (.possible ss) := fun _ e => by cases e; exact h
theorem pv_map {f : List Sol → List Sol} (hf : ∀ ss, ∀ s ∈ f ss, ∃ s0 ∈ ss, s.2.1 = s0.2.1) {v : Sols} (h : PV v) : PV (v.map f) := by
  cases v with
  | impossible e => exact pv_imp
  | possible ss => exact pv_pos fun s hs => by obtain ⟨s0, h0, e⟩ := hf ss s hs; rw [e]; exact h _ rfl s0 h0
theorem ps_wrap {f : Deriv → Deriv} : ∀ ss : List Sol, ∀ s ∈ ss.map (fun (cs, c, d) => (cs, c, f d)), ∃ s0 ∈ ss, s.2.1 = s0.2.1 := fun ss s hs => by
  obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs; exact ⟨s0, h0, rfl⟩
theorem pv_wrap {f : Deriv → Deriv} {v : Sols} (h : PV v) : PV (wrapS f v) := pv_map ps_wrap h
theorem ps_filter (g : TF → TF) : ∀ ss : List Sol, ∀ s ∈ withFilter g ss, ∃ s0 ∈ ss, s.2.1 = s0.2.1 := fun ss s hs => by
  obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs; exact ⟨s0, h0, rfl⟩
theorem pv_filter {g : TF → TF} {v : Sols} (h : PV v) : PV (v.map (withFilter g)) := pv_map (ps_filter g) h
theorem pv_fix {m : LetMap} {v : Sols} (h : PV v) : PV (v.map (fixSols m)) := pv_map (fun ss s hs => by
  obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs; exact ⟨s0, h0, rfl⟩) h
theorem pv_label {l : String} {v : Sols} (h : PV v) : PV (addClauseLabel l v) := pv_map (fun ss s hs => by
  obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs; exact ⟨s0, h0, rfl⟩) h
theorem ps_app {a b : List Sol} (h : PS a) (h' : PS b) : PS (a ++ b) := fun s hs => (List.mem_append.1 hs).elim (h s) (h' s)
theorem pv_disj {a b : Sols} (h : PV a) (h' : PV b) : PV (Verdict.disj a b) := by
  cases a <;> cases b <;> first | exact pv_imp | exact h | exact h' | exact pv_pos (ps_app (h _ rfl) (h' _ rfl))
theorem pv_disjs {vs : List Sols} (h : PVs vs) : PV (Verdict.disjs vs) := by
  cases vs with
  | nil => exact pv_imp
  | cons v vs =>
    rw [Verdict.disjs]
    have h0 := h v (.head _)
    have h1 : PVs vs := fun w hw => h w (.tail _ hw)
    clear h
    induction vs generalizing v with
    | nil => exact h0
    | cons w vs ih => exact ih _ (pv_disj h0 (h1 w (.head _))) fun x hx => h1 x (.tail _ hx)
theorem ps_all : ∀ {vs : List Sols}, PVs vs → ∀ l, Verdict.all vs = .possible l → ∀ ss ∈ l, PS ss
  | [], _, l, e => by simp only [Verdict.all, Verdict.possible.injEq] at e; subst e; exact fun _ h => nomatch h
  | .possible c :: vs, h, l, e => by
    simp only [Verdict.all] at e
    split at e
    · rename_i cs e1
      cases e
      intro ss hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h _ (.head _) _ rfl
      · exact ps_all (fun w hw => h w (.tail _ hw)) _ e1 ss hs
    · cases e
  | .impossible c :: vs, h, l, e => by
    simp only [Verdict.all] at e
    split at e <;> cases e
theorem plain_tensor {l : List (List Sol)} (h : ∀ ss ∈ l, PS ss) {ss : List Sol} (hs : ss ∈ cartesian l) : Plain (tensorSol ss).2.1 := by
  have h1 := AuxRules.mem_cartesian.1 hs
  have h2 : ∀ s ∈ ss, Plain s.2.1 := by
    clear hs
    induction h1 with
    | nil => exact fun _ h => nomatch h
    | cons a _ ih =>
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h _ (.head _) _ a
      · exact ih (fun x hx => h x (.tail _ hx)) s hs
  simp only [tensorSol, Plain]
  exact plainL_iff.2 fun c hc => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc; exact h2 s hs
theorem pv_and {vs : List Sols} (h : PVs vs) : PV ((Verdict.all vs).bind fun sols => Verdict.disjs ((cartesian sols).map fun ss => .possible [tensorSol ss])) := by
  cases e : Verdict.all vs with
  | impossible _ => exact pv_imp
  | possible l =>
    exact pv_disjs fun v hv => by
      obtain ⟨ss, hs, rfl⟩ := List.mem_map.1 hv
      exact pv_pos fun s hs' => by rw [List.mem_singleton.1 hs']; exact plain_tensor (ps_all h l e) hs
theorem pv_tens {vs : List Sols} (h : PVs vs) : PV ((Verdict.all vs).map fun l => (cartesian l).map tensorSol) := by
  cases e : Verdict.all vs with
  | impossible _ => exact pv_imp
  | possible l =>
    refine pv_pos fun s hs => ?_
    obtain ⟨ss, hs2, rfl⟩ := List.mem_map.1 hs
    exact plain_tensor (ps_all h l e) hs2
theorem pvs_two {a b : Sols} (h : PV a) (h' : PV b) : PVs [a, b] := fun v hv => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption

/-! ## The steps that can fail -/

theorem mapM_all {α β : Type} {f : α → Except String β} {P : β → Prop} : ∀ {l : List α} {bs}, (∀ a ∈ l, ∀ b, f a = .ok b → P b) → l.mapM f = .ok bs → ∀ b ∈ bs, P b
  | [], bs, _, h => by rw [List.mapM_nil] at h; cases h; exact fun _ h => nomatch h
  | a :: l, bs, hf, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := except_bind_ok h
    obtain ⟨cs, h2, h⟩ := except_bind_ok h
    cases h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hf a (.head _) _ h1
    · exact mapM_all (fun a ha => hf a (.tail _ ha)) h2 x hx
theorem filterMapM_all {α β : Type} {f : α → Except String (Option β)} {P : β → Prop} : ∀ {l : List α} {bs}, (∀ a ∈ l, ∀ b, f a = .ok (some b) → P b) →
    l.filterMapM f = .ok bs → ∀ b ∈ bs, P b
  | [], bs, _, h => by rw [List.filterMapM_nil] at h; cases h; exact fun _ h => nomatch h
  | a :: l, bs, hf, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨b, h1, h⟩ := except_bind_ok h
    cases b with
    | none => exact filterMapM_all (fun a ha => hf a (.tail _ ha)) h
    | some b =>
      obtain ⟨cs, h2, h⟩ := except_bind_ok h
      cases h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hf a (.head _) _ h1
      · exact filterMapM_all (fun a ha => hf a (.tail _ ha)) h2 x hx

theorem pv_quant {ctx : Ctx} {m : LetMap} {p : Bool} {x : TVar} {ss : List Sol} (h : PS ss) {v : Sols} (e : quantClauses ctx m p x ss = .ok v) : PV v := by
  unfold quantClauses at e
  obtain ⟨vs, h1, e⟩ := except_bind_ok e
  cases e
  refine pv_disjs (mapM_all (P := PV) (fun s hs b hb => ?_) h1)
  obtain ⟨cs, c, d⟩ := s
  obtain ⟨cvs, -, hb⟩ := except_bind_ok hb
  split at hb
  · cases hb; exact pv_pos fun s hs' => by rw [List.mem_singleton.1 hs']; exact (h _ hs : Plain (cs, c, d).2.1)
  · cases hb; exact pv_imp
theorem ps_next {is : List Interval} {r : Bool} {ss ss' : List Sol} (h : PS ss) (e : nextClauses is r ss = .ok ss') : PS ss' := by
  unfold nextClauses at e
  refine filterMapM_all (P := fun s : Sol => Plain s.2.1) (fun s hs b hb => ?_) e
  obtain ⟨cs, c, d⟩ := s
  obtain ⟨cls, -, hb⟩ := except_bind_ok hb
  cases hc : optAll cls with
  | none => rw [hc] at hb; cases hb
  | some x => rw [hc] at hb; cases hb; exact (h _ hs : Plain (cs, c, d).2.1)

/-! ## `aux` -/
abbrev T : St → Prop := fun _ => True
abbrev PP (x : Enf.EM Sols) : Prop := Post T PV x
theorem tt {α : Type} {x : Enf.EM α} : Post T (fun _ => True) x := fun _ _ _ _ _ => ⟨trivial, trivial⟩
theorem ps_of {v : Sols} {ss : List Sol} (h : PV v) (e : v = .possible ss) : PS ss := h _ e
theorem pv_pred {df : LetD} {cl : List Clause} {w : Sols} (h : PV w) : PV (w.map fun sols => sols.map fun (_, c, _) => (cl, c, Deriv.leaf)) :=
  pv_map (fun ss s hs => by obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs; exact ⟨s0, h0, rfl⟩) h
theorem pv_leaf {cl : List Clause} {c : Constr} {d : Deriv} (h : Plain c) : PV (.possible [(cl, c, d)]) := pv_pos fun s hs => by rw [List.mem_singleton.1 hs]; exact h
theorem ps_nonempty {ss : List Sol} {p : Sol → Bool} (h : PS ss) : PS (ss.filter p) := fun s hs => h s (List.mem_filter.1 hs).1
/-- The solutions of `EVENTUALLY` and `ALWAYS`. -/
theorem ps_ev {ss ss' : List Sol} {g : Sol → Except String (Option Sol)} (h : PS ss) (hg : ∀ s s', g s = .ok (some s') → s'.2.1 = s.2.1) (e : ss.filterMapM g = .ok ss') : PS ss' :=
  filterMapM_all (P := fun s : Sol => Plain s.2.1) (fun s hs b hb => by rw [hg s b hb]; exact h s hs) e

theorem post_thr {e : String} : PP (liftE (.error e)) := post_lift fun _ h => by cases h
theorem ps_held {f : Deriv → Deriv} {ss : List Sol} (h : PS ss) : PS (ss.map fun x => (x.1, x.2.1, f x.2.2)) := fun s hs => by
  obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs; exact h s0 h0
theorem ps_nil : PS [] := fun _ h => nomatch h
theorem step_ev {F : List Clause → Except String (List (Option Clause))} {G : List (Option Clause) → Option (List Clause)} {g : Sol → Except String (Option Sol)}
    (hg : ∀ s, g s = (F s.1 >>= fun cls => pure ((G cls).map (·, s.2)))) (s s' : Sol) (h : g s = .ok (some s')) : s'.2.1 = s.2.1 := by
  rw [hg] at h
  obtain ⟨cls, -, h⟩ := except_bind_ok h
  cases e : G cls with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; cases h; rfl

theorem aux_plain {ctx : Ctx} {m : LetMap} (hm : PM m) : ∀ (k : Nat) (f : TF) (t : Enftype), F.size f ≤ k → PP (aux ctx m t f) := by
  intro k
  induction k with
  | zero => intro f t hk; rw [F.size_form] at hk; omega
  | succ k ih =>
    intro f t hk
    have hs := F.size_form f
    have L : ∀ (fs : List TF) t, F.sizeL fs ≤ k → Post T PVs (auxL ctx m t fs) := by
      intro fs
      induction fs with
      | nil => intro t _; rw [auxL]; exact post_pure fun _ h => nomatch h
      | cons f fs il =>
        intro t hk; rw [F.sizeL] at hk; rw [auxL]
        refine post_bind (ih f t (by omega)) fun v hv => post_bind (il t (by omega)) fun vs hvs => post_pure fun w hw => ?_
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hv
        · exact hvs w hw
    have O : ∀ (fs l : List TF) t, F.sizeL fs ≤ k → PP (runOr ctx m t l fs) := by
      intro fs
      induction fs with
      | nil => intro l t _; rw [runOr]; exact post_pure pv_imp
      | cons f fs il =>
        intro l t hk; rw [F.sizeL] at hk; rw [runOr]
        exact post_bind (il _ t (by omega)) fun v hv => post_bind (ih f t (by omega)) fun w hw => post_pure (pv_disj (pv_filter (pv_wrap hw)) hv)
    have A : ∀ (fs l : List TF) t, F.sizeL fs ≤ k → PP (runAnd ctx m t l fs) := by
      intro fs
      induction fs with
      | nil => intro l t _; rw [runAnd]; exact post_pure pv_imp
      | cons f fs il =>
        intro l t hk; rw [F.sizeL] at hk; rw [runAnd]
        exact post_bind (il _ t (by omega)) fun v hv => post_bind (ih f t (by omega)) fun w hw => post_pure (pv_disj (pv_filter (pv_wrap hw)) hv)
    rw [aux]
    dsimp only
    repeat' first
      | exact post_thr
      | refine post_bind (Q := PV) ?_ (fun _ h => post_pure (pv_fix h))
      | refine post_bind (Q := PV) (ih _ _ ?_) (fun v hv => ?_)
      | refine post_bind (Q := PVs) (L _ _ ?_) (fun v hv => ?_)
      | refine post_bind (Q := PV) (O _ _ _ ?_) (fun v hv => ?_)
      | refine post_bind (Q := PV) (A _ _ _ ?_) (fun v hv => ?_)
      | exact O _ _ _ (by have e := ‹F.form f = _›; rw [e] at hs; simp only [Form.size, F.sizeL] at hs; omega)
      | exact A _ _ _ (by have e := ‹F.form f = _›; rw [e] at hs; simp only [Form.size, F.sizeL] at hs; omega)
      | refine post_bind (Q := PS) (post_lift fun a ha => ps_next ?_ ha) (fun v hv => ?_)
      | refine post_bind (Q := PS) (post_lift fun a ha => ps_ev ?_ ?_ ha) (fun v hv => ?_)
      | exact post_lift fun a ha => pv_quant (ps_of (pv_wrap ‹PV _›) ‹_›) ha
      | exact post_pure pv_imp
      | exact post_pure (pv_wrap ‹PV _›)
      | exact post_pure (pv_filter (pv_wrap ‹PV _›))
      | exact post_pure (pv_label (pv_wrap ‹PV _›))
      | exact post_pure (pv_and ‹PVs _›)
      | exact post_pure (pv_tens ‹PVs _›)
      | exact post_pure (pv_tens (pvs_two ‹PV _› ‹PV _›))
      | exact post_pure (pv_pred (hm _ _ ‹_›).1)
      | exact post_pure (pv_pred (hm _ _ ‹_›).2)
      | exact post_pure (pv_leaf (by simp only [Plain, PlainL, and_self]))
      | split
      | refine post_bind (Q := fun _ => True) tt (fun _ _ => ?_)
    all_goals first
      | exact ps_nil
      | exact ps_held (ps_of ‹PV _› ‹_›)
      | exact ps_held (ps_of ‹PV _› rfl)
      | exact ps_of (pv_wrap ‹PV _›) ‹_›
      | exact post_pure (pv_pos ‹PS _›)
      | exact post_pure (pv_pos (ps_nonempty ‹PS _›))
      | exact post_pure (pv_map (fun ss s hs => by obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs; exact ⟨s0, h0, rfl⟩) (hm _ _ ‹_›).1)
      | exact post_pure (pv_map (fun ss s hs => by obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs; exact ⟨s0, h0, rfl⟩) (hm _ _ ‹_›).2)
      | exact post_pure (pv_disj (pv_filter (pv_wrap (by assumption))) (pv_filter (pv_wrap (by assumption))))
      | (intro s s' h
         obtain ⟨cls, -, h⟩ := except_bind_ok h
         split at h
         · split at h
           · cases h; rfl
           · cases h
         · cases h)
      | skip
    all_goals
      have e := ‹F.form f = _›
      rw [e] at hs
      simp only [Form.size, F.sizeL] at hs
    all_goals first
      | omega
      | (have := size_lastNext ‹TF›; omega)
      | (have := F.size_lt_sizeL (List.mem_of_getLast? ‹List.getLast? _ = _›); omega)
      | (have := size_subst _ _ ‹subst _ _ = _›; omega)
      | (simp only [F.size, Form.size]; omega)
      | (simp only [F.size, Form.size, F.sizeL]; omega)
      | trace_state
end PlainAll
