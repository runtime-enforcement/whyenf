/-
  **Two policies with a future operator that a past-only version replaces.**

  The compiler rejects `script1` (nokia) and `logging_behavior__exe` (ic), as a table with an
  obligation reads the future. Without `EVENTUALLY[…]` in the places below it accepts them. This
  file proves that the past-only versions imply the originals, at each time-point of each infinite
  trace: `script1_past`, `logging_past`. (Nothing uses this file; the compiler does not rewrite
  policies.) The converse is false: the past-only versions ask for more.

  The syntax trees are those of the texts: `#guard` runs the parser on the texts at each build and
  compares its result (the kernel does not check that, the parser being `partial`).
-/
import Spec.Tool
import Spec.Final
import Efc.Export
import trusted.Program.Compiler.Parser

namespace EnfflashVerified.Gen.PastOnly
open Paper Efc

/-- The text parses to the tree `f`. -/
def parses (text : String) (f : Formula) : Bool :=
  match parseFormula text >>= Formula.init with
  | .ok g => Sexp.render (F.toSexp g) == Sexp.render (F.toSexp f)
  | .error _ => false

variable {M : Meaning V} {E : Finset (String × ℕ)}

theorem τ_mono (σ : Trace (voc M E).toSignature) (h : σ.length = ⊤) : Monotone σ.toStr.τ :=
  monotone_nat_of_le_succ fun i => by
    show σ.τ i ≤ σ.τ (i + 1)
    cases hs : σ.seq with
    | fin l => simp [Trace.length, hs, Seq.length] at h
    | inf f =>
      have := σ.mono i (f i) (f (i + 1)) (by simp [hs, Seq.get?]) (by simp [hs, Seq.get?])
      simpa [Trace.τ, hs, Seq.get?] using this

/-! ### The formulas of the trees -/

theorem i_full : interval (.U (.second 0)) = some (Interval.icc 0 ⊤ le_top) := rfl
theorem i_zero : ∃ h, interval (.B (.second 0) (.second 0)) = some (Interval.icc 0 (0 : ℕ) h) := ⟨by norm_num, rfl⟩
theorem i_ten : ∃ h, interval (.B (.second 0) (.minute 10 (-1))) = some (Interval.icc 0 (599 : ℕ) h) :=
  ⟨by norm_num, rfl⟩
theorem mem_icc0 {n m : ℕ} {h} : n ∈ Interval.icc 0 (m : ℕ) h ↔ n ≤ m := by
  show (0 ≤ n ∧ (n : ℕ∞) ≤ (m : ℕ)) ↔ _
  simp

theorem f_pred {e : String} {ts : List (Efc.Term String)} {φ : UFormula (voc M E)}
    (h : formula M E (mk (.pred e ts)) = some φ) :
    ∃ e' : {e // e ∈ E}, e'.1 = (e, ts.length) ∧ φ = .pred e' (terms M E ts) := by
  simp only [Efc.mk, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨e', he, rfl⟩ := h
  unfold event at he
  split at he
  · cases he; exact ⟨_, rfl, rfl⟩
  · cases he

theorem f_let {e : String} {ty ps} {a b : Formula} {φ : UFormula (voc M E)}
    (h : formula M E (mk (.flet e ty ps a b)) = some φ) :
    ∃ (e' : {e // e ∈ E}) (φa φb : UFormula (voc M E)), e'.1 = (e, ps.length) ∧ formula M E a = some φa ∧
      formula M E b = some φb ∧ φ = .letin e' (ps.map (·.1)) φa φb := by
  simp only [Efc.mk, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨e', he, φa, ha, φb, hb, rfl⟩ := h
  unfold event at he
  split at he
  · cases he; exact ⟨_, φa, φb, rfl, ha, hb, rfl⟩
  · cases he

theorem f_neg {a : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.neg a)) = some φ) :
    ∃ φa, formula M E a = some φa ∧ φ = .neg φa := by
  simp only [Efc.mk, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨φa, ha, rfl⟩ := h; exact ⟨φa, ha, rfl⟩

theorem f_ex {x : String} {a : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.exists x a)) = some φ) :
    ∃ φa, formula M E a = some φa ∧ φ = .ex x φa := by
  simp only [Efc.mk, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨φa, ha, rfl⟩ := h; exact ⟨φa, ha, rfl⟩

theorem f_all {x : String} {a : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.forall x a)) = some φ) :
    ∃ φa, formula M E a = some φa ∧ ∀ σ v i, φ.sat σ v i ↔ ∀ d, φa.sat σ (v.upd x d) i := by
  simp only [Efc.mk, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨φa, ha, rfl⟩ := h
  exact ⟨φa, ha, fun σ v i => by simp only [UFormula.sat, not_exists, not_not]⟩

theorem f_imp {s} {a b : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.imp s a b)) = some φ) :
    ∃ φa φb, formula M E a = some φa ∧ formula M E b = some φb ∧
      ∀ σ v i, φ.sat σ v i ↔ (φa.sat σ v i → φb.sat σ v i) := by
  simp only [Efc.mk, formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨φa, ha, φb, hb, rfl⟩ := h
  exact ⟨φa, φb, ha, hb, fun σ v i => by simp only [UFormula.sat, not_and, not_not]⟩

theorem f_or {s} {a b : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.or s [a, b])) = some φ) :
    ∃ φa φb, formula M E a = some φa ∧ formula M E b = some φb ∧ φ = Gen.or φa φb ∧
      ∀ σ v i, φ.sat σ v i ↔ (φa.sat σ v i ∨ φb.sat σ v i) := by
  simp only [Efc.mk, formula, form, disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨φa, ha, φb, hb, rfl⟩ := h
  exact ⟨φa, φb, ha, hb, rfl, fun σ v i => by simp only [Gen.or, UFormula.sat, not_and_or, not_not]⟩

theorem f_and {s} {a b : Formula} {fs : List Formula} {φ : UFormula (voc M E)}
    (h : formula M E (mk (.and s (a :: b :: fs))) = some φ) :
    ∃ φa φb, formula M E a = some φa ∧ conj M E (b :: fs) = some φb ∧ φ = .and φa φb := by
  simp only [Efc.mk, formula, form, conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨φa, ha, φb, hb, rfl⟩ := h
  exact ⟨φa, φb, ha, hb, rfl⟩

/-- `((e ∧ a) ∧ b) ∧ c` means `e ∧ ((a ∧ b) ∧ c)`. -/
theorem f_and3 {s} {e a b c : Formula} {φ : UFormula (voc M E)}
    (h : formula M E (mk (.and s [mk (.and s [mk (.and s [e, a]), b]), c])) = some φ) :
    ∃ φe φr, formula M E e = some φe ∧
      (∃ φ1 φ2 φ3, formula M E a = some φ1 ∧ formula M E b = some φ2 ∧ formula M E c = some φ3 ∧
        φr = .and (.and φ1 φ2) φ3) ∧
      φ.fv = (UFormula.and φe φr).fv ∧ ∀ σ v i, φ.sat σ v i ↔ (UFormula.and φe φr).sat σ v i := by
  simp only [Efc.mk, formula, form, conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, ⟨_, ⟨φe, he, φ1, h1, rfl⟩, φ2, h2, rfl⟩, φ3, h3, rfl⟩ := h
  refine ⟨φe, _, he, ⟨φ1, φ2, φ3, h1, h2, h3, rfl⟩, ?_, fun σ v i => ?_⟩
  · simp only [UFormula.fv, Set.union_assoc]
  · simp only [UFormula.sat, and_assoc]

theorem f_always {a : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.always (.U (.second 0)) a)) = some φ) :
    ∃ φa, formula M E a = some φa ∧ ∀ σ v i, φ.sat σ v i ↔ ∀ j ≥ i, φa.sat σ v j := by
  simp only [Efc.mk, formula, form, i_full, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨φa, ha, rfl⟩ := h
  refine ⟨φa, ha, fun σ v i => ?_⟩
  have hm : ∀ n : ℕ, n ∈ Interval.icc 0 ⊤ le_top := fun n => ⟨Nat.zero_le _, le_top⟩
  simp only [UFormula.sat, not_exists, not_and, implies_true, and_true, not_not, hm, true_implies]

theorem f_since {s} {a b : Formula} {φ : UFormula (voc M E)}
    (h : formula M E (mk (.since s (.U (.second 0)) a b)) = some φ) :
    ∃ φa φb, formula M E a = some φa ∧ formula M E b = some φb ∧
      ∀ σ v i, φ.sat σ v i ↔ ∃ j ≤ i, φb.sat σ v j ∧ ∀ k, j < k → k ≤ i → φa.sat σ v k := by
  simp only [Efc.mk, formula, form, i_full, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨φa, ha, φb, hb, rfl⟩ := h
  have hm : ∀ n : ℕ, n ∈ Interval.icc 0 ⊤ le_top := fun n => ⟨Nat.zero_le _, le_top⟩
  exact ⟨φa, φb, ha, hb, fun σ v i => by simp only [UFormula.sat, hm, true_and]⟩

/-! ### Script -/

/-- `[0, 1)`, in seconds. -/
abbrev I0 : Efc.Interval := .B (.second 0) (.second 0)
abbrev script (e : String) : Formula := mk (.pred e [.const (.str "script")])
abbrev op (e : String) : Formula := mk (.pred e [.const (.str "script"), .var "db", .var "data"])

/-- The policy, with `s` for the start and `e` for the end of the script (in both places). -/
def scriptTree (s e : Formula) : Formula :=
  mk (.always (.U (.second 0)) (mk (.forall "db" (mk (.forall "data" (mk (.imp .N
    (mk (.or .N [mk (.or .N [mk (.or .N [op "select", op "insert"]), op "delete"]), op "update"]))
    (mk (.or .N [mk (.since .N (.U (.second 0)) (mk (.neg (mk (.once I0 e)))) (mk (.once I0 s))),
      mk (.once I0 e)])))))))))

def scriptOrig : Formula := scriptTree (mk (.eventually I0 (script "start"))) (mk (.eventually I0 (script "end")))
def scriptPast : Formula := scriptTree (script "start") (script "end")

/-- `ONCE[0, 1)` and `EVENTUALLY[0, 1)`: at a time-point with the same timestamp. -/
theorem f_once {a : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.once I0 a)) = some φ) :
    ∃ φa, formula M E a = some φa ∧ ∀ σ v i, Monotone σ.τ →
      (φ.sat σ v i ↔ ∃ j ≤ i, σ.τ j = σ.τ i ∧ φa.sat σ v j) := by
  obtain ⟨h0, hi⟩ := i_zero
  simp only [Efc.mk, formula, form, hi, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨φa, ha, rfl⟩ := h
  refine ⟨φa, ha, fun σ v i hm => ?_⟩
  simp only [UFormula.sat, implies_true, and_true, mem_icc0]
  exact exists_congr fun j => and_congr_right fun hj => and_congr_left fun _ =>
    ⟨fun h => by have := hm hj; omega, fun h => by omega⟩

theorem f_ev {a : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.eventually I0 a)) = some φ) :
    ∃ φa, formula M E a = some φa ∧ ∀ σ v i, Monotone σ.τ →
      (φ.sat σ v i ↔ ∃ j ≥ i, σ.τ j = σ.τ i ∧ φa.sat σ v j) := by
  obtain ⟨h0, hi⟩ := i_zero
  simp only [Efc.mk, formula, form, hi, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨φa, ha, rfl⟩ := h
  refine ⟨φa, ha, fun σ v i hm => ?_⟩
  simp only [UFormula.sat, implies_true, and_true, mem_icc0]
  exact exists_congr fun j => and_congr_right fun hj => and_congr_left fun _ =>
    ⟨fun h => by have := hm hj; omega, fun h => by omega⟩

/-- The argument, for the time-points `s` and `e` of the script's starts and ends. -/
theorem script_core {τ : ℕ → ℕ} (hm : Monotone τ) (s e : ℕ → Prop) (i : ℕ)
    (h : (∃ j ≤ i, (∃ l ≤ j, τ l = τ j ∧ s l) ∧ ∀ k, j < k → k ≤ i → ¬ ∃ l ≤ k, τ l = τ k ∧ e l) ∨
      ∃ l ≤ i, τ l = τ i ∧ e l) :
    (∃ j ≤ i, (∃ l ≤ j, τ l = τ j ∧ ∃ m ≥ l, τ m = τ l ∧ s m) ∧
        ∀ k, j < k → k ≤ i → ¬ ∃ l ≤ k, τ l = τ k ∧ ∃ m ≥ l, τ m = τ l ∧ e m) ∨
      ∃ l ≤ i, τ l = τ i ∧ ∃ m ≥ l, τ m = τ l ∧ e m := by
  rcases h with ⟨j, hj, ⟨l, hl, ht, hs⟩, hk⟩ | ⟨l, hl, ht, he⟩
  · by_cases hE : ∃ l ≤ i, τ l = τ i ∧ ∃ m ≥ l, τ m = τ l ∧ e m
    · exact .inr hE
    · refine .inl ⟨j, hj, ⟨l, hl, ht, l, le_rfl, rfl, hs⟩, ?_⟩
      rintro k hjk hki ⟨l', hl', ht', m, hm', htm, hem⟩
      rcases le_total m k with h1 | h1
      · exact hk k hjk hki ⟨m, h1, by omega, hem⟩
      · rcases le_total m i with h2 | h2
        · exact hk m (by omega) h2 ⟨m, le_rfl, rfl, hem⟩
        · have := hm hki; have := hm h2
          exact hE ⟨i, le_rfl, rfl, m, h2, by omega, hem⟩
  · exact .inr ⟨l, hl, ht, l, le_rfl, rfl, he⟩

def scriptText : String := include_str "../../../../tests/benchmarks/nokia/whyenf/formulae/script1.mfotl"

#guard parses scriptText scriptOrig
#guard parses (scriptText.replace "EVENTUALLY[0,1) " "") scriptPast

/-- **Script: the past-only version implies the original**, at each time-point. -/
theorem script_past {φ ψ : UFormula (voc M E)} (hφ : formula M E scriptOrig = some φ)
    (hψ : formula M E scriptPast = some ψ) (σ : Trace (voc M E).toSignature) (i : ℕ)
    (h : ψ.satTr σ Val.empty i) : φ.satTr σ Val.empty i := by
  refine ⟨h.1, ?_⟩
  have hm := τ_mono σ h.1
  replace h := h.2
  generalize σ.toStr = σ at hm h
  obtain ⟨φ1, h1, e1⟩ := f_always hφ
  obtain ⟨ψ1, g1, d1⟩ := f_always hψ
  obtain ⟨φ2, h2, e2⟩ := f_all h1
  obtain ⟨ψ2, g2, d2⟩ := f_all g1
  obtain ⟨φ3, h3, e3⟩ := f_all h2
  obtain ⟨ψ3, g3, d3⟩ := f_all g2
  obtain ⟨α, φ4, ha, h4, e4⟩ := f_imp h3
  obtain ⟨β, ψ4, hb, g4, d4⟩ := f_imp g3
  cases Option.some.inj (ha.symm.trans hb)
  rw [e1]; rw [d1] at h
  intro j hj
  have h' := h j hj
  rw [e2]; rw [d2] at h'
  intro a
  have h'' := h' a
  rw [e3]; rw [d3] at h''
  intro b
  have h3' := h'' b
  rw [e4]; rw [d4] at h3'
  intro hp
  have h4' := h3' hp
  clear h h' h'' h3'
  generalize (Val.empty.upd "db" a).upd "data" b = v at h4' ⊢
  -- the original's parts
  obtain ⟨φ5, φ6, h5, h6, -, e5⟩ := f_or h4
  obtain ⟨φ7, φ8, h7, h8, e7⟩ := f_since h5
  obtain ⟨φ9, h9, rfl⟩ := f_neg h7
  cases Option.some.inj (h6.symm.trans h9)
  obtain ⟨φe', he', e6⟩ := f_once h6
  obtain ⟨φe, he, ee⟩ := f_ev he'
  obtain ⟨φs', hs', e8⟩ := f_once h8
  obtain ⟨φs, hs, es⟩ := f_ev hs'
  -- those of the past-only version
  obtain ⟨ψ5, ψ6, g5, g6, -, d5⟩ := f_or g4
  obtain ⟨ψ7, ψ8, g7, g8, d7⟩ := f_since g5
  obtain ⟨ψ9, g9, rfl⟩ := f_neg g7
  cases Option.some.inj (g6.symm.trans g9)
  obtain ⟨ψe, ge, d6⟩ := f_once g6
  obtain ⟨ψs, gs, d8⟩ := f_once g8
  cases Option.some.inj (he.symm.trans ge)
  cases Option.some.inj (hs.symm.trans gs)
  rw [d5, d7] at h4'
  rw [e5, e7]
  simp only [UFormula.sat, d6 _ _ _ hm, d8 _ _ _ hm] at h4'
  simp only [UFormula.sat, e6 _ _ _ hm, e8 _ _ _ hm, ee _ _ _ hm, es _ _ _ hm]
  exact script_core hm (fun j => φs.sat σ v j) (fun j => φe.sat σ v j) j h4'

/-! ### Logging behavior -/

/-- `[0, 10m)`, in seconds. -/
abbrev I9 : Efc.Interval := .B (.second 0) (.minute 10 (-1))
abbrev x (s : String) : Efc.Term String := .var s
abbrev lt' (e : String) (ps : List String) (a b : Formula) : Formula :=
  mk (.flet e (.Obs, .NonCau) (ps.map fun p => (p, none)) a b)
abbrev ev (e : String) (ts : List String) : Formula := mk (.pred e (ts.map .var))

def five : List String := ["subnet", "node_id", "count", "min", "max"]

/-- The body of the let `compute`, `((end' ∧ msg_count) ∧ min) ∧ max` as parsed. -/
def computeBody (end' : Formula) : Formula :=
  mk (.and .N [mk (.and .N [mk (.and .N [end', ev "msg_count" ["node_id", "subnet", "count"]]),
   mk (.agg "min" .min (x "m") ["subnet"] (ev "typical_behaviors" ["subnet", "m"]))]),
   mk (.agg "max" .max (x "m") ["subnet"] (ev "typical_behaviors" ["subnet", "m"]))])

def tooMany : Formula := mk (.eqConst (.app "gt" [.app "float_of_int" [x "count"],
  .app "fmul" [.app "float_of_int" [x "max"], .const (.float 1.1)]]) (.int 1))
def tooFew : Formula := mk (.eqConst (.app "lt" [.app "float_of_int" [x "count"],
  .app "fmul" [.app "float_of_int" [x "min"], .const (.float 0.9)]]) (.int 1))

def exceedsBody : Formula :=
  mk (.or .N [mk (.and .N [ev "compute" five, tooMany]), mk (.and .N [ev "compute" five, tooFew])])

def alertBody : Formula :=
  mk (.imp .N (mk (.and .N [ev "exceeds" five, mk (.neg (mk (.prev I9 (mk (.exists "a" (mk (.exists "b"
      (mk (.exists "c" (ev "exceeds" ["subnet", "node_id", "a", "b", "c"]))))))))))]))
    (ev "alert_continuous_violations" five))

/-- From the let `compute` on; `end'` says that no test ends. -/
def lastLets (end' : Formula) : Formula :=
  lt' "compute" five (computeBody end')
  (lt' "exceeds" five exceedsBody
  (mk (.forall "subnet" (mk (.forall "node_id" (mk (.forall "count" (mk (.forall "min" (mk (.forall "max"
    alertBody)))))))))))

/-- The policy. -/
def logTree (end' : Formula) : Formula :=
  lt' "node_added_to_subnet" ["node_id", "subnet"] (mk (.exists "node_addr" (mk (.or .N [
    ev "originally_in_subnet" ["node_id", "node_addr", "subnet"],
    ev "registry__node_added_to_subnet" ["node_id", "node_addr", "subnet"]]))))
  (lt' "node_removed_from_subnet" ["node_id"]
    (mk (.exists "node_addr" (ev "registry__node_removed_from_subnet" ["node_id", "node_addr"])))
  (lt' "in_subnet" ["node_id", "subnet"] (mk (.since .N (.U (.second 0))
    (mk (.neg (mk (.and .N [ev "node_removed_from_subnet" ["node_id"],
      mk (.once (.U (.second 0)) (ev "node_added_to_subnet" ["node_id", "subnet"]))]))))
    (ev "node_added_to_subnet" ["node_id", "subnet"])))
  (lt' "is_proper_tp" [] (mk (.once (.U (.second 1)) (mk .TT)))
  (lt' "relevant_node" ["node_id", "subnet"] (mk (.since .N (.U (.minute 10 0))
    (mk (.neg (mk (.and .N [mk (.neg (ev "in_subnet" ["node_id", "subnet"])),
      mk (.once (.U (.second 0)) (ev "in_subnet" ["node_id", "subnet"]))]))))
    (mk (.and .N [ev "in_subnet" ["node_id", "subnet"], ev "is_proper_tp" []]))))
  (lt' "relevant_log" ["node_id", "subnet", "level", "message", "i"]
    (mk (.exists "host_id" (mk (.exists "component" (mk (.and .N [mk (.and .N [mk (.and .N [
      ev "log" ["host_id", "node_id", "subnet", "component", "level", "message"],
      mk (.eqConst (.app "match" [x "component", .const (.str "^orchestrator::ic_execution_environment::")]) (.int 1))]),
      mk (.neg (mk (.eqConst (x "node_id") (.str ""))))]), ev "tp" ["i"]]))))))
  (lt' "msg_count" ["node_id", "subnet", "count"]
    (mk (.agg "count" .sum (x "c") ["node_id", "subnet"] (mk (.or .N [
      mk (.and .N [mk (.agg "c" .cnt (x "i") ["node_id", "subnet"]
        (mk (.once I9 (ev "relevant_log" ["node_id", "subnet", "level", "message", "i"])))),
        ev "relevant_node" ["node_id", "subnet"]]),
      mk (.and .N [ev "relevant_node" ["node_id", "subnet"], mk (.eqConst (x "c") (.int 0))])]))))
  (lt' "typical_behavior" ["subnet", "median"] (mk (.and .N [
    mk (.agg "median" .med (x "count") ["subnet"] (ev "msg_count" ["node_id", "subnet", "count"])),
    mk (.exists "n" (mk (.and .N [mk (.agg "n" .cnt (x "node_id") ["subnet"] (ev "relevant_node" ["node_id", "subnet"])),
      mk (.eqConst (.app "geq" [x "n", .const (.int 3)]) (.int 1))])))]))
  (lt' "typical_behaviors" ["subnet", "median"] (mk (.once I9 (ev "typical_behavior" ["subnet", "median"])))
  (lastLets end')))))))))

def logOrig : Formula := logTree (mk (.neg (mk (.eventually I9 (ev "end_test" [])))))
def logPast : Formula := logTree (mk (.neg (ev "end_test" [])))

def logText : String := include_str "../../../../tests/benchmarks/ic/enfguard/formulae/logging_behavior__exe.mfotl"

#guard parses logText logOrig
#guard parses (logText.replace "(NOT EVENTUALLY[0,10m) end_test())" "(NOT end_test())") logPast

/-- No event of `σ` has the name of the let `compute` or `exceeds`. -/
def NoLet (σ : Str (voc M E).toSignature) : Prop :=
  ∀ i, ∀ e ∈ σ.D i, e.e.1.1 ≠ "compute" ∧ e.e.1.1 ≠ "exceeds"

/-- The lets before `compute` are the same in both versions. -/
theorem peel {e : String} {ps : List String} {a b b' : Formula} (he : e ≠ "compute" ∧ e ≠ "exceeds")
    (H : ∀ {φ ψ : UFormula (voc M E)}, formula M E b = some φ → formula M E b' = some ψ →
      ∀ σ : Str (voc M E).toSignature, Monotone σ.τ → NoLet σ → ∀ v i, ψ.sat σ v i → φ.sat σ v i)
    {φ ψ : UFormula (voc M E)} (hφ : formula M E (lt' e ps a b) = some φ) (hψ : formula M E (lt' e ps a b') = some ψ)
    (σ : Str (voc M E).toSignature) (hm : Monotone σ.τ) (hn : NoLet σ) (v i) (h : ψ.sat σ v i) : φ.sat σ v i := by
  obtain ⟨e1, φa, φb, h1, h2, h3, rfl⟩ := f_let hφ
  obtain ⟨e2, ψa, ψb, g1, g2, g3, rfl⟩ := f_let hψ
  cases Option.some.inj (h2.symm.trans g2)
  obtain rfl : e1 = e2 := Subtype.ext (h1.trans g1.symm)
  refine H h3 g3 (σ.extend _ _ _ _) hm ?_ v i h
  rintro j ev' (hev | ⟨hev, -⟩)
  · exact hn j ev' hev
  · rw [hev, h1]; exact he

/-- `e(ts)` in a structure with the let `e`, when no other event has the name `e`. -/
theorem sat_let {σ : Str (voc M E).toSignature} {e : (voc M E).ℰ} {xs : List String} {X : Set String}
    {P : Val (voc M E) → ℕ → Prop} (hno : ∀ i, ∀ ev ∈ σ.D i, ev.e ≠ e) (ts v i) :
    (UFormula.pred e ts).sat (σ.extend e xs X P) v i ↔ ∃ ds, Term.evalList v ts = some ds ∧ ds.length = (voc M E).ι e ∧
      ∃ v' : Val (voc M E), v'.Covers X ∧ xs.map v' = ds.map some ∧ P v' i := by
  simp only [UFormula.sat]
  refine exists_congr fun ds => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ev, hev | ⟨he, v', h1, h2, h3⟩, h4, rfl⟩
    · exact absurd h4 (hno i ev hev)
    · exact ⟨by rw [← h4]; exact ev.arity, v', h1, h2, h3⟩
  · rintro ⟨hl, v', h1, h2, h3⟩
    exact ⟨⟨e, ds, hl⟩, .inr ⟨rfl, v', h1, h2, h3⟩, rfl, rfl⟩

/-- `e(ts)` where the structure is extended with another let. -/
theorem sat_other {σ : Str (voc M E).toSignature} {e e' : (voc M E).ℰ} {xs : List String} {X : Set String}
    {P : Val (voc M E) → ℕ → Prop} (he : e ≠ e') (ts v i) :
    (UFormula.pred e ts).sat (σ.extend e' xs X P) v i ↔ (UFormula.pred e ts).sat σ v i := by
  simp only [UFormula.sat]
  refine exists_congr fun ds => and_congr_right fun _ => exists_congr fun ev => ?_
  constructor
  · rintro ⟨hev | ⟨h1, -⟩, h2, h3⟩
    · exact ⟨hev, h2, h3⟩
    · exact absurd (h2.symm.trans h1) he
  · rintro ⟨hev, h⟩; exact ⟨.inl hev, h⟩

/-- A let whose body is `Z ∧ Q`, `Z` without variables: so are its instances. -/
theorem gate {Z : ℕ → Prop} {Q : Val (voc M E) → ℕ → Prop} {n : ℕ} {ts : List (Term (voc M E))} {xs : List String}
    {X : Set String} {P : Val (voc M E) → ℕ → Prop} (hP : ∀ v i, P v i ↔ Z i ∧ Q v i) (v i) :
    (∃ ds, Term.evalList v ts = some ds ∧ ds.length = n ∧
      ∃ v' : Val (voc M E), v'.Covers X ∧ xs.map v' = ds.map some ∧ P v' i) ↔
    Z i ∧ ∃ ds, Term.evalList v ts = some ds ∧ ds.length = n ∧
      ∃ v' : Val (voc M E), v'.Covers X ∧ xs.map v' = ds.map some ∧ Q v' i := by
  simp only [hP]
  constructor
  · rintro ⟨ds, h1, h2, v', h3, h4, h5, h6⟩; exact ⟨h5, ds, h1, h2, v', h3, h4, h6⟩
  · rintro ⟨h5, ds, h1, h2, v', h3, h4, h6⟩; exact ⟨ds, h1, h2, v', h3, h4, h5, h6⟩

/-- The argument: `Xo`, `Xp` say that a test ends (soon, now), `Q v i` that the counts exceed. -/
theorem log_core {τ : ℕ → ℕ} (hm : Monotone τ) (e Q0 P A : ℕ → Prop) (i : ℕ)
    (h : (¬ e i ∧ Q0 i) ∧ ¬ (i > 0 ∧ (¬ e (i - 1) ∧ P (i - 1)) ∧ τ i - τ (i - 1) ≤ 599) → A i)
    (h' : ((¬ ∃ m ≥ i, τ m - τ i ≤ 599 ∧ e m) ∧ Q0 i) ∧
      ¬ (i > 0 ∧ ((¬ ∃ m ≥ i - 1, τ m - τ (i - 1) ≤ 599 ∧ e m) ∧ P (i - 1)) ∧ τ i - τ (i - 1) ≤ 599)) : A i := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine h ⟨⟨fun he => h1 ⟨i, le_rfl, by omega, he⟩, h2⟩, ?_⟩
  rintro ⟨h4, ⟨h5, h6⟩, h7⟩
  refine h3 ⟨h4, ⟨?_, h6⟩, h7⟩
  rintro ⟨m, hm1, hm2, hm3⟩
  rcases Nat.lt_or_ge m i with h8 | h8
  · obtain rfl : m = i - 1 := by omega
    exact h5 hm3
  · have := hm (Nat.sub_le i 1)
    exact h1 ⟨m, h8, by omega, hm3⟩

theorem f_ev9 {a : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.eventually I9 a)) = some φ) :
    ∃ φa, formula M E a = some φa ∧ φ.fv = φa.fv ∧ ∀ σ v i,
      (φ.sat σ v i ↔ ∃ m ≥ i, σ.τ m - σ.τ i ≤ 599 ∧ φa.sat σ v m) := by
  obtain ⟨h0, hi⟩ := i_ten
  simp only [Efc.mk, formula, form, hi, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨φa, ha, rfl⟩ := h
  refine ⟨φa, ha, by simp [UFormula.fv], fun σ v i => ?_⟩
  simp only [UFormula.sat, implies_true, and_true, mem_icc0]

theorem f_prev9 {a : Formula} {φ : UFormula (voc M E)} (h : formula M E (mk (.prev I9 a)) = some φ) :
    ∃ φa, formula M E a = some φa ∧ ∀ σ v i,
      (φ.sat σ v i ↔ i > 0 ∧ φa.sat σ v (i - 1) ∧ σ.τ i - σ.τ (i - 1) ≤ 599) := by
  obtain ⟨h0, hi⟩ := i_ten
  simp only [Efc.mk, formula, form, hi, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨φa, ha, rfl⟩ := h
  exact ⟨φa, ha, fun σ v i => by simp only [UFormula.sat, mem_icc0]⟩

theorem f_eq {a : Efc.Term String} {d : Efc.Dom} {φ : UFormula (voc M E)} (h : formula M E (mk (.eqConst a d)) = some φ) :
    ∃ t d, φ = .eq t d := by
  simp only [Efc.mk, formula, form, Option.some.injEq] at h
  exact ⟨_, _, h.symm⟩

theorem f_end {φ ψ : UFormula (voc M E)} (hφ : formula M E (mk (.neg (mk (.eventually I9 (ev "end_test" []))))) = some φ)
    (hψ : formula M E (mk (.neg (ev "end_test" []))) = some ψ) :
    φ.fv = ∅ ∧ ψ.fv = ∅ ∧ ∀ σ : Str (voc M E).toSignature, ∃ e : ℕ → Prop, ∀ v i,
      (ψ.sat σ v i ↔ ¬ e i) ∧ (φ.sat σ v i ↔ ¬ ∃ m ≥ i, σ.τ m - σ.τ i ≤ 599 ∧ e m) := by
  obtain ⟨φ1, h1, rfl⟩ := f_neg hφ
  obtain ⟨ψ1, g1, rfl⟩ := f_neg hψ
  obtain ⟨φ2, h2, hfv, hs⟩ := f_ev9 h1
  cases Option.some.inj (h2.symm.trans g1)
  obtain ⟨e', -, rfl⟩ := f_pred g1
  have hf : (UFormula.pred (Voc := voc M E) e' (terms M E ([].map .var))).fv = ∅ := rfl
  refine ⟨hfv.trans hf, hf, fun σ => ⟨fun j => ∃ ev ∈ σ.D j, ev.e = e' ∧ ev.args = [], fun v i => ?_⟩⟩
  have hp : ∀ j, (UFormula.pred e' (terms M E ([].map .var))).sat σ v j ↔ ∃ ev ∈ σ.D j, ev.e = e' ∧ ev.args = [] := by
    intro j
    show (∃ ds, some [] = some ds ∧ ∃ ev ∈ σ.D j, ev.e = e' ∧ ev.args = ds) ↔ _
    constructor
    · rintro ⟨ds, h, r⟩; cases h; exact r
    · intro r; exact ⟨[], rfl, r⟩
  constructor
  · exact not_congr (hp i)
  · show ¬ _ ↔ _
    rw [hs]
    exact not_congr (exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ => hp m)

/-- The structure `σ` with a let `ec` whose body is `Z ∧ Q`: so are the instances of `ec`. -/
def Gated (e : (voc M E).ℰ) (σ : Str (voc M E).toSignature) (Z : ℕ → Prop)
    (R : List (Term (voc M E)) → Val (voc M E) → ℕ → Prop) : Prop :=
  ∀ ts v i, (UFormula.pred e ts).sat σ v i ↔ Z i ∧ R ts v i

/-- What the instances of a let with the body `Q` say. -/
def Inst (e : (voc M E).ℰ) (xs : List String) (X : Set String) (Q : Val (voc M E) → ℕ → Prop)
    (ts : List (Term (voc M E))) (v : Val (voc M E)) (i : ℕ) : Prop :=
  ∃ ds, Term.evalList v ts = some ds ∧ ds.length = (voc M E).ι e ∧
    ∃ v' : Val (voc M E), v'.Covers X ∧ xs.map v' = ds.map some ∧ Q v' i

theorem gated {σ : Str (voc M E).toSignature} {e : (voc M E).ℰ} {xs : List String} {X : Set String}
    {P : Val (voc M E) → ℕ → Prop} {Z : ℕ → Prop} {Q : Val (voc M E) → ℕ → Prop}
    (hno : ∀ i, ∀ ev ∈ σ.D i, ev.e ≠ e) (hP : ∀ v i, P v i ↔ Z i ∧ Q v i) :
    Gated e (σ.extend e xs X P) Z (Inst e xs X Q) := fun ts v i =>
  (sat_let hno ts v i).trans (gate hP v i)

/-- The body of `exceeds`, on structures where `compute` is `Z ∧ R`. -/
theorem exceeds_gated {φx : UFormula (voc M E)} (h : formula M E exceedsBody = some φx) {ec : {e // e ∈ E}}
    (hc : ec.1 = ("compute", 5)) (R : List (Term (voc M E)) → Val (voc M E) → ℕ → Prop) :
    ∃ Q : Val (voc M E) → ℕ → Prop, ∀ (σ : Str (voc M E).toSignature) (Z : ℕ → Prop),
      Gated ec σ Z R → ∀ v i, φx.sat σ v i ↔ Z i ∧ Q v i := by
  obtain ⟨φ1, φ2, a1, a2, -, a3⟩ := f_or h
  obtain ⟨φ3, φ4, b1, b2, rfl⟩ := f_and a1
  obtain ⟨φ5, φ6, b3, b4, rfl⟩ := f_and a2
  obtain ⟨ec1, c1, rfl⟩ := f_pred b1
  obtain rfl : ec1 = ec := Subtype.ext (c1.trans hc.symm)
  obtain ⟨ec2, c2, rfl⟩ := f_pred b3
  obtain rfl : ec1 = ec2 := Subtype.ext (hc.trans c2.symm)
  obtain ⟨t4, d4, rfl⟩ := f_eq (a := .app "gt" _) (by simpa only [conj, tooMany] using b2)
  obtain ⟨t6, d6, rfl⟩ := f_eq (a := .app "lt" _) (by simpa only [conj, tooFew] using b4)
  refine ⟨fun v i => R (terms M E (five.map .var)) v i ∧ (Term.eval v t4 = some d4 ∨ Term.eval v t6 = some d6),
    fun σ Z hg v i => ?_⟩
  rw [a3]
  show ((UFormula.pred ec1 _).sat σ v i ∧ Term.eval v t4 = some d4 ∨
    (UFormula.pred ec1 _).sat σ v i ∧ Term.eval v t6 = some d6) ↔ _
  rw [hg]
  tauto

/-- The alert, on structures where `exceeds` is `Zo ∧ R` and `Zp ∧ R`. -/
theorem alert_step {χ : UFormula (voc M E)} (h : formula M E alertBody = some χ) {ee : {e // e ∈ E}}
    (hx : ee.1 = ("exceeds", 5)) {R : List (Term (voc M E)) → Val (voc M E) → ℕ → Prop}
    {σo σp : Str (voc M E).toSignature} {τ : ℕ → ℕ} (hm : Monotone τ) {e : ℕ → Prop}
    (ho : Gated ee σo (fun j => ¬ ∃ m ≥ j, τ m - τ j ≤ 599 ∧ e m) R) (hp : Gated ee σp (fun j => ¬ e j) R)
    (hτo : σo.τ = τ) (hτp : σp.τ = τ)
    (hoth : ∀ ea : (voc M E).ℰ, ea.1 = ("alert_continuous_violations", 5) →
      ∀ ts v i, (UFormula.pred ea ts).sat σo v i ↔ (UFormula.pred ea ts).sat σp v i)
    (w i) (H : χ.sat σp w i) : χ.sat σo w i := by
  obtain ⟨χ6, χ7, k6, k7, l6⟩ := f_imp h
  rw [l6] at H ⊢
  obtain ⟨ea, m1, rfl⟩ := f_pred k7
  rw [hoth ea m1]
  obtain ⟨χ8, χ9, k8, k9, rfl⟩ := f_and k6
  obtain ⟨ee1, m2, rfl⟩ := f_pred k8
  obtain rfl : ee1 = ee := Subtype.ext (m2.trans hx.symm)
  obtain ⟨χ10, k10, rfl⟩ := f_neg k9
  obtain ⟨χ11, k11, l11⟩ := f_prev9 k10
  obtain ⟨χ12, k12, rfl⟩ := f_ex k11
  obtain ⟨χ13, k13, rfl⟩ := f_ex k12
  obtain ⟨χ14, k14, rfl⟩ := f_ex k13
  obtain ⟨ee2, m3, rfl⟩ := f_pred k14
  obtain rfl : ee1 = ee2 := Subtype.ext (hx.trans m3.symm)
  generalize (UFormula.pred ea _).sat σp w = A at H ⊢
  have key : ∀ (σ : Str (voc M E).toSignature) (Z : ℕ → Prop), Gated ee1 σ Z R → ∀ ts ts' j,
      ((UFormula.and (.pred ee1 ts) (.neg χ10)).sat σ w j ↔ (UFormula.pred ee1 ts).sat σ w j ∧ ¬ χ10.sat σ w j) ∧
      ((UFormula.ex (Voc := voc M E) "a" (.ex "b" (.ex "c" (.pred ee1 ts')))).sat σ w j ↔
        Z j ∧ ∃ a b c, R ts' (((w.upd "a" a).upd "b" b).upd "c" c) j) := by
    intro σ Z hg ts ts' j
    refine ⟨Iff.rfl, ?_⟩
    show (∃ a b c, (UFormula.pred ee1 ts').sat σ (((w.upd "a" a).upd "b" b).upd "c" c) j) ↔ _
    simp only [hg ts', exists_and_left]
  have eo := fun j => (key σo _ ho (terms M E (five.map .var))
    (terms M E (["subnet", "node_id", "a", "b", "c"].map .var)) j)
  have ep := fun j => (key σp _ hp (terms M E (five.map .var))
    (terms M E (["subnet", "node_id", "a", "b", "c"].map .var)) j)
  rw [(eo i).1, ho, l11, (eo (i - 1)).2, hτo]
  rw [(ep i).1, hp, l11, (ep (i - 1)).2, hτp] at H
  exact log_core hm e (fun j => R (terms M E (five.map .var)) w j) (fun j => ∃ a b c,
    R (terms M E (["subnet", "node_id", "a", "b", "c"].map .var)) (((w.upd "a" a).upd "b" b).upd "c" c) j) A i H

/-- The two last lets and the alert. -/
theorem last {φ ψ : UFormula (voc M E)}
    (hφ : formula M E (lastLets (mk (.neg (mk (.eventually I9 (ev "end_test" [])))))) = some φ)
    (hψ : formula M E (lastLets (mk (.neg (ev "end_test" [])))) = some ψ)
    (σ : Str (voc M E).toSignature) (hm : Monotone σ.τ) (hn : NoLet σ) (v i) (h : ψ.sat σ v i) : φ.sat σ v i := by
  obtain ⟨ec, φa, φb, h1, h2, h3, rfl⟩ := f_let hφ
  obtain ⟨ec', ψa, ψb, g1, g2, g3, rfl⟩ := f_let hψ
  obtain rfl : ec = ec' := Subtype.ext (h1.trans g1.symm)
  obtain ⟨φe, φr, he, ⟨φ1, φ2, φ3, r1, r2, r3, rfl⟩, hfa, hsa⟩ := f_and3 h2
  obtain ⟨ψe, ψr, ge, ⟨ψ1, ψ2, ψ3, s1, s2, s3, rfl⟩, hfb, hsb⟩ := f_and3 g2
  cases Option.some.inj (r1.symm.trans s1)
  cases Option.some.inj (r2.symm.trans s2)
  cases Option.some.inj (r3.symm.trans s3)
  generalize hr : UFormula.and (.and φ1 φ2) φ3 = φr at hfa hsa hfb hsb
  obtain ⟨fv1, fv2, hend⟩ := f_end he ge
  obtain ⟨e, hend⟩ := hend σ
  obtain ⟨ee, φx, φc, h4, h5, h6, rfl⟩ := f_let h3
  obtain ⟨ee', ψx, ψc, g4, g5, g6, rfl⟩ := f_let g3
  obtain rfl : ee = ee' := Subtype.ext (h4.trans g4.symm)
  cases Option.some.inj (h5.symm.trans g5)
  cases Option.some.inj (h6.symm.trans g6)
  have hnc : ∀ i, ∀ ev ∈ σ.D i, ev.e ≠ ec := fun i ev hev hh => (hn i ev hev).1 (by rw [hh, h1])
  have hne : ∀ i, ∀ ev ∈ σ.D i, ev.e ≠ ee := fun i ev hev hh => (hn i ev hev).2 (by rw [hh, h4])
  have hce : ec ≠ ee := fun hh => by have := h1.symm.trans (hh ▸ h4); simp at this
  have hfv : φa.fv = φr.fv := by rw [hfa]; simp [UFormula.fv, fv1]
  have hfv' : ψa.fv = φr.fv := by rw [hfb]; simp [UFormula.fv, fv2]
  rw [UFormula.sat, UFormula.sat] at h ⊢
  rw [hfv]; rw [hfv'] at h
  -- `compute`, then `exceeds`, on both sides
  have Co := gated (xs := (five.map fun p => (p, (none : Option Efc.Ty))).map (·.1)) (X := φr.fv) hnc
    (P := fun v' j => φa.sat σ v' j) (Q := fun v' j => φr.sat σ v' j)
    (fun v i => (hsa σ v i).trans (and_congr_left fun _ => (hend v i).2))
  have Cp := gated (xs := (five.map fun p => (p, (none : Option Efc.Ty))).map (·.1)) (X := φr.fv) hnc
    (P := fun v' j => ψa.sat σ v' j) (Q := fun v' j => φr.sat σ v' j)
    (fun v i => (hsb σ v i).trans (and_congr_left fun _ => (hend v i).1))
  have To : ∀ xs X P i, ∀ ev ∈ (σ.extend ec xs X P).D i, ev.e ≠ ee := by
    rintro xs X P i ev (hev | ⟨hev, -⟩)
    · exact hne i ev hev
    · rw [hev]; exact hce
  obtain ⟨Q, hQ⟩ := exceeds_gated h5 h1 (Inst ec ((five.map fun p => (p, (none : Option Efc.Ty))).map (·.1)) φr.fv
    fun v' j => φr.sat σ v' j)
  have Do := gated (σ := σ.extend ec ((five.map fun p => (p, (none : Option Efc.Ty))).map (·.1)) φr.fv
      fun v' j => φa.sat σ v' j)
    (xs := (five.map fun p => (p, (none : Option Efc.Ty))).map (·.1)) (X := φx.fv)
    (To _ _ _) (hQ _ _ Co)
  have Dp := gated (σ := σ.extend ec ((five.map fun p => (p, (none : Option Efc.Ty))).map (·.1)) φr.fv
      fun v' j => ψa.sat σ v' j)
    (xs := (five.map fun p => (p, (none : Option Efc.Ty))).map (·.1)) (X := φx.fv)
    (To _ _ _) (hQ _ _ Cp)
  -- the alert
  obtain ⟨χ1, k1, l1⟩ := f_all h6
  obtain ⟨χ2, k2, l2⟩ := f_all k1
  obtain ⟨χ3, k3, l3⟩ := f_all k2
  obtain ⟨χ4, k4, l4⟩ := f_all k3
  obtain ⟨χ5, k5, l5⟩ := f_all k4
  simp only [l1, l2, l3, l4, l5] at h ⊢
  intro d1 d2 d3 d4 d5
  refine alert_step k5 h4 hm Do Dp rfl rfl ?_ _ _ (h d1 d2 d3 d4 d5)
  intro ea hea ts v i
  have hae : ea ≠ ee := fun hh => by have := hea.symm.trans (hh ▸ h4); simp at this
  have hac : ea ≠ ec := fun hh => by have := hea.symm.trans (hh ▸ h1); simp at this
  rw [sat_other hae, sat_other hae, sat_other hac, sat_other hac]

/-- **Logging behavior: the past-only version implies the original**, at each time-point of the
    traces without events called `compute` or `exceeds`, the names of two lets (the traces of
    `Enforces` have only events of the signature). -/
theorem logging_past {φ ψ : UFormula (voc M E)} (hφ : formula M E logOrig = some φ)
    (hψ : formula M E logPast = some ψ) (σ : Trace (voc M E).toSignature)
    (hn : ∀ i, ∀ e ∈ σ.D i, e.e.1.1 ≠ "compute" ∧ e.e.1.1 ≠ "exceeds") (i : ℕ)
    (h : ψ.satTr σ Val.empty i) : φ.satTr σ Val.empty i := by
  refine ⟨h.1, ?_⟩
  refine peel (by decide) (peel (by decide) (peel (by decide) (peel (by decide) (peel (by decide) (peel (by decide)
    (peel (by decide) (peel (by decide) (peel (by decide) last)))))))) hφ hψ σ.toStr (τ_mono σ h.1) hn _ i h.2

/-! The hypotheses of the theorems hold for some events: the four formulas exist. -/

/-- The events of `script1`. -/
def Es : Finset (String × ℕ) := {("select",3),("insert",3),("delete",3),("update",3),("start",1),("end",1)}
/-- The events and lets of `logging_behavior__exe`. -/
def El : Finset (String × ℕ) := {("originally_in_subnet",3),("registry__node_added_to_subnet",3),
 ("registry__node_removed_from_subnet",2),("node_added_to_subnet",2),("node_removed_from_subnet",1),("in_subnet",2),("is_proper_tp",0),("relevant_node",2),("log",6),("tp",1),("relevant_log",5),
 ("msg_count",3),("typical_behavior",2),("typical_behaviors",2),("compute",5),("end_test",0),("exceeds",5),("alert_continuous_violations",5)}
theorem script_exists (M : Meaning V) : (formula M Es scriptOrig).isSome ∧ (formula M Es scriptPast).isSome := by
  refine ⟨rfl, rfl⟩
theorem logging_exists (M : Meaning V) : (formula M El logOrig).isSome ∧ (formula M El logPast).isSome := by
  refine ⟨rfl, rfl⟩

end EnfflashVerified.Gen.PastOnly
