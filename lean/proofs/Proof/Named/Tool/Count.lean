/-
  **A run of the tool on the first `C` entries** (`turns_upto`): it follows Algorithm 1 as long as the numbers of the
  time-points up to these entries are right; and **how many time-points there are up to the time of the last one**
  (`few_upto`), if the tool has done these entries.
-/
import Proof.Named.Tool.Run
import Proof.PlaceOrd
import Proof.Few

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

namespace OnLoaded.Loop

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {sg : Efc.Sig} {l : Efc.Core.Loaded} {S : Sem V} {rd : String → Prop}
  {inN : ℕ → Set (U32 × List V)} (X : Ext.XProgram S.voc) (Cau Sup : Set U32)
  (hCau : ∀ C, InDB (V := S.voc) ∅ Cau C → Legal M E l (Causable M E sg) C)
  (hSup : ∀ C, InDB (V := S.voc) ∅ Sup C → Legal M E l (Suppressable M E sg) C) (hnd : l.names.Nodup)
include hCau hSup hnd

/-- The ideal enforcer follows the one by numbers also within an iteration. -/
theorem part_ideal {ρ : Trace (voc M E).toSignature} {ρN : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hN : IsNum rd l inN ρ ρN) (hall : ∀ k, ∃ st σ, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some (some st, σ))
    (j : ℕ) (ts : List ℕ) {stN} (hr : (mid (EnfflashVerified.enforcer X Cau Sup) ρN j).bind
      (proLoop (EnfflashVerified.enforcer X Cau Sup) ts) = some stN) (hs : stN.1.isSome) :
    ∃ st, (mid (ideal M E sg l inN X Cau Sup) ρ j).bind (proLoop (ideal M E sg l inN X Cau Sup) ts) = some st ∧
      st.2.len = stN.2.len := by
  have hrun : ∀ k st, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some st → st.1.isSome := fun k st h => by
    obtain ⟨s, σ, h'⟩ := hall k; rw [h'] at h; cases h; rfl
  obtain ⟨xs, σN, hk⟩ := hall j
  obtain ⟨σ, hrσ, h⟩ := run_ideal (rd := rd) (inN := inN) (P := fun _ => True) X Cau Sup hCau hSup hnd (fun _ _ _ _ => trivial) hρ hN
    (fun _ _ _ => trivial) hrun j _ hk
  dsimp only at hrσ h
  have hlen := h.len
  obtain ⟨-, hNτ, hNi, hND⟩ := hN
  have hτ : ρN.τ j = ρ.τ j := congrFun hNτ j
  unfold mid at hr
  rw [hk] at hr
  obtain ⟨st1, hm, hr⟩ := Option.bind_eq_some_iff.1 hr
  have hm : mu1 (EnfflashVerified.enforcer X Cau Sup) (ρ.τ j) (ρN.D j) (some xs, σN) = some st1 := by rw [← hτ]; exact hm
  cases hmu : Ext.mu X xs σN.len (ρ.τ j) ((fun ev => (ev.e, ev.args)) '' ρN.D j ∪ fixedEvents X (false, σN.len, (ρ.τ j))) with
  | none =>
    simp only [mu1, EnfflashVerified.enforcer, hmu] at hm
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [num_none X Cau Sup _ _ stN hr] at hs; cases hs
  | some r =>
    obtain ⟨xs', C, N⟩ := r
    by_cases hin : InDB (V := S.voc) ∅ Cau C ∧ InDB (V := S.voc) ∅ Sup N
    · simp only [mu1, EnfflashVerified.enforcer, hmu, dif_pos hin] at hm
      obtain ⟨σN1, hs1, rfl⟩ := Option.map_eq_some_iff.1 hm
      rw [shown_empty, shown_empty] at hs1
      have hfin := (canSnoc_of hs1).2.1
      have hfC : C.Finite := finite_of_toDB hin.1 (hfin.subset Set.subset_union_right)
      have hfρ : (ρ.D j).Finite := by
        unfold Trace.D
        cases hg : ρ.seq.get? j with
        | none => exact Set.finite_empty
        | some p => exact ρ.finite j p hg
      obtain ⟨σ1, h1, h2⟩ := h.snoc (D := (ρ.D j \ (visible M E l (Suppressable M E sg) N).1) ∪ (visible M E l (Causable M E sg) C).1) hs1
        ((hfρ.subset Set.sdiff_subset).union (visible_finite hfC))
        (dr_mu hnd (hCau C hin.1) (hSup N hin.2) hin.1 hin.2 (hND j)) (fun _ _ => trivial)
      obtain ⟨σ', h3, h4⟩ := proLoop_ideal (inN := inN) X Cau Sup hCau hnd (fun _ _ _ _ => trivial) (j + 1) _ xs' σ1 σN1 stN h2 hr hs
      refine ⟨(stN.1.map (·, j + 1), σ'), ?_, h4.len⟩
      have hm' : mu1 (ideal M E sg l inN X Cau Sup) (ρ.τ j) (ρ.D j) (some (xs, j), σ) = some (some (xs', j + 1), σ1) := by
        rw [show (fun ev : Draft.Event S.voc.toSignature => (ev.e, ev.args)) '' ρN.D j = _ from hNi j] at hmu
        simp only [mu1, ideal, hlen, hmu, if_pos hin]
        rw [h1]; rfl
      have he : mid (ideal M E sg l inN X Cau Sup) ρ j = some (some (xs', j + 1), σ1) := by
        unfold mid; rw [hrσ]; exact hm'
      rw [he]; exact h3
    · simp only [mu1, EnfflashVerified.enforcer, hmu, dif_neg hin] at hm
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hm
      rw [num_none X Cau Sup _ _ stN hr] at hs; cases hs

end

end OnLoaded.Loop

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded}
  {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop}
  (hS : Setting M E H sg c l G X Cau Sup W ds tp ts otp P)
  {inp : ℕ → (Entry V)} {hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n}

theorem Inv.len_lt {d : Tool V} {xs σ t₀ τ} (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) : σ.len < 2 ^ 63 := by
  have := h.output
  scalar_tac

include hS

/-- **The tool follows Algorithm 1 on the first `C` entries**, or has stopped for a reason of the statement, or has begun
    a later entry. -/
theorem turns_upto {C T : ℕ} (hT : ∀ m < C, timeAt inp m ≤ T) (hP : ∀ b len t', len < 2 ^ 63 → (b = true ∨ t' ≤ T) → P (b, len, t'))
    (hstart : Ret (start H c log) (Started l G ds tp ts otp))
    (hrun : ∀ k, ∃ xs σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (some (xs, k), σ))
    (hres : Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log) (stops : ℕ → ℕ) :
    ∀ n, (∃ d xs σ t₀ τ, turns H c log stops inp n = .ok d ∧ Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ ∧ d.begun ≤ C) ∨
      (∃ s, turns H c log stops inp n = .error s ∧ StopOk sg c inp s) ∨
      ∃ m ≤ n, ∃ d, turns H c log stops inp m = .ok d ∧ C < d.begun
  | 0 => by
    rcases outcome_ret hstart with ⟨enf, -, hr, hp⟩ | ⟨e, he, hr⟩
    · exact .inl ⟨⟨enf, 0, []⟩, _, _, 0, 0, by unfold turns; rw [hr], inv_start hS hp, Nat.zero_le _⟩
    · exact .inr (.inl ⟨.failed (some e), by unfold turns; rw [hr], e, he, rfl⟩)
  | n + 1 => by
    rcases turns_upto hT hP hstart hrun hres stops n with ⟨d, xs, σ, t₀, τ, hd, hI, hC⟩ | ⟨s, hs, hok⟩ | ⟨m, hm, h⟩
    · have h1 : turns H c log stops inp (n + 1) = turn H c log stops inp d := by rw [turns, hd]
      rcases turn_inv hS hrun hres stops hI fun b t' hb => hP b _ t' hI.len_lt
        (hb.imp_right fun h => h.2.trans_le (hT _ (by omega))) with ⟨d', xs', σ', t₀', τ', h2, h3⟩ | ⟨s, h2, h3⟩
      · by_cases hC' : d'.begun ≤ C
        · exact .inl ⟨d', xs', σ', t₀', τ', h1.trans h2, h3, hC'⟩
        · exact .inr (.inr ⟨n + 1, le_rfl, d', h1.trans h2, by omega⟩)
      · exact .inr (.inl ⟨s, h1.trans h2, h3⟩)
    · exact .inr (.inl ⟨s, by rw [turns, hs], hok⟩)
    · exact .inr (.inr ⟨m, by omega, h⟩)

/-- **The numbers of the time-points up to the time of the entry begun last**, if its outputs are given and the later
    entries have later times. -/
theorem few_upto {d : Tool V} {xs σ t₀ τ} (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ)
    {n : ℕ} (hn : d.begun = n + 1) (hidle : ∀ t, d.enf.now = some t → d.enf.next = t ∧ d.enf.react = false)
    (hlater : ∀ m, n < m → timeAt inp n < timeAt inp m)
    {ρN : Trace G.S.voc.toSignature}
    (hN : OnLoaded.Loop.IsNum (rd l) l (fun j => inSet M E sg l inp (place inp j)) (logTrace M E sg inp hinp) ρN)
    (hρ : ρN.length = ⊤) (hall : ∀ k, ∃ st σ, runA (EnfflashVerified.enforcer X Cau Sup) ρN k = some (some st, σ)) {b : ℕ}
    (hb : Trace.τI X Cau Sup hρ hall b ≤ timeAt inp n) : b < 2 ^ 63 := by
  have hτN : ρN.τ = (logTrace M E sg inp hinp).τ := hN.2.1
  rcases h.phase with ⟨h0, -⟩ | ⟨n', t, h1, hnow, ht, -, -, -⟩
  · omega
  obtain rfl : n' = n := by omega
  obtain ⟨hnext, hreact⟩ := hidle t hnow
  have hdone : done inp d = cnt inp (n' + 1) := by unfold done; rw [hreact, if_neg (by simp), hn]
  -- the next time-point of the log is later
  have hlt : timeAt inp n' < (logTrace M E sg inp hinp).τ (done inp d) := by
    show timeAt inp n' < timeAt inp (place inp (done inp d))
    refine hlater _ ?_
    rw [hdone]; exact le_place hinp (n' + 1)
  have hpos := h.pos
  rw [hnext, ht] at hpos
  rcases hpos with ⟨h0, -⟩ | ⟨j, hj, hjT, hst⟩
  · -- no time-point of the log so far
    rw [h0, ← hτN] at hlt
    have := Trace.τI_mono X Cau Sup hρ hall (Nat.zero_le b)
    rw [Trace.τI_zero X Cau Sup hρ hall] at this
    omega
  rw [hj] at hlt
  -- the enforcer by numbers
  have hgood := hall (j + 1)
  obtain ⟨s1, σ1, hg⟩ := hgood
  rw [run_succ_eq, proRange_inf hρ, range'_split (show ρN.τ j ≤ timeAt inp n' by rw [hτN]; exact hjT)
    (show timeAt inp n' ≤ ρN.τ (j + 1) by rw [hτN]; exact hlt.le), bind_proLoop_append] at hg
  obtain ⟨stN, hsN, hg⟩ := Option.bind_eq_some_iff.1 hg
  have hsome : stN.1.isSome := by
    obtain ⟨s, σs⟩ := stN
    cases s with
    | some _ => rfl
    | none => have := OnLoaded.num_none X Cau Sup _ _ _ hg; cases this
  obtain ⟨st, hst', hlen⟩ := OnLoaded.Loop.part_ideal X Cau Sup hS.cau hS.sup hS.nd (log_length M E sg hinp) hN hall j _ hsN hsome
  have hτj : ρN.τ j = (logTrace M E sg inp hinp).τ j := congrFun hτN j
  rw [hτj] at hst'
  have e := hst'.symm.trans hst
  injection e with e
  have h1 := Trace.few_of X Cau Sup hρ hall (by rw [hτN]; exact hjT) (by rw [hτN]; exact hlt) hsN hb
  have h2 := h.len_lt
  rw [← hlen, e] at h1
  exact h1.trans_lt h2

end

end EnfflashVerified.Gen
