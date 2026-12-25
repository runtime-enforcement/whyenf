/-
  **The driver loop follows Algorithm 1 over a whole input** (step 6 of the plan in `README.md`):
  after the first `n` time-points of the input, the driver is where Algorithm 1 is after the
  first `cnt n` iterations of its outer loop (the non-`tick()` time-points so far), and the
  part of the iteration's inner loop up to the driver's `now` (`Inv`, `process_inv`).
-/
import Proof.DriverSim

namespace EnfflashVerified
open Paper Paper.Enforcer Aeneas Aeneas.Std enfflash_core enfflash_core.engine EnfflashCore

/-! ### Counting the time-points that are not `tick()` -/

/-- The number of time-points among the first `n` of the input that are not `tick()`. -/
def cnt (inp : ℕ → TimePoint) (n : ℕ) : ℕ := (List.range n).countP fun m => !isTick (inp m)

/-- The driver's `now` before the time-point `n`. -/
def nowOpt (inp : ℕ → TimePoint) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some (nowAt inp n)

def nowD (inp : ℕ → TimePoint) (n : ℕ) : ℕ := (nowOpt inp n).getD 0

theorem cnt_zero (inp : ℕ → TimePoint) : cnt inp 0 = 0 := by simp [cnt]

theorem cnt_succ_tick {inp : ℕ → TimePoint} {n : ℕ} (h : isTick (inp n) = true) : cnt inp (n + 1) = cnt inp n := by
  simp [cnt, List.range_succ, List.countP_append, h]

theorem cnt_succ_ev {inp : ℕ → TimePoint} {n : ℕ} (h : isTick (inp n) = false) : cnt inp (n + 1) = cnt inp n + 1 := by
  simp [cnt, List.range_succ, List.countP_append, h]

theorem nu_cnt {inp : ℕ → TimePoint} {ν : ℕ → ℕ} (hν : StrictMono ν)
    (ht : ∀ n, isTick (inp n) = false ↔ ∃ j, ν j = n) :
    ∀ n, n ≤ ν (cnt inp n) ∧ ∀ i < cnt inp n, ν i < n
  | 0 => ⟨Nat.zero_le _, by simp [cnt_zero]⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := nu_cnt hν ht n
    cases htk : isTick (inp n)
    · obtain ⟨j, hj⟩ := (ht n).1 htk
      have hcj : cnt inp n ≤ j := by
        by_contra hlt; have := ih2 j (by omega); omega
      have hle : ν (cnt inp n) ≤ ν j := hν.monotone hcj
      have heq : ν (cnt inp n) = n := by omega
      rw [cnt_succ_ev htk]
      refine ⟨?_, fun i hi => ?_⟩
      · have := hν (show cnt inp n < cnt inp n + 1 by omega); omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · have := ih2 i hi; omega
        · omega
    · rw [cnt_succ_tick htk]
      have hne : ν (cnt inp n) ≠ n := fun he => by
        have := (ht n).2 ⟨_, he⟩; rw [htk] at this; cases this
      exact ⟨by omega, fun i hi => by have := ih2 i hi; omega⟩

theorem nu_cnt_ev {inp : ℕ → TimePoint} {ν : ℕ → ℕ} (hν : StrictMono ν)
    (ht : ∀ n, isTick (inp n) = false ↔ ∃ j, ν j = n) {n : ℕ} (h : isTick (inp n) = false) :
    ν (cnt inp n) = n := by
  obtain ⟨ih1, ih2⟩ := nu_cnt hν ht n
  obtain ⟨j, hj⟩ := (ht n).1 h
  have hcj : cnt inp n ≤ j := by
    by_contra hlt; have := ih2 j (by omega); omega
  have := hν.monotone hcj
  omega

/-! ### Algorithm 1 -/

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

/-- Algorithm 1 after `j` iterations and the `μ` step of the next one. -/
noncomputable def mid (ρ : Trace Sig) (j : ℕ) : Option (E.𝒮 × Trace Sig) :=
  (E.run ρ j).bind (mu1 E (ρ.τ j) (ρ.D j))

theorem run_succ_eq (ρ : Trace Sig) (j : ℕ) : E.run ρ (j + 1) = (mid E ρ j).bind (E.proLoop (proRange ρ j)) := by
  show (E.run ρ j).bind (E.iter ρ j) = _
  unfold mid
  rw [Option.bind_assoc]
  congr 1; funext st; exact iter_eq E ρ j st

theorem bind_proLoop_append (o : Option (E.𝒮 × Trace Sig)) (xs ys : List ℕ) :
    o.bind (E.proLoop (xs ++ ys)) = (o.bind (E.proLoop xs)).bind (E.proLoop ys) := by
  cases o with
  | none => rfl
  | some st => exact proLoop_append (E := E) xs ys st

theorem proRange_inf {ρ : Trace Sig} (hρ : ρ.length = ⊤) (j : ℕ) :
    proRange ρ j = List.range' (ρ.τ j) (ρ.τ (j + 1) - ρ.τ j) := by
  unfold proRange; rw [if_pos (by rw [hρ]; exact ENat.coe_lt_top _)]

end

/-! ### The invariant -/

section
variable {R F : Type} (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {G : Setup R V}
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
  {X : Ext.XProgram G.S.voc} (hX : ProgramIs G X) (l : Efc.Core.Loaded) (Cau Sup : Set U32)

/-- What the proof needs of the input trace `ρ`, the driver's input `inp` and the places `ν`
    of `ρ`'s time-points in `inp` (they come from `Sees`, `SoundEnforcer` and the readback). -/
structure SimOK (ρ : Trace G.S.voc.toSignature) (inp : ℕ → TimePoint) (ν : ℕ → ℕ) : Prop where
  len : ρ.length = ⊤
  run : ∀ k, ∃ st, (enforcer X Cau Sup).run ρ k = some st ∧ st.1.isSome
  mono : StrictMono ν
  tick : ∀ n, isTick (inp n) = false ↔ ∃ j, ν j = n
  τ : ∀ j, ρ.τ j = nowAt inp (ν j)
  D : ∀ j, Event.raw '' ρ.D j = {x | x ∈ numbered l (inp (ν j)) ++ tpTs l (ν j) (ρ.τ j)}
  input : ∀ j n (ev : alloc.vec.Vec (U32 × R)), ev.val.map (fun y => (y.1, G.cells y.2)) =
      (numbered l (inp (ν j)) ++ tpTs l (ν j) (ρ.τ j)) ++ outTpEv l n →
    InputIs G (Event.raw '' ρ.D j ∪ fixedEvents X n) ev
  inputA : ∀ n (ev : alloc.vec.Vec (U32 × R)),
    ev.val.map (fun y => (y.1, G.cells y.2)) = outTpEv l n → InputIs G (fixedEvents X n) ev

/-- The driver `d`, which has output `outs`, after the first `n` time-points of the input. -/
def Inv (ρ : Trace G.S.voc.toSignature) (inp : ℕ → TimePoint) (n : ℕ) (d : Driver R) (outs : List OutTP) : Prop :=
  d.received = n ∧ d.now = nowOpt inp n ∧ cnt inp n ≤ d.output ∧
  (cnt inp n = 0 → outs = [] ∧ d.output = 0 ∧
    ∃ t₁ τ', t₁ ≤ nowD inp n ∧ τ' ≤ nowD inp n ∧ StateIs G t₁ τ' 0 ⟨fun _ => ∅, ∅⟩ d.engine) ∧
  ∀ j, cnt inp n = j + 1 → ρ.τ j ≤ nowD inp n ∧ ∃ st t₁ τ', t₁ ≤ nowD inp n ∧ τ' ≤ nowD inp n ∧
    (mid (enforcer X Cau Sup) ρ j).bind
      ((enforcer X Cau Sup).proLoop (List.range' (ρ.τ j) (nowD inp n - ρ.τ j))) = some st ∧
    Rel l t₁ τ' st d outs

include hR hf hG hX

theorem process_core {ρ : Trace G.S.voc.toSignature} {inp : ℕ → TimePoint} {ν : ℕ → ℕ}
    (hS : SimOK l Cau Sup (X := X) ρ inp ν) (n N : ℕ) (L : List ℕ) (d : Driver R) (outs : List OutTP)
    (hN : N = nowAt inp n)
    (hL : (n = 0 ∧ L = []) ∨ ∃ m, n = m + 1 ∧ L = List.range' (nowAt inp m) (N - nowAt inp m))
    (hinv : Inv l Cau Sup (X := X) ρ inp n d outs) :
    Ret (do
      let (d, o) ← driverActs K I J G.cells l G.prog funs L d
      let index := d.received
      let d := { d with now := some N, received := d.received + 1 }
      if isTick (inp n) then .ok (d, o)
      else
        let D := numbered l (inp n) ++ tpTs l index N
        let nowU ← u64Of N
        let rs ← rows I (D ++ outTpEv l d.output)
        let evs ← vecOf rs
        let e ← engine.Engine.react K I J d.engine G.prog funs nowU evs
        .ok ({ d with engine := e, output := d.output + 1 },
          o ++ [⟨N, visible l (({x | x ∈ D} \ evSet G.cells e.suppressed.val) ∪ evSet G.cells e.caused.val)⟩]))
      fun r => Inv l Cau Sup (X := X) ρ inp (n + 1) r.1 (outs ++ r.2) := by
  obtain ⟨hrec, hnow, hcnt, h0, hj⟩ := hinv
  have hInA := hS.inputA
  have hDN : nowD inp n ≤ N := by
    rcases hL with ⟨rfl, -⟩ | ⟨m, rfl, -⟩
    · simp [nowD, nowOpt]
    · simp only [nowD, nowOpt, Option.getD_some, hN]; exact nowAt_mono inp (by omega)
  have hLD : n ≠ 0 → L = List.range' (nowD inp n) (N - nowD inp n) := by
    rcases hL with ⟨rfl, -⟩ | ⟨m, rfl, rfl⟩
    · intro h; exact absurd rfl h
    · intro _; simp [nowD, nowOpt]
  have hnext : N ≤ ρ.τ (cnt inp n) := by
    rw [hS.τ, hN]; exact nowAt_mono inp (nu_cnt hS.mono hS.tick n).1
  have hacts : Ret (driverActs K I J G.cells l G.prog funs L d) fun r =>
      r.1.now = d.now ∧ r.1.received = d.received ∧ cnt inp n ≤ r.1.output ∧
      (cnt inp n = 0 → outs ++ r.2 = [] ∧ r.1.output = 0 ∧
        ∃ t₁ τ', t₁ ≤ N ∧ τ' ≤ N ∧ StateIs G t₁ τ' 0 ⟨fun _ => ∅, ∅⟩ r.1.engine) ∧
      ∀ j, cnt inp n = j + 1 → ρ.τ j ≤ N ∧ ∃ st t₁ τ', t₁ ≤ N ∧ τ' ≤ N ∧
        (mid (enforcer X Cau Sup) ρ j).bind
          ((enforcer X Cau Sup).proLoop (List.range' (ρ.τ j) (N - ρ.τ j))) = some st ∧
        Rel l t₁ τ' st r.1 (outs ++ r.2) := by
    by_cases hc : cnt inp n = 0
    · obtain ⟨ho, hout, t₁, τ', ht, hτ, hst⟩ := h0 hc
      by_cases hn : n = 0
      · rcases hL with ⟨-, rfl⟩ | ⟨m, rfl, -⟩
        · exact ret_ok.2 ⟨rfl, rfl, hcnt, fun _ => ⟨by simp [ho], hout, t₁, τ', by omega, by omega, hst⟩,
            fun j hj' => by omega⟩
        · omega
      · rw [hLD hn]
        refine (acts_init K I J hR hf hG hX l hInA (N - nowD inp n) t₁ (nowD inp n) τ' d hst hout ht hτ).mono ?_
        rintro ⟨d1, o1⟩ ⟨ho1, hd1, ⟨t₂, τ₂, ht2, hτ2, hst2⟩, hn1, hr1⟩
        simp only at ho1 hd1 hn1 hr1 hst2 ht2 hτ2 ⊢
        exact ⟨hn1, hr1, by omega, fun _ => ⟨by simp [ho, ho1], hd1, t₂, τ₂, by omega, by omega, hst2⟩,
          fun j hj' => by omega⟩
    · obtain ⟨j, hcj⟩ : ∃ j, cnt inp n = j + 1 := ⟨cnt inp n - 1, by omega⟩
      have hn : n ≠ 0 := by rintro rfl; simp [cnt_zero] at hcj
      obtain ⟨hτj, st, t₁, τ', ht, hτ, hmid, hrel⟩ := hj j hcj
      rw [hLD hn]
      have hnext' : N ≤ ρ.τ (j + 1) := hcj ▸ hnext
      have hsplit : List.range' (ρ.τ j) (ρ.τ (j + 1) - ρ.τ j) = List.range' (ρ.τ j) (nowD inp n - ρ.τ j) ++
          (List.range' (nowD inp n) (N - nowD inp n) ++ List.range' N (ρ.τ (j + 1) - N)) := by
        rw [← range'_split hDN hnext', ← range'_split hτj (hDN.trans hnext')]
      have hrunj := run_succ_eq (enforcer X Cau Sup) ρ j
      rw [proRange_inf hS.len, hsplit, bind_proLoop_append, hmid] at hrunj
      have hg : GoodS ((enforcer X Cau Sup).proLoop
          (List.range' (nowD inp n) (N - nowD inp n) ++ List.range' N (ρ.τ (j + 1) - N)) st) := by
        obtain ⟨st'', h1, h2⟩ := hS.run (j + 1)
        rw [hrunj] at h1; exact ⟨st'', h1, h2⟩
      refine (acts_sim K I J hR hf hG hX l Cau Sup hInA (N - nowD inp n) t₁ (nowD inp n) τ' st d outs _
        hrel ht hτ hg).mono ?_
      rintro ⟨d1, o1⟩ ⟨st1, t₂, τ₂, ht2, hτ2, hpl, -, hrel1, hn1, hr1⟩
      simp only at hn1 hr1 hrel1 ⊢
      refine ⟨hn1, hr1, ?_, fun h => by omega, fun j' hj' => ?_⟩
      · obtain ⟨xs, -, -, hfl, Lst, hLst, -⟩ := hrel
        obtain ⟨xs1, -, -, hfl1, -⟩ := hrel1
        have := (proLoop_spec _ _ st st1 hpl ⟨Lst, hLst⟩).2.1
        omega
      · obtain rfl : j' = j := by omega
        refine ⟨hτj.trans hDN, st1, t₂, τ₂, by omega, by omega, ?_, hrel1⟩
        rw [range'_split hτj hDN, bind_proLoop_append, hmid]; exact hpl
  refine hacts.bind ?_
  rintro ⟨d1, o1⟩ ⟨hn1, hr1, hc1, h01, hj1⟩
  simp only at hn1 hr1 hc1 h01 hj1
  by_cases ht : isTick (inp n) = true
  · simp only [ht, ↓reduceIte]
    refine ret_ok.2 ⟨by simp [hr1, hrec], by simp [nowOpt, hN], by rw [cnt_succ_tick ht]; exact hc1, ?_, ?_⟩
    · intro h; rw [cnt_succ_tick ht] at h
      obtain ⟨ho, hd, t₁, τ', a, b, c⟩ := h01 h
      exact ⟨ho, hd, t₁, τ', by simp only [nowD, nowOpt, Option.getD_some]; omega,
        by simp only [nowD, nowOpt, Option.getD_some]; omega, c⟩
    · intro j hj; rw [cnt_succ_tick ht] at hj
      obtain ⟨hτj, st, t₁, τ', a, b, c, e⟩ := hj1 j hj
      refine ⟨by simpa [nowD, nowOpt, hN] using hτj, st, t₁, τ', by simpa [nowD, nowOpt, hN] using a,
        by simpa [nowD, nowOpt, hN] using b, by simpa [nowD, nowOpt, hN] using c, e⟩
  · have ht' : isTick (inp n) = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ↓reduceIte]
    have hνn : ν (cnt inp n) = n := nu_cnt_ev hS.mono hS.tick ht'
    have hτj' : ρ.τ (cnt inp n) = N := by rw [hS.τ, hνn, hN]
    -- the state of Algorithm 1 after `cnt n` iterations
    obtain ⟨st, t₁, τ', ht1, hτ1, hrun, hrel⟩ : ∃ st t₁ τ', t₁ ≤ N ∧ τ' ≤ N ∧
        (enforcer X Cau Sup).run ρ (cnt inp n) = some st ∧ Rel l t₁ τ' st d1 (outs ++ o1) := by
      by_cases hc : cnt inp n = 0
      · obtain ⟨ho, hd, t₁, τ', a, b, c⟩ := h01 hc
        refine ⟨((enforcer X Cau Sup).s₀, Trace.empty), t₁, τ', a, b, by rw [hc]; rfl,
          ⟨⟨fun _ => ∅, ∅⟩, rfl, by rw [hd]; exact c, by rw [hd]; rfl, [], rfl, by rw [ho]; rfl⟩⟩
      · obtain ⟨j, hcj⟩ : ∃ j, cnt inp n = j + 1 := ⟨cnt inp n - 1, by omega⟩
        obtain ⟨hτj, st, t₁, τ', a, b, c, e⟩ := hj1 j hcj
        refine ⟨st, t₁, τ', a, b, ?_, e⟩
        rw [hcj, run_succ_eq, proRange_inf hS.len, ← hcj, hτj', c]
    obtain ⟨xs, hxs, -⟩ := id hrel
    obtain ⟨s0, σ⟩ := st
    simp only at hxs; subst hxs
    have hDl : Event.raw '' ρ.D (cnt inp n) = {x | x ∈ numbered l (inp n) ++ tpTs l d1.received N} := by
      rw [hS.D, hνn, hτj', hr1, hrec]
    have hIn : ∀ n' (ev : alloc.vec.Vec (U32 × R)), ev.val.map (fun y => (y.1, G.cells y.2)) =
        (numbered l (inp n) ++ tpTs l d1.received N) ++ outTpEv l n' →
        InputIs G (Event.raw '' ρ.D (cnt inp n) ∪ fixedEvents X n') ev := by
      intro n' ev hev
      apply hS.input
      rw [hνn, hτj', hev, hr1, hrec]
    have hg : GoodS ((mu1 (enforcer X Cau Sup) N (ρ.D (cnt inp n)) (some xs, σ)).bind
        ((enforcer X Cau Sup).proLoop (proRange ρ (cnt inp n)))) := by
      obtain ⟨st'', h1, h2⟩ := hS.run (cnt inp n + 1)
      refine ⟨st'', ?_, h2⟩
      have hit := iter_eq (enforcer X Cau Sup) ρ (cnt inp n) (some xs, σ)
      rw [hτj'] at hit
      have h3 : (Enforcer.run (enforcer X Cau Sup) ρ (cnt inp n)).bind
          (Enforcer.iter (enforcer X Cau Sup) ρ (cnt inp n)) = some st'' := h1
      rw [hrun] at h3
      exact hit.symm.trans h3
    refine (react_step K I J hR hf hG hX l Cau Sup t₁ τ' N xs σ
      { d1 with now := some N, received := d1.received + 1 } outs o1 (ρ.D (cnt inp n))
      (numbered l (inp n) ++ tpTs l d1.received N) hDl hIn hrel ht1 hτ1 _
      (fun σ => goodS_none (X := X) (Cau := Cau) (Sup := Sup)) hg).mono ?_
    rintro ⟨d2, o2⟩ ⟨st', hmu, -, hrel2, hn2, hr2, hout2⟩
    simp only at hn2 hr2 hout2 hrel2 ⊢
    have hm : mid (enforcer X Cau Sup) ρ (cnt inp n) = some st' := by
      unfold mid; rw [hrun, hτj']; exact hmu
    unfold Inv
    refine ⟨by rw [hr2, hr1, hrec], by rw [hn2, hN]; rfl, by rw [cnt_succ_ev ht', hout2]; omega, ?_, ?_⟩
    · intro h; rw [cnt_succ_ev ht'] at h; cases h
    intro j hj
    rw [cnt_succ_ev ht'] at hj
    obtain rfl : j = cnt inp n := by omega
    refine ⟨by simp only [nowD, nowOpt, Option.getD_some]; omega, st', N, N, by simp [nowD, nowOpt, hN],
      by simp [nowD, nowOpt, hN], ?_, by simpa [nowD, nowOpt, hN] using hrel2⟩
    rw [hm]
    show (enforcer X Cau Sup).proLoop (List.range' (ρ.τ (cnt inp n)) (nowD inp (n + 1) - ρ.τ (cnt inp n))) st' = some st'
    simp only [nowD, nowOpt, Option.getD_some]
    rw [hτj', hN, Nat.sub_self]; rfl

end

end EnfflashVerified
