/-
  **The tool on the first `C` entries of a log, for values with only finitely many numbers** (`enforces_upto`). The
  values of time-points beyond 63 bits are wrong, but the tool never gets there: it stops. So the log is continued after
  these entries with entries at ever later times (`Tail`), and the time-points after the last of the `C` entries get
  numbers `lateTp` that never let the program wait for a time-point that does not come.
-/
import Proof.Named.Tool.Count
import Proof.Named.Tool.Cut
import Proof.Named.Tool.Generic

namespace EnfflashVerified.Gen
open Named Paper Paper.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore Efc
open Classical

variable {V : Type} [Vals V]

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded}
  {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop}
  {inp : ℕ → (Entry V)} {hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n}
  {d : Tool V} {xs : Ext.XState G.S.voc} {σ : Trace (voc M E).toSignature} {t₀ τ : ℕ}

theorem Inv.idle (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) (hq : Quiet d.enf) : IdleNow d.enf := by
  intro t ht
  obtain ⟨h1, h2⟩ := hq t ht
  rcases h.phase with ⟨-, h0, -⟩ | ⟨n, t', -, h3, -, -, h4, -⟩
  · rw [h0] at ht; cases ht
  · rw [ht] at h3; cases h3
    exact ⟨UScalar.eq_of_val_eq (by scalar_tac), h2⟩

/-- When the entries begun are done, their outputs are complete. -/
theorem Inv.stamps (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) (hq : Quiet d.enf) :
    d.outs.map stamp = (List.range d.begun).flatMap (due inp) := by
  have hidle := h.idle hq
  rcases h.phase with ⟨h0, -, -, h1', -⟩ | ⟨n, t, h1', h2', h3', -, -, -, -, h4'⟩
  · rw [h0, h1']; rfl
  · rw [h4', h1', List.range_succ, List.flatMap_append, List.flatMap_singleton, due_eq n, (hidle t h2').1, h3', (hidle t h2').2]
    simp

end

/-- After the first `C` entries, all at most at `T`, every entry comes later than all before. -/
structure Tail (inp : ℕ → Entry V) (C T : ℕ) : Prop where
  le : ∀ m < C, timeAt inp m ≤ T
  last : 0 < C → T = timeAt inp (C - 1)
  lt : ∀ m, C ≤ m → T < timeAt inp m
  mono : ∀ m k, C ≤ m → m < k → timeAt inp m < timeAt inp k

/-- The value for the number of a time-point: right up to `T`, and later `0` for an entry of the log and more for an
    inserted time-point. -/
noncomputable def lateTp (T : ℕ) (p : Ext.Place) : V :=
  if p.1 = true ∨ p.2.2 ≤ T then if p.2.1 < 2 ^ 63 then Vals.of (.int p.2.1) else Vals.of (.int (1 : ℕ)) else Vals.of (.int (0 : ℕ))

/-- `geq` is right on natural numbers below `2 ^ 63`. -/
def Meaning.Geq63 (M : Meaning V) : Prop :=
  ∀ a b : ℕ, a < 2 ^ 63 → b < 2 ^ 63 → M.fn "geq" [Vals.of (.int a), Vals.of (.int b)] = Vals.of (.int 1) → b ≤ a

/-- **What holds of the runs of the tool on the first `C` entries.** -/
def RunsUpto (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Sig) (c : Core.Compiled) (inp : ℕ → Entry V) (C : ℕ)
    (σ' : Trace (voc M E).toSignature) : Prop :=
  -- it starts
  (∀ log, ∃ e, start H c log = .ok e) ∧ Known M E sg c inp σ' ∧
  ∀ (log : Bool) (stops : ℕ → ℕ) n,
    (∀ d, turns H c log stops inp n = .ok d → d.begun ≤ C → Correct M E sg c inp σ' d ∧ d.begun < 2 ^ 63 ∧
      (Quiet d.enf → d.outs.map stamp = (List.range d.begun).flatMap (due inp) ∧
        -- to stop and resume here fails only for a size
        ∀ k s, resumes H c log k d.enf = .error s → ∃ e, EnfflashCore.Stop e ∧ s = .failed (some e))) ∧
    ∀ errs s, Reports H (Dom.ofC c) errs → turns H c log stops inp n = .error s →
      (∀ m < n, ∀ d, turns H c log stops inp m = .ok d → Quiet d.enf → d.begun ≠ C) →
        StopOk sg c inp s ∨ ∃ e ∈ errs, s = .failed (some e)

/-- **The compiler and the tool enforce the policy on the first `C` entries**: if a run has done them, or if their number and
    their time are small. -/
theorem enforces_upto {py : Option String} {fs : Bool} {sg : Sig} {f : Formula} {c : Core.Compiled} (hcompc : Compiles py fs sg f c)
    {M : Meaning V} (hM : M.Ok sg) (hfloat : ConstsOk V) (hge : M.Geq63) :
    ∃ E : Finset (String × ℕ), (∀ n k, IsEvent sg n k → (n, k) ∈ E) ∧ ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
    ∃ num : Named.Numbers, num.Of c ∧ ∀ H : Host V, Behaves M H c num → H.Ok →
      ∀ inp : ℕ → Entry V, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) → ∀ C T, Tail inp C T →
        (T + C < 2 ^ 63 ∨ (0 < C ∧ ∃ log stops n d, turns H c log stops inp n = .ok d ∧ d.begun = C ∧ Quiet d.enf)) →
        ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧ RunsUpto M E H sg c inp C σ' := by
  obtain ⟨E, hE, φ, hφ, hcl, num, hnum, h⟩ := tool_ready hcompc hM hfloat
  refine ⟨E, hE, φ, hφ, hcl, num, hnum, fun H hB hH inp hinp C T hT hC => ?_⟩
  let P : Ext.Place → Prop := fun n => n.2.1 < 2 ^ 63 ∧ (n.1 = true ∨ n.2.2 ≤ T)
  obtain ⟨l, num', G, X, Cau, Sup, W, ds, tp, ts, otp, hdom, hB', hS, hstart, hstarts, ρN, hN, h⟩ :=
    h H hB hH inp hinp (lateTp T) P (fun n hn => by
      unfold lateTp; rw [if_pos hn.2, if_pos hn.1])
  have hP : ∀ b len t', len < 2 ^ 63 → (b = true ∨ t' ≤ T) → P (b, len, t') := fun _ _ _ h1 h2 => ⟨h1, h2⟩
  have hres : ∀ log, Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp (OnLoaded.idealHost M H l num') log :=
    fun log => resume_ok hS (hstart log)
  -- the tool with the ideal host, if Algorithm 1 runs
  have hideal : (∀ k, ∃ xs σ, (algo M E sg l X Cau Sup inp).run (logTrace M E sg inp hinp) k = some (some (xs, k), σ)) → ∀ log stops n, _ :=
    fun hrun log stops n => turns_upto hS (hinp := hinp) hT.le hP (hstart log) hrun (hres log) stops n
  have hend : (∀ k, ∃ xs σ, (algo M E sg l X Cau Sup inp).run (logTrace M E sg inp hinp) k = some (some (xs, k), σ)) → ∀ log stops n,
      turns (OnLoaded.idealHost M H l num') c log stops inp n = .error (.failed none) →
      ∃ m ≤ n, ∃ d, turns (OnLoaded.idealHost M H l num') c log stops inp m = .ok d ∧ C < d.begun := by
    intro hrun log stops n h0
    rcases hideal hrun log stops n with ⟨d, _, _, _, _, hd, -⟩ | ⟨s, hs, hok⟩ | h1
    · rw [h0] at hd; cases hd
    · rw [h0] at hs; cases hs; obtain ⟨e, -, he⟩ := hok; cases he
    · exact h1
  -- a run of the tool that goes on up to entry `C` is that with the ideal host
  have hreal : (∀ k, ∃ xs σ, (algo M E sg l X Cau Sup inp).run (logTrace M E sg inp hinp) k = some (some (xs, k), σ)) → ∀ log stops n d,
      turns H c log stops inp n = .ok d → d.begun ≤ C →
      ∃ xs σ t₀ τ, Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ := by
    intro hrun log stops n d hd hdC
    rcases real_upto rfl (funsLe_any hB') (hend hrun log stops) n with h1 | ⟨why, h1, -⟩ | ⟨m, hm, d1, h1, hq, hC1⟩
    · rcases hideal hrun log stops n with ⟨d', xs, σ, t₀, τ, hd', hI, -⟩ | ⟨s, hs, -⟩ | ⟨m, hm, d', hd', hC'⟩
      · cases (h1.symm.trans hd).symm.trans hd'; exact ⟨_, _, _, _, hI⟩
      · cases (h1.symm.trans hd).symm.trans hs
      · obtain ⟨d2, h2, h3⟩ := turns_before (h1.symm.trans hd) m hm
        cases h2.symm.trans hd'; omega
    · cases h1.symm.trans hd
    · -- it had done all entries before, so this turn began another one, or it has done none since
      have hstep : ∀ k, ∀ d2, turns H c log stops inp (m + 1 + k) = .ok d2 → C < d2.begun := by
        intro k
        induction k with
        | zero =>
          intro d2 h2
          have h2 : turns H c log stops inp (m + 1) = .ok d2 := h2
          rw [turns, h1] at h2
          have h2 : turn H c log stops inp d1 = .ok d2 := h2
          have hs := step_quiet H.key H.const H.row H.calls (funs := H.funs) d1.enf hq
          unfold turn at h2; rw [outcome_ok hs] at h2
          dsimp only at h2
          split at h2
          · cases h2
          · cases h2
          · cases h2; show C < d1.begun + 1; omega
        | succ k ih =>
          intro d2 h2
          obtain ⟨d3, h3, h4⟩ := turns_before h2 (m + 1 + k) (by omega)
          exact (ih d3 h3).trans_le h4
      have := hstep (n - (m + 1)) d (by rw [show m + 1 + (n - (m + 1)) = n by omega]; exact hd)
      omega
  -- the numbers of the time-points
  have hτN : ρN.τ = (logTrace M E sg inp hinp).τ := hN.2.1
  have hlate : ∀ k, T < ρN.τ k → C ≤ place inp k := by
    intro k hk
    by_contra hlt
    rw [hτN] at hk
    exact absurd (hT.le _ (not_le.1 hlt)) (not_le.2 hk)
  have hTP : TpOrd X Cau Sup (lateTp T) (fun a b => M.fn "geq" [a, b] = Vals.of (.int 1)) (· = ρN) := by
    refine tpOrd_of (tpv := lateTp T) (ge := fun a b => M.fn "geq" [a, b] = Vals.of (.int 1)) (ρN := ρN) X Cau Sup T (2 ^ 63) (fun t ht k m hk hm => ?_) (fun hρ hall b hb => ?_) (fun p q a b t ht ha hb hab => ?_)
      (fun a b t ht hb hab => ?_)
    · have h1 := hlate k (hk ▸ ht)
      have h2 := hlate m (hm ▸ ht)
      rw [hτN] at hk hm
      have h3 : timeAt inp (place inp k) = timeAt inp (place inp m) := hk.trans hm.symm
      rcases lt_trichotomy (place inp k) (place inp m) with h4 | h4 | h4
      · have := hT.mono _ _ h1 h4; omega
      · exact (place_mono hinp).injective h4
      · have := hT.mono _ _ h2 h4; omega
    · rcases hC with hC | ⟨hC0, log, stops, n, d, hd, hdC, hq⟩
      · refine lt_of_le_of_lt (Trace.few_count X Cau Sup hρ hall (T := T) (C := C) (fun m hm => ?_) hb) hC
        rw [hτN]
        exact hT.lt _ (hm.trans ((place_mono hinp).id_le m))
      · have hrun := OnLoaded.Loop.run_some X Cau Sup hS.cau hS.sup hS.nd (log_length M E sg hinp) hN hall
        obtain ⟨xs, σ, t₀, τ, hI⟩ := hreal hrun log stops n d hd hdC.le
        obtain rfl := hT.last hC0
        exact few_upto hS hI (n := C - 1) (by omega) (hI.idle hq) (fun m hm => hT.lt m (by omega)) hN hρ hall hb
    · unfold lateTp at hab
      dsimp only at hab
      rw [if_pos (Or.inr ht), if_pos ha, if_pos (Or.inr ht), if_pos hb] at hab
      exact hge a b ha hb hab
    · unfold lateTp at hab
      dsimp only at hab
      rw [if_neg (by simp only [Bool.false_eq_true, false_or]; omega), if_pos (Or.inl rfl)] at hab
      split_ifs at hab with hb'
      · have := hge 0 b (by norm_num) hb' hab; omega
      · have := hge 0 1 (by norm_num) (by norm_num) hab; omega
  obtain ⟨σ', hsat, hknown, hrun, hpre⟩ := h hTP
  refine ⟨σ', hsat, hstarts, hknown, fun log stops n => ⟨fun d hd hdC => ?_, fun errs s hrep hs hC' => ?_⟩⟩
  · obtain ⟨xs, σ, t₀, τ, hI⟩ := hreal hrun log stops n d hd hdC
    refine ⟨hI.correct hrun hpre, by have := hI.received; scalar_tac, fun hq => ⟨hI.stamps hq, fun k s hs => ?_⟩⟩
    rcases resumes_inv (hres log) k hI (hI.idle hq) with ⟨enf', h1, -⟩ | ⟨e, he, h1⟩
    · rw [resumes_ideal, hs] at h1; cases h1
    · rw [resumes_ideal, hs] at h1; cases h1; exact ⟨e, he, rfl⟩
  · rw [← hdom] at hrep
    rcases real_upto rfl (funsLe_reports hB' hrep) (hend hrun log stops) n with h1 | ⟨why, h1, ⟨e, he, rfl⟩ | ⟨h2, -⟩⟩ | ⟨m, hm, d1, h1, hq, hC1⟩
    · rcases hideal hrun log stops n with ⟨d', xs, σ, t₀, τ, hd', -⟩ | ⟨s', hs', hok⟩ | ⟨m, hm, d', hd', hC2⟩
      · cases (h1.symm.trans hs).symm.trans hd'
      · cases (h1.symm.trans hs).symm.trans hs'; exact .inl hok
      · obtain ⟨m', hm', d2, h2, hq, h3⟩ := turns_past hd' hC2
        by_contra hgoal
        -- the real one is the same at `m'`, or has stopped before
        rcases real_upto rfl (funsLe_reports hB' hrep) (hend hrun log stops) m' with h4 | ⟨why, h4, h5⟩ | ⟨k, hk, d4, h4, hq4, h5⟩
        · exact hC' m' (by omega) d2 (h4.trans h2) hq h3
        · have h6 := turns_error h4 n (by omega)
          rw [hs] at h6; cases h6
          rcases h5 with ⟨e, he, rfl⟩ | ⟨h5, -⟩
          · exact hgoal (.inr ⟨e, he, rfl⟩)
          · exact h5.elim
        · exact hC' k (by omega) d4 h4 hq4 h5
    · cases h1.symm.trans hs
      exact .inr ⟨e, he, rfl⟩
    · exact h2.elim
    · exact absurd hC1 (hC' m hm d1 h1 hq)

end EnfflashVerified.Gen
