/-
  **The two theorems for the first entries of a log** (`core_enforces`, `core_runs`). The log is continued after the
  entries that the runs take (`upto`): so what `Gen.enforces_upto` says of the loop holds of the runs of the statement.
-/
import Proof.New.Run
import Proof.Named.Tool.Upto

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore Gen
open Named (utf8 Same bytes outcome)
open value (Value)
open Classical

/-! ## The continued log -/

section
variable (log : ℕ → EnfflashVerified.Entry) (C : ℕ)

/-- The last time of the first `C` entries. -/
def lastTime : ℕ := if C = 0 then 0 else EnfflashVerified.timeAt log (C - 1)

/-- The first `C` entries of `log`, and then entries without events, each later than the one before. -/
def upto (m : ℕ) : EnfflashVerified.Entry := if m < C then log m else ⟨lastTime log C + 1 + m, alloc.vec.Vec.new _⟩

variable {C}

theorem upto_lt {m : ℕ} (h : m < C) : upto log C m = log m := if_pos h

theorem timeAt_upto {m : ℕ} (h : m < C) : EnfflashVerified.timeAt (upto log C) m = EnfflashVerified.timeAt log m :=
  Finset.sup_congr rfl fun k hk => by rw [upto_lt log (by have := Finset.mem_range.1 hk; omega)]

theorem timeAt_le {m k : ℕ} (l : ℕ → EnfflashVerified.Entry) (h : m ≤ k) : EnfflashVerified.timeAt l m ≤ EnfflashVerified.timeAt l k :=
  Finset.sup_mono (Finset.range_mono (by omega))

theorem timeAt_late {m : ℕ} (h : C ≤ m) : EnfflashVerified.timeAt (upto log C) m = lastTime log C + 1 + m := by
  have hm : upto log C m = ⟨lastTime log C + 1 + m, alloc.vec.Vec.new _⟩ := if_neg (by omega)
  refine le_antisymm (Finset.sup_le fun k hk => ?_) ?_
  · have hk := Finset.mem_range.1 hk
    by_cases h' : k < C
    · rw [upto_lt log h']
      have : (log k).ts ≤ lastTime log C := by
        unfold lastTime; rw [if_neg (by omega)]
        exact Finset.le_sup (f := fun m => (log m).ts) (Finset.mem_range.2 (by omega))
      omega
    · have : upto log C k = ⟨lastTime log C + 1 + k, alloc.vec.Vec.new _⟩ := if_neg h'
      rw [this]; show lastTime log C + 1 + k ≤ _; omega
  · have := Finset.le_sup (f := fun k => (upto log C k).ts) (Finset.mem_range.2 (Nat.lt_succ_self m))
    simp only [hm] at this; exact this

theorem upto_tail : Gen.Tail (inp (upto log C)) C (lastTime log C) where
  le m hm := by
    show EnfflashVerified.timeAt (upto log C) m ≤ _
    rw [timeAt_upto log hm]; unfold lastTime; rw [if_neg (by omega)]
    exact timeAt_le log (by omega)
  last hC := by
    show _ = EnfflashVerified.timeAt (upto log C) (C - 1)
    rw [timeAt_upto log (by omega)]; unfold lastTime; rw [if_neg (by omega)]
  lt m hm := by show _ < EnfflashVerified.timeAt (upto log C) m; rw [timeAt_late log hm]; omega
  mono m k hm hk := by
    show EnfflashVerified.timeAt (upto log C) m < EnfflashVerified.timeAt (upto log C) k
    rw [timeAt_late log hm, timeAt_late log (by omega)]; omega

theorem upto_progress : ∀ t, ∃ n, ¬ (inp (upto log C) n).isTick ∧ t < Gen.timeAt (inp (upto log C)) n := by
  intro t
  refine ⟨C + t, ?_, ?_⟩
  · have hm : upto log C (C + t) = ⟨lastTime log C + 1 + (C + t), alloc.vec.Vec.new _⟩ := if_neg (by omega)
    show ¬ (upto log C (C + t)).events.val.map _ = _
    rw [hm]; simp
  · show t < EnfflashVerified.timeAt (upto log C) (C + t)
    rw [timeAt_late log (by omega)]; omega

theorem run_upto {F : Type} (I : tool.Funs F) (funs : F) (sg : EnfflashVerified.Sig) (P : EnfflashVerified.Program) (label : Bool) (stops : ℕ → ℕ) :
    ∀ {n : ℕ}, n ≤ C → run I funs sg P label stops (upto log C) n = run I funs sg P label stops log n
  | 0, _ => rfl
  | n + 1, h => by
    have h1 : EnfflashVerified.timeAt (upto log C) n = EnfflashVerified.timeAt log n := timeAt_upto log (by omega)
    have h2 : seen sg (upto log C) n = seen sg log n := by unfold seen; rw [upto_lt log (by omega), h1]
    rw [run, run, run_upto I funs sg P label stops (by omega : n ≤ C), upto_lt log (by omega), h1, h2]

end

/-! ## The place of a run -/

section
variable {F : Type} {I : tool.Funs F} {funs : F} {sg : EnfflashVerified.Sig} {P : EnfflashVerified.Program} {c : Efc.Core.Compiled}
  {T : load.Tables} {N : tool.Names} {label : Bool} {stops : ℕ → ℕ} {log : ℕ → EnfflashVerified.Entry}

theorem run_pred {n : ℕ} {s} (h : run I funs sg P label stops log (n + 1) = ok (some s)) : ∃ s', run I funs sg P label stops log n = ok (some s') := by
  rw [run] at h
  rcases HostMono.res_cases (run I funs sg P label stops log n) with ⟨a, ha⟩ | ⟨x, hx⟩ | hx
  · cases a with
    | none => rw [ha, bind_ok] at h; simp at h
    | some a => exact ⟨a, ha⟩
  · rw [hx] at h; simp at h
  · rw [hx] at h; simp at h

theorem run_place (hR : Reads P c T N) : ∀ {n : ℕ} {t out}, run I funs sg P label stops log n = ok (some (t, out)) →
    ∃ m d, AtPlace I funs sg c T N label stops log n t out m d
  | 0, t, out, h => by
    rcases run_start I funs sg (label := label) (stops := stops) (log := log) hR with ⟨t', out', m, d, h1, h2⟩ | ⟨x, h1, -⟩ | ⟨h1, -⟩
    · rw [h] at h1; cases Result.ok_injective h1; exact ⟨m, d, h2⟩
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1
  | n + 1, t, out, h => by
    obtain ⟨⟨t0, out0⟩, h0⟩ := run_pred h
    obtain ⟨m, d, hp⟩ := run_place hR h0
    rcases run_step I funs sg hR h0 hp with ⟨t', out', m', d', h1, h2⟩ | ⟨h1, -⟩ | ⟨s, -, -, -, -, h1⟩ | ⟨-, x, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h] at h1; cases Result.ok_injective h1; exact ⟨m', d', h2⟩
    · rw [h] at h1; simp at h1
    · exact absurd h (h1 _)
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1
    · exact absurd h (h1 _)

/-- The entries that have begun have times below `2 ^ 63`. -/
theorem turns_ts {H : Host Value} {inp : ℕ → Gen.Entry Value} : ∀ {n : ℕ} {d : Gen.Tool Value}, turns H c label stops inp n = .ok d → ∀ k < d.begun, (inp k).ts < 2 ^ 63
  | 0, d, h, k, hk => by
    unfold turns at h
    split at h
    · cases h
    · cases h; exact absurd hk (Nat.not_lt_zero _)
  | n + 1, d, h, k, hk => by
    unfold turns at h
    split at h
    · cases h
    · rename_i d1 h1
      by_cases hk' : k < d1.begun
      · exact turns_ts h1 k hk'
      unfold turn at h
      split at h
      · cases h
      · cases h
      · cases h; exact absurd hk hk'
      · split at h
        · cases h
        · cases h
        · rename_i e _ _ u e2 h2
          cases h
          have hk : k < d1.begun + 1 := hk
          obtain rfl : k = d1.begun := by omega
          cases hr : Gen.resumes H c label (stops d1.begun) e with
          | error s => rw [hr] at h2; cases h2
          | ok e1 =>
            rw [hr] at h2
            have h2 := outcome_ok_iff.1 h2
            refine May.eq_ok (p := fun r => r.1 = .Ok u → (inp d1.begun).ts < 2 ^ 63) ?_ h2 rfl
            unfold Gen.begin
            refine (ret_u64Of _).may.bind fun time ht => (may_true _).bind fun evs _ => (may_true _).bind fun evs _ => ?_
            exact may_of_eq_ok fun ⟨r, e3⟩ hb hr => by
              rw [← ht]; dsimp only at hr; subst hr; exact begin_time _ _ _ _ _ _ _ hb

end

/-! ## The runs of the statement -/

section
variable {F : Type} {I : tool.Funs F} {funs : F} {sg : EnfflashVerified.Sig} {P : EnfflashVerified.Program} {c : Efc.Core.Compiled}
  {T : load.Tables} {N : tool.Names} {M : Gen.Meaning Value} {E : Finset (String × ℕ)} {sg₀ : Efc.Sig} {φ : EnfflashVerified.UFormula (voc M E)}
  {log : ℕ → EnfflashVerified.Entry}

/-- What `enforces_upto` says. -/
def Enforced (M : Gen.Meaning Value) (E : Finset (String × ℕ)) (H : Host Value) (sg₀ : Efc.Sig) (c : Efc.Core.Compiled) (φ : EnfflashVerified.UFormula (voc M E)) : Prop :=
  ∀ inp : ℕ → Gen.Entry Value, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < Gen.timeAt inp n) → ∀ C T, Tail inp C T →
    (T + C < 2 ^ 63 ∨ (0 < C ∧ ∃ log stops n d, turns H c log stops inp n = .ok d ∧ d.begun = C ∧ Quiet d.enf)) →
    ∃ σ' : Paper.Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Paper.Val.empty i) ∧ RunsUpto M E H sg₀ c inp C σ'

theorem table_of (hS : Same T c) {σ' : Paper.Trace (voc M E).toSignature} {inp : ℕ → Gen.Entry Value} {d : Gen.Tool Value}
    (h : Correct M E sg₀ c inp σ' d) : ∀ x ∈ d.outs, InTable T x.2 := by
  have hl : T.names.val.length = c.names.length := by have := congrArg List.length hS.names; simpa using this
  intro x hx
  obtain ⟨h1, h2⟩ := h.allowed x hx
  constructor
  · intro y hy
    obtain ⟨ev, ⟨h3, -⟩, -⟩ := h1 y hy
    rw [hl]; exact (List.getElem?_eq_some_iff.1 h3).1
  · intro y hy
    obtain ⟨ev, ⟨h3, -⟩, -⟩ := h2 y hy
    rw [hl]; exact (List.getElem?_eq_some_iff.1 h3).1

/-- **1.** One trace for all runs. -/
theorem core_enforces (hR : Reads P c T N) (hE : Enforced M E (host I funs T N) sg₀ c φ)
    (hprog : ∀ t, ∃ n, ¬ (log n).isTick ∧ t < EnfflashVerified.timeAt log n) :
    ∃ C, ∃ σ' : Paper.Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Paper.Val.empty i) ∧ Known M E sg₀ c (inp (upto log C)) σ' ∧
      ∀ label stops n t out, run I funs sg P label stops log n = ok (some (t, out)) → n ≤ C ∧ n < 2 ^ 63 ∧
        (∀ k < n, EnfflashVerified.timeAt (upto log C) k < 2 ^ 63) ∧ ∃ d : Gen.Tool Value, d.begun = n ∧ Correct M E sg₀ c (inp (upto log C)) σ' d ∧ out = outOf sg T (upto log C) d.outs ∧
          d.outs.map stamp = (List.range n).flatMap (due (inp (upto log C))) := by
  let S : ℕ → Prop := fun n => ∃ label stops t out, run I funs sg P label stops log n = ok (some (t, out))
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, S n → n ≤ B := by
    obtain ⟨n0, -, h0⟩ := hprog (2 ^ 63)
    refine ⟨n0, fun n ⟨label, stops, t, out, h⟩ => ?_⟩
    by_contra hn
    obtain ⟨m, d, hp⟩ := run_place hR h
    have : EnfflashVerified.timeAt log n0 < 2 ^ 63 :=
      (Finset.sup_lt_iff (by norm_num)).2 fun k hk => turns_ts hp.turns k (by rw [hp.begun]; have := Finset.mem_range.1 hk; omega)
    omega
  obtain ⟨C, hC, hmax⟩ : ∃ C, (C = 0 ∨ S C) ∧ ∀ n, S n → n ≤ C := by
    by_cases hS : ∃ n, S n
    · obtain ⟨n, hn⟩ := hS
      exact ⟨Nat.findGreatest S B, .inr (Nat.findGreatest_spec (hB n hn) hn), fun k hk => Nat.le_findGreatest (hB k hk) hk⟩
    · exact ⟨0, .inl rfl, fun n hn => absurd ⟨n, hn⟩ hS⟩
  have hbound : lastTime log C + C < 2 ^ 63 ∨ (0 < C ∧ ∃ label stops n d, turns (host I funs T N) c label stops (inp (upto log C)) n = .ok d ∧ d.begun = C ∧ Quiet d.enf) := by
    rcases Nat.eq_zero_or_pos C with rfl | h0
    · left; unfold lastTime; norm_num
    · obtain ⟨label, stops, t, out, h⟩ := hC.resolve_left (by omega)
      rw [← run_upto log I funs sg P label stops le_rfl] at h
      obtain ⟨m, d, hp⟩ := run_place hR h
      exact .inr ⟨h0, label, stops, m, d, hp.turns, hp.begun, hp.quiet⟩
  obtain ⟨σ', hsat, -, hknown, hrun⟩ := hE _ (upto_progress log (C := C)) C _ (upto_tail log) hbound
  refine ⟨C, σ', hsat, hknown, fun label stops n t out h => ?_⟩
  have hn := hmax n ⟨label, stops, t, out, h⟩
  rw [← run_upto log I funs sg P label stops hn] at h
  obtain ⟨m, d, hp⟩ := run_place hR h
  obtain ⟨h1, h63, h2⟩ := (hrun label stops m).1 d hp.turns (by rw [hp.begun]; exact hn)
  refine ⟨hn, hp.begun ▸ h63, fun k hk => (Finset.sup_lt_iff (by norm_num)).2 fun j hj =>
    turns_ts hp.turns j (by rw [hp.begun]; have := Finset.mem_range.1 hj; omega), d, hp.begun, h1, hp.out fun m d h3 h4 h5 => (((hrun label stops m).1 d h3 (by omega)).2.2 h5).1, ?_⟩
  rw [(h2 hp.quiet).1, hp.begun]

/-- **It starts.** -/
theorem core_starts (hR : Reads P c T N) (hE : Enforced M E (host I funs T N) sg₀ c φ) (label : Bool) (stops : ℕ → ℕ) :
    ∃ s, run I funs sg P label stops log 0 = ok (some s) := by
  obtain ⟨σ', -, hs, -, -⟩ := hE _ (upto_progress log (C := 0)) 0 _ (upto_tail log) (.inl (by unfold lastTime; norm_num))
  obtain ⟨e, he⟩ := hs label
  have e1 : run I funs sg P label stops log 0 = (do let t ← accepted (tool.Tool.start Rows P label); ok (some (t, []))) := by
    rw [run]; rfl
  exact ⟨_, by rw [e1, start_eq I funs hR, he, bind_ok, bind_ok]⟩

/-- **2.** The next entry. -/
theorem core_runs (hR : Reads P c T N) (hS : Same T c) (hE : Enforced M E (host I funs T N) sg₀ c φ) {errs : Set Error}
    (hrep : Reports (host I funs T N) (Dom.ofC c) (errs ∪ {e | Stop e})) {label : Bool} {stops : ℕ → ℕ} {n : ℕ} {t out}
    (h : run I funs sg P label stops log n = ok (some (t, out))) :
    (∃ s, run I funs sg P label stops log (n + 1) = ok (some s)) ∨
    (run I funs sg P label stops log (n + 1) = ok none ∧ (inp log n).wrong sg₀ c) ∨
    ((∃ t', EnfflashVerified.restart P label (stops n) t = ok t') ∧ ∃ e ∈ errs, run I funs sg P label stops log (n + 1) = .fail e) ∨
    2 ^ 63 ≤ EnfflashVerified.timeAt log n + n + 1 ∨ ∃ e, Stop e ∧ run I funs sg P label stops log (n + 1) = .fail e := by
  by_cases hbig : 2 ^ 63 ≤ EnfflashVerified.timeAt log n + n + 1
  · exact .inr (.inr (.inr (.inl hbig)))
  have hlast : lastTime log (n + 1) = EnfflashVerified.timeAt log n := by unfold lastTime; rw [if_neg (by omega)]; rfl
  obtain ⟨σ', -, -, -, hrun⟩ := hE _ (upto_progress log (C := n + 1)) (n + 1) _ (upto_tail log) (.inl (by rw [hlast]; omega))
  rw [← run_upto log (C := n + 1) I funs sg P label stops (by omega)] at h
  rw [← run_upto log (C := n + 1) I funs sg P label stops le_rfl]
  obtain ⟨m, d, hp⟩ := run_place hR h
  -- why the loop stops
  have hstop : ∀ {m s}, Early I funs c T N label stops (inp (upto log (n + 1))) n m → turns (host I funs T N) c label stops (inp (upto log (n + 1))) m = .error s →
      StopOk sg₀ c (inp (upto log (n + 1))) s ∨ ∃ e ∈ errs ∪ {e | Stop e}, s = .failed (some e) := fun {m s} he hs =>
    (hrun label stops m).2 _ s hrep hs fun m' hm' d' hd' hq hb => by have := he m' hm' d' hd' hq; omega
  have hinp : inp (upto log (n + 1)) n = inp log n := by unfold inp; rw [upto_lt log (Nat.lt_succ_self n)]
  have htime : Gen.timeAt (inp (upto log (n + 1))) n = EnfflashVerified.timeAt log n := timeAt_upto log (Nat.lt_succ_self n)
  rcases run_step I funs sg hR h hp with ⟨t', out', m', d', h1, -⟩ | ⟨h1, m', w, h2, h3⟩ | ⟨s, h1, h2, h3, h4, -⟩ | ⟨h0, x, h1, h2⟩ | ⟨-, m', h1, h2⟩ |
    ⟨-, m', d', h1, h2, x, hx, h3⟩
  · exact .inl ⟨_, h1⟩
  · refine .inr (.inl ⟨h1, ?_⟩)
    rcases hstop h2 h3 with h4 | ⟨e, -, h4⟩
    · cases w with
      | Pending => exact h4.elim
      | Overflow => have h4 : 2 ^ 63 ≤ Gen.timeAt (inp (upto log (n + 1))) n + n + 1 := h4; rw [htime] at h4; exact absurd h4 hbig
      | Arity _ _ _ => have h4 : (inp (upto log (n + 1)) n).wrong sg₀ c := h4; rw [hinp] at h4; exact h4
      | Internal _ => have h4 : (inp (upto log (n + 1)) n).wrong sg₀ c := h4; rw [hinp] at h4; exact h4
    · cases h4
  · obtain ⟨e, he, rfl⟩ := (((hrun label stops m).1 d hp.turns (by rw [hp.begun]; omega)).2.2 hp.quiet).2 _ _ h1
    exact .inr (.inr (.inr (.inr ⟨e, he, h4 e rfl⟩)))
  · rcases h2 with h2 | ⟨m', h2, h3⟩
    · exact .inr (.inr (.inr (.inr ⟨x, h2, h1⟩)))
    · rcases hstop h2 h3 with ⟨e, he, h4⟩ | ⟨e, he, h4⟩
      · cases h4; exact .inr (.inr (.inr (.inr ⟨x, he, h1⟩)))
      · cases h4
        rcases he with he | he
        · exact .inr (.inr (.inl ⟨h0, x, he, h1⟩))
        · exact .inr (.inr (.inr (.inr ⟨x, he, h1⟩)))
  · rcases hstop h1 h2 with ⟨e, he, h4⟩ | ⟨e, he, h4⟩
    · cases h4
    · cases h4
  · exact absurd (table_of hS ((hrun label stops m').1 d' h1 h2.le).1 x hx) h3

end

end EnfflashVerified.New
