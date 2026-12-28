/-
  **A run of the tool** (`turns_inv`), and what the statement says of it while it runs (`Inv.correct`), when all
  functions return.
-/
import Proof.Named.Tool.Sim

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded}
  {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop}
  (hS : Setting M E H sg c l G X Cau Sup W ds tp ts otp P)
  {inp : ℕ → (Entry V)} {hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n}

variable (G l ds tp ts otp) in
/-- The enforcer at the start. -/
def Started (enf : enforcer.Enforcer V (Row V)) : Prop :=
  Fixed G (l.names.map utf8) (Kind (l.names.map utf8) ds) tp ts otp enf ∧ StateIs G 0 0 0 ⟨fun _ => ∅, ∅⟩ enf.engine ∧
    enf.now = none ∧ enf.received.val = 0 ∧ enf.output.val = 0 ∧ enf.next.val = 0 ∧ enf.react = false

include hS

theorem inv_start {enf : enforcer.Enforcer V (Row V)} (h : Started l G ds tp ts otp enf) :
    Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp ⟨enf, 0, []⟩ ⟨fun _ => ∅, ∅⟩ Trace.empty 0 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, by rw [OnLoaded.len_empty]; exact h2, hS.init, by rw [OnLoaded.len_empty]; exact h5, Nat.zero_le _, Nat.zero_le _,
    rfl, h4, ?_, by simp, by simp, .inl ⟨rfl, h3, h7, rfl, h6⟩,
    fun t ht => by have ht : enf.now = some t := ht; rw [h3] at ht; cases ht⟩
  have : done inp ⟨enf, 0, []⟩ = 0 := by
    unfold done; dsimp only
    rw [h7, if_neg (by simp), cnt_zero]
  rw [this]; exact .inl ⟨rfl, rfl⟩

variable (hP : ∀ n, P n) (hstart : Ret (start H c log) (Started l G ds tp ts otp))
  (hrun : ∀ k, ∃ xs σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (some (xs, k), σ))
  (hres : Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
    (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log)
include hP hstart hrun hres

/-- **The tool follows Algorithm 1**, or has stopped for a reason of the statement. -/
theorem turns_inv (stops : ℕ → ℕ) : ∀ n, (∃ d xs σ t₀ τ, turns H c log stops inp n = .ok d ∧ Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) ∨
    ∃ s, turns H c log stops inp n = .error s ∧ StopOk sg c inp s
  | 0 => by
    rcases outcome_ret hstart with ⟨enf, -, hr, hp⟩ | ⟨e, he, hr⟩
    · exact .inl ⟨⟨enf, 0, []⟩, _, _, 0, 0, by unfold turns; rw [hr], inv_start hS hp⟩
    · exact .inr ⟨.failed (some e), by unfold turns; rw [hr], e, he, rfl⟩
  | n + 1 => by
    rcases turns_inv stops n with ⟨d, xs, σ, t₀, τ, hd, hI⟩ | ⟨s, hs, hok⟩
    · have h1 : turns H c log stops inp (n + 1) = turn H c log stops inp d := by rw [turns, hd]
      rw [h1]; exact turn_inv hS hrun hres stops hI fun _ _ _ => hP _
    · exact .inr ⟨s, by rw [turns, hs], hok⟩

omit hS hP hstart hres in
/-- **While the tool runs, its output is correct.** -/
theorem Inv.correct {d : Tool V} {xs σ t₀ τ} (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ)
    {σ' : Trace (voc M E).toSignature}
    (hσ' : ∀ k s σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (s, σ) → Prefix σ σ') :
    Correct M E sg c inp σ' d := by
  have hle : d.enf.next.val ≤ (logTrace M E sg inp hinp).τ (done inp d) := by
    rcases h.phase with ⟨-, -, -, -, h0⟩ | ⟨n, t, hn, -, ht, -, hle, hre, -⟩
    · rw [h0]; exact Nat.zero_le _
    · have := now_le (M := M) (E := E) (sg := sg) (hinp := hinp) hn fun hr => (hre hr).1
      omega
  obtain ⟨k, st, hk, hp⟩ := h.pos.out (hρ := rfl) hle ⟨_, h.seq⟩ fun k => by obtain ⟨xs, σ, h⟩ := hrun k; exact ⟨_, h⟩
  have hpre := hp.trans (hσ' k st.1 st.2 hk)
  refine ⟨fun i x hx => hpre i x (by show σ.seq.get? i = _; rw [h.seq]; exact hx), h.allowed, ?_, ?_, h.right⟩
  · rcases h.phase with ⟨h0, -⟩ | ⟨n, t, hn, -, -, -, -, -, -, hst⟩
    · rw [h0]; exact List.nil_prefix
    · rw [hst, hn, Nat.add_sub_cancel]; exact List.prefix_append _ _
  · rcases h.phase with ⟨h0, -, -, h1, -⟩ | ⟨n, t, hn, hnow, ht, hprev, hle, hre, hnre, hst⟩
    · rw [h0, h1]; exact List.nil_prefix
    · rw [hst, hn, List.range_succ, List.flatMap_append, List.flatMap_singleton, due_eq n]
      refine (List.prefix_append_right_inj _).2 ?_
      by_cases hl : d.enf.react = true ∨ (inp n).isTick
      · rw [if_pos hl, List.append_nil]
        refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
        refine List.IsPrefix.map _ ?_
        have hle' : d.enf.next.val ≤ timeAt inp n := by rw [← ht]; exact hle
        rw [range'_split hprev hle']
        exact List.prefix_append _ _
      · rw [if_neg hl]
        push_neg at hl
        rw [if_neg hl.2, hnre (by simpa using hl.1) hl.2, ht]

end

end EnfflashVerified.Gen
