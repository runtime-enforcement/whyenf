/-
  **More on the runs of the tool** (`more_of`), under the assumptions of `runs_of`: the tool starts, takes fewer than `2 ^ 63`
  entries, has given all outputs of the entries it has done, and is stopped and started again unless a size is too large.
-/
import Proof.Named.Tool.Runs
import Proof.Named.Tool.Idle

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore Efc

variable {V : Type} [Vals V]

/-- What `Runs` does not say of the runs on `inp`. -/
def More (H : Host V) (c : Core.Compiled) (inp : ℕ → Entry V) : Prop :=
  (∀ log, ∃ e, start H c log = .ok e) ∧
  ∀ (log : Bool) (stops : ℕ → ℕ) n d, turns H c log stops inp n = .ok d → d.begun < 2 ^ 63 ∧
    (Quiet d.enf → d.outs.map stamp = (List.range d.begun).flatMap (due inp) ∧
      ∀ k s, resumes H c log k d.enf = .error s → ∃ e, EnfflashCore.Stop e ∧ s = .failed (some e))

variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {num : OnLoaded.Numbers} {sg : Efc.Sig} {c : Core.Compiled}
  {l : Core.Loaded} {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop}

theorem more_of (hB : OnLoaded.Behaves M H l num) (hS : Setting M E (OnLoaded.idealHost M H l num) sg c l G X Cau Sup W ds tp ts otp P)
    (hP : ∀ n, P n) (hstart : ∀ log, Ret (start (OnLoaded.idealHost M H l num) c log) (Started l G ds tp ts otp))
    (hstarts : ∀ log, ∃ e, start (OnLoaded.idealHost M H l num) c log = .ok e)
    {inp : ℕ → Entry V} (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n)
    (hrun : ∀ k, ∃ xs σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (some (xs, k), σ)) :
    More H c inp := by
  have hres : ∀ log, Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp (OnLoaded.idealHost M H l num) log :=
    fun log => resume_ok hS (hstart log)
  have hT := fun log stops => turns_inv hS hP (hinp := hinp) (hstart log) hrun (hres log) stops
  refine ⟨hstarts, fun log stops n d hd => ?_⟩
  have hend : ∀ m, turns (OnLoaded.idealHost M H l num) c log stops inp m ≠ .error (.failed none) := by
    intro m h
    rcases hT log stops m with ⟨d, _, _, _, _, hd, -⟩ | ⟨s, hs, hok⟩
    · rw [h] at hd; cases hd
    · rw [h] at hs; cases hs; obtain ⟨e, -, he⟩ := hok; cases he
  have hd' : turns (OnLoaded.idealHost M H l num) c log stops inp n = .ok d := by
    rcases turns_real rfl (funsLe_any hB) stops n (fun m _ => hend m) with h | ⟨why, h, -⟩
    · exact h.symm.trans hd
    · cases hd.symm.trans h
  rcases hT log stops n with ⟨d', xs, σ, t₀, τ, h1, hI⟩ | ⟨s, hs, -⟩
  · cases hd'.symm.trans h1
    refine ⟨by have := hI.received; scalar_tac, fun hq => ⟨hI.stamps hq, fun k s hs => ?_⟩⟩
    rcases resumes_inv (hres log) k hI (hI.idle hq) with ⟨enf', h1, -⟩ | ⟨e, he, h1⟩
    · rw [resumes_ideal, hs] at h1; cases h1
    · rw [resumes_ideal, hs] at h1; cases h1; exact ⟨e, he, rfl⟩
  · cases hd'.symm.trans hs

end EnfflashVerified.Gen
