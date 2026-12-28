/-
  **What holds of all runs of the tool** (`runs_of`), from the setting (`Setting`) and the output `σ'` of Algorithm 1: used for
  policies (`Final.lean`) and for `.ef` programs (`Proof/Named/EfGen.lean`).
-/
import Proof.Named.Tool.Setup
import Proof.Named.Tool.Real
import Proof.Named.Tool.Twin
import Proof.Named.Tool.Resume

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {l : Efc.Core.Loaded}
  {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop} {num : OnLoaded.Numbers}

theorem runs_of (hB : OnLoaded.Behaves M H l num) (hS : Setting M E (OnLoaded.idealHost M H l num) sg c l G X Cau Sup W ds tp ts otp P)
    (hP : ∀ n, P n) (hstart : ∀ log, Ret (start (OnLoaded.idealHost M H l num) c log) (Started l G ds tp ts otp))
    {inp : ℕ → (Entry V)} (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n)
    (hrun : ∀ k, ∃ xs σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (some (xs, k), σ))
    {σ' : Trace (voc M E).toSignature}
    (hpre : ∀ k s σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (s, σ) → Prefix σ σ') :
    Runs M E H sg c num.dom inp σ' := by
  have hres : ∀ log, Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp (OnLoaded.idealHost M H l num) log :=
    fun log => resume_ok hS (hstart log)
  have hT := fun log stops => turns_inv hS hP (hinp := hinp) (hstart log) hrun (hres log) stops
  have hend : ∀ log stops n, turns (OnLoaded.idealHost M H l num) c log stops inp n ≠ .error (.failed none) := by
    intro log stops n h
    rcases hT log stops n with ⟨d, _, _, _, _, hd, -⟩ | ⟨s, hs, hok⟩
    · rw [h] at hd; cases hd
    · rw [h] at hs; cases hs; obtain ⟨e, -, he⟩ := hok; cases he
  -- what the real tool does while it runs or when it refuses, the one with the ideal host does
  have hreal : ∀ log stops n, turns H c log stops inp n = turns (OnLoaded.idealHost M H l num) c log stops inp n ∨
      ∃ why, turns H c log stops inp n = .error (.failed why) := fun log stops n => by
    rcases turns_real rfl (funsLe_any hB) stops n (fun m _ => hend log stops m) with h | ⟨why, h, -⟩
    · exact .inl h
    · exact .inr ⟨why, h⟩
  have hok : ∀ log stops n d, turns H c log stops inp n = .ok d → turns (OnLoaded.idealHost M H l num) c log stops inp n = .ok d := by
    intro log stops n d hd
    rcases hreal log stops n with h | ⟨_, h⟩
    · exact h.symm.trans hd
    · cases hd.symm.trans h
  refine fun log stops n => ⟨fun d hd => ?_, fun d d' hd hd' => ?_, fun m r hr => ?_, fun hr => ?_, fun errs why hrep hw => ?_⟩
  · rcases hT log stops n with ⟨d', xs, σ, _, _, hd', hI⟩ | ⟨s, hs, -⟩
    · cases (hok _ _ _ _ hd).symm.trans hd'
      exact hI.correct hrun hpre
    · cases (hok _ _ _ _ hd).symm.trans hs
  · have h := turns_same hS hP (hinp := hinp) (hres log) (hres false) (hstart log) (hstart false) hrun stops (fun _ => 0) n d d' (hok _ _ _ _ hd) (hok _ _ _ _ hd')
    exact ⟨h.begun, h.outs⟩
  · rcases hreal log stops n with h | ⟨_, h⟩
    · rcases hT log stops n with ⟨d', _, _, _, _, hd', -⟩ | ⟨s, hs, hok⟩
      · cases hr.symm.trans (h.trans hd')
      · cases hr.symm.trans (h.trans hs); exact hok
    · cases hr.symm.trans h
  · rcases hreal log stops n with h | ⟨_, h⟩
    · rcases hT log stops n with ⟨d', _, _, _, _, hd', -⟩ | ⟨s, hs, hok⟩
      · cases hr.symm.trans (h.trans hd')
      · cases hr.symm.trans (h.trans hs); exact hok
    · cases hr.symm.trans h
  · rcases turns_real rfl (funsLe_reports hB hrep) stops n (fun m _ => hend log stops m) with h | ⟨_, h, h' | ⟨h', -⟩⟩
    · rcases hT log stops n with ⟨d', _, _, _, _, hd', -⟩ | ⟨s, hs, hok⟩
      · cases hw.symm.trans (h.trans hd')
      · cases hw.symm.trans (h.trans hs)
        obtain ⟨e, he, rfl⟩ := hok
        refine ⟨e, rfl, .inr ?_⟩
        cases e <;> first | exact .inl rfl | exact .inr rfl | exact he.elim
    · cases hw.symm.trans h
      obtain ⟨e, he, rfl⟩ := h'; exact ⟨e, rfl, .inl he⟩
    · exact h'.elim

end EnfflashVerified.Gen
