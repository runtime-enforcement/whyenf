/-
  **From the ideal host to the real one, for the tool** (`turns_real`). `idealHost` (`Proof/Named/RealHost.lean`)
  gives the value that `M` says where a real function fails or runs forever. The tool with the real host does what
  the tool with the ideal one does, until a function goes wrong: then the tool stops, with the function's error, or
  runs forever if the function does.
-/
import Proof.Named.Tool.Run
import Proof.Named.RealHost

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical HostMono

variable {V : Type} [Vals V]

theorem outcome_div {α : Type} {m : Result α} (h : m = Result.div) : outcome m = .error (.failed none) := by
  unfold outcome
  rw [OnLoaded.value?_none (by rintro ⟨a, ha⟩; rw [h] at ha; simp at ha)]
  have : ¬ ∃ e, m = .fail e := by rintro ⟨e, he⟩; rw [h] at he; simp at he
  simp only [the, dif_neg this]

theorem le_of {r : Rel} {α : Type} {m m' : Result α} (h : ∀ a, m = .ok a → m' = .ok a)
    (hb : (∃ a, m = .ok a) ∨ r.Bad m) : Le r m m' := by
  rcases hb with ⟨a, ha⟩ | hb
  · rw [h a ha, ha]; exact .refl _
  · exact .bad hb

section
variable {M : Meaning V} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded} {num : OnLoaded.Numbers}

/-- Without any assumption on the functions, a call may fail with any error or run forever. -/
theorem funsLe_any (hb : OnLoaded.Behaves M H l num) :
    FunsLe ⟨Set.univ, True, false⟩ H.calls (OnLoaded.idealHost M H l num).calls H.funs := by
  have hc := OnLoaded.idealHost_le M H l hb
  have key : ∀ {α : Type} (m : Result α), (∃ a, m = .ok a) ∨ Rel.Bad ⟨Set.univ, True, false⟩ m := fun m => by
    rcases res_cases m with h | ⟨e, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨e, trivial, h⟩)
    · exact .inr (.inr ⟨trivial, h⟩)
  exact ⟨fun f a => le_of (hc.1 f a) (key _), fun f a => le_of (hc.2.1 f a) (key _), fun f a => le_of (hc.2.2 f a) (key _)⟩

theorem funsLe_reports (hb : OnLoaded.Behaves M H l num) {errs : Set Error} (hr : Reports H num.dom errs) :
    FunsLe ⟨errs, False, false⟩ H.calls (OnLoaded.idealHost M H l num).calls H.funs := by
  have hc := OnLoaded.idealHost_le M H l hb
  refine ⟨fun f a => ?_, fun f a => ?_, fun f a => ?_⟩
  · by_cases hd : num.dom.fn f.val
    · exact le_of (hc.1 f a) ((hr.call f a hd).imp_right .inl)
    · rw [show (OnLoaded.idealHost M H l num).calls.call H.funs f a = H.calls.call H.funs f a from if_neg hd]; exact .refl _
  · by_cases hd : num.dom.test f.val
    · exact le_of (hc.2.1 f a) ((hr.check f a hd).imp_right .inl)
    · rw [show (OnLoaded.idealHost M H l num).calls.check H.funs f a = H.calls.check H.funs f a from if_neg hd]; exact .refl _
  · by_cases hd : num.dom.op f.val
    · exact le_of (hc.2.2 f a) ((hr.aggregate f a hd).imp_right .inl)
    · rw [show (OnLoaded.idealHost M H l num).calls.aggregate H.funs f a = H.calls.aggregate H.funs f a from if_neg hd]; exact .refl _

/-- Stopping and resuming calls no function. -/
theorem resume_ideal (enf : enforcer.Enforcer V (Row V)) : resume (OnLoaded.idealHost M H l num) c log enf = resume H c log enf := rfl

theorem resumes_ideal : ∀ (k : ℕ) (enf : enforcer.Enforcer V (Row V)),
    resumes (OnLoaded.idealHost M H l num) c log k enf = resumes H c log k enf
  | 0, _ => rfl
  | k + 1, enf => by
    show resume (OnLoaded.idealHost M H l num) c log enf >>= resumes (OnLoaded.idealHost M H l num) c log k =
      resume H c log enf >>= resumes H c log k
    rw [resume_ideal, funext (resumes_ideal k)]

/-- **The tool with the real host does the same as with the ideal one, until a function goes wrong.** -/
theorem turns_real {r : Rel} (hr : r.left = false) (h : FunsLe r H.calls (OnLoaded.idealHost M H l num).calls H.funs)
    {inp : ℕ → (Entry V)} (stops : ℕ → ℕ) :
    ∀ n, (∀ m ≤ n, turns (OnLoaded.idealHost M H l num) c log stops inp m ≠ .error (.failed none)) → turns H c log stops inp n = turns (OnLoaded.idealHost M H l num) c log stops inp n ∨
      ∃ why, turns H c log stops inp n = .error (.failed why) ∧ ((∃ e ∈ r.errs, why = some e) ∨ (r.forever ∧ why = none))
  | 0, _ => .inl rfl
  | n + 1, hend => by
    rcases turns_real hr h stops n (fun m hm => hend m (by omega)) with hn | ⟨why, hn, hw⟩
    swap
    · exact .inr ⟨why, by rw [turns, hn], hw⟩
    cases ht : turns (OnLoaded.idealHost M H l num) c log stops inp n with
    | error s => exact .inl (by rw [turns, turns, hn, ht])
    | ok d =>
      have e1 : turns H c log stops inp (n + 1) = turn H c log stops inp d := by rw [turns, hn, ht]
      have e2 : turns (OnLoaded.idealHost M H l num) c log stops inp (n + 1) = turn (OnLoaded.idealHost M H l num) c log stops inp d := by
        rw [turns, ht]
      have hle := HostMono.enforcer_step_le H.key H.row h H.const d.enf
      have hd : enforcer.Enforcer.step H.key H.const H.row (OnLoaded.idealHost M H l num).calls d.enf H.funs ≠ Result.div := by
        intro hd
        apply hend (n + 1) le_rfl
        rw [e2]; unfold turn
        have hd' : enforcer.Enforcer.step (OnLoaded.idealHost M H l num).key (OnLoaded.idealHost M H l num).const (OnLoaded.idealHost M H l num).row
          (OnLoaded.idealHost M H l num).calls d.enf (OnLoaded.idealHost M H l num).funs = Result.div := hd
        rw [outcome_div hd']
      rw [e1, e2]
      rcases hle.same hr hd with hs | ⟨e, he, hs⟩ | ⟨hf, hs⟩
      · left
        have hs' : enforcer.Enforcer.step H.key H.const H.row H.calls d.enf H.funs =
          enforcer.Enforcer.step (OnLoaded.idealHost M H l num).key (OnLoaded.idealHost M H l num).const (OnLoaded.idealHost M H l num).row
            (OnLoaded.idealHost M H l num).calls d.enf (OnLoaded.idealHost M H l num).funs := hs
        unfold turn; rw [hs']; simp only [resumes_ideal]; rfl
      · exact .inr ⟨some e, by unfold turn; rw [outcome_fail hs], .inl ⟨e, he, rfl⟩⟩
      · exact .inr ⟨none, by unfold turn; rw [outcome_div hs], .inr ⟨hf, rfl⟩⟩

end

end EnfflashVerified.Gen
