/-
  **The definitions of `trusted/Ef/` are those of `Spec/Tool.lean` for the values of the compiler** (`Efc.EF.Val`): the
  run of the tool (`turns_gen`), and what holds of the runs (`runs_gen`).
-/
import Spec.Tool
import Proof.Named.Bytes.Reads
import Proof.AlgRun

namespace EnfflashVerified.Named
open Paper Aeneas Aeneas.Std enfflash_core

@[reducible] def Meaning.gen (M : Meaning) : Gen.Meaning V := ⟨M.arity, M.fn, M.agg⟩
def Entry.gen (e : Entry) : Gen.Entry V := ⟨e.ts, e.events⟩
noncomputable def Host.gen (H : Host) : Gen.Host V := ⟨H.F, H.funs, H.key, H.rowKey, H.calls, constant, inspect⟩
def Tool.gen (d : Tool) : Gen.Tool V := ⟨d.enf, d.begun, d.outs⟩
/-- A log. -/
def genLog (inp : ℕ → Entry) (n : ℕ) : Gen.Entry V := (inp n).gen

/-! ## The run -/

section
variable (H : Host) (c : Efc.Core.Compiled) (log : Bool)

theorem start_gen : Gen.start H.gen c log = start H c log := by
  unfold Gen.start start
  exact congrArg (create H c >>= ·) (funext fun ⟨p, e⟩ => rfl)
theorem begin_gen (enf : enforcer.Enforcer V Row) (e : Entry) : Gen.begin H.gen enf e.gen = begin H enf e := rfl
theorem resume_gen (enf : enforcer.Enforcer V Row) : Gen.resume H.gen c log enf = resume H c log enf := by
  have e : ∀ b : alloc.vec.Vec U8, (do
          let new ← Gen.start H.gen c log
          let (r, enf) ← restore.restore H.gen.key H.gen.const H.gen.row new b.slice
          Result.ok (Option.map (fun _ => enf) r)) = (do
          let new ← start H c log
          let (r, enf) ← restore.restore H.key constant H.row new b.slice
          Result.ok (Option.map (fun _ => enf) r)) := by
    intro b
    rw [start_gen]
    exact congrArg (start H c log >>= ·) (funext fun new => congrArg (_ >>= ·) (funext fun ⟨r, e⟩ => rfl))
  have e' : outcome (do
      let b ← save.save H.gen.key H.gen.const H.gen.insp H.gen.row enf
      match b with
      | none => .ok none
      | some b =>
        let new ← Gen.start H.gen c log
        let (r, enf) ← restore.restore H.gen.key H.gen.const H.gen.row new b.slice
        .ok (r.map fun _ => enf)) = outcome (do
      let b ← save.save H.key constant inspect H.row enf
      match b with
      | none => .ok none
      | some b =>
        let new ← start H c log
        let (r, enf) ← restore.restore H.key constant H.row new b.slice
        .ok (r.map fun _ => enf)) :=
    congrArg outcome (congrArg (save.save H.key constant inspect H.row enf >>= ·) (funext fun b => by
      cases b with
      | none => rfl
      | some b => exact e b))
  unfold Gen.resume resume
  generalize h : outcome _ = x
  generalize h' : outcome _ = y
  have : x = y := h.symm.trans (e'.trans h')
  subst this
  clear h h' e' e
  rcases x with s | _ | e <;> rfl
theorem resumes_gen : ∀ (k : ℕ) (enf : enforcer.Enforcer V Row), Gen.resumes H.gen c log k enf = resumes H c log k enf
  | 0, _ => rfl
  | k + 1, enf => by
    rw [Gen.resumes, resumes, resume_gen]
    exact congrArg (_ >>= ·) (funext fun e => resumes_gen k e)

theorem turn_gen (stops : ℕ → ℕ) (inp : ℕ → Entry) (d : Tool) :
    Gen.turn H.gen c log stops (genLog inp) d.gen = (turn H c log stops inp d).map Tool.gen := by
  have e : outcome (enforcer.Enforcer.step H.gen.key H.gen.const H.gen.row H.gen.calls d.gen.enf H.gen.funs) =
    outcome (enforcer.Enforcer.step H.key constant H.row H.calls d.enf H.funs) := rfl
  unfold Gen.turn turn
  simp only [e]
  generalize outcome (enforcer.Enforcer.step H.key constant H.row H.calls d.enf H.funs) = y
  rcases y with s | ⟨(_ | o) | r, enf⟩
  · rfl
  · simp only [resumes_gen]
    have e2 : ∀ enf, outcome (Gen.begin H.gen enf (genLog inp d.gen.begun)) = outcome (begin H enf (inp d.begun)) := fun _ => rfl
    simp only [e2]
    simp only [show d.gen.begun = d.begun from rfl]
    generalize (resumes H c log (stops d.begun) enf >>= fun enf => outcome (begin H enf (inp d.begun))) = z
    rcases z with s | ⟨_ | r, enf⟩ <;> rfl
  · rfl
  · rfl

theorem turns_gen (stops : ℕ → ℕ) (inp : ℕ → Entry) :
    ∀ n, Gen.turns H.gen c log stops (genLog inp) n = (turns H c log stops inp n).map Tool.gen
  | 0 => by
    unfold Gen.turns turns
    rw [start_gen]
    rcases outcome (start H c log) with s | enf <;> rfl
  | n + 1 => by
    rw [Gen.turns, turns, turns_gen stops inp n]
    rcases turns H c log stops inp n with s | d
    · rfl
    · exact turn_gen H c log stops inp d

end

/-! ## What holds of the runs -/

section
variable {M : Meaning} {E : Finset (String × ℕ)} {H : Host} {sg : Efc.Sig} {c : Efc.Core.Compiled} {num : Numbers}

theorem behaves_gen (h : Behaves M H c num) : Gen.Behaves M.gen H.gen c num := ⟨h.call, h.check, h.aggregate⟩
theorem meaning_gen (h : M.Ok sg) : M.gen.Ok sg := ⟨h.arity, h.eq, h.strict⟩
theorem geq_gen (h : M.Ok sg) : M.gen.Geq := h.geq

theorem correct_gen {inp : ℕ → Entry} {σ' : Trace (voc M E).toSignature} {d : Tool}
    (h : Gen.Correct M.gen E sg c (genLog inp) σ' d.gen) : Correct M E sg c inp σ' d :=
  ⟨h.output, fun x hx => ⟨fun y hy => ((h.allowed x hx).1 y hy).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun y hy => ((h.allowed x hx).2 y hy).imp fun _ h => ⟨h.1, h.2.1⟩⟩, h.complete, h.inOrder, h.right⟩

/-- **What holds of all runs of the tool for any type of values holds of today's.** -/
theorem runs_gen {inp : ℕ → Entry} {σ' : Trace (voc M E).toSignature} {D : Gen.Dom} (h : Gen.Runs M.gen E H.gen sg c D (genLog inp) σ') :
    Runs M E H sg c inp σ' := by
  intro log stops n
  obtain ⟨h1, h2, h3, h4, h5⟩ := h log stops n
  simp only [turns_gen] at h1 h2 h3 h4 h5
  refine ⟨fun d hd => correct_gen (h1 d.gen (by rw [hd]; rfl)),
    fun d d' hd hd' => h2 d.gen d'.gen (by rw [hd]; rfl) (by rw [hd']; rfl),
    fun m r hr => h3 m r (by rw [hr]; rfl), fun hr => h4 (by rw [hr]; rfl),
    fun errs why hR hr => h5 errs why ⟨fun f a _ => hR.call f a, fun f a _ => hR.check f a, fun f a _ => hR.aggregate f a⟩ (by rw [hr]; rfl)⟩

/-- If floats with the same bits are equal, equal constants have one value. -/
theorem consts_gen (hf : ∀ a b : Float, a.toBits = b.toBits → a = b) : ConstsOk V := by
  intro a b h
  cases a <;> cases b <;> simp only [Efc.Dom.beq, beq_iff_eq, Bool.false_eq_true] at h
  · subst h; rfl
  · subst h; rfl
  · rw [hf _ _ h]

/-- Today's constants and state file are as asked. -/
theorem host_gen (hf : ∀ a b : Float, a.toBits = b.toBits → a = b) (H : Host) : H.gen.Ok := by
  have hc : Gen.ConstOk constant := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun u f hu => ?_, fun v s hv => ?_⟩
    · show Result.ok ((the fun x : Float => x.toBits.toNat = u.val).map _) = _
      rw [hu, Gen.Bytes.the_float hf f]; rfl
    · show Result.ok ((the fun x : String => utf8 x = v.val).map _) = _
      rw [hv]
      exact congrArg (fun o : Option String => Result.ok (o.map Efc.EF.Val.str)) (Gen.Bytes.the_str s)
  refine ⟨hc, fun v => ?_⟩
  cases v with
  | int i =>
    refine EnfflashCore.Ret.bind (p := fun j : I64 => j.val = i) ?_ fun j hj => EnfflashCore.ret_ok.2 ?_
    · unfold IScalar.tryMk Result.ofOption
      have := IScalar.tryMkOpt_eq .I64 i
      split at this
      · rename_i y h; rw [h]; exact EnfflashCore.ret_ok.2 this.1
      · rename_i h; rw [h]; exact EnfflashCore.ret_fail
    · show Result.ok (Efc.EF.Val.int j.val) = _
      rw [hj]
  | bool b => exact EnfflashCore.ret_ok.2 rfl
  | float f => exact (ret_u64Of _).bind fun u hu => EnfflashCore.ret_ok.2 (hc.float u f hu)
  | str s => exact (ret_vecOf _).bind fun v hv => EnfflashCore.ret_ok.2 (hc.str v s hv)

end

end EnfflashVerified.Named
