/-
  **Stopping and resuming** (`resumes_of`): an enforcer that `restore` makes from what `save` wrote is at the same place
  of the log, in the same state of the semantics.
-/
import Proof.Named.Tool.Run
import Proof.Named.State.Same

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

/-- `save`, then `restore` into a new enforcer: what `resume` runs. -/
noncomputable def saved (H : Host V) (c : Efc.Core.Compiled) (log : Bool) (enf : enforcer.Enforcer V (Row V)) : Result (Option (enforcer.Enforcer V (Row V))) := do
  let b ← save.save H.key H.const H.insp H.row enf
  match b with
  | none => .ok none
  | some b =>
    let new ← start H c log
    let (r, enf) ← restore.restore H.key H.const H.row new b.slice
    .ok (r.map fun _ => enf)

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded}
  {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop}
  {inp : ℕ → (Entry V)} {hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n}

variable (G l ds tp ts otp) in
/-- The enforcer `enf'` is as good as `enf`, for the state `xs` of the semantics. -/
structure Restored (t₀ τ len : ℕ) (xs : Ext.XState G.S.voc) (enf enf' : enforcer.Enforcer V (Row V)) : Prop where
  fixed : Fixed G (l.names.map utf8) (Kind (l.names.map utf8) ds) tp ts otp enf'
  state : StateIs G t₀ τ len xs enf'.engine
  now : enf'.now = enf.now
  next : enf'.next = enf.next
  react : enf'.react = enf.react
  output : enf'.output = enf.output
  received : enf'.received = enf.received

/-- Such an enforcer can take the place of the other between two entries. -/
theorem Inv.restored {d : Tool V} {xs σ t₀ τ} (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ)
    (hidle : IdleNow d.enf) {enf' : enforcer.Enforcer V (Row V)} (hr : Restored l G ds tp ts otp t₀ τ σ.len xs d.enf enf') :
    Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp ⟨enf', d.begun, d.outs⟩ xs σ t₀ τ := by
  have hnr : d.enf.react = false := by
    rcases h.phase with ⟨-, -, h0, -⟩ | ⟨n, t, -, h2, -⟩
    · exact h0
    · exact (hidle t h2).2
  have hdone : done inp ⟨enf', d.begun, d.outs⟩ = done inp d := by unfold done; dsimp only; rw [hr.react]
  refine ⟨hr.fixed, hr.state, h.keeps, ?_, ?_, ?_, h.seq, ?_, ?_, h.allowed, h.right, ?_, ?_⟩ <;> dsimp only
  · rw [hr.output]; exact h.output
  · rw [hr.next]; exact h.ht₀
  · rw [hr.next]; exact h.hτ
  · rw [hr.received]; exact h.received
  · rw [hdone, hr.next]; exact h.pos
  · rw [hr.now, hr.next, hr.react]
    rcases h.phase with h | ⟨n, t, h1, h2, h3, h4, h5, -, h7, h8⟩
    · exact .inl h
    · exact .inr ⟨n, t, h1, h2, h3, h4, h5, fun h => (by rw [hnr] at h; cases h), h7, h8⟩
  · rw [hr.now]; exact h.top

/-- It is enough that `saved` gives such an enforcer: the hypothesis is what is to be proved of `save.rs` and
    `restore.rs`. -/
theorem resumes_of
    (hsaved : ∀ {enf : enforcer.Enforcer V (Row V)} {t₀ τ len : ℕ} {xs : Ext.XState G.S.voc},
      Fixed G (l.names.map utf8) (Kind (l.names.map utf8) ds) tp ts otp enf → StateIs G t₀ τ len xs enf.engine →
      0 ≤ enf.received.val → 0 ≤ enf.output.val → IdleNow enf → enf.react = false → (∀ t, enf.now = some t → t.val < 2 ^ 63) →
      (enf.now = none → enf.next.val = 0) →
      Ret (saved H c log enf) fun r => ∃ enf', r = some enf' ∧ Restored l G ds tp ts otp t₀ τ len xs enf enf') :
    Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log := by
  intro d xs σ t₀ τ h hidle
  have hnr : d.enf.react = false := by
    rcases h.phase with ⟨-, -, h0, -⟩ | ⟨n, t, -, h2, -⟩
    · exact h0
    · exact (hidle t h2).2
  have h0 : d.enf.now = none → d.enf.next.val = 0 := by
    intro hn
    rcases h.phase with ⟨-, -, -, -, h0⟩ | ⟨n, t, -, h2, -⟩
    · exact h0
    · rw [hn] at h2; cases h2
  have e : resume H c log d.enf = match outcome (saved H c log d.enf) with
      | .error s => .error s | .ok none => .error .state | .ok (some enf) => .ok enf := rfl
  rw [e]
  rcases outcome_ret (hsaved h.fixed h.state (by rw [h.received]; positivity) (by rw [h.output]; positivity) hidle hnr h.top h0)
    with ⟨r, -, hr, enf', rfl, hp⟩ | ⟨e, he, hr⟩
  · exact .inl ⟨enf', by rw [hr], hp.now, hp.next, hp.react, h.restored hidle hp⟩
  · exact .inr ⟨e, he, by rw [hr]⟩

theorem wrap_ret {α : Type} {m : Result α} {p : α → Prop} (h : Ret m p) :
    Ret (do let x ← m; .ok (some x)) fun o => ∃ x, o = some x ∧ p x := h.bind fun x hx => ret_ok.2 ⟨x, rfl, hx⟩

open State in
/-- What `save` writes of an enforcer between two entries, `restore` reads into every new one. -/
theorem save_ret (hS : Setting M E H sg c l G X Cau Sup W ds tp ts otp P) {enf : enforcer.Enforcer V (Row V)} {t₀ τ len : ℕ}
    {xs : Ext.XState G.S.voc} (hf : Fixed G (l.names.map utf8) (Kind (l.names.map utf8) ds) tp ts otp enf) (hs : StateIs G t₀ τ len xs enf.engine)
    (hrec : 0 ≤ enf.received.val) (hout : 0 ≤ enf.output.val) (hidle : IdleNow enf) (hreact : enf.react = false)
    (htop : ∀ t, enf.now = some t → t.val < 2 ^ 63) (hnext : enf.now = none → enf.next.val = 0)
    {new : enforcer.Enforcer V (Row V)} (hnew : Fixed G (l.names.map utf8) (Kind (l.names.map utf8) ds) tp ts otp new)
    (hnews : ∃ t₀ τ len xs, StateIs G t₀ τ len xs new.engine) :
    Ret (save.save H.key H.const H.insp H.row enf) fun b => ∃ bs, b = some bs ∧
      Ret (restore.restore H.key H.const H.row new bs.slice) fun r => r.1 = some () ∧ Restored l G ds tp ts otp t₀ τ len xs enf r.2 := by
  have hc := hS.cells
  have hG := hS.good
  have hR : Rowlike H.row G.cells := by rw [hc]; exact OnLoaded.rowlike_host H
  obtain ⟨E₁, hI⟩ := hs.idle
  obtain ⟨_, _, _, _, ⟨E₀, hI₀⟩, -, -⟩ := hnews
  unfold save.save save.prepare
  rw [idle_eq H.key H.const H.row enf hidle]
  refine Ret.bind (p := fun o => ∃ e₁, o = some { enf with engine := e₁ } ∧ SamePlans enf.engine e₁ ∧ Idle G τ xs.T (fun _ => ∅) e₁) ?_ ?_
  · refine rgo rfl (rgo_if (fun _ => (settled_ret hc hG hI).bind ?_) (fun h => absurd rfl h))
    rintro _ rfl
    refine rgo_if (fun _ => ?_) (fun h => absurd rfl h)
    rw [hf.program]
    exact (forget_events_spec H.key H.row hR hG hI).bind fun e₁ h => ret_ok.2 ⟨e₁, rfl, h.1, h.2.1⟩
  rintro _ ⟨e₁, rfl, hP, hI₁⟩
  have hd := hs.duties
  have hfit := engine_fits hc hG hI₁ hI₀ (by rw [hP.2.1]; exact hd.timedOk) (by rw [hP.2.2.1]; exact hd.countedOk)
  have hround := file_round (H := H) hS.host (x := { enf with engine := e₁ }) (x₀ := new) (by rw [hnew.program]; exact hf.program.symm)
    (by rw [hf.program]; exact hfit) hrec hout htop
  have hprog : enf.program = G.prog := hf.program
  dsimp only at hround ⊢
  have h := wrap_ret (hround.mono (q := fun bs : alloc.vec.Vec U8 => Ret (restore.restore H.key H.const H.row new bs.slice) fun r =>
    r.1 = some () ∧ Restored l G ds tp ts otp t₀ τ len xs enf r.2) fun bs hr => hr.mono ?_)
  · simp only [Std.bind_assoc] at h
    exact h
  · rintro _ ⟨e', hlk, rfl⟩
    rw [hprog] at hlk
    have hsame := engine_same hc hG hI₁ hI₀ hlk
    refine ⟨rfl, ⟨hnew.program, hnew.hidden, hnew.len, hnew.seen, hnew.sorted, hnew.inputs, hnew.tp, hnew.ts, hnew.out_tp⟩, ⟨⟨_, hsame⟩, ?_, ?_⟩,
      rfl, ?_, hreact.symm, rfl, rfl⟩
    · dsimp only
      rw [hlk.timed, hlk.counted, hP.2.1, hP.2.2.1]; exact hd
    · dsimp only
      rw [hlk.len, hP.2.2.2.1]; exact hs.len
    · dsimp only
      cases hn : enf.now with
      | none => exact UScalar.eq_of_val_eq (by rw [hnext hn]; rfl)
      | some t => exact (hidle t hn).1.symm

/-- **Stopping and resuming**: the enforcer goes on where it was. -/
theorem resume_ok (hS : Setting M E H sg c l G X Cau Sup W ds tp ts otp P) (hstart : Ret (start H c log) (Started l G ds tp ts otp))
    :
    Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log := by
  refine resumes_of fun {enf t₀ τ len xs} hf hs hrec hout hidle hreact htop hnext => ?_
  unfold saved
  rcases ret_iff.1 hstart with ⟨new, hnew, h1, h2, -⟩ | ⟨e, he, hstop⟩
  · refine (save_ret hS hf hs hrec hout hidle hreact htop hnext h1 ⟨_, _, _, _, h2⟩).bind ?_
    rintro _ ⟨bs, rfl, hr⟩
    refine rgo hnew (hr.bind ?_)
    rintro ⟨r, enf'⟩ ⟨h, hp⟩
    dsimp only at h hp ⊢
    subst h
    exact ret_ok.2 ⟨enf', rfl, hp⟩
  · refine (save_ret hS hf hs hrec hout hidle hreact htop hnext hf ⟨_, _, _, _, hs⟩).bind ?_
    rintro _ ⟨bs, rfl, -⟩
    dsimp only
    rw [he]
    exact Ret.bind (p := fun _ => False) (ret_fail hstop) fun _ h => h.elim

end

end EnfflashVerified.Gen
