/-
  **Stopping and resuming changes no output, nor does `--label`** (`turns_same`): two runs of the tool on the same log, stopped at different
  places, are after the same number of turns at the same place, and have put out the same, up to the order of the
  commands of one output. Algorithm 1 fixes the state of the semantics at each place (`At.unique`), and this state
  fixes what a step puts out (`step_out`).
-/
import Proof.Named.Tool.Run

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Draft.Enforcer

/-- Algorithm 1 has one state at each place. -/
theorem At.unique {Sig : Draft.Signature} {Cau Sup : Set Sig.ℰ} {E : Enforcer Sig Cau Sup} {ρ : Trace Sig} {c t : ℕ}
    {st st' : E.𝒮 × Trace Sig} (h : At E ρ c t st) (h' : At E ρ c t st') : st = st' := by
  rcases h with ⟨h0, h1⟩ | ⟨j, hj, -, h1⟩ <;> rcases h' with ⟨h0', h1'⟩ | ⟨j', hj', -, h1'⟩
  · rw [h1, h1']
  · omega
  · omega
  · obtain rfl : j = j' := by omega
    exact Option.some.inj (h1.symm.trans h1')

namespace Gen
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

/-- What `SameOutputs` asks of two outputs. -/
def SameOut (x y : ℕ × enforcer.Out (Row V)) : Prop :=
  stamp x = stamp y ∧ x.2.inserted = y.2.inserted ∧ x.2.cause.val.Perm y.2.cause.val ∧ x.2.suppress.val.Perm y.2.suppress.val

theorem sameOutputs_snoc {xs ys : List (ℕ × enforcer.Out (Row V))} {x y} (h : SameOutputs xs ys) (hxy : SameOut x y) :
    SameOutputs (xs ++ [x]) (ys ++ [y]) :=
  List.rel_append h (.cons hxy .nil)

theorem lists_perm {G : Setup (Row V) V} {hidden : List Bool} {A : Set (U32 × List V)} {xs ys : List (U32 × (Row V))}
    (hx : Lists G.cells hidden A xs) (hy : Lists G.cells hidden A ys) (hx' : xs.Nodup) (hy' : ys.Nodup) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx' hy').2 fun z => (hx z).trans (hy z).symm

/-- The sets of events fix the commands, up to their order. -/
theorem commands_perm {G : Setup (Row V) V} {names : List (List U8)} {D C N : Set (U32 × List V)} {o o' : enforcer.Out (Row V)}
    (h : CommandsAre G names D C N o) (h' : CommandsAre G names D C N o') :
    o.cause.val.Perm o'.cause.val ∧ o.suppress.val.Perm o'.suppress.val :=
  ⟨lists_perm h.1 h'.1 h.2.2.2.1 h'.2.2.2.1, lists_perm h.2.1 h'.2.1 h.2.2.2.2 h'.2.2.2.2⟩

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded}
  {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop}
  (hS : Setting M E H sg c l G X Cau Sup W ds tp ts otp P) (hP : ∀ n, P n)
  {inp : ℕ → (Entry V)} {hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n}

variable (M E sg l G X otp inp) in
/-- What a step at the time `t` for the entry `n` puts out in the state `xs`, with `len` time-points before. -/
def StepIs (n t len : ℕ) (xs : Ext.XState G.S.voc) (pro : Bool) (o : enforcer.Out (Row V)) : Prop :=
  o.time.val = t ∧ o.proactive = pro ∧
  if pro = true then
    (o.inserted = false ∧ Ext.nu X xs len t (fixedEvents X (true, len, t)) = some (xs, none) ∧ o.cause.val = [] ∧ o.suppress.val = []) ∨
      (o.inserted = true ∧ ∃ s' C N, Ext.nu X xs len t (fixedEvents X (true, len, t)) = some (s', some (C, N)) ∧
        CommandsAre G (l.names.map utf8) {x | x ∈ builtinEv otp (Vals.of (.int len) : V)} C N o)
  else o.inserted = false ∧ ∃ s' C N, Ext.mu X xs len t (inSet M E sg l inp n ∪ fixedEvents X (false, len, t)) = some (s', C, N) ∧
    CommandsAre G (l.names.map utf8) {x | x ∈ inSet M E sg l inp n ∨ x ∈ builtinEv otp (Vals.of (.int len) : V)} C N o

theorem StepIs.same {n t len : ℕ} {xs : Ext.XState G.S.voc} {pro : Bool} {o o' : enforcer.Out (Row V)}
    (h : StepIs M E sg l G X otp inp n t len xs pro o) (h' : StepIs M E sg l G X otp inp n t len xs pro o') :
    SameOut (n, o) (n, o') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨by unfold stamp; rw [h1, h2, h1', h2'], ?_⟩
  cases pro with
  | true =>
    rw [if_pos rfl] at h3 h3'
    rcases h3 with ⟨hi, hnu, hc, hs⟩ | ⟨hi, s', C, N, hnu, hcmd⟩ <;>
      rcases h3' with ⟨hi', hnu', hc', hs'⟩ | ⟨hi', s'', C', N', hnu', hcmd'⟩
    · exact ⟨by rw [hi, hi'], by rw [hc, hc'], by rw [hs, hs']⟩
    · rw [hnu] at hnu'; cases hnu'
    · rw [hnu] at hnu'; cases hnu'
    · rw [hnu] at hnu'; cases hnu'
      exact ⟨by rw [hi, hi'], commands_perm hcmd hcmd'⟩
  | false =>
    rw [if_neg (by simp)] at h3 h3'
    obtain ⟨hi, s', C, N, hmu, hcmd⟩ := h3
    obtain ⟨hi', s'', C', N', hmu', hcmd'⟩ := h3'
    rw [hmu] at hmu'; cases hmu'
    exact ⟨by rw [hi, hi'], commands_perm hcmd hcmd'⟩

include hS hP

/-- **What a step of the entry begun last does.** -/
theorem step_out {d d' : Tool V} {xs σ t₀ τ} (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ)
    (hidle : ¬ IdleNow d.enf) {stops : ℕ → ℕ} (hd : turn H c log stops inp d = .ok d') :
    ∃ o t, d.enf.now = some t ∧ d'.begun = d.begun ∧ d'.enf.now = d.enf.now ∧ d'.outs = d.outs ++ [(d.begun - 1, o)] ∧
      StepIs M E sg l G X otp inp (d.begun - 1) d.enf.next.val σ.len xs (decide (d.enf.next.val < t.val)) o ∧
      d'.enf.next.val = (if d.enf.next.val < t.val then d.enf.next.val + 1 else d.enf.next.val) ∧
      d'.enf.react = if d.enf.next.val < t.val then d.enf.react else false := by
  have hR : Rowlike H.row G.cells := hS.cells ▸ OnLoaded.rowlike_host H
  have hC : ∀ i : I64, H.const.int i = .ok ((fun i => (Vals.of (.int i) : V)) i.val) := hS.host.const.int
  rcases h.phase with ⟨-, h1, -⟩ | ⟨n, t, hn, hnow, ht, hprev, hle, hre, hnre, hst⟩
  · exact absurd (fun t ht => by rw [h1] at ht; cases ht) hidle
  have hbeg : d.begun - 1 = n := by omega
  by_cases hlt : d.enf.next.val < t.val
  · have hD : ∀ evs : alloc.vec.Vec (U32 × (Row V)), pairs G.cells evs.val = builtinEv otp ((fun i => (Vals.of (.int i) : V)) (σ.len : ℤ)) →
        InputIs G (fixedEvents X (true, σ.len, d.enf.next.val)) evs := by
      intro evs hevs
      have := hS.inputs (inp := inp) (n := n) (es := []) (len := σ.len) (evs := evs) true d.enf.next.val (hP _) (by rw [hevs]; rfl) (by simp [pairs])
      simpa [pairs] using this
    rcases outcome_ret (step_act (intV := fun i => (Vals.of (.int i) : V)) H.key hC hR H.calls hS.law hS.good hS.prog h.fixed h.state
        h.output hnow hlt h.hτ h.ht₀ hD) with ⟨r, -, hr, hp⟩ | ⟨e, he, hr⟩
    swap
    · unfold turn at hd; rw [hr] at hd; cases hd
    rcases hp with ⟨rfl, hov⟩ | ⟨o, e, k, nx, rfl, hnx, hfix, ho1, ho2, hp⟩
    · unfold turn at hd; rw [hr] at hd; cases hd
    unfold turn at hd; rw [hr] at hd; cases hd
    refine ⟨o, t, hnow, rfl, rfl, rfl, ⟨by rw [ho1], by rw [ho2, decide_eq_true hlt], ?_⟩, by rw [if_pos hlt]; exact hnx, by rw [if_pos hlt]⟩
    rw [if_pos (decide_eq_true hlt)]
    rcases hp with ⟨hi, -, hnu, hc1, hc2, -⟩ | ⟨hi, -, s', C, N, hnu, -, hcmd⟩
    · exact .inl ⟨hi, hnu, hc1, hc2⟩
    · exact .inr ⟨hi, s', C, N, hnu, hcmd⟩
  · have hnext : d.enf.next = t := UScalar.eq_of_val_eq (by omega)
    have hreact : d.enf.react = true := by
      by_contra hno
      refine hidle fun t' ht' => ?_
      rw [hnow] at ht'; cases ht'
      exact ⟨hnext, by simpa using hno⟩
    obtain ⟨-, hevs⟩ := hre hreact
    have hD : ∀ evs : alloc.vec.Vec (U32 × (Row V)), pairs G.cells evs.val = pairs G.cells d.enf.events.val ++ builtinEv otp ((fun i => (Vals.of (.int i) : V)) (σ.len : ℤ)) →
        InputIs G (inSet M E sg l inp n ∪ fixedEvents X (false, σ.len, t.val)) evs := by
      intro evs he
      have := hS.inputs (inp := inp) (n := n) (es := d.enf.events.val) (len := σ.len) (evs := evs) false t.val (hP _) he
        (fun x hx => by rw [← hevs]; exact hx)
      rwa [hevs] at this
    rcases outcome_ret (step_react (intV := fun i => (Vals.of (.int i) : V)) H.key hC hR H.calls hS.law hS.good hS.prog h.fixed h.state
        h.output hnow hnext hreact (hnext ▸ h.hτ) (hnext ▸ h.ht₀) hD) with ⟨r, -, hr, hp⟩ | ⟨e, he, hr⟩
    swap
    · unfold turn at hd; rw [hr] at hd; cases hd
    rcases hp with ⟨rfl, hov⟩ | ⟨o, e, k, es, rfl, hfix, ho1, ho2, hi, hk, s', C, N, hmu, hst', hcmd⟩
    · unfold turn at hd; rw [hr] at hd; cases hd
    unfold turn at hd; rw [hr] at hd; cases hd
    have hset : {x | x ∈ pairs G.cells d.enf.events.val ∨ x ∈ builtinEv otp ((fun i => (Vals.of (.int i) : V)) (σ.len : ℤ))} =
        {x | x ∈ inSet M E sg l inp n ∨ x ∈ builtinEv otp (Vals.of (.int σ.len) : V)} := by rw [← hevs]; rfl
    refine ⟨o, t, hnow, rfl, rfl, rfl, ⟨by rw [ho1, hnext], by rw [ho2, decide_eq_false hlt], ?_⟩, by rw [if_neg hlt], by rw [if_neg hlt]⟩
    rw [if_neg (by simp [hlt]), hbeg]
    exact ⟨hi, s', C, N, by rw [hnext]; exact hmu, hset ▸ hcmd⟩

/-- Two runs at the same place, with the same outputs. -/
structure Twin (d d' : Tool V) : Prop where
  begun : d.begun = d'.begun
  now : d.enf.now = d'.enf.now
  next : d.enf.next = d'.enf.next
  react : d.enf.react = d'.enf.react
  outs : SameOutputs d.outs d'.outs

omit hS hP in
theorem Twin.state {d d' : Tool V} (h : Twin d d') {xs σ t₀ τ xs' σ' t₀' τ'}
    (hd : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ)
    (hd' : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d' xs' σ' t₀' τ') : xs = xs' ∧ σ = σ' := by
  have e : done inp d = done inp d' := by unfold done; rw [h.begun, h.react]
  have h1 := hd.pos
  rw [e, h.next] at h1
  have := h1.unique hd'.pos
  exact ⟨(Prod.mk.inj (Option.some.inj (Prod.mk.inj this).1)).1, (Prod.mk.inj this).2⟩

variable {log' : Bool}
  (hres : Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
    (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log)
  (hres' : Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
    (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log')
include hres hres'

theorem Twin.turn {d d' e e' : Tool V} (h : Twin d d') {xs σ t₀ τ xs' σ' t₀' τ'}
    (hd : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ)
    (hd' : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d' xs' σ' t₀' τ') {stops stops' : ℕ → ℕ}
    (he : Gen.turn H c log stops inp d = .ok e) (he' : Gen.turn H c log' stops' inp d' = .ok e') : Twin e e' := by
  obtain ⟨rfl, rfl⟩ := h.state hd hd'
  by_cases hidle : IdleNow d.enf
  · have hidle' : IdleNow d'.enf := by unfold IdleNow; rw [← h.now, ← h.next, ← h.react]; exact hidle
    rcases turn_next hS hres hd hidle stops with ⟨f, h1, h2, h3, h4⟩ | ⟨s, hs, -⟩
    swap
    · rw [hs] at he; cases he
    rcases turn_next hS hres' hd' hidle' stops' with ⟨f', h1', h2', h3', h4'⟩ | ⟨s, hs, -⟩
    swap
    · rw [hs] at he'; cases he'
    rw [h1] at he; cases he
    rw [h1'] at he'; cases he'
    have hb := h.begun
    refine ⟨by show d.begun + 1 = d'.begun + 1; rw [hb], ?_, UScalar.eq_of_val_eq (by rw [h3, h3', hb]), ?_, h.outs⟩
    · rcases h2.phase with ⟨h0, -⟩ | ⟨n, t, hn, hnow, ht, -⟩
      · exact absurd h0 (Nat.succ_ne_zero _)
      rcases h2'.phase with ⟨h0, -⟩ | ⟨n', t', hn', hnow', ht', -⟩
      · exact absurd h0 (Nat.succ_ne_zero _)
      have hnn : n = n' := by dsimp only at hn hn'; omega
      show f.now = f'.now
      rw [show f.now = some t from hnow, show f'.now = some t' from hnow']
      exact congrArg some (UScalar.eq_of_val_eq (by rw [ht, ht', hnn]))
    · exact Bool.eq_iff_iff.2 (h4.trans (by rw [hb]; exact h4'.symm))
  · have hidle' : ¬ IdleNow d'.enf := by unfold IdleNow; rw [← h.now, ← h.next, ← h.react]; exact hidle
    obtain ⟨o, t, h1, h2, h3, h4, h5, h6, h7⟩ := step_out hS hP hd hidle he
    obtain ⟨o', t', h1', h2', h3', h4', h5', h6', h7'⟩ := step_out hS hP hd' hidle' he'
    obtain rfl : t = t' := by rw [h.now, h1'] at h1; exact (Option.some.inj h1).symm
    rw [← h.begun, ← h.next] at h5'
    refine ⟨by rw [h2, h2', h.begun], by rw [h3, h3', h.now], UScalar.eq_of_val_eq (by rw [h6, h6', h.next]),
      by rw [h7, h7', h.next, h.react], ?_⟩
    rw [h4, h4', ← h.begun]
    exact sameOutputs_snoc h.outs (h5.same h5')

variable (hstart : Ret (start H c log) (Started l G ds tp ts otp)) (hstart' : Ret (start H c log') (Started l G ds tp ts otp))
  (hrun : ∀ k, ∃ xs σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (some (xs, k), σ))
include hstart hstart' hrun

/-- **Two runs of the tool, with or without `--label` and stopped at different places, do the same as long as both run.** -/
theorem turns_same (stops stops' : ℕ → ℕ) : ∀ n d d', turns H c log stops inp n = .ok d → turns H c log' stops' inp n = .ok d' → Twin d d'
  | 0, d, d', hd, hd' => by
    rcases outcome_ret hstart with ⟨e, -, hr, h⟩ | ⟨e, -, hr⟩ <;> unfold turns at hd <;> rw [hr] at hd <;> cases hd
    rcases outcome_ret hstart' with ⟨e', -, hr', h'⟩ | ⟨e', -, hr'⟩ <;> unfold turns at hd' <;> rw [hr'] at hd' <;> cases hd'
    obtain ⟨-, -, h1, -, -, h2, h3⟩ := h
    obtain ⟨-, -, h1', -, -, h2', h3'⟩ := h'
    exact ⟨rfl, h1.trans h1'.symm, UScalar.eq_of_val_eq (h2.trans h2'.symm), h3.trans h3'.symm, .nil⟩
  | n + 1, d, d', hd, hd' => by
    rcases turns_inv hS hP (hinp := hinp) hstart hrun hres stops n with ⟨e, xs, σ, _, _, he, hI⟩ | ⟨s, hs, -⟩
    swap
    · rw [turns, hs] at hd; cases hd
    rcases turns_inv hS hP (hinp := hinp) hstart' hrun hres' stops' n with ⟨e', xs', σ', _, _, he', hI'⟩ | ⟨s, hs, -⟩
    swap
    · rw [turns, hs] at hd'; cases hd'
    rw [turns, he] at hd; rw [turns, he'] at hd'
    exact (turns_same stops stops' n e e' he he').turn hS hP hres hres' hI hI' hd hd'

end

end Gen
end EnfflashVerified
