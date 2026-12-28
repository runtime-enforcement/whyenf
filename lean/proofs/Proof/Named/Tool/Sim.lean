/-
  **The tool runs Algorithm 1** (`turn_inv`, `turns_inv`): if all functions return, each turn of the tool is a step of
  Algorithm 1 with the ideal enforcer (`Loop.ideal`) on the trace of the log, and the tool stops only for the reasons
  that the statement gives.
-/
import Proof.Named.Tool.Take
import Proof.Named.Tool.Steps
import Proof.Named.Tool.Position

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

/-! ### The outputs due -/

section
variable {inp : ℕ → (Entry V)}

theorem due_eq (n : ℕ) : due inp n = (List.range' (timeAt inp (n - 1)) (timeAt inp n - timeAt inp (n - 1))).map (n, true, ·) ++
    if (inp n).isTick then [] else [(n, false, timeAt inp n)] := by
  unfold due
  congr 1
  split_ifs with h
  · subst h; simp
  · rfl

theorem due_length (n : ℕ) : ((List.range n).flatMap (due inp)).length ≤ timeAt inp (n - 1) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, due_eq, List.length_append,
      List.length_map, List.length_range', Nat.add_sub_cancel]
    have := timeAt_mono inp (Nat.sub_le n 1)
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega

end

/-! ### What the program and the tables must satisfy -/

/-- The tool runs the program `X` with the names of `l`, and `W` holds of the states of `X`. -/
structure Setting (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Efc.Sig) (c : Efc.Core.Compiled) (l : Efc.Core.Loaded)
    (G : Setup (Row V) V) (X : Ext.XProgram G.S.voc) (Cau Sup : Set U32) (W : Ext.XState G.S.voc → Prop)
    (ds : List (List U8 × Usize)) (tp ts otp : Option U32) (P : Ext.Place → Prop) : Prop where
  host : H.Ok
  cells : G.cells = fun r => r.val
  law : Lawful H.calls H.funs G.S
  good : EnfflashCore.Good G
  prog : ProgramIs G X
  cau : ∀ C, InDB (V := G.S.voc) ∅ Cau C → OnLoaded.Legal M E l (Causable M E sg) C
  sup : ∀ C, InDB (V := G.S.voc) ∅ Sup C → OnLoaded.Legal M E l (Suppressable M E sg) C
  typed : ∀ x n p, l.names[x.val]? = some n → sg.find? n = some (.pred p) → G.S.voc.ι x = p.arity
  /-- The number of a time-point is right at the places `P`. -/
  input : ∀ (n : Ext.Place), P n → ∀ (xs : List (U32 × List V)) (ev : alloc.vec.Vec (U32 × (Row V))),
    (∀ x ∈ xs, ∃ m p, l.names[x.1.val]? = some m ∧ sg.find? m = some (.pred p) ∧ p.arity = x.2.length) →
    ev.val.map (fun y => (y.1, y.2.val)) = xs ++ EnfflashVerified.outTpEv l n.2.1 → InputIs G ({x | x ∈ xs} ∪ fixedEvents X n) ev
  init : W ⟨fun _ => ∅, ∅⟩
  keepMu : ∀ s len t D s' C N, W s → Ext.mu X s len t D = some (s', C, N) → W s'
  keepNu : ∀ s len t D s' C N, W s → Ext.nu X s len t D = some (s', some (C, N)) → W s' ∧ InDB (V := G.S.voc) ∅ Sup N
  nd : l.names.Nodup
  h32 : l.names.length ≤ U32.max
  names : c.names = l.names
  sig : ∀ n k, IsEvent sg n k → n ∈ l.names → ∃ p, sg.find? n = some (.pred p) ∧ p.arity = k
  noTp : ∀ ev : Draft.Event (voc M E).toSignature, ev.e ∈ Causable M E sg → ev.e.1.1 ∈ l.names → ev.e.1.1 ≠ "_tp"
  noBuiltin : ∀ ev : Draft.Event (voc M E).toSignature, ev.e ∈ Suppressable M E sg → ev.e.1.1 ≠ "tp" ∧ ev.e.1.1 ≠ "ts"
  events : ∀ n k, IsEvent sg n k → (n, k) ∈ E
  decls : ds.map (fun d => (d.1, d.2.val)) = (Efc.EF.eventDecls sg).map fun e => (utf8 e.name, e.types.length)
  tp : IsBuiltin (l.names.map utf8) l.builtins.1 tpBytes tp
  ts : IsBuiltin (l.names.map utf8) l.builtins.2.1 tsBytes ts
  otp : IsBuiltin (l.names.map utf8) l.builtins.2.2 outTpBytes otp

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded}
  {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop}
  (hS : Setting M E H sg c l G X Cau Sup W ds tp ts otp P)

include hS

theorem Setting.otp_mem (n : ℕ) (x : U32 × List V) : x ∈ builtinEv otp (Vals.of (.int n) : V) ↔
    l.builtins.2.2 = true ∧ l.names[x.1.val]? = some "_tp" ∧ x.2 = [Vals.of (.int n)] := by
  have h : IsBuiltin (l.names.map utf8) l.builtins.2.2 (utf8 "_tp") otp := by rw [utf8_outTp]; exact hS.otp
  exact isBuiltin_iff hS.nd h

theorem Setting.otp_eq (n : ℕ) : builtinEv otp (Vals.of (.int n) : V) = EnfflashVerified.outTpEv l n := by
  have h := hS.otp
  unfold EnfflashVerified.outTpEv builtinEv
  unfold IsBuiltin at h
  split_ifs at h ⊢ with hb
  · have h1 : EnfflashVerified.number l "_tp" = otp := by
      rw [← utf8_outTp] at h
      cases ho : otp with
      | some p => rw [ho] at h; exact (OnLoaded.number_iff l hS.nd p _).2 ((isNumber_some hS.nd).1 h)
      | none =>
        rw [ho] at h
        cases hn : EnfflashVerified.number l "_tp" with
        | none => rfl
        | some p =>
          have := (isNumber_some hS.nd).2 ((OnLoaded.number_iff l hS.nd p _).1 hn)
          cases h.unique this
    rw [h1]; rfl
  · rw [h]; rfl

/-- What the engine gets for the events `D` of an entry, or for none. -/
theorem Setting.inputs {n : ℕ} {inp : ℕ → (Entry V)} {len : ℕ} (b : Bool) (now : ℕ) (hP : P (b, len, now)) {evs : alloc.vec.Vec (U32 × (Row V))} {es : List (U32 × (Row V))}
    (h : pairs G.cells evs.val = pairs G.cells es ++ builtinEv otp (Vals.of (.int len)))
    (hes : ∀ x ∈ pairs G.cells es, x ∈ inSet M E sg l inp n) :
    InputIs G ({x | x ∈ pairs G.cells es} ∪ fixedEvents X (b, len, now)) evs := by
  refine hS.input (b, len, now) hP _ evs (fun x hx => ?_) ?_
  · obtain ⟨ev, ⟨hev, -⟩, ⟨h1, h2⟩, -⟩ := hes x hx
    obtain ⟨p, hp, ha⟩ := hS.sig _ _ hev (List.mem_of_getElem? h1)
    exact ⟨_, p, h1, hp, by rw [ha, ← h2]; exact ev.arity.symm⟩
  · rw [← hS.otp_eq, ← h, hS.cells]; rfl

variable (M E sg c l) in
/-- The number of time-points of the log whose reactions are done. -/
noncomputable def done (inp : ℕ → (Entry V)) (d : Tool V) : ℕ := if d.enf.react = true then cnt inp (d.begun - 1) else cnt inp d.begun

/-! ### The invariant -/

variable (M E sg c l X Cau Sup) in
/-- Algorithm 1 for a log. -/
noncomputable abbrev algo (inp : ℕ → (Entry V)) : Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) :=
  OnLoaded.Loop.ideal M E sg l (fun j => inSet M E sg l inp (place inp j)) X Cau Sup

variable (M E sg c l X Cau Sup W ds tp ts otp) in
/-- The tool `d` is where Algorithm 1 is after the steps so far, with the state `xs` and the trace `σ`. -/
structure Inv (inp : ℕ → (Entry V)) (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) (d : Tool V)
    (xs : Ext.XState G.S.voc) (σ : Trace (voc M E).toSignature) (t₀ τ : ℕ) : Prop where
  fixed : Fixed G (l.names.map utf8) (Kind (l.names.map utf8) ds) tp ts otp d.enf
  state : StateIs G t₀ τ σ.len xs d.enf.engine
  keeps : W xs
  output : d.enf.output.val = σ.len
  ht₀ : t₀ ≤ d.enf.next.val
  hτ : τ ≤ d.enf.next.val
  seq : σ.seq = .fin (points M E sg c inp d.outs)
  received : d.enf.received.val = d.begun
  pos : At (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) (done inp d) d.enf.next.val (some (xs, done inp d), σ)
  allowed : ∀ x ∈ d.outs, Commands M E c (Causable M E sg ∩ Exact M E sg) x.2.cause ∧
    Commands M E c (Suppressable M E sg ∩ Exact M E sg) x.2.suppress
  right : ∀ m < d.begun, ¬ (inp m).wrong sg c
  phase : (d.begun = 0 ∧ d.enf.now = none ∧ d.enf.react = false ∧ d.outs = [] ∧ d.enf.next.val = 0) ∨
    ∃ n t, d.begun = n + 1 ∧ d.enf.now = some t ∧ t.val = timeAt inp n ∧ timeAt inp (n - 1) ≤ d.enf.next.val ∧
      d.enf.next.val ≤ t.val ∧
      (d.enf.react = true → ¬ (inp n).isTick ∧ {x | x ∈ pairs G.cells d.enf.events.val} = inSet M E sg l inp n) ∧
      (d.enf.react = false → ¬ (inp n).isTick → d.enf.next = t) ∧
      d.outs.map stamp = (List.range n).flatMap (due inp) ++
        ((List.range' (timeAt inp (n - 1)) (d.enf.next.val - timeAt inp (n - 1))).map (n, true, ·) ++
          if d.enf.react = true ∨ (inp n).isTick then [] else [(n, false, timeAt inp n)])
  top : ∀ t, d.enf.now = some t → t.val < 2 ^ 63

omit hS in
theorem points_snoc (inp : ℕ → (Entry V)) (outs : List (ℕ × enforcer.Out (Row V))) (x : ℕ × enforcer.Out (Row V)) :
    points M E sg c inp (outs ++ [x]) = points M E sg c inp outs ++ if !x.2.proactive || x.2.inserted then
      [(x.2.time.val, ((if x.2.proactive then ∅ else dbAt M E sg inp x.1) \ named M E c x.2.suppress) ∪ named M E c x.2.cause)]
      else [] := by
  unfold points
  rw [List.filter_append, List.map_append, List.filter_singleton]
  congr 1
  split_ifs <;> simp_all

variable {inp : ℕ → (Entry V)} {hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n}

/-- The rows of the commands are rows. -/
theorem Setting.rows {C N : Set (U32 × List V)} (h : ∀ x ∈ C ∪ N, ∃ r, G.cells r = x.2) : ∀ x ∈ C ∪ N, ∃ r : (Row V), r.val = x.2 := by
  intro x hx; obtain ⟨r, hr⟩ := h x hx; rw [hS.cells] at hr; exact ⟨r, hr⟩

/-- The events that the rules cause and suppress have the declared numbers of arguments. -/
theorem Setting.exact {A : Set (voc M E).ℰ} {K : Set U32} {C : Set (U32 × List V)} (hC : InDB (V := G.S.voc) ∅ K C)
    (h : OnLoaded.Legal M E l A C) : OnLoaded.Legal M E l (A ∩ Exact M E sg) C := by
  intro x hx
  refine (h x hx).imp_right fun ⟨ev, he, ha⟩ => ⟨ev, he, ha, fun p hp => ?_⟩
  rw [← hS.typed x.1 _ p he.1 hp]
  exact ev.arity.symm.trans ((congrArg List.length he.2).trans (hC x hx (Set.notMem_empty _)).2)

/-- What the commands of a step do, and that the signature allows them. -/
theorem Setting.commands {db : DB (voc M E).toSignature} {D C N : Set (U32 × List V)} {o : enforcer.Out (Row V)}
    (hC : InDB (V := G.S.voc) ∅ Cau C) (hN : InDB (V := G.S.voc) ∅ Sup N)
    (hD1 : ∀ x ∈ D, (∃ ev ∈ db, OnLoaded.Is M E l ev x) ∨ l.names[x.1.val]? = some "_tp")
    (hD2 : ∀ ev ∈ db, ∀ x, OnLoaded.Is M E l ev x → x ∈ D ∨ ev.e.1.1 = "tp" ∨ ev.e.1.1 = "ts")
    (h : CommandsAre G (l.names.map utf8) D C N o) :
    (db \ named M E c o.suppress) ∪ named M E c o.cause =
      (db \ (OnLoaded.visible M E l (Suppressable M E sg) N).1) ∪ (OnLoaded.visible M E l (Causable M E sg) C).1 ∧
    Commands M E c (Causable M E sg ∩ Exact M E sg) o.cause ∧ Commands M E c (Suppressable M E sg ∩ Exact M E sg) o.suppress := by
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [hS.cells] at h1 h2
  exact ⟨points_eq hS.nd hS.names (hS.cau C hC) (hS.sup N hN) hD1 hD2 hS.noTp hS.noBuiltin (hS.rows h3) h1 h2,
    commands_ok hS.names h1 (fun _ h => h.1) (hS.exact hC (hS.cau C hC)),
    commands_ok hS.names h2 (fun _ h => h.1.1) (hS.exact hN (hS.sup N hN))⟩

/-- Why the tool may stop. -/
def StopOk (sg : Efc.Sig) (c : Efc.Core.Compiled) (inp : ℕ → (Entry V)) : Stop → Prop
  | .refused m r => match r with
    | .Pending => False
    | .Overflow => 2 ^ 63 ≤ timeAt inp m + m + 1
    | _ => (inp m).wrong sg c
  | .state => False
  | .failed why => ∃ e, EnfflashCore.Stop e ∧ why = some e

/-- The next proactive or reactive step of Algorithm 1 does not fail. -/
theorem Inv.len_le {d : Tool V} {xs σ t₀ τ} (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) {n : ℕ}
    (hn : d.begun = n + 1) (hleft : d.enf.react = true ∨ (inp n).isTick) : σ.len ≤ timeAt inp n + n := by
  rcases h.phase with ⟨h0, -⟩ | ⟨n', t, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · omega
  obtain rfl : n' = n := by omega
  have hlen : σ.len ≤ d.outs.length := by
    rw [len_eq_flen h.seq, flen_of_fin h.seq]
    unfold points
    rw [List.length_map]; exact List.length_filter_le _ _
  have h9 := congrArg List.length h8
  rw [if_pos hleft] at h9
  simp only [List.length_map, List.length_append, List.length_range', List.length_nil] at h9
  have := due_length (inp := inp) n'
  omega

omit hS in
/-- The next time-point of the log is not before the entry begun last. -/
theorem now_le {d : Tool V} {n : ℕ} (hn : d.begun = n + 1) (ht : d.enf.react = true → ¬ (inp n).isTick) :
    timeAt inp n ≤ (logTrace M E sg inp hinp).τ (done inp d) := by
  rw [log_τ]; unfold done
  split_ifs with hr
  · rw [hn, Nat.add_sub_cancel, place_cnt hinp (ht hr)]
  · exact timeAt_mono inp (by rw [hn]; exact (Nat.le_succ n).trans (le_place hinp _))

omit hS in
theorem At.zero {Sig : Signature} {Cau Sup : Set Sig.ℰ} {A : Enforcer Sig Cau Sup} {ρ : Trace Sig} {t t' : ℕ} {st}
    (h : At A ρ 0 t st) : At A ρ 0 t' st := by
  rcases h with h | ⟨j, h, -⟩
  · exact .inl h
  · cases h

/-- Neither a step of the last entry nor its reaction is left. -/
def IdleNow (enf : enforcer.Enforcer V (Row V)) : Prop := ∀ t, enf.now = some t → enf.next = t ∧ enf.react = false

/-- The next entry begins, or the tool stops for a reason of the statement. -/
theorem begin_inv {d : Tool V} {xs σ t₀ τ} (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) (hidle : IdleNow d.enf) :
    (∃ enf', outcome (begin H d.enf (inp d.begun)) = .ok (.Ok (), enf') ∧
      Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp ⟨enf', d.begun + 1, d.outs⟩ xs σ t₀ τ ∧
      enf'.next.val = timeAt inp (d.begun - 1) ∧ (enf'.react = true ↔ ¬ (inp d.begun).isTick)) ∨
    (∃ r enf', outcome (begin H d.enf (inp d.begun)) = .ok (.Err r, enf') ∧ StopOk sg c inp (.refused d.begun r)) ∨
    ∃ e, EnfflashCore.Stop e ∧ outcome (begin H d.enf (inp d.begun)) = .error (.failed (some e)) := by
  have hnr : d.enf.react = false := by
    rcases h.phase with ⟨-, -, h0, -⟩ | ⟨n, t, -, h2, -⟩
    · exact h0
    · exact (hidle t h2).2
  have hpos : done inp d = cnt inp d.begun := by unfold done; rw [hnr]; rfl
  have htime : max ((d.enf.now.map (·.val)).getD 0) (inp d.begun).ts = timeAt inp d.begun := by
    rcases h.phase with ⟨h0, h1, -⟩ | ⟨n, t, h1, h2, h3, -⟩
    · rw [h0, h1, timeAt_zero]; simp
    · rw [h1, h2, timeAt_succ, ← h3]; rfl
  have hbeg := begin_ret (M := M) hS.cells H hS.nd hS.h32 hS.names hS.decls hS.events hS.tp hS.ts hS.host.const.int h.fixed hidle inp d.begun
    h.received htime
  rcases outcome_ret hbeg with ⟨r, -, hr, hp⟩ | ⟨e, he, hr⟩
  swap
  · exact .inr (.inr ⟨e, he, hr⟩)
  rcases hp with ⟨rfl, hov⟩ | ⟨why, rfl, h1, h2, hw⟩ | ⟨nw, nx, k, es, tick, rfl, h1, hmax, h2, h3, h4, h5, h6⟩
  · exact .inr (.inl ⟨_, _, hr, hov⟩)
  · refine .inr (.inl ⟨_, _, hr, ?_⟩)
    unfold StopOk; cases why <;> first | exact hw | exact absurd rfl h1 | exact absurd rfl h2
  have hdone : done inp { d with enf := { d.enf with now := some nw, received := k, events := es, next := nx, react := !tick }, begun := d.begun + 1 } = done inp d := by
    rw [hpos]; unfold done; dsimp only
    cases tick with
    | true => rw [Bool.not_true, if_neg (by simp), cnt_tick (h4.1 rfl)]
    | false => rw [Bool.not_false, if_pos rfl, Nat.add_sub_cancel]
  -- the time from which the steps of the new entry go
  have hnx : d.enf.next.val ≤ nx.val ∧ nx.val = timeAt inp (d.begun - 1) ∧ (d.begun = 0 ∨ nx = d.enf.next) := by
    rcases h.phase with ⟨h0, h1', -, -, hz⟩ | ⟨n, t, h1', h2', h3', -⟩
    · rw [h1'] at h2
      have : nx = nw := h2
      rw [h0] at h1 ⊢
      exact ⟨by rw [hz]; exact Nat.zero_le _, by rw [this, h1], .inl rfl⟩
    · rw [h2'] at h2
      have h7 : nx = t := h2
      have h8 := (hidle t h2').1
      rw [h7, h8]
      exact ⟨le_rfl, by rw [h3', h1', Nat.add_sub_cancel], .inr rfl⟩
  have hstamps : d.outs.map stamp = (List.range d.begun).flatMap (due inp) := by
    rcases h.phase with ⟨h0, -, -, h1', -⟩ | ⟨n, t, h1', h2', h3', -, -, -, -, h4'⟩
    · rw [h0, h1']; rfl
    · rw [h4', h1', List.range_succ, List.flatMap_append, List.flatMap_singleton, due_eq n, (hidle t h2').1, h3', hnr]
      simp
  refine .inl ⟨_, hr, ?_, hnx.2.1, ?_⟩
  swap
  · show (!tick) = true ↔ _
    rw [← h4]; cases tick <;> simp
  refine ⟨⟨h.fixed.program, h.fixed.hidden, h.fixed.len, h.fixed.seen, h.fixed.sorted, h.fixed.inputs, h.fixed.tp, h.fixed.ts, h.fixed.out_tp⟩,
    h.state, h.keeps, h.output, h.ht₀.trans hnx.1, h.hτ.trans hnx.1, h.seq, h3, ?_, h.allowed, ?_, .inr ⟨d.begun, nw, rfl, rfl, h1, hnx.2.1.ge, ?_, ?_, ?_, ?_⟩, fun t ht => by cases ht; exact hmax⟩
  · rw [hdone]
    rcases hnx.2.2 with h0 | h0
    · have h7 := h.pos
      have : done inp d = 0 := by rw [hpos, h0, cnt_zero]
      rw [this] at h7 ⊢; exact At.zero h7
    · show At _ _ _ nx.val _
      rw [h0]; exact h.pos
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact h.right m hm
    · exact h5
  · show nx.val ≤ nw.val
    rw [hnx.2.1, h1]; exact timeAt_mono inp (Nat.sub_le _ _)
  · intro ht
    have ht : tick = false := by simpa using ht
    exact ⟨fun hh => (by rw [h4.2 hh] at ht; cases ht), h6 ht⟩
  · intro ht hh
    have ht : tick = true := by simpa using ht
    exact absurd (h4.1 ht) hh
  · have hor : (!tick) = true ∨ (inp d.begun).isTick := by
      cases tick with
      | true => exact .inr (h4.1 rfl)
      | false => exact .inl rfl
    show d.outs.map stamp = _ ++ (List.map _ (List.range' _ (nx.val - _)) ++ if (!tick) = true ∨ _ then _ else _)
    rw [if_pos hor, hnx.2.1, Nat.sub_self, hstamps]; simp

/-- One stop and resumption: the same place in the log, the same state of the semantics, or a stop at the limits. -/
def Resumes (inp : ℕ → (Entry V)) (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) (H : Host V) (log : Bool) : Prop :=
  ∀ {d : Tool V} {xs σ t₀ τ}, Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ → IdleNow d.enf →
    (∃ enf', resume H c log d.enf = .ok enf' ∧ enf'.now = d.enf.now ∧ enf'.next = d.enf.next ∧ enf'.react = d.enf.react ∧
      Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp ⟨enf', d.begun, d.outs⟩ xs σ t₀ τ) ∨
    ∃ e, EnfflashCore.Stop e ∧ resume H c log d.enf = .error (.failed (some e))

omit hS in
theorem resumes_inv (hres : Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log) : ∀ (k : ℕ) {d : Tool V} {xs σ t₀ τ},
    Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ → IdleNow d.enf →
    (∃ enf', resumes H c log k d.enf = .ok enf' ∧ IdleNow enf' ∧
      Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp ⟨enf', d.begun, d.outs⟩ xs σ t₀ τ) ∨
    ∃ e, EnfflashCore.Stop e ∧ resumes H c log k d.enf = .error (.failed (some e))
  | 0, d, _, _, _, _, h, hi => .inl ⟨d.enf, rfl, hi, h⟩
  | k + 1, d, _, _, _, _, h, hi => by
    rcases hres h hi with ⟨enf', hr, h1, h2, h3, h'⟩ | ⟨e, he, hr⟩
    · have hi' : IdleNow enf' := by unfold IdleNow; rw [h1, h2, h3]; exact hi
      have e1 : resumes H c log (k + 1) d.enf = resumes H c log k enf' := by
        show resume H c log d.enf >>= resumes H c log k = _
        rw [hr]; rfl
      rw [e1]
      exact resumes_inv hres k (d := ⟨enf', d.begun, d.outs⟩) h' hi'
    · refine .inr ⟨e, he, ?_⟩
      show resume H c log d.enf >>= resumes H c log k = _
      rw [hr]; rfl

/-- What a turn does when no step is left. -/
theorem turn_idle {d : Tool V} (hidle : IdleNow d.enf) (stops : ℕ → ℕ) : turn H c log stops inp d =
    match resumes H c log (stops d.begun) d.enf >>= fun enf => outcome (begin H enf (inp d.begun)) with
    | .error s => .error s
    | .ok (.Err r, _) => .error (.refused d.begun r)
    | .ok (.Ok _, enf) => .ok { d with enf, begun := d.begun + 1 } := by
  have hstep := step_none (R := (Row V)) H.key (C := H.const) (I := H.row) H.calls (funs := H.funs) d.enf hidle
  unfold turn; rw [outcome_ok hstep]; rfl

/-- The next entry, after any number of stops. -/
theorem turn_next (hres : Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log) {d : Tool V} {xs σ t₀ τ}
    (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) (hidle : IdleNow d.enf) (stops : ℕ → ℕ) :
    (∃ enf', turn H c log stops inp d = .ok ⟨enf', d.begun + 1, d.outs⟩ ∧
      Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp ⟨enf', d.begun + 1, d.outs⟩ xs σ t₀ τ ∧
      enf'.next.val = timeAt inp (d.begun - 1) ∧ (enf'.react = true ↔ ¬ (inp d.begun).isTick)) ∨
    ∃ s, turn H c log stops inp d = .error s ∧ StopOk sg c inp s := by
  rw [turn_idle hS hidle]
  rcases resumes_inv hres (stops d.begun) h hidle with ⟨enf₁, hr, hi, h₁⟩ | ⟨e, he, hr⟩
  swap
  · exact .inr ⟨.failed (some e), by rw [hr]; rfl, e, he, rfl⟩
  have e1 : (resumes H c log (stops d.begun) d.enf >>= fun enf => outcome (begin H enf (inp d.begun))) = outcome (begin H enf₁ (inp d.begun)) := by
    rw [hr]; rfl
  rw [e1]
  rcases begin_inv hS h₁ hi with ⟨enf', hb, h2, h3, h4⟩ | ⟨r, enf', hb, h2⟩ | ⟨e, he, hb⟩
  · have hb : outcome (begin H enf₁ (inp d.begun)) = .ok (.Ok (), enf') := hb
    exact .inl ⟨enf', by rw [hb], h2, h3, h4⟩
  · have hb : outcome (begin H enf₁ (inp d.begun)) = .ok (.Err r, enf') := hb
    exact .inr ⟨_, by rw [hb], h2⟩
  · have hb : outcome (begin H enf₁ (inp d.begun)) = .error (.failed (some e)) := hb
    exact .inr ⟨.failed (some e), by rw [hb], e, he, rfl⟩

theorem turn_inv (hrun : ∀ k, ∃ xs σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (some (xs, k), σ))
    (hres : Resumes (M := M) (E := E) (sg := sg) (c := c) (l := l) (X := X) (Cau := Cau) (Sup := Sup) (W := W)
      (ds := ds) (tp := tp) (ts := ts) (otp := otp) inp hinp H log) (stops : ℕ → ℕ)
    {d : Tool V} {xs σ t₀ τ} (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ)
    (hP : ∀ b t', (b = true ∨ (0 < d.begun ∧ t' = timeAt inp (d.begun - 1))) → P (b, σ.len, t')) :
    (∃ d' xs' σ' t₀' τ', turn H c log stops inp d = .ok d' ∧ Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d' xs' σ' t₀' τ') ∨
      ∃ s, turn H c log stops inp d = .error s ∧ StopOk sg c inp s := by
  have hR : Rowlike H.row G.cells := hS.cells ▸ OnLoaded.rowlike_host H
  have hρ : (logTrace M E sg inp hinp).length = ⊤ := rfl
  have hC : ∀ i : I64, H.const.int i = .ok ((fun i => (Vals.of (.int i) : V)) i.val) := hS.host.const.int
  by_cases hidle : ∀ t, d.enf.now = some t → d.enf.next = t ∧ d.enf.react = false
  · rcases turn_next hS hres h hidle stops with ⟨enf', h1, h2, -⟩ | hs
    · exact .inl ⟨_, _, _, _, _, h1, h2⟩
    · exact .inr hs
  · -- a step of the entry begun last
    rcases h.phase with ⟨-, h1, -⟩ | ⟨n, t, hn, hnow, ht, hprev, hle, hre, hnre, hst⟩
    · exact absurd (fun t ht => by rw [h1] at ht; cases ht) hidle
    have hbeg : d.begun - 1 = n := by omega
    have hτle : timeAt inp n ≤ (logTrace M E sg inp hinp).τ (done inp d) := now_le (M := M) (E := E) (sg := sg) (hinp := hinp) hn fun hr => (hre hr).1
    have hfail : ∀ e, EnfflashCore.Stop e → outcome (enforcer.Enforcer.step H.key H.const H.row H.calls d.enf H.funs) = .error (.failed (some e)) →
        ∃ s, turn H c log stops inp d = .error s ∧ StopOk sg c inp s := by
      intro e he hr
      refine ⟨.failed (some e), ?_, e, he, rfl⟩
      unfold turn; rw [hr]
    have hover : (d.enf.react = true ∨ (inp n).isTick) → σ.len = 2 ^ 63 - 1 →
        outcome (enforcer.Enforcer.step H.key H.const H.row H.calls d.enf H.funs) = .ok (.Err .Overflow, d.enf) →
        ∃ s, turn H c log stops inp d = .error s ∧ StopOk sg c inp s := by
      intro hl hlen hr
      refine ⟨.refused (d.begun - 1) .Overflow, ?_, ?_⟩
      · unfold turn; rw [hr]
      · show 2 ^ 63 ≤ timeAt inp (d.begun - 1) + (d.begun - 1) + 1
        have := Inv.len_le hS h hn hl
        rw [hbeg]; omega
    by_cases hlt : d.enf.next.val < t.val
    · -- a proactive step
      have hleft : d.enf.react = true ∨ (inp n).isTick := by
        by_contra hno
        push_neg at hno
        have := hnre (by simpa using hno.1) hno.2
        rw [this] at hlt; exact lt_irrefl _ hlt
      have hD : ∀ evs : alloc.vec.Vec (U32 × (Row V)), pairs G.cells evs.val = builtinEv otp ((fun i => (Vals.of (.int i) : V)) (σ.len : ℤ)) →
          InputIs G (fixedEvents X (true, σ.len, d.enf.next.val)) evs := by
        intro evs hevs
        have := hS.inputs (inp := inp) (n := n) (es := []) (len := σ.len) (evs := evs) true d.enf.next.val (hP _ _ (.inl rfl)) (by rw [hevs]; rfl) (by simp [pairs])
        simpa [pairs] using this
      rcases outcome_ret (step_act (intV := fun i => (Vals.of (.int i) : V)) H.key hC hR H.calls hS.law hS.good hS.prog h.fixed h.state h.output hnow hlt h.hτ h.ht₀ hD) with
        ⟨r, -, hr, hp⟩ | ⟨e, he, hr⟩
      swap
      · exact .inr (hfail e he hr)
      rcases hp with ⟨rfl, hov⟩ | ⟨o, e, k, nx, rfl, hnx, hfix, ho1, ho2, hp⟩
      · exact .inr (hover hleft hov hr)
      left
      have hturn : turn H c log stops inp d = .ok { d with enf := { d.enf with engine := e, output := k, next := nx }, outs := d.outs ++ [(d.begun - 1, o)] } := by
        unfold turn; rw [hr]
      have hstamps : (d.outs ++ [(d.begun - 1, o)]).map stamp = (List.range n).flatMap (due inp) ++
          ((List.range' (timeAt inp (n - 1)) (nx.val - timeAt inp (n - 1))).map (n, true, ·) ++
            if d.enf.react = true ∨ (inp n).isTick then [] else [(n, false, timeAt inp n)]) := by
        rw [List.map_append, hst, if_pos hleft, hnx, show d.enf.next.val + 1 - timeAt inp (n - 1) = d.enf.next.val - timeAt inp (n - 1) + 1 by omega,
          List.range'_1_concat, List.map_append]
        simp only [List.map_cons, List.map_nil, List.append_nil, List.append_assoc, stamp, ho1, ho2, hbeg,
          show timeAt inp (n - 1) + (d.enf.next.val - timeAt inp (n - 1)) = d.enf.next.val by omega]
      have hphase : ∃ n' t', d.begun = n' + 1 ∧ d.enf.now = some t' ∧ t'.val = timeAt inp n' ∧ timeAt inp (n' - 1) ≤ nx.val ∧
          nx.val ≤ t'.val ∧
          (d.enf.react = true → ¬ (inp n').isTick ∧ {x | x ∈ pairs G.cells d.enf.events.val} = inSet M E sg l inp n') ∧
          (d.enf.react = false → ¬ (inp n').isTick → nx = t') ∧
          (d.outs ++ [(d.begun - 1, o)]).map stamp = (List.range n').flatMap (due inp) ++
            ((List.range' (timeAt inp (n' - 1)) (nx.val - timeAt inp (n' - 1))).map (n', true, ·) ++
              if d.enf.react = true ∨ (inp n').isTick then [] else [(n', false, timeAt inp n')]) :=
        ⟨n, t, hn, hnow, ht, by omega, by omega, hre, fun h1 h2 => by rcases hleft with h | h; exacts [(by rw [h] at h1; cases h1), absurd h h2], hstamps⟩
      rcases hp with ⟨hi, hk, hnu, hc1, hc2, τ', hτ', hst'⟩ | ⟨hi, hk, s', C, N, hnu, hst', hcmd⟩
      · refine ⟨_, xs, σ, d.enf.next.val + 1, τ', hturn, hfix, hst', h.keeps, by rw [show k = d.enf.output from hk]; exact h.output, hnx.ge, by
          show τ' ≤ nx.val; omega, ?_, h.received, ?_, ?_, h.right, .inr hphase, h.top⟩
        · rw [points_snoc, h.seq]; simp [ho2, hi]
        · show At (algo M E sg l X Cau Sup inp) _ (done inp d) nx.val (some (xs, done inp d), σ)
          rw [hnx]
          have h7 := h.pos
          cases hc : done inp d with
          | zero => rw [hc] at h7; exact At.zero h7
          | succ j => rw [hc] at h7; exact h7.pro (OnLoaded.Loop.pro_none hnu)
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h.allowed x hx
          · rw [List.mem_singleton.1 hx]
            exact ⟨fun y hy => by rw [hc1] at hy; simp at hy, fun y hy => by rw [hc2] at hy; simp at hy⟩
      · have h7 := h.pos
        cases hc : done inp d with
        | zero =>
          exfalso
          rw [hc] at h7
          rcases h7 with ⟨-, h7⟩ | ⟨j, h7, -⟩
          · have h8 : xs = ⟨fun _ => ∅, ∅⟩ := congrArg Prod.fst (Option.some.inj (congrArg Prod.fst h7))
            rw [h8, OnLoaded.Loop.nu_init] at hnu; cases hnu
          · cases h7
        | succ j =>
          rw [hc] at h7 hτle
          have hle' : d.enf.next.val ≤ (logTrace M E sg inp hinp).τ (j + 1) := by omega
          obtain ⟨xs1, σ1, h8⟩ := hrun (j + 1)
          rw [h7.rest hρ hle'] at h8
          obtain ⟨m, hm⟩ : ∃ m, (logTrace M E sg inp hinp).τ (j + 1) - d.enf.next.val = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
          rw [hm, List.range'_succ] at h8
          obtain ⟨hinC, σ', hs', hpro⟩ := OnLoaded.Loop.pro_some hnu ⟨_, h8, rfl⟩
          obtain ⟨hW, hinN⟩ := hS.keepNu _ _ _ _ _ _ _ h.keeps hnu
          obtain ⟨hpt, hcau, hsup⟩ := hS.commands (db := ∅) hinC hinN (fun x hx => .inr ((hS.otp_mem _ x).1 hx).2.1)
            (fun ev hev => absurd hev (Set.notMem_empty _)) hcmd
          have hlen := (OnLoaded.len_snoc h.seq hs').1
          rw [← hlen] at hst'
          refine ⟨_, s', σ', d.enf.next.val + 1, d.enf.next.val, hturn, hfix, hst', hW, by rw [hlen]; exact hk, hnx.ge, by
            show _ ≤ nx.val; omega, ?_, h.received, ?_, ?_, h.right, .inr hphase, h.top⟩
          · rw [snoc_seq h.seq hs', points_snoc]
            simp only [ho1, ho2, hi, Bool.not_true, Bool.or_true, if_true]
            rw [hpt]; simp
          · show At (algo M E sg l X Cau Sup inp) _ (done inp d) nx.val (some (s', done inp d), σ')
            rw [hnx, hc]; exact h7.pro hpro
          · intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact h.allowed x hx
            · rw [List.mem_singleton.1 hx]; exact ⟨hcau, hsup⟩
    · -- the reaction
      have hnext : d.enf.next = t := UScalar.eq_of_val_eq (by omega)
      have hreact : d.enf.react = true := by
        by_contra hno
        refine hidle fun t' ht' => ?_
        rw [hnow] at ht'; cases ht'
        exact ⟨hnext, by simpa using hno⟩
      obtain ⟨hntick, hevs⟩ := hre hreact
      have hdone : done inp d = cnt inp n := by unfold done; rw [if_pos hreact, hbeg]
      have hplace : place inp (cnt inp n) = n := place_cnt hinp hntick
      have hτn : (logTrace M E sg inp hinp).τ (cnt inp n) = t.val := by rw [log_τ, hplace, ht]
      have hDn : (logTrace M E sg inp hinp).D (cnt inp n) = dbAt M E sg inp n := by rw [log_D, hplace]
      have hD : ∀ evs : alloc.vec.Vec (U32 × (Row V)), pairs G.cells evs.val = pairs G.cells d.enf.events.val ++ builtinEv otp ((fun i => (Vals.of (.int i) : V)) (σ.len : ℤ)) →
          InputIs G (inSet M E sg l inp (place inp (cnt inp n)) ∪ fixedEvents X (false, σ.len, t.val)) evs := by
        intro evs he
        have := hS.inputs (inp := inp) (n := n) (es := d.enf.events.val) (len := σ.len) (evs := evs) false t.val (hP _ _ (.inr ⟨by omega, by rw [ht, hbeg]⟩)) he
          (fun x hx => by rw [← hevs]; exact hx)
        rw [hplace]; rwa [hevs] at this
      rcases outcome_ret (step_react (intV := fun i => (Vals.of (.int i) : V)) H.key hC hR H.calls hS.law hS.good hS.prog h.fixed h.state h.output hnow hnext hreact
          (hnext ▸ h.hτ) (hnext ▸ h.ht₀) hD) with ⟨r, -, hr, hp⟩ | ⟨e, he, hr⟩
      swap
      · exact .inr (hfail e he hr)
      rcases hp with ⟨rfl, hov⟩ | ⟨o, e, k, es, rfl, hfix, ho1, ho2, -, hk, s', C, N, hmu, hst', hcmd⟩
      · exact .inr (hover (.inl hreact) hov hr)
      left
      have hturn : turn H c log stops inp d = .ok { d with enf := { d.enf with engine := e, output := k, events := es, react := false }, outs := d.outs ++ [(d.begun - 1, o)] } := by
        unfold turn; rw [hr]
      have h7 := h.pos
      rw [hdone, hnext, ← hτn] at h7
      obtain ⟨xs1, σ1, h8⟩ := hrun (cnt inp n + 1)
      rw [h7.next hρ] at h8
      rw [hDn, hτn] at h8
      have hg : GoodS ((mu1 (algo M E sg l X Cau Sup inp) t.val (dbAt M E sg inp n) (some (xs, cnt inp n), σ)).bind
          (proLoop (algo M E sg l X Cau Sup inp) (proRange (logTrace M E sg inp hinp) (cnt inp n)))) := ⟨_, h8, rfl⟩
      obtain ⟨hinC, hinN, σ', hs', hmu1⟩ := OnLoaded.Loop.mu_some (inN := fun j => inSet M E sg l inp (place inp j)) (j := cnt inp n) hmu hg
      rw [← hτn, ← hDn] at hmu1
      obtain ⟨hpt, hcau, hsup⟩ := hS.commands (db := dbAt M E sg inp n) hinC hinN (fun x hx => by
          rcases hx with hx | hx
          · have hx : x ∈ {x | x ∈ pairs G.cells d.enf.events.val} := hx
            rw [hevs] at hx
            obtain ⟨ev, hev, his, -⟩ := hx
            exact .inl ⟨ev, hev, his⟩
          · exact .inr ((hS.otp_mem _ x).1 hx).2.1)
        (fun ev hev x his => by
          by_cases h1 : ev.e.1.1 = "tp"
          · exact .inr (.inl h1)
          by_cases h2 : ev.e.1.1 = "ts"
          · exact .inr (.inr h2)
          left; left
          show x ∈ {x | x ∈ pairs G.cells d.enf.events.val}
          rw [hevs]; exact ⟨ev, hev, his, .inr ⟨fun h => absurd h h1, fun h => absurd h h2⟩⟩) hcmd
      have hlen := (OnLoaded.len_snoc h.seq hs').1
      rw [← hlen] at hst'
      have hdone' : done inp { d with enf := { d.enf with engine := e, output := k, events := es, react := false }, outs := d.outs ++ [(d.begun - 1, o)] } = cnt inp n + 1 := by
        unfold done; dsimp only
        rw [if_neg (by simp), hn, cnt_ev hntick]
      refine ⟨_, s', σ', t.val, t.val, hturn, hfix, hst', hS.keepMu _ _ _ _ _ _ _ h.keeps hmu, by rw [hlen]; exact hk, hnext.symm ▸ le_rfl, hnext.symm ▸ le_rfl,
        ?_, h.received, ?_, ?_, h.right, .inr ⟨n, t, hn, hnow, ht, hprev, hle, fun h => (by cases h), fun _ _ => hnext, ?_⟩, h.top⟩
      · rw [snoc_seq h.seq hs', points_snoc]
        simp only [ho1, ho2, Bool.not_false, Bool.true_or, if_true, hbeg]
        rw [if_neg (by simp), hpt]
      · rw [hdone']
        show At _ _ _ d.enf.next.val _
        rw [hnext, ← hτn]; exact h7.mu hρ hmu1
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h.allowed x hx
        · rw [List.mem_singleton.1 hx]; exact ⟨hcau, hsup⟩
      · show (d.outs ++ [(d.begun - 1, o)]).map stamp = _ ++ (_ ++ if false = true ∨ _ then _ else _)
        rw [if_neg (by simp [hntick]), List.map_append, hst, if_pos (.inl hreact)]
        simp [stamp, ho1, ho2, hbeg, ht]

end

end EnfflashVerified.Gen
