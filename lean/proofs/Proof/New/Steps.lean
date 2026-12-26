/-
  **The tool of the Rust library, step by step**: `Tool.start`, `Tool.begin`, `Tool.step` and `restart` do what the
  loop of `Spec/Tool.lean` (`Gen.start`, `Gen.begin`, `Gen.turn`, `Gen.resumes`) does with the functions by name.
-/
import Proof.New.ByName
import Proof.Named.Tool.Cut
import EnfflashCore.EnforcerNew

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore Gen
open Named (utf8 Same bytes outcome)
open value (Value)

theorem deref_slice {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := Slice.ext _ _ (deref_val v)

/-- An enforcer of the tool. -/
abbrev Enf := enforcer.Enforcer Value (Row Value)

/-! ## What a step leaves as it is -/

section
variable {F W R : Type} (K : coll.Key W) (C : load.Constant W) (I : coll.Tuple R W)

theorem commands_rest (self : enforcer.Enforcer W R) (time : U64) (p i : Bool) :
    May (enforcer.Enforcer.commands K C I self time p i) fun r => r.1.proactive = p ∧ r.1.inserted = i ∧ r.1.time = time ∧
      r.2.now = self.now ∧ r.2.next = self.next ∧ r.2.react = self.react ∧ r.2.names = self.names := by
  unfold enforcer.Enforcer.commands
  refine (may_true _).bind fun _ _ => (may_true _).bind fun ⟨_, _, _, _⟩ _ => (may_true _).bind fun _ _ => may_ok.2 ?_
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem act_rest (J : coll.Functions F W) (self : enforcer.Enforcer W R) (funs : F) (t : U64) :
    May (enforcer.Enforcer.act K C I J self funs t) fun r => (∀ o, r.1 = .Ok o → o.proactive = true) ∧
      r.2.now = self.now ∧ r.2.next = self.next ∧ r.2.react = self.react ∧ r.2.names = self.names := by
  unfold enforcer.Enforcer.act
  refine may_if (fun _ => may_ok.2 ⟨(by rintro o ⟨⟩), rfl, rfl, rfl, rfl⟩) fun _ => ?_
  refine (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun ⟨b, _⟩ _ => ?_
  refine may_if (fun _ => (may_true _).bind fun _ _ => ?_) fun _ => may_ok.2 ⟨(by rintro o ⟨⟩; rfl), rfl, rfl, rfl, rfl⟩
  refine (commands_rest K C I _ _ _ _).bind fun ⟨o, s⟩ h => may_ok.2 ⟨?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  rintro o' ⟨⟩; exact h.1

/-- What a step does to the fields that the loop looks at. -/
theorem step_rest (J : coll.Functions F W) (self : enforcer.Enforcer W R) (funs : F) :
    May (enforcer.Enforcer.step K C I J self funs) fun r => r.2.names = self.names ∧ (r.1 = .Ok none → r.2 = self) ∧
      ∀ o, r.1 = .Ok (some o) → r.2.now = self.now ∧ ∃ t, self.now = some t ∧
        (o.proactive = true ∧ self.next.val < t.val ∧ r.2.next.val = self.next.val + 1 ∨
         o.proactive = false ∧ ¬ self.next < t ∧ r.2.next = self.next ∧ r.2.react = false) := by
  unfold enforcer.Enforcer.step
  cases hn : self.now with
  | none => exact may_ok.2 ⟨rfl, fun _ => rfl, by rintro o ⟨⟩⟩
  | some t =>
    dsimp only
    refine may_if (fun hlt => ?_) fun hlt => may_if (fun _ => may_if (fun _ => may_ok.2 ⟨rfl, (by rintro ⟨⟩), (by rintro o ⟨⟩)⟩) fun _ => ?_)
      fun _ => may_ok.2 ⟨rfl, fun _ => rfl, by rintro o ⟨⟩⟩
    · refine (act_rest K C I J self funs _).bind fun ⟨r, s⟩ h => ?_
      dsimp only at h
      cases r with
      | Err r => exact may_ok.2 ⟨h.2.2.2.2, (by rintro ⟨⟩), by rintro o ⟨⟩⟩
      | Ok o =>
        refine (may_of_spec (U64.add_spec (x := self.next) (y := 1#u64) (by scalar_tac))).bind fun i hi => may_ok.2 ⟨h.2.2.2.2, (by rintro ⟨⟩), ?_⟩
        rintro o' ⟨⟩
        exact ⟨h.2.1.trans hn, t, rfl, .inl ⟨h.1 _ rfl, by scalar_tac, by simpa using hi⟩⟩
    · dsimp only [core.mem.replace]
      refine (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => ?_
      refine (commands_rest K C I _ _ _ _).bind fun ⟨o, s⟩ h => may_ok.2 ⟨h.2.2.2.2.2.2, (by rintro ⟨⟩), ?_⟩
      rintro o' ⟨⟩
      exact ⟨h.2.2.2.1, t, rfl, .inr ⟨h.1, hlt, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩

theorem begin_rest {E : Type} (J : enforcer.Event E R) (self : enforcer.Enforcer W R) (ts : U64) (evs : alloc.vec.Vec E) :
    May (enforcer.Enforcer.begin K C I J self ts evs) fun r => r.2.names = self.names := by
  unfold enforcer.Enforcer.begin
  refine (may_true _).bind fun b _ => may_if (fun _ => ?_) fun _ => may_ok.2 rfl
  refine (may_true _).bind fun r _ => ?_
  cases r with
  | Err r => exact may_ok.2 rfl
  | Ok e =>
    dsimp only
    refine (may_true _).bind fun ⟨o, now⟩ _ => may_if (fun _ => may_ok.2 rfl) fun _ => may_if (fun _ => may_ok.2 rfl) fun _ => ?_
    refine (may_true _).bind fun tick _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_if (fun _ => may_ok.2 rfl) fun _ => ?_
    exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2 rfl

theorem restore_rest (self : enforcer.Enforcer W R) (b : Slice U8) :
    May (restore.restore K C I self b) fun r => r.2.names = self.names := by
  unfold restore.restore
  refine may_if (fun _ => may_ok.2 rfl) fun _ => (may_true _).bind fun e _ => (may_true _).bind fun st _ => (may_true _).bind fun i _ => ?_
  refine may_if (fun _ => may_ok.2 rfl) fun _ => (may_true _).bind fun s1 _ => (may_true _).bind fun o _ => ?_
  cases o with
  | none => exact may_ok.2 rfl
  | some v =>
  refine (may_true _).bind fun b1 _ => (may_true _).bind fun o1 _ => ?_
  rcases o1 with _ | ⟨now, i3⟩
  · exact may_ok.2 rfl
  refine (may_true _).bind fun o2 _ => ?_
  rcases o2 with _ | ⟨rec, i4⟩
  · exact may_ok.2 rfl
  refine (may_true _).bind fun o3 _ => ?_
  rcases o3 with _ | ⟨out, i5⟩
  · exact may_ok.2 rfl
  refine may_if (fun _ => may_ok.2 rfl) fun _ => may_if (fun _ => may_ok.2 rfl) fun _ => ?_
  cases now with
  | none =>
    refine (may_true _).bind fun ⟨o4, e⟩ _ => ?_
    cases o4 with
    | none => exact may_ok.2 rfl
    | some j => exact may_if (fun _ => may_ok.2 rfl) fun _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2 rfl
  | some t =>
    refine may_if (fun _ => may_ok.2 rfl) fun _ => (may_true _).bind fun ⟨o4, e⟩ _ => ?_
    cases o4 with
    | none => exact may_ok.2 rfl
    | some j => exact may_if (fun _ => may_ok.2 rfl) fun _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2 rfl

theorem new_rest (p : engine.Program W) (e : engine.Engine W R) (t : load.Tables) (log : Bool) :
    May (enforcer.Enforcer.new K C I p e t log) fun s => s.names = t.names := by
  unfold enforcer.Enforcer.new
  refine (may_true _).bind fun o _ => (new_names t.names).may.bind fun names hnames => ?_
  obtain rfl : names = t.names := alloc.vec.Vec.ext _ _ hnames
  refine (may_true _).bind fun ⟨_, _, _⟩ _ => ?_
  iterate 19 refine (may_true _).bind fun _ _ => ?_
  exact may_ok.2 rfl

theorem new_now (p : engine.Program W) (e : engine.Engine W R) (t : load.Tables) (log : Bool) :
    May (enforcer.Enforcer.new K C I p e t log) fun s => s.now = none := by
  unfold enforcer.Enforcer.new
  refine (may_true _).bind fun o _ => (new_names t.names).may.bind fun names hnames => ?_
  obtain rfl : names = t.names := alloc.vec.Vec.ext _ _ hnames
  refine (may_true _).bind fun ⟨_, _, _⟩ _ => ?_
  iterate 19 refine (may_true _).bind fun _ _ => ?_
  exact may_ok.2 rfl

end

/-! ## Results of the tool and of the loop -/

/-- `r` is the result `x` of the loop: the same value, the same error, or no end. -/
def Agree {α β : Type} (f : α → β) (r : Result β) : Except Named.Stop α → Prop
  | .ok a => r = ok (f a)
  | .error (.failed (some e)) => r = .fail e
  | .error (.failed none) => r = .div
  | .error .state => r = .fail .panic
  | .error (.refused _ _) => False

theorem agree_outcome {α β : Type} (f : α → β) (m : Result α) : Agree f (do let a ← m; ok (f a)) (outcome m) := by
  rcases HostMono.res_cases m with ⟨a, h⟩ | ⟨e, h⟩ | h
  · rw [outcome_ok h, h]; exact bind_ok _ _
  · rw [outcome_fail h, h]; exact bind_fail _ _
  · rw [outcome_div h, h]; exact bind_div _

section
variable {F : Type} (I : tool.Funs F) (funs : F) (T : load.Tables) (N : tool.Names)

/-- The tool with the enforcer `e`. -/
abbrev mk (e : Enf) : tool.Tool (Row Value) := ⟨e, T, N⟩

/-- A refusal (`none`) counts as an error. -/
def accepted {α : Type} (r : Result (Option α)) : Result α := do
  let a ← r
  Result.ofOption a .panic

/-- The tool is stopped and started again from its saved state, `k` times. -/
noncomputable def restart (P : alloc.vec.Vec U8 × alloc.vec.Vec U8) (label : Bool) : ℕ → tool.Tool (Row Value) → Result (tool.Tool (Row Value))
  | 0, t => .ok t
  | k + 1, t => do
    let state ← accepted (tool.Tool.save Rows t)
    let new ← accepted (tool.Tool.start Rows P label)
    let t ← accepted (tool.Tool.restore Rows new state)
    restart P label k t

variable {P : alloc.vec.Vec U8 × alloc.vec.Vec U8} {c : Efc.Core.Compiled} {T N}

/-- The program `P` is that of the compiler's output `c`, with the tables `T` and the names `N`. -/
structure Reads (P : alloc.vec.Vec U8 × alloc.vec.Vec U8) (c : Efc.Core.Compiled) (T : load.Tables) (N : tool.Names) : Prop where
  program : P.1.val = bytes c.program
  tables : P.2.val = bytes c.tables
  load : load.tables (alloc.vec.Vec.deref P.2) = ok (some T)
  names : tool.names_of T = ok N

theorem vecOf_eq {α : Type} {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : vecOf l = ok v := by
  subst h
  unfold vecOf
  rw [dif_pos v.property]
  exact congrArg ok (alloc.vec.Vec.val_from _ _)

theorem start_unf (P1 P2 : alloc.vec.Vec U8) (label : Bool) : tool.Tool.start Rows (P1, P2) label = (do
    let o ← load.tables (alloc.vec.Vec.deref P2)
    match o with
    | none => ok none
    | some t => do
      let o1 ← load.program valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows (alloc.vec.Vec.deref P1)
      match o1 with
      | none => ok none
      | some x => do
        let enf ← enforcer.Enforcer.new valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows x.1 x.2 t label
        let names ← tool.names_of t
        ok (some ⟨enf, t, names⟩)) := by
  unfold tool.Tool.start
  refine congrArg (Std.bind _) (funext fun o => ?_)
  cases o with
  | none => rfl
  | some t =>
    refine congrArg (Std.bind _) (funext fun o => ?_)
    rcases o with _ | ⟨a, b⟩ <;> rfl

theorem start_eq (hR : Reads P c T N) (label : Bool) :
    accepted (tool.Tool.start Rows P label) = (do let e ← Gen.start (host I funs T N) c label; ok (mk T N e)) := by
  obtain ⟨P1, P2⟩ := P
  have h2 : load.tables (alloc.vec.Vec.deref P2) = ok (some T) := hR.load
  rw [start_unf]
  unfold accepted Gen.start Gen.create
  rw [vecOf_eq hR.program, vecOf_eq hR.tables, h2]
  simp only [bind_ok]
  show _ = _
  have h3 : load.program (host I funs T N).key (host I funs T N).const (host I funs T N).row P1.slice =
    load.program valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows (alloc.vec.Vec.deref P1) := by rw [deref_slice]; rfl
  rw [h3]
  have h4 : load.tables P2.slice = ok (some T) := by rw [← deref_slice]; exact h2
  simp only [h4, bind_ok]
  rcases HostMono.res_cases (load.program valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows (alloc.vec.Vec.deref P1)) with
    ⟨o, h⟩ | ⟨e, h⟩ | h
  · rw [h]
    cases o with
    | none => simp [Result.ofOption]
    | some x =>
      obtain ⟨prog, en⟩ := x
      simp only [bind_ok, Result.ofOption]
      rcases HostMono.res_cases (enforcer.Enforcer.new valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows prog en T label) with
        ⟨e, h'⟩ | ⟨e, h'⟩ | h'
      · have h5 : enforcer.Enforcer.new (host I funs T N).key (host I funs T N).const (host I funs T N).row prog en T label = ok e := h'
        rw [h', hR.names]; simp only [bind_ok, Result.ofOption, uncurry_apply_pair, h5]
      · have h5 : enforcer.Enforcer.new (host I funs T N).key (host I funs T N).const (host I funs T N).row prog en T label = .fail e := h'
        rw [h']; simp only [bind_fail, uncurry_apply_pair, h5]
      · have h5 : enforcer.Enforcer.new (host I funs T N).key (host I funs T N).const (host I funs T N).row prog en T label = .div := h'
        rw [h']; simp only [bind_div, uncurry_apply_pair, h5]
  · rw [h]; simp only [bind_fail]
  · rw [h]; simp only [bind_div]

theorem start_agree (hR : Reads P c T N) (label : Bool) :
    Agree (mk T N) (accepted (tool.Tool.start Rows P label)) (outcome (Gen.start (host I funs T N) c label)) := by
  rw [start_eq I funs hR]; exact agree_outcome _ _

theorem resume_agree (hR : Reads P c T N) (label : Bool) (e : Enf) :
    Agree (mk T N) (do
      let state ← accepted (tool.Tool.save Rows (mk T N e))
      let new ← accepted (tool.Tool.start Rows P label)
      accepted (tool.Tool.restore Rows new state)) (Gen.resume (host I funs T N) c label e) := by
  rw [start_eq I funs hR]
  unfold accepted Gen.resume
  rcases HostMono.res_cases (tool.Tool.save Rows (mk T N e)) with ⟨o, h⟩ | ⟨e', h⟩ | h
  · have h0 : save.save (host I funs T N).key (host I funs T N).const (host I funs T N).insp (host I funs T N).row e = ok o := h
    rw [h, h0]
    simp only [bind_ok]
    cases o with
    | none => rw [outcome_ok rfl]; simp [Agree, Result.ofOption]
    | some b =>
      simp only [Result.ofOption, bind_ok]
      rcases HostMono.res_cases (Gen.start (host I funs T N) c label) with ⟨new, h'⟩ | ⟨e', h'⟩ | h'
      · rw [h']
        simp only [bind_ok]
        unfold tool.Tool.restore
        dsimp only
        rw [deref_slice]
        rcases HostMono.res_cases (restore.restore valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows new b.slice) with
          ⟨⟨r, enf⟩, h2⟩ | ⟨e', h2⟩ | h2
        · have h3 : restore.restore (host I funs T N).key (host I funs T N).const (host I funs T N).row new b.slice = ok (r, enf) := h2
          rw [h2, h3]
          simp only [bind_ok, uncurry_apply_pair, Option.map]
          cases r with
          | none => rw [outcome_ok (a := none) rfl]; exact bind_ok _ _
          | some u => rw [outcome_ok (a := some enf) rfl]; exact bind_ok _ _
        · have h3 : restore.restore (host I funs T N).key (host I funs T N).const (host I funs T N).row new b.slice = .fail e' := h2
          rw [h2, h3]; simp only [bind_fail]; rw [outcome_fail rfl]; rfl
        · have h3 : restore.restore (host I funs T N).key (host I funs T N).const (host I funs T N).row new b.slice = .div := h2
          rw [h2, h3]; simp only [bind_div]; rw [outcome_div rfl]; rfl
      · rw [h']; simp only [bind_fail]; rw [outcome_fail rfl]; rfl
      · rw [h']; simp only [bind_div]; rw [outcome_div rfl]; rfl
  · have h0 : save.save (host I funs T N).key (host I funs T N).const (host I funs T N).insp (host I funs T N).row e = .fail e' := h
    rw [h, h0]; simp only [bind_fail]; rw [outcome_fail rfl]; rfl
  · have h0 : save.save (host I funs T N).key (host I funs T N).const (host I funs T N).insp (host I funs T N).row e = .div := h
    rw [h, h0]; simp only [bind_div]; rw [outcome_div rfl]; rfl

/-- **Stopping and starting again.** -/
theorem restart_agree (hR : Reads P c T N) (label : Bool) : ∀ (k : ℕ) (e : Enf),
    Agree (mk T N) (restart P label k (mk T N e)) (Gen.resumes (host I funs T N) c label k e)
  | 0, _ => rfl
  | k + 1, e => by
    have h := resume_agree I funs hR label e
    have e1 : restart P label (k + 1) (mk T N e) = (do
        let t ← (do
          let state ← accepted (tool.Tool.save Rows (mk T N e))
          let new ← accepted (tool.Tool.start Rows P label)
          accepted (tool.Tool.restore Rows new state))
        restart P label k t) := by
      rw [restart]; simp only [Std.bind_assoc]
    rw [e1]
    show Agree _ _ (Gen.resume (host I funs T N) c label e >>= Gen.resumes (host I funs T N) c label k)
    generalize (do
          let state ← accepted (tool.Tool.save Rows (mk T N e))
          let new ← accepted (tool.Tool.start Rows P label)
          accepted (tool.Tool.restore Rows new state) : Result (tool.Tool (Row Value))) = m at h ⊢
    cases hr : Gen.resume (host I funs T N) c label e with
    | ok e' =>
      rw [hr] at h
      have h : m = ok (mk T N e') := h
      rw [h, bind_ok]
      exact restart_agree hR label k e'
    | error s =>
      rw [hr] at h
      show Agree _ _ (.error s)
      cases s with
      | refused => exact h.elim
      | state => have h : m = .fail .panic := h; rw [h]; exact bind_fail _ _
      | failed w =>
        cases w with
        | none => have h : m = .div := h; rw [h]; exact bind_div _
        | some e' => have h : m = .fail e' := h; rw [h]; exact bind_fail _ _

/-- The entry of the loop for one of the tool. -/
def entry (ts : ℕ) (evs : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec Value)) : Gen.Entry Value :=
  ⟨ts, evs.val.map fun x => (x.1.val, x.2.val)⟩

theorem mapM_vecs : ∀ l : List (alloc.vec.Vec U8 × alloc.vec.Vec Value),
    ((l.map fun x => (x.1.val, x.2.val)).mapM fun x : List U8 × List Value => do
      let n ← vecOf x.1
      let args ← vecOf x.2
      .ok (n, args) : Result (List (alloc.vec.Vec U8 × Row Value))) = ok l
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.mapM_cons, mapM_vecs l]
    simp only [vecOf_eq rfl, bind_ok, bind_tc_ok]
    rfl

theorem refused_ok (r : enforcer.Refusal) : ∃ p, tool.refused r = ok p := by cases r <;> exact ⟨_, rfl⟩

theorem gen_begin (e : Enf) (ts : ℕ) (evs : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec Value)) :
    Gen.begin (host I funs T N) e (entry ts evs) = (do
      let time ← u64Of ts
      enforcer.Enforcer.begin valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows logEvent e time evs) := by
  unfold Gen.begin entry
  dsimp only
  refine congrArg (Std.bind (u64Of ts)) (funext fun time => ?_)
  rw [mapM_vecs]
  simp only [bind_ok, vecOf_eq (rfl : evs.val = _)]
  rfl

/-- The next entry: as in the loop, and a refusal is one. -/
theorem begin_agree (e : Enf) (time : U64) (evs : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec Value)) :
    ∃ q : enforcer.Refusal → U8 × Usize, tool.Tool.begin Rows (mk T N e) time evs = (do
      let (r, e) ← enforcer.Enforcer.begin valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows logEvent e time evs
      match r with
      | .Ok _ => ok (.Ok (), mk T N e)
      | .Err r => ok (.Err (q r), mk T N e)) := by
  choose q hq using refused_ok
  refine ⟨q, ?_⟩
  unfold tool.Tool.begin
  obtain ⟨en, h1, h2⟩ := begin_tot evs
  rw [h1, bind_ok]
  obtain rfl : en = evs := alloc.vec.Vec.ext _ _ h2
  refine congrArg (Std.bind _) (funext fun ⟨r, e'⟩ => ?_)
  cases r with
  | Ok u => rfl
  | Err r =>
    show (do let p ← tool.refused r; ok (core.result.Result.Err p, mk T N e')) = ok (.Err (q r), mk T N e')
    rw [hq, bind_ok]

/-- The named commands. -/
def nm (T : load.Tables) (xs : alloc.vec.Vec (U32 × Row Value)) : List (alloc.vec.Vec U8 × alloc.vec.Vec Value) :=
  xs.val.map fun x => (T.names.val.getD x.1.val (alloc.vec.Vec.new U8), x.2)

/-- The commands of an output name events of the table. -/
def InTable (T : load.Tables) (o : enforcer.Out (Row Value)) : Prop :=
  (∀ x ∈ o.cause.val, x.1.val < T.names.val.length) ∧ ∀ x ∈ o.suppress.val, x.1.val < T.names.val.length

theorem step_unf (e : Enf) : tool.Tool.step Rows I (mk T N e) funs = (do
    let (r, e') ← enforcer.Enforcer.step valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows
      (tool.ByName.Insts.Enfflash_coreCollFunctionsValue I) e ⟨funs, T, N⟩
    match r with
    | .Ok none => ok (.Ok none, mk T N e')
    | .Ok (some o) => do
      let x ← tool.Tool.output Rows (mk T N e') o
      ok (.Ok (some x), mk T N e')
    | .Err r => do
      let p ← tool.refused r
      ok (.Err p, mk T N e')) := by
  unfold tool.Tool.step tool.no_tables
  rw [bind_ok]
  refine congrArg (Std.bind _) (funext fun ⟨r, e'⟩ => ?_)
  rcases r with (_ | o) | r <;> rfl

/-- A step whose output names events of the table. -/
theorem step_some {e e' : Enf} {o : enforcer.Out (Row Value)} (hn : e.names = T.names) (ho : InTable T o)
    (h : enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs = ok (.Ok (some o), e')) :
    ∃ ca su, ca.val = nm T o.cause ∧ su.val = nm T o.suppress ∧
      tool.Tool.step Rows I (mk T N e) funs = ok (.Ok (some (o.time, o.proactive, o.inserted, ca, su)), mk T N e') := by
  have hn' : e'.names = T.names := ((step_rest _ _ _ _ _ _).eq_ok h).1.trans hn
  obtain ⟨ca, h1, h2⟩ := named_tot T.names o.cause ho.1
  obtain ⟨su, h3, h4⟩ := named_tot T.names o.suppress ho.2
  refine ⟨ca, su, h2, h4, ?_⟩
  rw [step_unf]
  have h : enforcer.Enforcer.step valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows
    (tool.ByName.Insts.Enfflash_coreCollFunctionsValue I) e ⟨funs, T, N⟩ = ok (.Ok (some o), e') := h
  rw [h, bind_ok]
  show (do let x ← tool.Tool.output Rows (mk T N e') o; ok (core.result.Result.Ok (some x), mk T N e')) = _
  unfold tool.Tool.output
  dsimp only
  rw [hn', h1, h3]
  simp only [bind_ok]
  exact bind_ok _ _

theorem step_bad {e e' : Enf} {o : enforcer.Out (Row Value)} (hn : e.names = T.names) (ho : ¬ InTable T o)
    (h : enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs = ok (.Ok (some o), e'))
    (a) : tool.Tool.step Rows I (mk T N e) funs ≠ ok a := by
  intro ha
  have hn' : e'.names = T.names := ((step_rest _ _ _ _ _ _).eq_ok h).1.trans hn
  refine ho (May.eq_ok (p := fun _ => InTable T o) ?_ ha)
  rw [step_unf]
  have h : enforcer.Enforcer.step valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows
    (tool.ByName.Insts.Enfflash_coreCollFunctionsValue I) e ⟨funs, T, N⟩ = ok (.Ok (some o), e') := h
  rw [h, bind_ok]
  show May (do let x ← tool.Tool.output Rows (mk T N e') o; ok (core.result.Result.Ok (some x), mk T N e')) _
  refine May.bind (p := fun _ => InTable T o) ?_ fun _ h => may_ok.2 h
  unfold tool.Tool.output
  dsimp only
  rw [hn']
  exact (named_may _ _).bind fun _ h1 => (named_may _ _).bind fun _ h2 => may_ok.2 ⟨h1, h2⟩

theorem step_other {e : Enf} (h : ∀ o e', enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs ≠ ok (.Ok (some o), e')) :
    (∃ e', enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs = ok (.Ok none, e') ∧
        tool.Tool.step Rows I (mk T N e) funs = ok (.Ok none, mk T N e')) ∨
    (∃ r e' q, enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs = ok (.Err r, e') ∧
        tool.Tool.step Rows I (mk T N e) funs = ok (.Err q, mk T N e')) ∨
    (∃ x, enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs = .fail x ∧
        tool.Tool.step Rows I (mk T N e) funs = .fail x) ∨
    (enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs = .div ∧
        tool.Tool.step Rows I (mk T N e) funs = .div) := by
  have e1 : ∀ m, enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs = m →
      enforcer.Enforcer.step valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows
        (tool.ByName.Insts.Enfflash_coreCollFunctionsValue I) e ⟨funs, T, N⟩ = m := fun _ h => h
  have e2 := step_unf I funs (T := T) (N := N) e
  rcases HostMono.res_cases (enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls e (host I funs T N).funs) with
    ⟨⟨r, e'⟩, h1⟩ | ⟨x, h1⟩ | h1
  · rw [e1 _ h1, bind_ok] at e2
    rcases r with (_ | o) | r
    · exact .inl ⟨e', h1, e2⟩
    · exact absurd h1 (h o e')
    · obtain ⟨q, hq⟩ := refused_ok r
      have e2 : tool.Tool.step Rows I (mk T N e) funs = (do let p ← tool.refused r; ok (.Err p, mk T N e')) := e2
      rw [hq, bind_ok] at e2
      exact .inr (.inl ⟨r, e', q, h1, e2⟩)
  · rw [e1 _ h1, bind_fail] at e2; exact .inr (.inr (.inl ⟨x, h1, e2⟩))
  · rw [e1 _ h1, bind_div] at e2; exact .inr (.inr (.inr ⟨h1, e2⟩))

end

end EnfflashVerified.New
