/-
  **One entry of the log** (`feed_sim`): `Tool.feed` does the turns of the loop from one entry to the next, and gives their
  outputs, with names for the numbers of events.
-/
import Proof.New.Steps

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore Gen
open Named (utf8 Same bytes outcome)
open value (Value)
open Classical

/-- The commands of the tool: events with their names. -/
abbrev Cmds := alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec Value)

/-- What the tool gives for the outputs `os` of an entry: the inserted time-points, and the commands of the reaction, if there is one. -/
def Feeds (T : load.Tables) (os : List (enforcer.Out (Row Value))) (ins : List (U64 × Cmds))
    (ca su : List (alloc.vec.Vec U8 × alloc.vec.Vec Value)) : Prop :=
  ∃ ps, (∀ p ∈ ps, p.proactive = true) ∧
    ins.map (fun x => (x.1, x.2.val)) = (ps.filter (·.inserted)).map (fun o => (o.time, nm T o.cause)) ∧
    (os = ps ∧ ca = [] ∧ su = [] ∨ ∃ o, o.proactive = false ∧ os = ps ++ [o] ∧ ca = nm T o.cause ∧ su = nm T o.suppress)

section
variable {F : Type} (I : tool.Funs F) (funs : F) {P : alloc.vec.Vec U8 × alloc.vec.Vec U8} {c : Efc.Core.Compiled}
  {T : load.Tables} {N : tool.Names} (label : Bool) (stops : ℕ → ℕ) (inp : ℕ → Gen.Entry Value)

variable (T N c) in
/-- Up to turn `m`, no entry after `n` was done. -/
def Early (n m : ℕ) : Prop := ∀ m' < m, ∀ d, turns (host I funs T N) c label stops inp m' = .ok d → Quiet d.enf → d.begun ≤ n

variable (T N c) in
/-- The result `r` of the tool for an entry, from the place `d` in the loop: the place at the end of the entry, or why it stops. -/
def FeedRes (d : Gen.Tool Value) (acc : List (U64 × Cmds)) (r : Result (Option (tool.Tool (Row Value) × alloc.vec.Vec (U64 × Cmds) × Cmds × Cmds))) : Prop :=
  (∃ ins ca su m d' os ins', r = ok (some (mk T N d'.enf, ins, ca, su)) ∧ turns (host I funs T N) c label stops inp m = .ok d' ∧
    Quiet d'.enf ∧ d'.begun = d.begun ∧ d'.enf.names = T.names ∧ d'.outs = d.outs ++ os.map (d.begun - 1, ·) ∧
    ins.val = acc ++ ins' ∧ Feeds T os ins' ca.val su.val) ∨
  (r = ok none ∧ ∃ m w, Early I funs c T N label stops inp (d.begun - 1) m ∧ turns (host I funs T N) c label stops inp m = .error (.refused (d.begun - 1) w)) ∨
  (∃ x, r = .fail x ∧ (Stop x ∨ ∃ m, Early I funs c T N label stops inp (d.begun - 1) m ∧ turns (host I funs T N) c label stops inp m = .error (.failed (some x)))) ∨
  (r = .div ∧ ∃ m, Early I funs c T N label stops inp (d.begun - 1) m ∧ turns (host I funs T N) c label stops inp m = .error (.failed none)) ∨
  -- an output without a name (this does not happen)
  ((∀ a, r ≠ ok a) ∧ ∃ m d', turns (host I funs T N) c label stops inp m = .ok d' ∧ d'.begun = d.begun ∧ ∃ x ∈ d'.outs, ¬ InTable T x.2)

theorem feed_loop_eq (t : tool.Tool (Row Value)) (acc : alloc.vec.Vec (U64 × Cmds)) :
    tool.Tool.feed_loop Rows I funs t acc = Std.bind (tool.Tool.feed_loop.body Rows I funs t acc) fun r => match r with
      | .cont x => tool.Tool.feed_loop Rows I funs x.1 x.2
      | .done y => ok y := by
  conv => lhs; unfold tool.Tool.feed_loop; rw [Std.loop.eq_1]
  refine congrArg (Std.bind _) (funext fun r => ?_)
  cases r <;> rfl

section
variable {t t' : tool.Tool (Row Value)} (acc : alloc.vec.Vec (U64 × Cmds))

theorem loop_some {x : U64 × Bool × Bool × Cmds × Cmds} (h : tool.Tool.step Rows I t funs = ok (.Ok (some x), t')) :
    tool.Tool.feed_loop Rows I funs t acc =
      if x.2.1 = true then if x.2.2.1 = true then (do let a ← alloc.vec.Vec.push acc (x.1, x.2.2.2.1); tool.Tool.feed_loop Rows I funs t' a)
        else tool.Tool.feed_loop Rows I funs t' acc
      else ok (some (t', acc, x.2.2.2.1, x.2.2.2.2)) := by
  obtain ⟨time, pro, ins, ca, su⟩ := x
  rw [feed_loop_eq]
  unfold tool.Tool.feed_loop.body
  rw [h]
  simp only [bind_ok, uncurry_apply_pair]
  cases pro
  · simp only [Bool.false_eq_true, if_false, bind_ok]
  · cases ins
    · simp only [Bool.false_eq_true, if_false, if_true, bind_ok]
    · simp only [if_true]
      rcases HostMono.res_cases (alloc.vec.Vec.push acc (time, ca)) with ⟨a, h⟩ | ⟨a, h⟩ | h <;> rw [h] <;>
        simp only [bind_ok, bind_fail, bind_div]

theorem loop_none (h : tool.Tool.step Rows I t funs = ok (.Ok none, t')) :
    tool.Tool.feed_loop Rows I funs t acc = ok (some (t', acc, alloc.vec.Vec.new _, alloc.vec.Vec.new _)) := by
  rw [feed_loop_eq]; unfold tool.Tool.feed_loop.body; rw [h]; simp only [bind_ok, uncurry_apply_pair]

theorem loop_err {q} (h : tool.Tool.step Rows I t funs = ok (.Err q, t')) : tool.Tool.feed_loop Rows I funs t acc = ok none := by
  rw [feed_loop_eq]; unfold tool.Tool.feed_loop.body; rw [h]; simp only [bind_ok, uncurry_apply_pair]

theorem loop_fail {x} (h : tool.Tool.step Rows I t funs = .fail x) : tool.Tool.feed_loop Rows I funs t acc = .fail x := by
  rw [feed_loop_eq]; unfold tool.Tool.feed_loop.body; rw [h]; simp only [bind_fail]

theorem loop_div (h : tool.Tool.step Rows I t funs = .div) : tool.Tool.feed_loop Rows I funs t acc = .div := by
  rw [feed_loop_eq]; unfold tool.Tool.feed_loop.body; rw [h]; simp only [bind_div]

end

/-- One more output. -/
theorem Feeds.cons {o : enforcer.Out (Row Value)} {os ins ca su} (ho : o.proactive = true) (h : Feeds T os ins ca su) :
    (o.inserted = true → ∀ v : Cmds, v.val = nm T o.cause → Feeds T (o :: os) ((o.time, v) :: ins) ca su) ∧
    (o.inserted = false → Feeds T (o :: os) ins ca su) := by
  obtain ⟨ps, h1, h2, h3⟩ := h
  have h1' : ∀ p ∈ o :: ps, p.proactive = true := by
    intro p hp; rcases List.mem_cons.1 hp with rfl | hp
    · exact ho
    · exact h1 p hp
  have h3' : (o :: os = o :: ps ∧ ca = [] ∧ su = [] ∨ ∃ o', o'.proactive = false ∧ o :: os = (o :: ps) ++ [o'] ∧ ca = nm T o'.cause ∧ su = nm T o'.suppress) := by
    rcases h3 with ⟨rfl, h⟩ | ⟨o', h4, rfl, h⟩
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨o', h4, rfl, h⟩
  refine ⟨fun hi v hv => ⟨o :: ps, h1', ?_, h3'⟩, fun hi => ⟨o :: ps, h1', ?_, h3'⟩⟩
  · rw [List.filter_cons_of_pos (by simpa using hi), List.map_cons, List.map_cons, h2, hv]
  · rw [List.filter_cons_of_neg (by simp [hi]), h2]

variable {label stops inp}

/-- A turn that gives an output. -/
theorem turns_step {m : ℕ} {d : Gen.Tool Value} (hd : turns (host I funs T N) c label stops inp m = .ok d) {o : enforcer.Out (Row Value)} {e : Enf}
    (h : enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls d.enf (host I funs T N).funs = ok (.Ok (some o), e)) :
    turns (host I funs T N) c label stops inp (m + 1) = .ok ⟨e, d.begun, d.outs ++ [(d.begun - 1, o)]⟩ := by
  rw [turns, hd]; dsimp only; unfold turn; rw [outcome_ok h]

/-- **The steps after an entry.** -/
theorem loop_sim :
    ∀ (k m : ℕ) (d : Gen.Tool Value) (acc : alloc.vec.Vec (U64 × Cmds)), (∀ t, d.enf.now = some t → t.val - d.enf.next.val ≤ k) →
      turns (host I funs T N) c label stops inp m = .ok d → 0 < d.begun → Early I funs c T N label stops inp (d.begun - 1) m → d.enf.names = T.names →
      FeedRes I funs c T N label stops inp d acc.val (tool.Tool.feed_loop Rows I funs (mk T N d.enf) acc) := by
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro m d acc hk hd hC hE hn
    by_cases hs : ∃ o e', enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls d.enf (host I funs T N).funs = ok (.Ok (some o), e')
    · obtain ⟨o, e', hs⟩ := hs
      have hd' := turns_step I funs hd hs
      by_cases ho : InTable T o
      swap
      · refine .inr (.inr (.inr (.inr ⟨fun a ha => ?_, m + 1, _, hd', rfl, (d.begun - 1, o), List.mem_append_right _ (List.mem_singleton_self _), ho⟩)))
        rcases HostMono.res_cases (tool.Tool.step Rows I (mk T N d.enf) funs) with ⟨b, h⟩ | ⟨x, h⟩ | h
        · exact step_bad I funs hn ho hs b h
        · rw [loop_fail I funs acc h] at ha; simp at ha
        · rw [loop_div I funs acc h] at ha; simp at ha
      have hE' : Early I funs c T N label stops inp (d.begun - 1) (m + 1) := by
        intro m' hm' d2 h2 hq2
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h | rfl
        · exact hE m' h d2 h2 hq2
        · cases h2.symm.trans hd
          rw [step_quiet _ _ _ _ _ hq2] at hs; simp at hs
      obtain ⟨ca, su, h1, h2, h3⟩ := step_some I funs hn ho hs
      obtain ⟨hn', -, h4⟩ := (step_rest _ _ _ _ _ _).eq_ok hs
      obtain ⟨hnow, t, ht, h4⟩ := h4 o rfl
      dsimp only at hn' hnow h4
      rw [loop_some I funs acc h3]
      dsimp only
      rcases h4 with ⟨hp, hlt, hnext⟩ | ⟨hp, hlt, hnext, hr⟩
      · first
        | (have := hk t ht; omega)
        | (rw [hp]
           have hk' : ∀ t, e'.now = some t → t.val - e'.next.val ≤ k := by
             intro t' ht'
             rw [hnow, ht] at ht'; cases ht'
             have := hk t ht; omega
           have key : ∀ (acc' : alloc.vec.Vec (U64 × Cmds)) (pre : List (U64 × Cmds)), acc'.val = acc.val ++ pre →
               (∀ os ins ca su, Feeds T os ins ca su → Feeds T (o :: os) (pre ++ ins) ca su) →
               FeedRes I funs c T N label stops inp d acc.val (tool.Tool.feed_loop Rows I funs (mk T N e') acc') := by
             intro acc' pre hacc hf
             rcases ih (m + 1) ⟨e', d.begun, d.outs ++ [(d.begun - 1, o)]⟩ acc' hk' hd' hC hE' (hn'.trans hn) with
               ⟨ins, ca, su, m', d', os, ins', hr, g1, g2, g3, g4, g5, g6, g7⟩ | ⟨hr, h⟩ | ⟨x, hr, h⟩ | ⟨hr, h⟩ | h
             · refine .inl ⟨ins, ca, su, m', d', o :: os, pre ++ ins', hr, g1, g2, g3, g4, ?_, ?_, hf _ _ _ _ g7⟩
               · rw [g5]; simp
               · rw [g6, hacc, List.append_assoc]
             · exact .inr (.inl ⟨hr, h⟩)
             · exact .inr (.inr (.inl ⟨x, hr, h⟩))
             · exact .inr (.inr (.inr (.inl ⟨hr, h⟩)))
             · exact .inr (.inr (.inr (.inr h)))
           rw [if_pos rfl]
           cases hi : o.inserted with
           | false =>
             rw [if_neg (by simp)]
             show FeedRes I funs c T N label stops inp d acc.val (tool.Tool.feed_loop Rows I funs (mk T N e') acc)
             exact key acc [] (by simp) fun os ins ca su h => (h.cons hp).2 hi
           | true =>
             rw [if_pos rfl]
             rcases ret_iff.1 (ret_push acc (o.time, ca)) with ⟨acc', ha, hacc⟩ | ⟨x, hx, hstop⟩
             · rw [ha]
               simp only [bind_ok]
               show FeedRes I funs c T N label stops inp d acc.val (tool.Tool.feed_loop Rows I funs (mk T N e') acc')
               exact key acc' [(o.time, ca)] hacc fun os ins ca' su h => (h.cons hp).1 hi ca h1
             · rw [hx]
               simp only [bind_fail]
               exact .inr (.inr (.inl ⟨x, rfl, .inl hstop⟩)))
      · rw [hp]
        rw [if_neg (by simp)]
        refine .inl ⟨acc, ca, su, m + 1, _, [o], [], rfl, hd', ?_, rfl, hn'.trans hn, by simp, by simp, [], by simp, by simp, .inr ⟨o, hp, rfl, h1, h2⟩⟩
        intro t' ht'
        have ht' : e'.now = some t' := ht'
        rw [hnow, ht] at ht'; cases ht'
        exact ⟨by show ¬ e'.next < t; rw [hnext]; exact hlt, hr⟩
    · have hE1 : ∀ {r}, enforcer.Enforcer.step (host I funs T N).key (host I funs T N).const (host I funs T N).row (host I funs T N).calls d.enf (host I funs T N).funs = r →
          r ≠ ok (.Ok none, d.enf) → Early I funs c T N label stops inp (d.begun - 1) (m + 1) := by
        intro r hr hne m' hm' d2 h2 hq2
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h | rfl
        · exact hE m' h d2 h2 hq2
        · cases h2.symm.trans hd
          exact absurd (hr.symm.trans (step_quiet _ _ _ _ _ hq2)) hne
      rcases step_other I funs (T := T) (N := N) (e := d.enf) (fun o e' h => hs ⟨o, e', h⟩) with
        ⟨e', h1, h2⟩ | ⟨r, e', q, h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : e' = d.enf := ((step_rest _ _ _ _ _ _).eq_ok h1).2.1 rfl
        rw [loop_none I funs acc h2]
        exact .inl ⟨acc, alloc.vec.Vec.new _, alloc.vec.Vec.new _, m, d, [], [], rfl, hd, idle_of_none _ _ _ _ _ _ h1, rfl, hn, by simp, by simp, [], by simp, by simp, .inl ⟨rfl, rfl, rfl⟩⟩
      · rw [loop_err I funs acc h2]
        refine .inr (.inl ⟨rfl, m + 1, r, hE1 h1 (by simp), ?_⟩)
        rw [turns, hd]; dsimp only; unfold turn; rw [outcome_ok h1]
      · rw [loop_fail I funs acc h2]
        refine .inr (.inr (.inl ⟨x, rfl, .inr ⟨m + 1, hE1 h1 (by simp), ?_⟩⟩))
        rw [turns, hd]; dsimp only; unfold turn; rw [outcome_fail h1]
      · rw [loop_div I funs acc h2]
        refine .inr (.inr (.inr (.inl ⟨rfl, m + 1, hE1 h1 (by simp), ?_⟩)))
        rw [turns, hd]; dsimp only; unfold turn; rw [outcome_div h1]

/-! ## The names stay -/

theorem start_names (hR : Reads P c T N) {e : Enf} (h : Gen.start (host I funs T N) c label = ok e) : e.names = T.names := by
  refine May.eq_ok (p := fun e : Enf => e.names = T.names) ?_ h
  unfold Gen.start
  refine (may_true _).bind fun ⟨p, en⟩ _ => ?_
  rw [vecOf_eq hR.tables]
  have h4 : load.tables P.2.slice = ok (some T) := by rw [← deref_slice]; exact hR.load
  simp only [bind_ok, h4, Result.ofOption, uncurry_apply_pair]
  exact new_rest _ _ _ _ _ _ _

theorem resume_names (hR : Reads P c T N) {e e' : Enf} (h : Gen.resume (host I funs T N) c label e = .ok e') : e'.names = T.names := by
  unfold Gen.resume at h
  split at h
  · cases h
  · cases h
  · rename_i e2 h2
    cases h
    refine May.eq_ok (p := fun o : Option Enf => ∀ e, o = some e → e.names = T.names) ?_ (outcome_ok_iff.1 h2) _ rfl
    refine (may_true _).bind fun b _ => ?_
    cases b with
    | none => exact may_ok.2 (by rintro _ ⟨⟩)
    | some b =>
      refine (may_of_eq_ok fun new hnew => start_names I funs hR hnew).bind fun new hnew => ?_
      refine (restore_rest _ _ _ _ _).bind fun ⟨r, e3⟩ h3 => may_ok.2 fun e he => ?_
      obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 he
      exact h3.trans hnew

theorem resumes_names (hR : Reads P c T N) : ∀ {k : ℕ} {e e' : Enf}, Gen.resumes (host I funs T N) c label k e = .ok e' →
    e.names = T.names → e'.names = T.names
  | 0, _, _, h, hn => by cases h; exact hn
  | k + 1, e, e', h, _ => by
    have h : Gen.resume (host I funs T N) c label e >>= Gen.resumes (host I funs T N) c label k = .ok e' := h
    cases hr : Gen.resume (host I funs T N) c label e with
    | error s => rw [hr] at h; cases h
    | ok e1 =>
      rw [hr] at h
      exact resumes_names hR (k := k) (e := e1) h (resume_names I funs hR hr)

/-- **The next entry.** -/
theorem feed_sim (hR : Reads P c T N) {m : ℕ} {d : Gen.Tool Value} (hd : turns (host I funs T N) c label stops inp m = .ok d) (hq : Quiet d.enf) (hn : d.enf.names = T.names)
    {e : Enf} (he : Gen.resumes (host I funs T N) c label (stops d.begun) d.enf = .ok e)
    {ts : ℕ} {evs : Cmds} (hinp : inp d.begun = entry ts evs) {time : U64} (ht : u64Of ts = ok time) :
    FeedRes I funs c T N label stops inp ⟨d.enf, d.begun + 1, d.outs⟩ [] (tool.Tool.feed Rows I (mk T N e) funs time evs) := by
  have hne := resumes_names I funs hR he hn
  have h0 : ∀ y, outcome (enforcer.Enforcer.begin valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows logEvent e time evs) = y →
      (Gen.resumes (host I funs T N) c label (stops d.begun) d.enf >>= fun enf => outcome (Gen.begin (host I funs T N) enf (inp d.begun))) = y := by
    intro y hy
    rw [he, hinp]
    show outcome (Gen.begin (host I funs T N) e (entry ts evs)) = y
    rw [gen_begin, ht, bind_ok]; exact hy
  have hE : Early I funs c T N label stops inp d.begun (m + 1) := by
    intro m' hm' d2 h2 hq2
    obtain ⟨d3, h3, h4⟩ := turns_before hd m' (by omega)
    cases h2.symm.trans h3; exact h4
  unfold tool.Tool.feed
  obtain ⟨q, hb⟩ := begin_agree (T := T) (N := N) e time evs
  rw [hb]
  rcases HostMono.res_cases (enforcer.Enforcer.begin valueKey value.Value.Insts.Enfflash_coreLoadConstant Rows logEvent e time evs) with
    ⟨⟨r, e2⟩, h⟩ | ⟨x, h⟩ | h
  · have hn2 : e2.names = T.names := ((begin_rest _ _ _ _ _ _ _).eq_ok h).trans hne
    rw [h, bind_ok]
    cases r with
    | Ok u =>
      have hturn : turns (host I funs T N) c label stops inp (m + 1) = .ok ⟨e2, d.begun + 1, d.outs⟩ := by
        rw [turns, hd]; dsimp only; unfold turn
        rw [outcome_ok (step_quiet _ _ _ _ _ hq)]; dsimp only; rw [h0 _ (outcome_ok h)]
      rw [uncurry_apply_pair]; dsimp only
      rw [bind_ok, uncurry_apply_pair]
      dsimp only
      rcases loop_sim I funs _ (m + 1) ⟨e2, d.begun + 1, d.outs⟩ (alloc.vec.Vec.new _) (fun t ht => by
        show _ ≤ (match e2.now with | some t => t.val | none => 0)
        have ht : e2.now = some t := ht
        rw [ht]; exact Nat.sub_le _ _) hturn (Nat.succ_pos _) hE hn2 with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    | Err r =>
      have hturn : turns (host I funs T N) c label stops inp (m + 1) = .error (.refused d.begun r) := by
        rw [turns, hd]; dsimp only; unfold turn
        rw [outcome_ok (step_quiet _ _ _ _ _ hq)]; dsimp only; rw [h0 _ (outcome_ok h)]
      rw [uncurry_apply_pair]; dsimp only
      rw [bind_ok]
      exact .inr (.inl ⟨rfl, m + 1, r, hE, hturn⟩)
  · have hturn : turns (host I funs T N) c label stops inp (m + 1) = .error (.failed (some x)) := by
      rw [turns, hd]; dsimp only; unfold turn
      rw [outcome_ok (step_quiet _ _ _ _ _ hq)]; dsimp only; rw [h0 _ (outcome_fail h)]
    rw [h]; simp only [bind_fail]
    exact .inr (.inr (.inl ⟨x, rfl, .inr ⟨m + 1, hE, hturn⟩⟩))
  · have hturn : turns (host I funs T N) c label stops inp (m + 1) = .error (.failed none) := by
      rw [turns, hd]; dsimp only; unfold turn
      rw [outcome_ok (step_quiet _ _ _ _ _ hq)]; dsimp only; rw [h0 _ (outcome_div h)]
    rw [h]; simp only [bind_div]
    exact .inr (.inr (.inr (.inl ⟨rfl, m + 1, hE, hturn⟩)))

end

end EnfflashVerified.New
