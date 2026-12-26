/-
  **The run of the statement** (`run_start`, `run_step`): each entry is one of the loop of `Spec/Tool.lean`, and the
  time-points of the output are those that the loop gives.
-/
import Proof.New.Feed
import trusted.Spec.Tool

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore Gen
open Named (utf8 Same bytes outcome)
open value (Value)
open Classical

theorem str_eq (s : String) : EnfflashVerified.str s = vecIf (utf8 s) := by
  unfold EnfflashVerified.str vecIf
  have : s.toByteArray.data.toList.map (fun b => (UScalar.ofNatCore b.toNat b.toNat_lt : U8)) = utf8 s := rfl
  simp only [this]

theorem str_val {s : String} (h : (utf8 s).length ≤ Usize.max) : (EnfflashVerified.str s).val = utf8 s := by rw [str_eq, vecIf_val h]

theorem small {s : String} (h : (utf8 s).length < 100) : (utf8 s).length ≤ Usize.max := by scalar_tac

variable {F : Type} (I : tool.Funs F) (funs : F) (sg : EnfflashVerified.Sig) {P : alloc.vec.Vec U8 × alloc.vec.Vec U8} {c : Efc.Core.Compiled}
  {T : load.Tables} {N : tool.Names} (label : Bool) (stops : ℕ → ℕ) (log : ℕ → EnfflashVerified.Entry)

/-- The log, for the loop. -/
def inp (n : ℕ) : Gen.Entry Value := entry (log n).ts (log n).events

theorem timeAt_eq (n : ℕ) : Gen.timeAt (inp log) n = EnfflashVerified.timeAt log n := rfl

theorem isTick_iff (n : ℕ) : (inp log n).isTick ↔ (log n).isTick := by
  show (log n).events.val.map (fun x => (x.1.val, x.2.val)) = [(utf8 "tick", [])] ↔ (log n).events.val = _
  have hs : (EnfflashVerified.str "tick").val = utf8 "tick" := str_val (small (by decide))
  constructor
  · intro h
    obtain ⟨x, hx, hv⟩ := List.map_eq_singleton_iff.1 h
    rw [hx]
    simp only [Prod.mk.injEq] at hv
    congr 1
    exact Prod.ext (alloc.vec.Vec.ext _ _ (hv.1.trans hs.symm)) (alloc.vec.Vec.ext _ _ hv.2)
  · intro h
    rw [h, List.map_singleton, hs]; rfl

theorem restart_eq : ∀ (k : ℕ) (t : tool.Tool (Row Value)), EnfflashVerified.restart P label k t = restart P label k t
  | 0, _ => rfl
  | k + 1, t => by
    unfold EnfflashVerified.restart restart
    exact congrArg (Std.bind _) (funext fun s => congrArg (Std.bind _) (funext fun new => congrArg (Std.bind _) (funext fun t => restart_eq k t)))

variable (T) in
/-- The time-point of an output. -/
noncomputable def point (x : ℕ × enforcer.Out (Row Value)) : Point :=
  if x.2.proactive then ⟨true, x.2.time.val, ∅, nm T x.2.cause, []⟩
  else ⟨false, x.2.time.val, seen sg log x.1, nm T x.2.cause, nm T x.2.suppress⟩

variable (T) in
/-- The output of the statement for the outputs of the loop. -/
noncomputable def outOf (outs : List (ℕ × enforcer.Out (Row Value))) : List Point :=
  (outs.filter fun x => !x.2.proactive || x.2.inserted).map (point sg T log)

theorem outOf_append (a b : List (ℕ × enforcer.Out (Row Value))) : outOf sg T log (a ++ b) = outOf sg T log a ++ outOf sg T log b := by
  unfold outOf; rw [List.filter_append, List.map_append]

/-- **The output of an entry.** -/
theorem out_eq {n : ℕ} {os : List (enforcer.Out (Row Value))} {ins : List (U64 × Cmds)} {ca su : List (alloc.vec.Vec U8 × alloc.vec.Vec Value)}
    (h : Feeds T os ins ca su) (hdue : (os.map (n, ·)).map stamp = due (inp log) n) :
    (ins.map fun (x : U64 × Cmds) => (⟨true, x.1.val, ∅, x.2.val, []⟩ : Point)) ++
      (if (log n).isTick ∧ ca = [] ∧ su = [] then [] else [⟨false, EnfflashVerified.timeAt log n, seen sg log n, ca, su⟩]) =
    outOf sg T log (os.map (n, ·)) := by
  obtain ⟨ps, h1, h2, h3⟩ := h
  have hins : (ins.map fun (x : U64 × Cmds) => (⟨true, x.1.val, ∅, x.2.val, []⟩ : Point)) = outOf sg T log (ps.map (n, ·)) := by
    have e := congrArg (List.map fun y : U64 × List (alloc.vec.Vec U8 × alloc.vec.Vec Value) => (⟨true, y.1.val, ∅, y.2, []⟩ : Point)) h2
    rw [List.map_map, List.map_map] at e
    unfold outOf
    rw [List.filter_map, List.map_map]
    refine e.trans ?_
    have hf : ps.filter ((fun x : ℕ × enforcer.Out (Row Value) => !x.2.proactive || x.2.inserted) ∘ (n, ·)) = ps.filter (·.inserted) :=
      List.filter_congr fun p hp => by simp [h1 p hp]
    rw [hf]
    refine List.map_congr_left fun p hp => ?_
    have := h1 p (List.mem_of_mem_filter hp)
    simp [point, this]
  have hdueT : (n, false, Gen.timeAt (inp log) n) ∈ due (inp log) n ↔ ¬ (log n).isTick := by
    rw [← isTick_iff]
    unfold due
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · split at h
        · cases h
        · obtain ⟨a, -, ha⟩ := List.mem_map.1 h; simp at ha
      · split at h
        · cases h
        · assumption
    · intro h; right; rw [if_neg h]; exact List.mem_singleton.2 rfl
  rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨o, ho, rfl, rfl, rfl⟩
  · have ht : (log n).isTick := by
      by_contra ht
      have := hdueT.2 ht
      rw [← hdue, List.map_map] at this
      obtain ⟨p, hp, hs⟩ := List.mem_map.1 this
      have h4 := h1 p hp
      simp [stamp, h4] at hs
    rw [if_pos ⟨ht, rfl, rfl⟩, List.append_nil, hins]
  · have hmem : stamp (n, o) ∈ due (inp log) n := by rw [← hdue]; simp
    have hst : ¬ (log n).isTick ∧ o.time.val = Gen.timeAt (inp log) n := by
      unfold due at hmem
      rw [List.mem_append] at hmem
      rcases hmem with h | h
      · split at h
        · cases h
        · obtain ⟨a, -, ha⟩ := List.mem_map.1 h; simp [stamp, ho] at ha
      · split at h
        · cases h
        · rename_i ht
          have h := List.mem_singleton.1 h
          simp only [stamp, Prod.mk.injEq] at h
          exact ⟨fun h' => ht ((isTick_iff log n).2 h'), h.2.2⟩
    rw [if_neg (fun h => hst.1 h.1), hins, List.map_append, outOf_append]
    congr 1
    simp [outOf, point, ho, hst.2, timeAt_eq]

/-! ## The run -/

variable (c T N) in
/-- The outputs of the first `n` entries are complete. -/
def Stamps (n : ℕ) : Prop := ∀ m d, turns (host I funs T N) c label stops (inp log) m = .ok d → d.begun ≤ n → Quiet d.enf →
    d.outs.map stamp = (List.range d.begun).flatMap (due (inp log))

variable (c T N) in
/-- After `n` entries, the tool `t` with the output `out` is at the place `d` of the loop. -/
structure AtPlace (n : ℕ) (t : tool.Tool (Row Value)) (out : List Point) (m : ℕ) (d : Gen.Tool Value) : Prop where
  turns : turns (host I funs T N) c label stops (inp log) m = .ok d
  quiet : Quiet d.enf
  begun : d.begun = n
  names : d.enf.names = T.names
  tool : t = mk T N d.enf
  out : Stamps I funs c T N label stops log n → out = outOf sg T log d.outs

variable {label stops log}

theorem u64_eq (n : ℕ) : EnfflashVerified.u64 n = u64Of n := by
  unfold EnfflashVerified.u64 u64Of u64?
  by_cases h : n < 2 ^ 64
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; rfl

theorem accepted_eq {α : Type} (r : Result (Option α)) : EnfflashVerified.accepted r = accepted r := rfl

/-- **The start.** -/
theorem run_start (hR : Reads P c T N) :
    (∃ t out m d, run I funs sg P label stops log 0 = ok (some (t, out)) ∧ AtPlace I funs sg c T N label stops log 0 t out m d) ∨
    (∃ x, run I funs sg P label stops log 0 = .fail x ∧ turns (host I funs T N) c label stops (inp log) 0 = .error (.failed (some x))) ∨
    (run I funs sg P label stops log 0 = .div ∧ turns (host I funs T N) c label stops (inp log) 0 = .error (.failed none)) := by
  have e : run I funs sg P label stops log 0 = (do let t ← accepted (tool.Tool.start Rows P label); ok (some (t, []))) := by
    rw [run]; rfl
  rw [e, start_eq I funs hR]
  rcases HostMono.res_cases (Gen.start (host I funs T N) c label) with ⟨a, h⟩ | ⟨x, h⟩ | h
  · refine .inl ⟨mk T N a, [], 0, ⟨a, 0, []⟩, by rw [h, bind_ok, bind_ok], ?_, ?_, rfl, start_names I funs hR h, rfl, fun _ => rfl⟩
    · unfold turns; rw [outcome_ok h]
    · intro t ht
      have hn : a.now = none := by
        refine May.eq_ok (p := fun e : Enf => e.now = none) ?_ h
        unfold Gen.start
        refine (may_true _).bind fun ⟨p, en⟩ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => ?_
        exact new_now _ _ _ _ _ _ _
      have ht : a.now = some t := ht
      rw [hn] at ht; cases ht
  · refine .inr (.inl ⟨x, by rw [h]; simp only [bind_fail], ?_⟩)
    unfold turns; rw [outcome_fail h]
  · refine .inr (.inr ⟨by rw [h]; simp only [bind_div], ?_⟩)
    unfold turns; rw [outcome_div h]

/-- **One more entry.** -/
theorem run_step (hR : Reads P c T N) {n : ℕ} {t : tool.Tool (Row Value)} {out : List Point}
    {m : ℕ} {d : Gen.Tool Value} (hrun : run I funs sg P label stops log n = ok (some (t, out)))
    (h : AtPlace I funs sg c T N label stops log n t out m d) :
    (∃ t' out' m' d', run I funs sg P label stops log (n + 1) = ok (some (t', out')) ∧ AtPlace I funs sg c T N label stops log (n + 1) t' out' m' d') ∨
    (run I funs sg P label stops log (n + 1) = ok none ∧ ∃ m w, Early I funs c T N label stops (inp log) n m ∧ turns (host I funs T N) c label stops (inp log) m = .error (.refused n w)) ∨
    -- it stops while it is started again
    (∃ s, Gen.resumes (host I funs T N) c label (stops n) d.enf = .error s ∧ Early I funs c T N label stops (inp log) n (m + 1) ∧ turns (host I funs T N) c label stops (inp log) (m + 1) = .error s ∧
      (∀ x, s = .failed (some x) → run I funs sg P label stops log (n + 1) = .fail x) ∧ ∀ y, run I funs sg P label stops log (n + 1) ≠ ok y) ∨
    -- or later
    ((∃ t', EnfflashVerified.restart P label (stops n) t = ok t') ∧ ∃ x, run I funs sg P label stops log (n + 1) = .fail x ∧
      (Stop x ∨ ∃ m, Early I funs c T N label stops (inp log) n m ∧ turns (host I funs T N) c label stops (inp log) m = .error (.failed (some x)))) ∨
    (run I funs sg P label stops log (n + 1) = .div ∧ ∃ m, Early I funs c T N label stops (inp log) n m ∧ turns (host I funs T N) c label stops (inp log) m = .error (.failed none)) ∨
    -- an output without a name (this does not happen)
    ((∀ s, run I funs sg P label stops log (n + 1) ≠ ok s) ∧
      ∃ m d, turns (host I funs T N) c label stops (inp log) m = .ok d ∧ d.begun = n + 1 ∧ ∃ x ∈ d.outs, ¬ InTable T x.2) := by
  obtain ⟨hd, hq, hb, hn, rfl, ho⟩ := h
  subst hb
  have hr := restart_agree I funs hR label (stops d.begun) d.enf
  have e : run I funs sg P label stops log (d.begun + 1) = (do
      let t ← restart P label (stops d.begun) (mk T N d.enf)
      let time ← u64Of (log d.begun).ts
      let r ← tool.Tool.feed Rows I t funs time (log d.begun).events
      ok (r.map fun (t, inserted, cause, suppress) =>
        let p := if (log d.begun).isTick ∧ cause.val = [] ∧ suppress.val = [] then []
          else [⟨false, EnfflashVerified.timeAt log d.begun, seen sg log d.begun, cause.val, suppress.val⟩]
        (t, out ++ inserted.val.map (fun (time, cause) => ⟨true, time.val, ∅, cause.val, []⟩) ++ p))) := by
    rw [run, hrun, bind_ok]
    dsimp only
    rw [restart_eq]
    refine congrArg (Std.bind _) (funext fun t => ?_)
    rw [u64_eq]
    refine congrArg (Std.bind _) (funext fun time => ?_)
    exact congrArg (Std.bind _) (funext fun r => rfl)
  cases he : Gen.resumes (host I funs T N) c label (stops d.begun) d.enf with
  | error s =>
    refine .inr (.inr (.inl ⟨s, rfl, fun m' hm' d2 h2 _ => ?_, ?_, ?_, fun y hy => ?_⟩))
    · obtain ⟨d3, h3, h4⟩ := turns_before hd m' (by omega)
      cases h2.symm.trans h3; exact h4
    · rw [turns, hd]; dsimp only; unfold turn
      rw [outcome_ok (step_quiet _ _ _ _ _ hq)]; dsimp only; rw [he]; rfl
    · rintro x rfl
      rw [he] at hr
      have hr : restart P label (stops d.begun) (mk T N d.enf) = .fail x := hr
      rw [e, hr]; simp only [bind_fail]
    · rw [e] at hy
      rw [he] at hr
      cases s with
      | refused => exact hr
      | state => have hr : restart P label (stops d.begun) (mk T N d.enf) = .fail .panic := hr; rw [hr] at hy; simp at hy
      | failed w =>
        cases w with
        | none => have hr : restart P label (stops d.begun) (mk T N d.enf) = .div := hr; rw [hr] at hy; simp at hy
        | some x => have hr : restart P label (stops d.begun) (mk T N d.enf) = .fail x := hr; rw [hr] at hy; simp at hy
  | ok e' =>
    rw [he] at hr
    have hr : restart P label (stops d.begun) (mk T N d.enf) = ok (mk T N e') := hr
    have hr' : ∃ t', EnfflashVerified.restart P label (stops d.begun) (mk T N d.enf) = ok t' := ⟨_, (restart_eq label _ _).trans hr⟩
    rw [e, hr, bind_ok]
    rcases HostMono.res_cases (u64Of (log d.begun).ts) with ⟨time, ht⟩ | ⟨x, ht⟩ | ht
    · rw [ht, bind_ok]
      rcases feed_sim I funs hR hd hq hn he rfl ht with
        ⟨ins, ca, su, m', d', os, ins', h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, m', w, h2⟩ | ⟨x, h1, h2⟩ | ⟨h1, m', h2⟩ | ⟨h1, m', d', h2⟩
      · rw [h1, bind_ok]
        refine .inl ⟨_, _, m', d', rfl, h2, h3, h4, h5, rfl, fun hL => ?_⟩
        have hdue : (os.map (d.begun, ·)).map stamp = due (inp log) d.begun := by
          have e1 := hL m' d' h2 (by rw [h4]) h3
          rw [h6, h4, List.map_append, hL m d hd (Nat.le_succ _) hq, List.range_succ, List.flatMap_append, List.flatMap_singleton] at e1
          exact List.append_cancel_left e1
        have h7 : ins.val = ins' := h7
        have := out_eq sg log h8 hdue
        rw [h6, outOf_append, ← ho fun m d h h' => hL m d h (h'.trans (Nat.le_succ _))]
        show _ = _ ++ outOf sg T log (os.map (d.begun, ·))
        rw [← this, h7, ← List.append_assoc]
      · rw [h1, bind_ok]
        exact .inr (.inl ⟨rfl, m', w, h2⟩)
      · rw [h1]; simp only [bind_fail]
        exact .inr (.inr (.inr (.inl ⟨hr', x, rfl, h2⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨by rw [h1]; simp only [bind_div], m', h2⟩))))
      · refine .inr (.inr (.inr (.inr (.inr ⟨fun s hs => ?_, m', d', h2⟩))))
        rcases HostMono.res_cases (tool.Tool.feed Rows I (mk T N e') funs time (log d.begun).events) with ⟨b, h⟩ | ⟨x, h⟩ | h
        · exact h1 b h
        · rw [h] at hs; simp at hs
        · rw [h] at hs; simp at hs
    · rw [ht]; simp only [bind_fail]
      refine .inr (.inr (.inr (.inl ⟨hr', x, rfl, .inl ?_⟩)))
      rcases ret_iff.1 (ret_u64Of (log d.begun).ts) with ⟨a, ha, -⟩ | ⟨y, hy, hs⟩
      · rw [ht] at ha; simp at ha
      · rw [ht] at hy; cases Result.fail_injective hy; exact hs
    · exfalso
      rcases ret_iff.1 (ret_u64Of (log d.begun).ts) with ⟨a, ha, -⟩ | ⟨y, hy, hs⟩
      · rw [ht] at ha; simp at ha
      · rw [ht] at hy; simp at hy

end EnfflashVerified.New
