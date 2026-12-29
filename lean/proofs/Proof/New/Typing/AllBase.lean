/-
  **`Enf.aux` and `replay`, all operators.** The parts of `aux` for EVENTUALLY, ALWAYS, NEXT and EXISTS as functions of one solution:
  each is the function that `replay` applies (`evCls`, `nextCls`, `quantCls`).
-/
import Proof.New.Typing.RuleClauses
open Efc Efc.Enf

namespace AuxAll
open AuxRules
variable {cc : CC}
variable {ctx : Ctx} {m : LetMap}

/-- The context with other held lets. -/
abbrev At (ctx : Ctx) (hl : List LetD) : Ctx := { ctx with held := hl }

theorem quantCls_at {hl} : quantCls (At ctx hl) m = quantCls ctx m := rfl
theorem heldOk_at {hl} : heldOk (At ctx hl) m = heldOk ctx m := rfl

/-! ## No deferred suppression (`Effect.fvs` fails on it) -/

def evS : Effect → Bool | .evSup .. => true | _ => false
def Quiet (cs : List Clause) : Prop := ∀ cl ∈ cs, ∀ ef ∈ cl.effects, evS ef = false

theorem Quiet.fix {cs} (h : Quiet cs) : Quiet (fixC m cs) := by
  intro cl hc ef he
  simp only [fixC, fixSols, List.map_cons, List.map_nil, List.head!_cons, List.mem_map] at hc
  obtain ⟨c, hc', rfl⟩ := hc
  obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
  have := h c hc' e he'
  cases e <;> first | rfl | simp [evS] at this

theorem Quiet.filter {cs f} (h : Quiet cs) : Quiet (filterCls f cs) := by
  intro cl hc
  obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
  exact h c hc'

theorem Quiet.label {cs} {s : String} (h : Quiet cs) : Quiet (cs.map fun cl => { cl with labels := s :: cl.labels }) := by
  intro cl hc
  obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
  exact h c hc'

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ bs, l.mapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨bs, hbs⟩ := mapM_ok (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: bs, by rw [List.mapM_cons, hb, hbs]; rfl⟩

theorem bind_ok {α β ε : Type} {x : Except ε α} {k : α → Except ε β} (h : ∃ a, x = .ok a) (hk : ∀ a, ∃ b, k a = .ok b) :
    ∃ b, (x >>= k) = .ok b := by
  obtain ⟨a, rfl⟩ := h; exact hk a

theorem Quiet.fvs {cs} (h : Quiet cs) {cl} (hc : cl ∈ cs) : ∃ vs, Effect.fvs cl.effects = .ok vs := by
  unfold Effect.fvs
  refine bind_ok (mapM_ok fun e he => ?_) fun _ => ⟨_, rfl⟩
  have := h cl hc e he
  cases e <;> first | exact ⟨_, rfl⟩ | simp [evS] at this

/-! ## EXISTS when suppressing -/

theorem quant_foldr {p : Bool} : ∀ (vars : List TVar) (t : Trigger),
    (∃ t', vars.foldr (quantStep ctx m p) (some t) = some t' ∧ normalizeTrigger ctx m (some vars) t p = .possible [t']) ∨
      vars.foldr (quantStep ctx m p) (some t) = none ∧ ∃ e, normalizeTrigger ctx m (some vars) t p = .impossible e
  | [], t => .inl ⟨t, rfl, rfl⟩
  | x :: vars, t => by
    have key : normalizeTrigger ctx m (some (x :: vars)) t p = match normalizeTrigger ctx m (some vars) t p with
      | .possible [t] =>
        if hasQuant t.filter || t.guards.any (·.any hasQuant) then .impossible (.rule "quantified trigger") else
        match pullGuard ctx m x p t with
        | none => .impossible (.rule "not guarded")
        | some t => .possible [t]
      | other => other := rfl
    rw [key, List.foldr_cons]
    rcases quant_foldr (p := p) vars t with ⟨t', h1, h2⟩ | ⟨h1, e, h2⟩
    · rw [h1, h2]
      simp only [quantStep, Option.bind_some]
      split
      · exact .inr ⟨rfl, _, rfl⟩
      · cases h : pullGuard ctx m x p t' with
        | none => exact .inr ⟨rfl, _, rfl⟩
        | some t2 => exact .inl ⟨t2, rfl, rfl⟩
    · rw [h1, h2]; exact .inr ⟨rfl, e, rfl⟩

/-- What `quantClauses` makes of one clause. -/
def quantV (ctx : Ctx) (m : LetMap) (p : Bool) (x : TVar) (cl : Clause) : Except String (Verdict Clause) := do
  let vars ← Effect.fvs cl.effects
  match normalizeTrigger ctx m (some vars) cl.trigger p with
  | .possible [t] => pure (Verdict.possible [{ cl with trigger := guardOwn ctx m p x t }])
  | .impossible e => pure (.impossible e)
  | _ => throw "Match_failure: normalize_trigger"

theorem quantClauses_eq {p x sols} : quantClauses ctx m p x sols = (do
    let vs ← sols.mapM fun s => do
      let cvs ← s.1.mapM (quantV ctx m p x)
      pure (match Verdict.all cvs with
        | .possible cls => Verdict.possible [(cls.flatten, s.2)]
        | .impossible e => .impossible e)
    return Verdict.disjs vs) := rfl

theorem quant_clause {p x} {cl : Clause} (h : ∃ vs, Effect.fvs cl.effects = .ok vs) :
    (∃ c, quantCls ctx m p x [cl] = some [c] ∧ quantV ctx m p x cl = .ok (.possible [c])) ∨
      quantCls ctx m p x [cl] = none ∧ ∃ e, quantV ctx m p x cl = .ok (.impossible e) := by
  obtain ⟨vs, h⟩ := h
  unfold quantV quantCls
  rw [List.mapM_cons, h]
  simp only [bind, Except.bind]
  rcases quant_foldr (ctx := ctx) (m := m) (p := p) vs cl.trigger with ⟨t, h1, h2⟩ | ⟨h1, e, h2⟩
  · rw [h1, h2]; exact .inl ⟨_, rfl, rfl⟩
  · rw [h1, h2]; exact .inr ⟨rfl, e, rfl⟩

theorem optM_cons {α β : Type} {f : α → Option β} {a : α} {l : List α} :
    (a :: l).mapM f = ([a].mapM f).bind fun x => (l.mapM f).map (x ++ ·) := by
  rw [List.mapM_cons, List.mapM_cons]
  cases f a with
  | none => rfl
  | some b => cases l.mapM f <;> simp

theorem quantCls_cons {p x} {cl : Clause} {cs} : quantCls ctx m p x (cl :: cs) =
    (quantCls ctx m p x [cl]).bind fun a => (quantCls ctx m p x cs).map (a ++ ·) := by
  exact optM_cons

theorem quant_sol {p x} : ∀ {cs : List Clause}, (∀ cl ∈ cs, ∃ vs, Effect.fvs cl.effects = .ok vs) → ∃ cvs, cs.mapM (quantV ctx m p x) = .ok cvs ∧
    ((∃ cls ls, quantCls ctx m p x cs = some cls ∧ Verdict.all cvs = .possible ls ∧ ls.flatten = cls) ∨
      quantCls ctx m p x cs = none ∧ ∃ e, Verdict.all cvs = .impossible e)
  | [], _ => ⟨[], rfl, .inl ⟨[], [], rfl, rfl, rfl⟩⟩
  | cl :: cs, h => by
    obtain ⟨cvs, h1, h2⟩ := quant_sol (cs := cs) fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [quantCls_cons]
    rcases quant_clause (ctx := ctx) (m := m) (p := p) (x := x) (h cl (by simp)) with ⟨c, h3, h4⟩ | ⟨h3, e, h4⟩
    · refine ⟨_, by rw [List.mapM_cons, h4, h1]; rfl, ?_⟩
      rw [h3, Verdict.all]
      rcases h2 with ⟨cls, ls, h5, h6, h7⟩ | ⟨h5, e, h6⟩
      · rw [h5, h6]; exact .inl ⟨_, _, rfl, rfl, by simp [h7]⟩
      · rw [h5, h6]; exact .inr ⟨rfl, e, rfl⟩
    · refine ⟨_, by rw [List.mapM_cons, h4, h1]; rfl, ?_⟩
      rw [h3, Verdict.all]
      refine .inr ⟨rfl, ?_⟩
      cases Verdict.all cvs <;> exact ⟨_, rfl⟩

/-- **`quantClauses`**: the solutions whose clauses `quantCls` can guard, with those clauses. -/
theorem quant_in {p x} {sols : List Sol} (h : ∀ s ∈ sols, Quiet s.1) : ∃ v, quantClauses ctx m p x sols = .ok v ∧
    ∀ (cc : CC) cs d, In v cs d ↔ ∃ cs', In (.possible sols) cs' d ∧ quantCls ctx m p x cs' = some cs := by
  rw [quantClauses_eq]
  have key : ∀ {sols : List Sol}, (∀ s ∈ sols, Quiet s.1) → ∃ vs, (sols.mapM fun s => do
      let cvs ← s.1.mapM (quantV ctx m p x)
      pure (match Verdict.all cvs with
        | .possible cls => Verdict.possible [(cls.flatten, s.2)]
        | .impossible e => .impossible e) : Except String (List Sols)) = .ok vs ∧
      ∀ (cc : CC) cs d, (∃ w ∈ vs, In w cs d) ↔ ∃ s ∈ sols, CC.C s.2.1 ∧ s.2.2 = d ∧ quantCls ctx m p x s.1 = some cs := by
    intro sols
    induction sols with
    | nil => exact fun _ => ⟨[], rfl, fun cc cs d => by simp⟩
    | cons s sols ih =>
      intro h
      obtain ⟨vs, h1, h2⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
      obtain ⟨cvs, h3, h4⟩ := quant_sol (ctx := ctx) (m := m) (p := p) (x := x) (cs := s.1) fun cl hc => (h s (by simp)).fvs hc
      refine ⟨_, by rw [List.mapM_cons, h3, h1]; rfl, fun cc cs d => ?_⟩
      simp only [List.exists_mem_cons_iff, h2]
      refine or_congr ?_ Iff.rfl
      rcases h4 with ⟨cls, ls, h5, h6, h7⟩ | ⟨h5, e, h6⟩
      · subst h7
        rw [h5, h6]
        refine (in_single (cs := ls.flatten) (c := s.2.1) (d := s.2.2)).trans ?_
        exact ⟨fun ⟨k, a, b⟩ => ⟨k, b.symm, by rw [a]⟩, fun ⟨k, a, b⟩ => ⟨k, (Option.some.inj b).symm, a.symm⟩⟩
      · rw [h5, h6]
        exact ⟨fun h => (not_in_imp h).elim, fun h => by cases h.2.2⟩
  obtain ⟨vs, h1, h2⟩ := key h
  refine ⟨_, by rw [h1]; rfl, fun cc cs d => ?_⟩
  rw [in_disjs, h2]
  constructor
  · rintro ⟨⟨a, b, c⟩, h, hC, rfl, h'⟩; exact ⟨a, in_possible.2 ⟨b, h, hC⟩, h'⟩
  · rintro ⟨a, h, h'⟩
    obtain ⟨b, h, hC⟩ := in_possible.1 h
    exact ⟨_, h, hC, rfl, h'⟩

/-! ## EVENTUALLY, ALWAYS, NEXT: one function of each solution -/

theorem mapM_pure' {α β : Type} {f : α → Except String β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok (g a)) →
    l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_pure' (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

theorem filterMapM_pure {α β : Type} {f : α → Except String (Option β)} {g : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = .ok (g a)) :
    l.filterMapM f = .ok (l.filterMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMapM_cons, h a (by simp), ih fun x hx => h x (List.mem_cons_of_mem _ hx), List.filterMap_cons]
    cases g a <;> rfl

/-- The clauses of an EVENTUALLY (ALWAYS): what `replay` makes. -/
def evPart (i j : Interval) (held : Option Held) (c : Bool) (cs : List Clause) : Option (List Clause) :=
  (evCls j held c cs).bind fun cls => if i.hasZero || cls.any (!·.effects.isEmpty) then some cls else none

/-- One solution of a deferred effect, as `aux` writes it (`q`: the effects that it defers). -/
def evSol (i j : Interval) (held : Option Held) (q : List Effect → Bool) (s : List Clause × Constr × Deriv) :
    Except String (Option Sol) := do
  let cls ← s.1.mapM fun cl => do
    let trivial := cl.trigger.guards.isEmpty && match cl.trigger.filter.form with | .TT => true | _ => false
    if trivial && q cl.effects then
      pure (some { cl with effects := ← cl.effects.mapM (Effect.eventualize j held) })
    else pure none
  pure (match optAll cls with
    | some cls => if i.hasZero || cls.any (!·.effects.isEmpty) then some (cls, s.2) else none
    | none => none)

theorem simple_ev {j held} {es : List Effect} (h : es.all Effect.isSimple = true) : ∃ es', es.mapM (Effect.eventualize j held) = .ok es' :=
  mapM_ok fun e he => by
    have := List.all_eq_true.1 h e he
    cases e <;> first | exact ⟨_, rfl⟩ | simp [Effect.isSimple] at this

/-- What is deferred: any simple effect (`false`), or only causing (`true`). -/
def evQ (c : Bool) (es : List Effect) : Bool :=
  if c then es.all (fun | .cau .. => true | _ => false) else es.all Effect.isSimple

theorem evQ_simple {c es} (h : evQ c es = true) : es.all Effect.isSimple = true := by
  cases c
  · exact h
  · refine List.all_eq_true.2 fun e he => ?_
    have := List.all_eq_true.1 h e he
    cases e <;> first | rfl | simp at this

def triv (cl : Clause) : Bool := cl.trigger.guards.isEmpty && match cl.trigger.filter.form with | .TT => true | _ => false

def evOne (j : Interval) (held : Option Held) (c : Bool) (cl : Clause) : Option Clause :=
  if triv cl && evQ c cl.effects then
    match cl.effects.mapM (Effect.eventualize j held) with
    | .ok effects => some { cl with effects }
    | .error _ => none
  else none

theorem evCls_one {j held c cs} : evCls j held c cs = cs.mapM (evOne j held c) := rfl

theorem evSol_eq {i j held c s} : evSol i j held (evQ c) s = .ok ((evPart i j held c s.1).map (·, s.2)) := by
  have h1 : ∀ cl ∈ s.1, (if (triv cl && evQ c cl.effects) = true then (do
        pure (some { cl with effects := ← cl.effects.mapM (Effect.eventualize j held) }))
      else pure none : Except String (Option Clause)) = .ok (evOne j held c cl) := by
    intro cl _
    unfold evOne
    by_cases h : (triv cl && evQ c cl.effects) = true
    · rw [if_pos h, if_pos h]
      rw [Bool.and_eq_true] at h
      obtain ⟨es, he⟩ := simple_ev (j := j) (held := held) (evQ_simple h.2)
      rw [he]; rfl
    · rw [if_neg h, if_neg h]; rfl
  have h2 : optAll (s.1.map (evOne j held c)) = evCls j held c s.1 := by
    rw [evCls_one, optAll, List.mapM_map]; rfl
  unfold evPart
  rw [← h2]
  refine (congrArg (fun x : Except String (List (Option Clause)) => x >>= fun cls => pure (match optAll cls with
    | some cls => if i.hasZero || cls.any (!·.effects.isEmpty) then some (cls, s.2) else none
    | none => none)) (mapM_pure' h1)).trans ?_
  show Except.ok _ = _
  cases optAll (s.1.map (evOne j held c)) with
  | none => rfl
  | some cls => simp only [Option.bind_some]; split <;> rfl

theorem evSols_eq {i j held c} {sols : List Sol} : sols.filterMapM (evSol i j held (evQ c)) = .ok (sols.filterMap fun s => (evPart i j held c s.1).map (·, s.2)) :=
  filterMapM_pure fun _ _ => evSol_eq

/-- What a NEXT can defer. -/
def nextB (cl : Clause) : Bool :=
  let suppressed := cl.effects.filterMap fun | .sup r ts => some (mkF (.pred r ts)) | _ => none
  let trivial := match cl.trigger.filter.form with
    | .TT => true
    | _ => suppressed.contains cl.trigger.filter
  trivial && cl.effects.all Effect.isSimple && !(true && cl.effects.isEmpty) && !cl.effects.isEmpty

/-- One clause of a NEXT, as `nextClauses` writes it. -/
def nextC (is : List Interval) (cl : Clause) : Except String (Option Clause) :=
  if nextB cl then do
    pure (some { trigger := Trigger.make (mkF .TT), effects := ← cl.effects.mapM (Effect.nextize is), labels := cl.labels })
  else pure none

theorem nextC_ok {is cl} : ∃ o, nextC is cl = .ok o := by
  unfold nextC
  split
  · rename_i h
    simp only [nextB, Bool.and_eq_true] at h
    obtain ⟨es, he⟩ : ∃ es, cl.effects.mapM (Effect.nextize is) = .ok es := mapM_ok fun e he => by
      have := List.all_eq_true.1 h.1.1.2 e he
      cases e <;> first | exact ⟨_, rfl⟩ | simp [Effect.isSimple] at this
    rw [he]; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem nextSols_eq {is} {sols : List Sol} : nextClauses is true sols = .ok (sols.filterMap fun s => (nextCls is s.1).map (·, s.2)) := by
  have h : ∀ s : Sol, (do
      let cls ← s.1.mapM (nextC is)
      pure ((optAll cls).map (·, s.2)) : Except String (Option Sol)) = .ok ((nextCls is s.1).map (·, s.2)) := by
    intro s
    obtain ⟨os, hos⟩ := mapM_ok (l := s.1) (f := nextC is) fun _ _ => nextC_ok
    have : nextCls is s.1 = optAll os := by
      have e : nextClauses is true [(s.1, .TT, .leaf)] = .ok ([(s.1, Constr.TT, Deriv.leaf)].filterMap fun s => (optAll os).map (·, s.2)) :=
        filterMapM_pure fun a ha => by
          obtain rfl := List.mem_singleton.1 ha
          show (s.1.mapM (nextC is) >>= _) = _
          rw [hos]; rfl
      unfold nextCls
      rw [e]
      cases optAll os <;> rfl
    rw [hos, this]; rfl
  exact filterMapM_pure fun s _ => h s

/-- The solutions after such a function. -/
theorem in_filterMap {F : List Clause → Option (List Clause)} {sols : List Sol} {cs d} :
    In (.possible (sols.filterMap fun s => (F s.1).map (·, s.2))) cs d ↔ ∃ cs', In (.possible sols) cs' d ∧ F cs' = some cs := by
  simp only [in_possible, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨⟨a, b, e⟩, h, x, h1, rfl, h2⟩, hC⟩; cases h2; exact ⟨a, ⟨_, h, hC⟩, h1⟩
  · rintro ⟨a, ⟨c, h, hC⟩, h1⟩; exact ⟨c, ⟨_, h, _, h1, rfl, rfl⟩, hC⟩

end AuxAll
