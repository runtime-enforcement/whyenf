/-
  **The two theorems of the statement**: `enforces : Enforces` and `keepsRunning : KeepsRunning`. The runs of the statement
  are those of the loop (`Run.lean`, `Cut.lean`), and the policy is the compiler's formula (`Bridge`).
-/
import Proof.New.Cut
import Proof.New.Bridge.Arity

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result enfflash_core EnfflashCore
open Named (utf8 Same bytes IsEvent)
open value (Value)
open Bridge (Accepted IsEv undb FitsEv ofTrace arityOf pro)
open Classical

/-! ## The functions -/

theorem meaning_eq (M : EnfflashVerified.Meaning) (ar : String → ℕ) : meaning ar M.fn M.agg = Bridge.gen M ar := by
  have e : ∀ op : Efc.Core.Operator, opName op = Bridge.opName op := by rintro (a | s) <;> [cases a; skip] <;> rfl
  unfold meaning Bridge.gen
  simp only [str_eq, e]

/-! ## The program -/

/-- What the compiler writes, the tool reads. -/
theorem reads_of {py : Option String} {fs : Bool} {s : Efc.Sig} {f : Efc.F String Unit} {c : Efc.Core.Compiled} (h : Efc.Compiles py fs s f c)
    {P : EnfflashVerified.Program} (h1 : P.1.val = bytes c.program) (h2 : P.2.val = bytes c.tables) :
    ∃ T N, Reads P c T N ∧ Same T c ∧ NamesOf T N := by
  obtain ⟨l, -, hchk⟩ := Gen.compiles_checked.1 h
  obtain ⟨rfl, -, hck1, hck2, hck3, -, hck5⟩ := Gen.checked_ok hchk
  obtain ⟨v, T, hv, ht, hs⟩ := Gen.Bytes.load_tables hck1 hck2 hck3 rfl hck5
  obtain rfl : P.2 = v := Result.ok_injective ((vecOf_eq h2).symm.trans hv)
  obtain ⟨N, hN, hn⟩ := names_tot T
  exact ⟨T, N, ⟨h1, h2, by rw [deref_slice]; exact ht, hN⟩, hs, hn⟩

/-! ## What both theorems use -/

/-- The assumptions, for the loop. -/
structure Ctx {F : Type} (I : tool.Funs F) (funs : F) (sg : EnfflashVerified.Sig) (φ : MFOTL) (P : EnfflashVerified.Program) (M : EnfflashVerified.Meaning)
    (py : Option String) (fs : Bool) (s : Efc.Sig) (f : Efc.F String Unit) (c : Efc.Core.Compiled) (T : load.Tables) (N : tool.Names)
    (E : Finset (String × ℕ)) (φ' : EnfflashVerified.UFormula (Bridge.voc M (arityOf s) E)) : Prop where
  acc : Accepted py fs sg φ s f c
  reads : Reads P c T N
  same : Same T c
  names : NamesOf T N
  events : ∀ n k, IsEvent s n k → (n, k) ∈ E
  formula : Gen.formula (Bridge.meaning M s) E f = some φ'
  closed : φ'.fv = ∅
  enforced : Enforced (Bridge.meaning M s) E (host I funs T N) s c φ'

theorem ctx_of {F : Type} {I : tool.Funs F} {funs : F} {sg : EnfflashVerified.Sig} {φ : MFOTL} {P : EnfflashVerified.Program} {M : EnfflashVerified.Meaning}
    {py : Option String} {fs : Bool} (hc : CompilesTo py fs sg φ P) (hM : M.Ok) (hF : EnfflashVerified.Funs.Give I funs M) :
    ∃ s f c T N E φ', Ctx I funs sg φ P M py fs s f c T N E φ' := by
  obtain ⟨Q, hQ, h1, h2⟩ := hc
  obtain ⟨s, f, c, h, rfl⟩ := Bridge.accepted hQ
  obtain ⟨T, N, hR, hS, hN⟩ := reads_of h.compiles h1 h2
  obtain ⟨hok, hgeq⟩ := Bridge.Accepted.meaning h hM
  obtain ⟨E, hE, φ', hφ, hcl, num, hnum, hall⟩ := Gen.enforces_upto h.compiles hok constsOk hgeq
  refine ⟨s, f, c, T, N, E, φ', h, hR, hS, hN, hE, hφ, hcl, hall _ ?_ (host_ok I funs T N)⟩
  have := byName_behaves (fn := M.fn) (agg := M.agg) ⟨hF.call, hF.aggregate⟩ (arityOf s) hS hN hnum
  rwa [meaning_eq] at this

section
variable {F : Type} {I : tool.Funs F} {funs : F} {sg : EnfflashVerified.Sig} {φ : MFOTL} {P : EnfflashVerified.Program} {M : EnfflashVerified.Meaning}
  {py : Option String} {fs : Bool} {s : Efc.Sig} {f : Efc.F String Unit} {c : Efc.Core.Compiled} {T : load.Tables} {N : tool.Names}
  {E : Finset (String × ℕ)} {φ' : EnfflashVerified.UFormula (Bridge.voc M (arityOf s) E)} (K : Ctx I funs sg φ P M py fs s f c T N E φ')
include K

/-! ## The events of the output -/

/-- The name of a command. -/
theorem Ctx.name {n : String} {i : ℕ} (h : c.names[i]? = some n) : (T.names.val.getD i (alloc.vec.Vec.new U8)).val = utf8 n := by
  have e := congrArg (·[i]?) K.same.names
  simp only [List.getElem?_map, h, Option.map_some] at e
  obtain ⟨v, hv, h2⟩ := Option.map_eq_some_iff.1 e
  rw [List.getD_eq_getElem?_getD, hv]; exact h2

/-- The events of the commands. -/
theorem Ctx.undb_named {A : Set (Bridge.voc M (arityOf s) E).ℰ} {xs : alloc.vec.Vec (U32 × Gen.Row Value)}
    (h : Gen.Commands (Bridge.meaning M s) E c A xs) : undb (Gen.named (Bridge.meaning M s) E c xs) = {e | e ∈ nm T xs} := by
  ext e
  constructor
  · rintro ⟨ev, ⟨x, hx, h1, h2⟩, h3, h4⟩
    exact List.mem_map.2 ⟨x, hx, Prod.ext (alloc.vec.Vec.ext _ _ ((K.name h1).trans h3.symm)) (alloc.vec.Vec.ext _ _ (h2.symm.trans h4.symm))⟩
  · intro he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨ev, ⟨h1, h2⟩, -⟩ := h x hx
    exact ⟨ev, ⟨x, hx, h1, h2⟩, K.name h1, h2.symm⟩

/-- The events of an entry. -/
theorem Ctx.undb_dbAt {log : ℕ → EnfflashVerified.Entry} {n : ℕ} (hn : n < 2 ^ 63) (ht : EnfflashVerified.timeAt log n < 2 ^ 63) :
    undb (Gen.dbAt (Bridge.meaning M s) E s (inp log) n) = seen sg log n := by
  have hint : ∀ {k : ℕ}, k < 2 ^ 63 → ∀ x : I64, x.val = k → (Vals.of (.int k) : Value) = .Int x := by
    intro k hk x hx
    obtain ⟨i, hi, hi'⟩ := Bridge.of_int hk
    rw [hi, IScalar.eq_of_val_eq (hi'.trans hx.symm)]
  have hstr : ∀ {m}, m = "tp" ∨ m = "ts" ∨ m = "tick" → (EnfflashVerified.str m).val = utf8 m := fun h => Bridge.str_val (Bridge.fits_builtin h)
  ext e
  constructor
  · rintro ⟨ev, ⟨hev, h1⟩, h2, h3⟩
    rcases h1 with h1 | h1
    · left
      obtain ⟨x, hx, h4⟩ := List.mem_map.1 h1
      simp only [Prod.mk.injEq] at h4
      have : x = e := Prod.ext (alloc.vec.Vec.ext _ _ (h4.1.trans h2.symm)) (alloc.vec.Vec.ext _ _ (h4.2.trans h3.symm))
      subst this
      refine ⟨hx, (Bridge.has_name K.acc h2).2 ?_⟩
      rw [h3, show ev.args.length = ev.e.1.2 from ev.arity]; exact hev
    · right
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
      rcases h1 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · obtain ⟨i, hi, hi'⟩ := Bridge.of_int hn
        exact ⟨i, by rw [h3, h5, hi], .inl ⟨alloc.vec.Vec.ext _ _ (by rw [h2, h4, hstr (.inl rfl)]), hi'⟩⟩
      · obtain ⟨i, hi, hi'⟩ := Bridge.of_int ht
        exact ⟨i, by rw [h3, h5, ← hi]; rfl, .inr ⟨alloc.vec.Vec.ext _ _ (by rw [h2, h4, hstr (.inr (.inl rfl))]), hi'⟩⟩
  · have mk : ∀ {m : String}, e.1.val = utf8 m → IsEvent s m e.2.val.length →
        ((utf8 m, e.2.val) ∈ (inp log n).events ∨ (m, e.2.val) ∈ [("tp", [(Vals.of (.int n) : Value)]), ("ts", [Vals.of (.int (Gen.timeAt (inp log) n))])]) →
        e ∈ undb (Gen.dbAt (Bridge.meaning M s) E s (inp log) n) := fun {m} h1 h2 h3 =>
      ⟨⟨⟨(m, e.2.val.length), K.events _ _ h2⟩, e.2.val, rfl⟩, ⟨h2, h3⟩, h1, rfl⟩
    rintro (⟨h1, h2⟩ | ⟨x, hx, h1⟩)
    · obtain ⟨m, h3, h4⟩ := (Bridge.has_iff K.acc).1 h2
      have h5 : e.1.val = utf8 m := by rw [h3]; exact Bridge.str_val (Bridge.isEvent_fits K.acc h4)
      exact mk h5 h4 (.inl (List.mem_map.2 ⟨e, h1, Prod.ext h5 rfl⟩))
    · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine mk (m := "tp") (by rw [h1, hstr (.inl rfl)]) (.inr (by rw [hx]; simp)) (.inr ?_)
        rw [hx, ← hint hn x (by exact_mod_cast h2)]; simp
      · refine mk (m := "ts") (by rw [h1, hstr (.inr (.inl rfl))]) (.inr (by rw [hx]; simp)) (.inr ?_)
        rw [hx, ← hint ht x (by exact_mod_cast h2)]; simp only [List.mem_cons]; exact .inr (.inl rfl)

/-- A time-point of the output, of the loop and of the statement. -/
theorem Ctx.point {log : ℕ → EnfflashVerified.Entry} {x : ℕ × enforcer.Out (Gen.Row Value)} (hn : x.1 < 2 ^ 63) (ht : EnfflashVerified.timeAt log x.1 < 2 ^ 63)
    {A B : Set (Bridge.voc M (arityOf s) E).ℰ} (hA : Gen.Commands (Bridge.meaning M s) E c A x.2.cause)
    (hB : Gen.Commands (Bridge.meaning M s) E c B x.2.suppress) :
    (point sg T log x).time = x.2.time.val ∧ (point sg T log x).events =
      undb (((if x.2.proactive then ∅ else Gen.dbAt (Bridge.meaning M s) E s (inp log) x.1) \ Gen.named (Bridge.meaning M s) E c x.2.suppress) ∪
        Gen.named (Bridge.meaning M s) E c x.2.cause) := by
  have hu : ∀ D S C : Paper.DB (Bridge.voc M (arityOf s) E).toSignature, undb ((D \ S) ∪ C) = {e | (e ∈ undb D ∧ e ∉ undb S) ∨ e ∈ undb C} := by
    intro D S C
    ext e
    constructor
    · rintro ⟨ev, ⟨h1, h2⟩ | h1, h3⟩
      · exact .inl ⟨⟨ev, h1, h3⟩, fun ⟨ev', h4, h5⟩ => h2 (IsEv.inj h3 h5 ▸ h4)⟩
      · exact .inr ⟨ev, h1, h3⟩
    · rintro (⟨⟨ev, h1, h3⟩, h2⟩ | ⟨ev, h1, h3⟩)
      · exact ⟨ev, .inl ⟨h1, fun h4 => h2 ⟨ev, h4, h3⟩⟩, h3⟩
      · exact ⟨ev, .inr h1, h3⟩
  rw [hu, K.undb_named hA, K.undb_named hB]
  unfold New.point
  split
  · refine ⟨rfl, ?_⟩
    ext e
    have : e ∉ undb (∅ : Paper.DB (Bridge.voc M (arityOf s) E).toSignature) := fun ⟨_, h, _⟩ => h
    simp [Point.events, this]
  · refine ⟨rfl, ?_⟩
    rw [K.undb_dbAt hn ht]; rfl

/-- What the signature allows. -/
theorem Ctx.allowed {ok : Efc.Enftype → Bool} {xs : alloc.vec.Vec (U32 × Gen.Row Value)}
    (hok : ∀ p : Efc.Pred, ok p.enftype = true → p.enftype.isCausable = true ∨ p.enftype.isSuppressable = true)
    (h : Gen.Commands (Bridge.meaning M s) E c (Gen.allowed (Bridge.meaning M s) E s ok ∩ Gen.Exact (Bridge.meaning M s) E s) xs) :
    ∀ e ∈ nm T xs, ∃ p : Efc.Pred, ok p.enftype = true ∧ ∃ d ∈ sg.events, EnfflashVerified.str d.event = e.1 ∧ d.arity = e.2.val.length ∧
      d.causable = p.enftype.isCausable ∧ d.suppressable = p.enftype.isSuppressable := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  obtain ⟨ev, ⟨h1, h2⟩, ⟨p, hp, hpo⟩, h3⟩ := h x hx
  obtain ⟨d, hd, h4, h5, h6, h7⟩ := Bridge.decl_of K.acc hp (List.mem_of_getElem? h1) (hok p hpo)
  refine ⟨p, hpo, d, hd, alloc.vec.Vec.ext _ _ ?_, ?_, h6, h7⟩
  · rw [Bridge.str_val (K.acc.fits d hd), h4]; exact (K.name h1).symm
  · rw [h5, ← h3 p hp]
    exact ev.arity.symm.trans (congrArg List.length h2)

end

/-- The proactive steps are in order. -/
theorem inserted_times {log : ℕ → EnfflashVerified.Entry} {n : ℕ} {outs : List (ℕ × enforcer.Out (Gen.Row Value))}
    (h : outs.map Gen.stamp = (List.range n).flatMap (Gen.due (inp log))) (sg : EnfflashVerified.Sig) (T : load.Tables) :
    ((outOf sg T log outs).filter (·.inserted)).Pairwise (·.time < ·.time) := by
  have h1 : (outs.filter (·.2.proactive)).map (·.2.time.val) = (List.range n).flatMap (pro (EnfflashVerified.timeAt log)) := by
    have e := congrArg (fun l : List (ℕ × Bool × ℕ) => (l.filter (·.2.1)).map (·.2.2)) h
    simp only [List.filter_map, List.map_map, List.filter_flatMap, List.map_flatMap] at e
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    · refine List.flatMap_congr fun m _ => ?_
      unfold Gen.due pro
      rw [List.filter_append, List.map_append]
      have : ∀ (b : Prop) [Decidable b] (t : ℕ), ((if b then [] else [(m, false, t)] : List (ℕ × Bool × ℕ)).filter (·.2.1)).map (·.2.2) = [] := by
        intro b _ t; split <;> simp
      rw [this, List.append_nil]
      split
      · rfl
      · rw [List.filter_map, List.map_map]
        rw [List.filter_eq_self.2 (by simp)]
        exact List.map_id _
  have h2 := (Bridge.pro_pairwise (EnfflashVerified.timeAt_mono log) n).1
  rw [← h1, List.pairwise_map] at h2
  unfold outOf
  rw [List.filter_map, List.pairwise_map]
  have hs : ((outs.filter fun x => !x.2.proactive || x.2.inserted).filter ((fun p : Point => p.inserted) ∘ point sg T log)).Sublist
      (outs.filter (·.2.proactive)) := by
    rw [List.filter_filter]
    refine List.monotone_filter_right _ fun x hx => ?_
    simp only [Function.comp_apply, Bool.and_eq_true] at hx
    unfold point at hx
    split at hx
    · assumption
    · exact absurd hx.1 (by simp)
  refine (h2.sublist hs).imp fun {a b} hab => ?_
  have ht : ∀ x : ℕ × enforcer.Out (Gen.Row Value), (point sg T log x).time = x.2.time.val := fun x => by unfold point; split <;> rfl
  rw [ht, ht]; exact hab

/-! ## The theorems -/

/-- **1. The output satisfies the policy.** -/
theorem enforces : Enforces := by
  intro py fs sg φ P M F I funs log ⟨hc, hM, hF, hprog⟩
  obtain ⟨s, f, c, T, N, E, φ', K⟩ := ctx_of hc hM hF
  obtain ⟨C, σ', hsat, hknown, hrun⟩ := core_enforces (sg := sg) K.reads K.enforced hprog
  have hlen : σ'.length = ⊤ := (hsat 0).1
  have hfit : ∀ i, ∀ ev ∈ σ'.D i, FitsEv ev := fun i ev hev =>
    Bridge.Accepted.fitsEv K.acc ((hknown i ev hev).imp (fun ⟨_, h⟩ => h.1) fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩)
  obtain ⟨hcl, hφ⟩ := Bridge.Accepted.trace K.acc K.formula K.closed hlen hfit hsat
  refine ⟨hcl, ofTrace σ' hlen, hφ, fun label stops n t out h => ?_⟩
  obtain ⟨hnC, hn, htime, d, hbegun, hcor, rfl, hst⟩ := hrun label stops n t out h
  have hentry : ∀ x ∈ d.outs, x.1 < n := fun x hx => by
    have : Gen.stamp x ∈ (List.range n).flatMap (Gen.due (inp (upto log C))) := hst ▸ List.mem_map_of_mem hx
    obtain ⟨m, hm, h2⟩ := List.mem_flatMap.1 this
    have : (Gen.stamp x).1 = m := by
      unfold Gen.due at h2
      rcases List.mem_append.1 h2 with h2 | h2
      · split at h2
        · cases h2
        · obtain ⟨a, -, ha⟩ := List.mem_map.1 h2; rw [← ha]
      · split at h2
        · cases h2
        · rw [List.mem_singleton.1 h2]
    exact (show x.1 = m from this) ▸ List.mem_range.1 hm
  refine ⟨fun i p hp => ?_, fun p hp => ?_, inserted_times hst sg T, fun m hm e he hd => ?_⟩
  · unfold outOf at hp
    rw [List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have hxm := List.mem_of_mem_filter (List.mem_of_getElem? hx)
    obtain ⟨hA, hB⟩ := hcor.allowed x hxm
    obtain ⟨h1, h2⟩ := K.point (log := upto log C) ((hentry x hxm).trans hn) (htime _ (hentry x hxm)) hA hB
    have h3 := hcor.output i _ (by unfold Gen.points; rw [List.getElem?_map, hx]; rfl)
    constructor
    · rw [h1]; show σ'.τ i = _; unfold Paper.Trace.τ; rw [h3]; rfl
    · rw [h2]; show undb (σ'.D i) = _; unfold Paper.Trace.D; rw [h3]; rfl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hA, hB⟩ := hcor.allowed x (List.mem_of_mem_filter hx)
    constructor
    · intro e he
      have he : e ∈ nm T x.2.cause := by unfold point at he; split at he <;> exact he
      obtain ⟨q, hq, d, hd, h1, h2, h3, -⟩ := K.allowed (fun _ h => .inl h) hA e he
      exact ⟨d, hd, h1, h2, h3.trans hq⟩
    · intro e he
      have he : e ∈ nm T x.2.suppress := by
        unfold point at he; split at he
        · cases he
        · exact he
      obtain ⟨q, hq, d, hd, h1, h2, -, h3⟩ := K.allowed (fun _ h => .inr h) hB e he
      exact ⟨d, hd, h1, h2, h3.trans hq⟩
  · obtain ⟨a, h1, h2⟩ := Bridge.declared_name K.acc hd
    by_contra hne
    refine hcor.right m (hbegun ▸ hm) ⟨a, e.2.val, ?_, fun h3 => hne ((Bridge.has_name K.acc h1).2 h3), .inl h2⟩
    unfold inp; rw [upto_lt log (hm.trans_le hnC)]
    exact List.mem_map.2 ⟨e, he, Prod.ext h1 rfl⟩

/-- **2. The tool does not stop without a reason.** -/
theorem keepsRunning : KeepsRunning := by
  intro py fs sg φ P M F I funs log ⟨hc, hM, hF, hprog⟩ label stops
  obtain ⟨s, f, c, T, N, E, φ', K⟩ := ctx_of hc hM hF
  refine ⟨core_starts K.reads K.enforced label stops, fun n t out h => ?_⟩
  have hrep := byName_reports (I := I) (funs := funs) K.same K.names hF.ends
  have e : {e | (∃ f args, I.call funs f args = .fail e) ∨ (∃ op m rows, I.aggregate funs op m rows = .fail e) ∨ EnfflashCore.Stop e} =
      {e | (∃ f args, I.call funs f args = .fail e) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail e} ∪ {e | EnfflashCore.Stop e} := by
    ext e; simp only [Set.mem_union, Set.mem_setOf_eq, or_assoc]
  rw [e] at hrep
  rcases core_runs K.reads K.same K.enforced hrep h with h1 | ⟨h1, a, args, h2, h3, -⟩ | ⟨h1, x, h2, h3⟩ | h1 | ⟨x, h1, h2⟩
  · exact .inl h1
  · obtain ⟨e, he, h4⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at h4
    refine .inr (.inl ⟨h1, e, he, fun h5 => h3 ?_⟩)
    rw [← h4.2]; exact (Bridge.has_name K.acc h4.1).1 h5
  · exact .inr (.inr (.inl ⟨h1, x, h3, h2⟩))
  · exact .inr (.inr (.inr (.inl h1)))
  · refine .inr (.inr (.inr (.inr ?_)))
    cases x <;> first | exact .inl h2 | exact .inr h2 | exact h1.elim

end EnfflashVerified.New
#print axioms EnfflashVerified.New.enforces
#print axioms EnfflashVerified.New.keepsRunning
