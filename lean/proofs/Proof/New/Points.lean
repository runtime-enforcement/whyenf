/-
  **The output of the statement and that of the loop** (`Sees.clauses`): the time-points of the output have the events that the
  loop gives, the signature allows the commands, and the inserted time-points are in order. This is the same for policies and for
  `.ef` files; `Sees` is what is needed of the signature.
-/
import Proof.New.Place
import Proof.New.Bridge.Traces

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result enfflash_core EnfflashCore

open Named (utf8 Same bytes IsEvent)
open value (Value)
open Bridge (IsEv undb pro utf8_inj)
open Classical

/-- A natural number below `2 ^ 63` is a machine number. -/
theorem of_int {n : ℕ} (h : n < 2 ^ 63) : ∃ i : I64, (Vals.of (.int n) : Value) = .Int i ∧ i.val = n :=
  ⟨New.i64 n, rfl, New.i64_val ⟨by omega, by exact_mod_cast h⟩⟩

/-- The signature `sg` of the statement is the signature `s` of the loop, for the program `c` with the tables `T`. -/
structure Sees (sg : EnfflashVerified.Sig) (s : Efc.Sig) (c : Efc.Core.Compiled) (T : load.Tables) (E : Finset (String × ℕ)) : Prop where
  same : Same T c
  events : ∀ n k, IsEvent s n k → (n, k) ∈ E
  has_iff : ∀ {e : EnfflashVerified.Event}, sg.has e ↔ ∃ n, e.1 = EnfflashVerified.str n ∧ IsEvent s n e.2.val.length
  fits : ∀ {n k}, IsEvent s n k → Bridge.Fits n
  fitsD : ∀ d ∈ sg.events, Bridge.Fits d.event
  declared : ∀ d ∈ sg.events, IsEvent s d.event d.arity
  /-- What the loop may cause or suppress is declared, with the same permissions. -/
  decl : ∀ {n : String} {p : Efc.Pred}, s.find? n = some (.pred p) → n ∈ c.names →
    (p.enftype.isCausable = true ∨ p.enftype.isSuppressable = true) →
    ∃ d ∈ sg.events, d.event = n ∧ d.arity = p.arity ∧ d.causable = p.enftype.isCausable ∧ d.suppressable = p.enftype.isSuppressable

section
variable {sg : EnfflashVerified.Sig} {s : Efc.Sig} {c : Efc.Core.Compiled} {T : load.Tables} {E : Finset (String × ℕ)}
  {M : EnfflashVerified.Meaning} {ar : String → ℕ} (K : Sees sg s c T E)
include K

theorem Sees.has_name {n : String} {e : EnfflashVerified.Event} (he : e.1.val = utf8 n) : sg.has e ↔ IsEvent s n e.2.val.length := by
  rw [K.has_iff]
  constructor
  · rintro ⟨n', h1, h2⟩
    have : n = n' := utf8_inj (he.symm.trans (h1 ▸ Bridge.str_val (K.fits h2)))
    exact this ▸ h2
  · exact fun h1 => ⟨n, (alloc.vec.Vec.eq_iff _ _).2 (he.trans (Bridge.str_val (K.fits h1)).symm), h1⟩

/-! ## The events of the output -/

/-- The name of a command. -/
theorem Sees.name {n : String} {i : ℕ} (h : c.names[i]? = some n) : (T.names.val.getD i (alloc.vec.Vec.new U8)).val = utf8 n := by
  have e := congrArg (·[i]?) K.same.names
  simp only [List.getElem?_map, h, Option.map_some] at e
  obtain ⟨v, hv, h2⟩ := Option.map_eq_some_iff.1 e
  rw [List.getD_eq_getElem?_getD, hv]; exact h2

/-- The events of the commands. -/
theorem Sees.undb_named {A : Set (Bridge.voc M ar E).ℰ} {xs : alloc.vec.Vec (U32 × Gen.Row Value)}
    (h : Gen.Commands (Bridge.gen M ar) E c A xs) : undb (Gen.named (Bridge.gen M ar) E c xs) = {e | e ∈ nm T xs} := by
  ext e
  constructor
  · rintro ⟨ev, ⟨x, hx, h1, h2⟩, h3, h4⟩
    exact List.mem_map.2 ⟨x, hx, Prod.ext (alloc.vec.Vec.ext _ _ ((K.name h1).trans h3.symm)) (alloc.vec.Vec.ext _ _ (h2.symm.trans h4.symm))⟩
  · intro he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨ev, ⟨h1, h2⟩, -⟩ := h x hx
    exact ⟨ev, ⟨x, hx, h1, h2⟩, K.name h1, h2.symm⟩

/-- The events of an entry. -/
theorem Sees.undb_dbAt {log : ℕ → EnfflashVerified.Entry} {n : ℕ} (hn : n < 2 ^ 63) (ht : EnfflashVerified.timeAt log n < 2 ^ 63) :
    undb (Gen.dbAt (Bridge.gen M ar) E s (inp log) n) = seen sg log n := by
  have hint : ∀ {k : ℕ}, k < 2 ^ 63 → ∀ x : I64, x.val = k → (Vals.of (.int k) : Value) = .Int x := by
    intro k hk x hx
    obtain ⟨i, hi, hi'⟩ := of_int hk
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
      refine ⟨hx, (K.has_name h2).2 ?_⟩
      rw [h3, show ev.args.length = ev.e.1.2 from ev.arity]; exact hev
    · right
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
      rcases h1 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · obtain ⟨i, hi, hi'⟩ := of_int hn
        exact ⟨i, by rw [h3, h5, hi], .inl ⟨alloc.vec.Vec.ext _ _ (by rw [h2, h4, hstr (.inl rfl)]), hi'⟩⟩
      · obtain ⟨i, hi, hi'⟩ := of_int ht
        exact ⟨i, by rw [h3, h5, ← hi]; rfl, .inr ⟨alloc.vec.Vec.ext _ _ (by rw [h2, h4, hstr (.inr (.inl rfl))]), hi'⟩⟩
  · have mk : ∀ {m : String}, e.1.val = utf8 m → IsEvent s m e.2.val.length →
        ((utf8 m, e.2.val) ∈ (inp log n).events ∨ (m, e.2.val) ∈ [("tp", [(Vals.of (.int n) : Value)]), ("ts", [Vals.of (.int (Gen.timeAt (inp log) n))])]) →
        e ∈ undb (Gen.dbAt (Bridge.gen M ar) E s (inp log) n) := fun {m} h1 h2 h3 =>
      ⟨⟨⟨(m, e.2.val.length), K.events _ _ h2⟩, e.2.val, rfl⟩, ⟨h2, h3⟩, h1, rfl⟩
    rintro (⟨h1, h2⟩ | ⟨x, hx, h1⟩)
    · obtain ⟨m, h3, h4⟩ := K.has_iff.1 h2
      have h5 : e.1.val = utf8 m := by rw [h3]; exact Bridge.str_val (K.fits h4)
      exact mk h5 h4 (.inl (List.mem_map.2 ⟨e, h1, Prod.ext h5 rfl⟩))
    · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine mk (m := "tp") (by rw [h1, hstr (.inl rfl)]) (.inr (by rw [hx]; simp)) (.inr ?_)
        rw [hx, ← hint hn x (by exact_mod_cast h2)]; simp
      · refine mk (m := "ts") (by rw [h1, hstr (.inr (.inl rfl))]) (.inr (by rw [hx]; simp)) (.inr ?_)
        rw [hx, ← hint ht x (by exact_mod_cast h2)]; simp only [List.mem_cons]; exact .inr (.inl rfl)

/-- A time-point of the output, of the loop and of the statement. -/
theorem Sees.point {log : ℕ → EnfflashVerified.Entry} {x : ℕ × enforcer.Out (Gen.Row Value)} (hn : x.1 < 2 ^ 63) (ht : EnfflashVerified.timeAt log x.1 < 2 ^ 63)
    {A B : Set (Bridge.voc M ar E).ℰ} (hA : Gen.Commands (Bridge.gen M ar) E c A x.2.cause)
    (hB : Gen.Commands (Bridge.gen M ar) E c B x.2.suppress) :
    (point sg T log x).time = x.2.time.val ∧ (point sg T log x).events =
      undb (((if x.2.proactive then ∅ else Gen.dbAt (Bridge.gen M ar) E s (inp log) x.1) \ Gen.named (Bridge.gen M ar) E c x.2.suppress) ∪
        Gen.named (Bridge.gen M ar) E c x.2.cause) := by
  have hu : ∀ D S C : Draft.DB (Bridge.voc M ar E).toSignature, undb ((D \ S) ∪ C) = {e | (e ∈ undb D ∧ e ∉ undb S) ∨ e ∈ undb C} := by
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
    have : e ∉ undb (∅ : Draft.DB (Bridge.voc M ar E).toSignature) := fun ⟨_, h, _⟩ => h
    simp [Point.events, this]
  · refine ⟨rfl, ?_⟩
    rw [K.undb_dbAt hn ht]; rfl

/-- What the signature allows. -/
theorem Sees.allowed {ok : Efc.Enftype → Bool} {xs : alloc.vec.Vec (U32 × Gen.Row Value)}
    (hok : ∀ p : Efc.Pred, ok p.enftype = true → p.enftype.isCausable = true ∨ p.enftype.isSuppressable = true)
    (h : Gen.Commands (Bridge.gen M ar) E c (Gen.allowed (Bridge.gen M ar) E s ok ∩ Gen.Exact (Bridge.gen M ar) E s) xs) :
    ∀ e ∈ nm T xs, ∃ p : Efc.Pred, ok p.enftype = true ∧ ∃ d ∈ sg.events, EnfflashVerified.str d.event = e.1 ∧ d.arity = e.2.val.length ∧
      d.causable = p.enftype.isCausable ∧ d.suppressable = p.enftype.isSuppressable := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  obtain ⟨ev, ⟨h1, h2⟩, ⟨p, hp, hpo⟩, h3⟩ := h x hx
  obtain ⟨d, hd, h4, h5, h6, h7⟩ := K.decl hp (List.mem_of_getElem? h1) (hok p hpo)
  refine ⟨p, hpo, d, hd, alloc.vec.Vec.ext _ _ ?_, ?_, h6, h7⟩
  · rw [Bridge.str_val (K.fitsD d hd), h4]; exact (K.name h1).symm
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

/-- **What the statement says of an output**, from what holds of the loop. -/
theorem outputs_ok {sg : EnfflashVerified.Sig} {s : Efc.Sig} {c : Efc.Core.Compiled} {T : load.Tables} {E : Finset (String × ℕ)}
    {M : EnfflashVerified.Meaning} {ar : String → ℕ} (K : Sees sg s c T E)
    {log : ℕ → EnfflashVerified.Entry} {n : ℕ} (hn : n ≤ 2 ^ 63) (htime : ∀ k < n, EnfflashVerified.timeAt log k < 2 ^ 63)
    {σ' : EfNew.Trace (Bridge.voc M ar E).toSignature} {d : Gen.Tool Value} (hbegun : d.begun = n)
    (hcor : Gen.Correct (Bridge.gen M ar) E s c (inp log) σ' d) (hst : d.outs.map Gen.stamp = (List.range n).flatMap (Gen.due (inp log))) :
    (∀ i p, (outOf sg T log d.outs)[i]? = some p → ∃ D, σ'.seq.get? i = some (p.time, D) ∧ undb D = p.events) ∧
    (∀ p ∈ outOf sg T log d.outs, (∀ e ∈ p.cause, ∃ d ∈ sg.events, EnfflashVerified.str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.causable) ∧
      ∀ e ∈ p.suppress, ∃ d ∈ sg.events, EnfflashVerified.str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.suppressable) ∧
    ((outOf sg T log d.outs).filter (·.inserted)).Pairwise (·.time < ·.time) ∧
    ∀ m < n, ∀ e ∈ (log m).events.val, (∃ d ∈ sg.events, EnfflashVerified.str d.event = e.1) → sg.has e := by
  have hentry : ∀ x ∈ d.outs, x.1 < n := fun x hx => by
    have : Gen.stamp x ∈ (List.range n).flatMap (Gen.due (inp log)) := hst ▸ List.mem_map_of_mem hx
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
    obtain ⟨h1, h2⟩ := K.point ((hentry x hxm).trans_le hn) (htime _ (hentry x hxm)) hA hB
    have h3 := hcor.output i _ (by unfold Gen.points; rw [List.getElem?_map, hx]; rfl)
    exact ⟨_, by rw [h1]; exact h3, h2.symm⟩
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
  · obtain ⟨a, h1, h2⟩ : ∃ n, e.1.val = utf8 n ∧ ∃ k, IsEvent s n k := by
      obtain ⟨d, hd, h1⟩ := hd
      exact ⟨d.event, h1 ▸ Bridge.str_val (K.fitsD d hd), d.arity, K.declared d hd⟩
    by_contra hne
    refine hcor.right m (hbegun ▸ hm) ⟨a, e.2.val, ?_, fun h3 => hne ((K.has_name h1).2 h3), .inl h2⟩
    exact List.mem_map.2 ⟨e, he, Prod.ext h1 rfl⟩

end EnfflashVerified.New
