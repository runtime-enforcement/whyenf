/-
  **The two signatures of a file**: `sig` of the loader has the events `tp`, `ts` and `tick` besides those of `sigOf`, and says
  the same of all that the theorem mentions.
-/
import Spec.Alg

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core

open EnfflashVerified.EfNew (Trace)

variable {V : Type} [Vals V]

/-- The events that `sig` adds. -/
def builtins3 : Sig :=
  [("tp", .pred ⟨1, [("", .const .int)], Enftype.obs, 0, .Builtin⟩), ("ts", .pred ⟨1, [("", .const .int)], Enftype.obs, 0, .Builtin⟩),
    ("tick", .pred ⟨0, [], Enftype.obs, 0, .Trace⟩)]

theorem stable_eq (s : Source) (f : String) : stableFun s f = stable s f := by
  unfold stableFun stable
  rw [Bool.eq_iff_iff, List.any_eq_true]
  refine List.contains_iff_mem.trans ⟨fun h => ⟨f, h, by simp⟩, ?_⟩
  rintro ⟨x, h, hx⟩; rwa [← of_decide_eq_true hx]

theorem sig_eq (s : Source) : sig s = sigOf s ++ builtins3 := by
  have h : stableFun s = stable s := funext (stable_eq s)
  unfold sig sigOf
  rw [← h]; rfl

theorem find_builtins {n : String} {e : SigEntry} (h : Sig.find? builtins3 n = some e) :
    n ∈ ["tp", "ts", "tick"] ∧ ∃ p, e = .pred p ∧ p.enftype = Enftype.obs := by
  unfold Sig.find? at h
  obtain ⟨⟨m, e'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some h1
  have hn : m = n := by simpa using List.find?_some h1
  simp only at h2; subst h2 hn
  simp only [builtins3, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by simp, _, rfl, rfl⟩

theorem find_sig (s : Source) (n : String) : (sig s).find? n = ((sigOf s).find? n).or (builtins3.find? n) := by
  rw [sig_eq]
  unfold Sig.find?
  rw [List.find?_append]
  cases List.find? (fun x => x.1 == n) (sigOf s) <;> rfl

theorem find_of {s : Source} {n : String} {e : SigEntry} (h : (sigOf s).find? n = some e) : (sig s).find? n = some e := by
  rw [find_sig, h]; rfl

theorem find_back {s : Source} {n : String} {e : SigEntry} (h : (sig s).find? n = some e) :
    (sigOf s).find? n = some e ∨ (n ∈ ["tp", "ts", "tick"] ∧ ∃ p, e = .pred p ∧ p.enftype = Enftype.obs) := by
  rw [find_sig] at h
  cases h1 : (sigOf s).find? n with
  | some e' => rw [h1] at h; exact .inl h
  | none => rw [h1] at h; exact .inr (find_builtins h)

theorem isEvent_sig (s : Source) (n : String) (k : ℕ) : IsEvent (sig s) n k ↔ IsEvent (sigOf s) n k := by
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨p, hp, h1, h2, h3⟩
    rcases find_back hp with h | ⟨h, -⟩
    · exact ⟨p, h, h1, h2, h3⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h h3
      exact absurd (by rcases h with h | h | h <;> simp [h]) h3
  · rintro ⟨p, hp, h⟩; exact ⟨p, find_of hp, h⟩

theorem allowed_sig (M : Meaning V) (E : Finset (String × ℕ)) (s : Source) {ok : Enftype → Bool} (hok : ok Enftype.obs = false) :
    allowed M E (sig s) ok = allowed M E (sigOf s) ok := by
  ext e
  constructor
  · rintro ⟨p, hp, h⟩
    rcases find_back hp with h1 | ⟨-, q, h1, h2⟩
    · exact ⟨p, h1, h⟩
    · cases h1; rw [h2, hok] at h; cases h
  · rintro ⟨p, hp, h⟩; exact ⟨p, find_of hp, h⟩

theorem ok_sig {M : Meaning V} {s : Source} (h : M.Ok (sigOf s)) : M.Ok (sig s) := by
  have hf : ∀ {g fn}, (sig s).find? g = some (.func fn) → (sigOf s).find? g = some (.func fn) := fun hg => by
    rcases find_back hg with h1 | ⟨-, q, h1, -⟩
    · exact h1
    · cases h1
  obtain ⟨le, h1, h2, h3⟩ := h.strict
  exact ⟨fun g fn hg => h.arity g fn (hf hg), h.eq, le, h1, h2, fun g fn hg => h3 g fn (hf hg)⟩

/-- An event that rules may cause or suppress has none of the program's own names, and is not `tp`, `ts` or `tick`. -/
theorem allowed_name {M : Meaning V} {E : Finset (String × ℕ)} {s : Source} {ok : Enftype → Bool} {e : (voc M E).ℰ}
    (h : e ∈ allowed M E (sigOf s) ok) : hidden e.1.1 = false ∧ e.1.1 ∈ s.events.map (·.1) := by
  obtain ⟨p, hp, -⟩ := h
  unfold Sig.find? at hp
  obtain ⟨⟨m, e'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hp
  have hm := List.mem_of_find?_eq_some h1
  have hn : m = e.1.1 := by simpa using List.find?_some h1
  simp only at h2; subst h2
  simp only [sigOf, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, reduceCtorEq, and_false, exists_const, or_false] at hm
  obtain ⟨⟨q, ts⟩, ⟨h3, h4⟩, h5, -⟩ := hm
  simp only at h4 h5
  subst h5
  rw [← hn]
  exact ⟨by simpa using h4, List.mem_map.2 ⟨_, h3, rfl⟩⟩

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {s : Source} {c : Efc.Core.Compiled} {inp : ℕ → Entry V}

theorem dbAt_sig (n : ℕ) : dbAt M E (sig s) inp n = dbAt M E (sigOf s) inp n := by
  ext ev; exact and_congr_left fun _ => isEvent_sig s _ _

theorem wrong_sig (e : Entry V) : e.wrong (sig s) c ↔ e.wrong (sigOf s) c := by
  unfold Entry.wrong; simp only [isEvent_sig]

theorem points_sig (outs : List (ℕ × enforcer.Out (Row V))) : points M E (sig s) c inp outs = points M E (sigOf s) c inp outs := by
  unfold points; simp only [dbAt_sig]

theorem correct_sig {σ' : Trace (voc M E).toSignature} {d : Tool V} (h : Correct M E (sig s) c inp σ' d) :
    Correct M E (sigOf s) c inp σ' d := by
  refine ⟨?_, ?_, h.complete, h.inOrder, fun m hm hw => h.right m hm ((wrong_sig _).2 hw)⟩
  · rw [← points_sig]; exact h.output
  · have := h.allowed
    unfold Causable Suppressable at this ⊢
    rw [allowed_sig M E s rfl, allowed_sig M E s rfl] at this
    have hx : ∀ e, e ∈ Exact M E (sig s) → e ∈ Exact M E (sigOf s) := fun e he p hp => he p (find_of hp)
    exact fun x h => ⟨fun y hy => ((this x h).1 y hy).imp fun _ h => ⟨h.1, h.2.1, hx _ h.2.2⟩, fun y hy => ((this x h).2 y hy).imp fun _ h => ⟨h.1, h.2.1, hx _ h.2.2⟩⟩

end

end EnfflashVerified.Gen.Ef.EfProof
