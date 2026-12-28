/-
  **The events of the output trace fit in memory** (`Accepted.fitsEv`): the compiler puts the declared events, with their
  numbers of arguments, into the tables of the program, and checks that these numbers are below `2 ^ 32`
  (`Efc.Encode.checked`).
-/
import Proof.New.Bridge.Sig

namespace EnfflashVerified.Bridge
open Aeneas Aeneas.Std
open Named (utf8 IsEvent)

/-- What `Efc.Encode.checked` checks of the declared events. -/
theorem declared_small {py fs s f} {c : Efc.Core.Compiled} (h : Efc.Compiles py fs s f c) :
    ∀ d ∈ Efc.EF.eventDecls s, d.types.length < 2 ^ 32 := by
  obtain ⟨t, o, h⟩ := h
  unfold Efc.compileWith at h
  split at h
  · cases h
  rename_i f0 nf hf
  cases t with
  | error e => cases h
  | ok t =>
    replace h : (do let o ← Efc.verifiedBuild fs s f f0 py t; let c ← Efc.Encode.checked s o.l; pure (o, c)) = Except.ok (o, c) := h
    rw [ok_bind] at h
    obtain ⟨o', -, h⟩ := h
    rw [ok_bind] at h
    obtain ⟨c', h, -⟩ := h
    unfold Efc.Encode.checked at h
    simp only at h
    split at h; · cases h
    split at h; · cases h
    rename_i h2
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, Efc.Encode.below, decide_eq_true_eq] at h2
    exact fun d hd => h2.2 _ (List.mem_map_of_mem (f := fun e : Efc.EF.EventDecl => (e.name, e.types.length)) hd)

theorem args_small {py fs s f} {c : Efc.Core.Compiled} (h : Efc.Compiles py fs s f c) {n p}
    (hp : s.find? n = some (.pred p)) (hk : p.kind = .Trace) (h1 : n ≠ "~tp") (h2 : n ≠ "tick") : p.argTtts.length < 2 ^ 32 := by
  have hc : (p.kind == .Trace && n != "~tp" && n != "tick") = true := by
    rw [kind_eq.2 hk, bne_iff_ne.2 h1, bne_iff_ne.2 h2]; rfl
  have hm : n ∈ (s.map (·.1)).eraseDups := by
    rw [List.mem_eraseDups]
    unfold Efc.Sig.find? at hp
    obtain ⟨⟨a, b⟩, hx, -⟩ := Option.map_eq_some_iff.1 hp
    have ha : a = n := by simpa using List.find?_some hx
    exact ha ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hx)
  have := declared_small h ⟨n, p.argTtts.map fun (_, t) => Efc.EF.tttToEf t⟩ (by
    unfold Efc.EF.eventDecls Efc.EF.sigEntries
    simp only [List.mem_mergeSort, List.mem_filterMap]
    exact ⟨(n, .pred p), ⟨n, hm, by rw [hp]; rfl⟩, by dsimp only; rw [if_pos hc]⟩)
  simpa using this

section
variable {py : Option String} {fs : Bool} {sg : Sig} {φ : MFOTL} {s : Efc.Sig} {f : Efc.F String Unit} {c : Efc.Core.Compiled}
  (h : Accepted py fs sg φ s f c)
include h

theorem isEvent_small {n : String} {k : ℕ} (he : IsEvent s n k) : k < 2 ^ 32 := by
  rcases he with ⟨p, hp, hk, rfl, hn⟩ | h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    exact args_small h.compiles hp hk hn.1 hn.2.2.2.2
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
    omega

/-- **An event of the log fits, and so does one that the program names and the signature lets the tool cause**, if it has
    the declared number of arguments. -/
theorem Accepted.fitsEv {M : Meaning} {N : String → ℕ} {E : Finset (String × ℕ)} {ev : Draft.Event (voc M N E).toSignature}
    (he : IsEvent s ev.e.1.1 ev.e.1.2 ∨ (ev.e.1.1 ∈ c.names ∧
      (∃ p, s.find? ev.e.1.1 = some (.pred p) ∧ p.enftype.isCausable = true) ∧
      ∀ p, s.find? ev.e.1.1 = some (.pred p) → ev.e.1.2 = p.arity)) : FitsEv ev := by
  have hmax : (4294967295 : ℕ) ≤ Usize.max := by scalar_tac
  have key : (utf8 ev.e.1.1).length ≤ Usize.max ∧ ev.e.1.2 < 2 ^ 32 := by
    rcases he with he | ⟨hn, ⟨p, hp, hc⟩, hk⟩
    · exact ⟨isEvent_fits h he, isEvent_small h he⟩
    · obtain ⟨h1, h2⟩ := sigOk_pred h.sig hp
      obtain ⟨h3, h4⟩ := h2 (.inl hc)
      obtain ⟨d, hd, h5, -⟩ := decl_of h hp hn (.inl hc)
      rw [hk p hp, h1]
      exact ⟨h5 ▸ h.fits d hd, args_small h.compiles hp h3 (fun e => h.noTp (e ▸ hn)) h4⟩
  have ha : ev.args.length ≤ Usize.max := by
    have : ev.args.length = ev.e.1.2 := ev.arity
    omega
  exact ⟨(.from _ key.1, .from _ ha), alloc.vec.Vec.from_val _ _, alloc.vec.Vec.from_val _ _⟩

/-- The events of the output have names of the signature, or `tp`, `ts`, `tick`. -/
theorem Accepted.named {M : Meaning} {N : String → ℕ} {E : Finset (String × ℕ)} {ev : Draft.Event (voc M N E).toSignature}
    (he : IsEvent s ev.e.1.1 ev.e.1.2 ∨ (ev.e.1.1 ∈ c.names ∧
      (∃ p, s.find? ev.e.1.1 = some (.pred p) ∧ p.enftype.isCausable = true) ∧
      ∀ p, s.find? ev.e.1.1 = some (.pred p) → ev.e.1.2 = p.arity)) {e : Event} (hev : IsEv ev e) :
    ∃ q ∈ "tp" :: "ts" :: "tick" :: sg.events.map (·.event), e.1 = str q := by
  have hf : ∀ q, Fits q → ev.e.1.1 = q → e.1 = str q := fun q hq h1 =>
    (alloc.vec.Vec.eq_iff _ _).2 (hev.1.trans ((h1 ▸ rfl : utf8 ev.e.1.1 = utf8 q).trans (str_val hq).symm))
  have hd : ∀ d ∈ sg.events, d.event = ev.e.1.1 → ∃ q ∈ "tp" :: "ts" :: "tick" :: sg.events.map (·.event), e.1 = str q :=
    fun d hd h1 => ⟨d.event, by simp only [List.mem_cons, List.mem_map]; exact .inr (.inr (.inr ⟨d, hd, rfl⟩)), hf _ (h.fits d hd) h1.symm⟩
  rcases he with he | ⟨hn, ⟨p, hp, hc⟩, -⟩
  · rcases (decl_iff h).2 he with ⟨d, h1, h2, -⟩ | h1
    · exact hd d h1 h2
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
      rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact ⟨_, by simp, hf _ (fits_builtin (by simp)) h1⟩
  · obtain ⟨d, h1, h2, -⟩ := decl_of h hp hn (.inl hc)
    exact hd d h1 h2

end

end EnfflashVerified.Bridge
#print axioms EnfflashVerified.Bridge.Accepted.named
#print axioms EnfflashVerified.Bridge.Accepted.fitsEv
