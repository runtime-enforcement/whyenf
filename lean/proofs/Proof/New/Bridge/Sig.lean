/-
  **From `CompilesTo` to today's `Compiles`** (`accepted`), and the events of the signature: the new `Sig.has` is today's
  `IsEvent` (`has_iff`, `has_name`), and what today's signature lets the tool cause and suppress, the new one does too
  (`decl_of`).
-/
import Proof.New.Bridge.Policy
import Proof.New.LetOrder
import Proof.New.LetEnds
import Proof.New.Stronger

namespace EnfflashVerified.Bridge
open Aeneas Aeneas.Std
open Named (utf8 IsEvent)
open Efc.Pol (resugar ok sized arities sigEvents sigOk)

theorem kind_eq {k : Efc.PredKind} : (k == .Trace) = true ↔ k = .Trace := by
  cases k <;> simp only [reduceCtorEq, iff_false, iff_true] <;> first | rfl | exact fun h => Bool.noConfusion h

theorem sigOk_pred {s : Efc.Sig} (h : sigOk s = true) {n p} (hp : s.find? n = some (.pred p)) :
    p.arity = p.argTtts.length ∧
      ((p.enftype.isCausable = true ∨ p.enftype.isSuppressable = true) → p.kind = .Trace ∧ n ≠ "tick") := by
  obtain ⟨⟨k, e⟩, hk, he⟩ := Option.map_eq_some_iff.1 hp
  have hn : k = n := by simpa using List.find?_some hk
  dsimp only at he
  subst hn he
  have h1 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 _ (List.mem_of_find?_eq_some hk)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, kind_eq, bne_iff_ne, and_assoc] at h1
  refine ⟨h1.1, fun hc => (fun h => ⟨h.1, h.2.1⟩) (h1.2.resolve_left fun h2 => ?_)⟩
  rcases hc with hc | hc
  · rw [h2.1] at hc; cases hc
  · rw [h2.2] at hc; cases hc

/-! ## `sigEvents` -/

theorem mem_sigEvents {s : Efc.Sig} {d : EventDecl} : d ∈ sigEvents s ↔
    ∃ p, s.find? d.event = some (.pred p) ∧ p.kind = .Trace ∧ d.event ≠ "~tp" ∧ d.event ≠ "tick" ∧
      d.arity = p.arity ∧ d.causable = p.enftype.isCausable ∧ d.suppressable = p.enftype.isSuppressable := by
  unfold sigEvents Efc.EF.sigEntries
  simp only [List.mem_mergeSort, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, e⟩, ⟨m, -, hm⟩, hd⟩
    obtain ⟨e', he', h'⟩ := Option.map_eq_some_iff.1 hm
    cases h'
    cases e with
    | func _ => simp at hd
    | pred p =>
      simp only at hd
      split_ifs at hd with hc
      cases hd
      simp only [Bool.and_eq_true, bne_iff_ne, kind_eq] at hc
      exact ⟨p, he', hc.1.1, hc.1.2, hc.2, rfl, rfl, rfl⟩
  · rintro ⟨p, hp, hk, h1, h2, h3, h4, h5⟩
    obtain ⟨n, a, c, u⟩ := d
    dsimp only at hp h1 h2 h3 h4 h5
    have hc : (p.kind == .Trace && n != "~tp" && n != "tick") = true := by
      rw [kind_eq.2 hk, bne_iff_ne.2 h1, bne_iff_ne.2 h2]; rfl
    refine ⟨(n, .pred p), ⟨n, ?_, by rw [hp]; rfl⟩, by dsimp only; rw [if_pos hc, h3, h4, h5]⟩
    rw [List.mem_eraseDups]
    unfold Efc.Sig.find? at hp
    obtain ⟨⟨a, b⟩, hx, -⟩ := Option.map_eq_some_iff.1 hp
    have ha : a = n := by simpa using List.find?_some hx
    subst ha
    exact List.mem_map_of_mem (List.mem_of_find?_eq_some hx)

theorem decl_eq {d d' : EventDecl} (h : (d == d') = true) : d = d' := by
  cases d; cases d'
  change (_ == _ && (_ == _ && (_ == _ && _ == _))) = true at h
  simpa using h

theorem decls_eq : ∀ {l l' : List EventDecl}, (l == l') = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: l', h => by
    change (a == b && l == l') = true at h
    rw [Bool.and_eq_true] at h
    rw [decl_eq h.1, decls_eq h.2]

/-! ## What `CompilesTo` says -/

/-- The policy `φ` with the signature `sg` is compiled as today's `f` with `s`, and the program is `c`. -/
structure Accepted (py : Option String) (fs : Bool) (sg : Sig) (φ : MFOTL) (s : Efc.Sig) (f : Efc.F String Unit)
    (c : Efc.Core.Compiled) : Prop where
  compiles : Efc.Compiles py fs s f c
  events : sigEvents s = sg.events
  fits : ∀ d ∈ sg.events, Fits d.event
  sized : sized φ = true
  ok : ok (arities s) φ = true
  resugar : resugar φ = .ok f
  sig : sigOk s = true
  noTp : "~tp" ∉ c.names

/-- On traces with events of the signature, `φ` holds if `χ` does (if `eq` is equality). -/
def Stronger (sg : Sig) (φ χ : MFOTL) : Prop := ∀ {M : Meaning} {σ : Trace}, M.Ok → Sharpen.Named (Efc.Pol.builtins ++ sg.events.map (·.event)) σ →
  (χ.fv = ∅ → φ.fv = ∅) ∧ ((∀ v i, χ.sat M σ v i) → ∀ v i, φ.sat M σ v i)

/-- One attempt. The compiler's work is on `χ`: `φ` with new names for some lets. -/
theorem accepted_once {py : Option String} {fs : Bool} {sg : Sig} {φ : MFOTL} {t o c}
    (h : Efc.Pol.compileOnceWith (m := Id) (fun _ => t) py fs sg φ = .ok (o, c)) :
    ∃ χ s f, Accepted py fs sg χ s f c ∧ Stronger sg φ χ := by
  unfold Efc.Pol.compileOnceWith Efc.Pol.compileOnceBy at h
  split at h
  · cases h
  rename_i s f hs
  unfold Efc.Pol.front at hs
  simp only [ok_bind] at hs
  obtain ⟨s0, -, hs⟩ := hs
  generalize Efc.Pol.readable s0 = s' at hs
  split at hs
  · cases hs
  rename_i h0
  split at hs
  · cases hs
  rename_i h1
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hs
  swap
  · cases hs
  rename_i χ hχ
  split at hs
  · cases hs
  rename_i h2
  split at hs
  · cases hs
  rename_i h3
  simp only [ok_bind] at hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, f', hf, hs⟩ := hs
  obtain ⟨rfl, rfl⟩ : s = s' ∧ f = f' := by cases hs; exact ⟨rfl, rfl⟩
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true] at h0 h2 h3
  have h : (match Efc.compileAny (m := Id) (fun _ => t) py fs s f with
    | .error e => Except.error e
    | .ok (o, c) => if c.names.contains "~tp" then .error "the program has a relation named ~tp" else .ok (o, c)) =
      Except.ok (o, c) := h
  split at h
  · cases h
  rename_i hc
  obtain ⟨t, hc⟩ := Efc.compileAny_ok hc
  split at h
  · cases h
  rename_i hn
  cases h
  exact ⟨χ, s, f, ⟨⟨t, o, hc⟩, decls_eq (by simpa [bne] using h1), fun d hd => Bridge.fits (h2.1 d hd), h2.2, h3, hf, h0,
    by simpa using hn⟩, fun _ hσ => ⟨fun h => (Sharpen.renameLets_fv hχ) ▸ h, fun h v i => (Sharpen.renameLets_sat hχ hσ).1 (h v i)⟩⟩

/-- One of the policies gave the result. -/
theorem tryAll_some {py : Option String} {fs : Bool} {sg : Sig} : ∀ {φs : List MFOTL} {t : ℕ → Except String Efc.Enf.TNFormula} {r},
    Efc.Pol.tryAll (m := Id) (fun k _ => t k) py fs sg φs = some r →
    ∃ φ ∈ φs, ∃ k, Efc.Pol.compileOnceWith (m := Id) (fun _ => t k) py fs sg φ = .ok r
  | [], _, _, h => by cases h
  | φ :: φs, t, r, h => by
      simp only [Efc.Pol.tryAll, Bind.bind, Pure.pure] at h
      split at h
      · rename_i r' h1; cases h; exact ⟨φ, List.mem_cons_self, 0, h1⟩
      · obtain ⟨ψ, h1, k, h2⟩ := tryAll_some (t := fun k => t (k + 1)) h
        exact ⟨ψ, List.mem_cons_of_mem _ h1, k + 1, h2⟩

/-- The compiler's work is on `χ`, which is `φ`, or a stronger policy that does not read the future, with new names for some
    lets. -/
theorem accepted {py : Option String} {fs : Bool} {sg : Sig} {φ : MFOTL} {P : List UInt8 × List UInt8}
    (h : Efc.Pol.CompilesTo py fs sg φ P) :
    ∃ χ s f c, Accepted py fs sg χ s f c ∧ Stronger sg φ χ ∧ P = (c.program, c.tables) := by
  obtain ⟨t, h0⟩ := h
  unfold Efc.Pol.compileToWith Efc.Pol.compileFullWith at h0
  have key : ∀ {ψ u o c}, Efc.Pol.compileOnceWith (m := Id) (fun _ => u) py fs sg ψ = .ok (o, c) → Stronger sg φ ψ →
      ∃ χ s f c', Accepted py fs sg χ s f c' ∧ Stronger sg φ χ ∧ (c.program, c.tables) = (c'.program, c'.tables) := fun h hw => by
    obtain ⟨χ, s, f, ha, hw'⟩ := accepted_once h
    exact ⟨χ, s, f, _, ha, fun {M _} hM hσ =>
      ⟨fun h => (hw (M := M) hM hσ).1 ((hw' (M := M) hM hσ).1 h), fun h => (hw (M := M) hM hσ).2 ((hw' (M := M) hM hσ).2 h)⟩, rfl⟩
  rcases h1 : Efc.Pol.compileOnceWith (m := Id) (fun _ => t 0) py fs sg φ with e | ⟨o, c⟩
  · simp only [h1, Bind.bind, Pure.pure] at h0
    split at h0
    · cases h0
    · rename_i r hr
      split at hr
      · rename_i r' h2
        cases hr; cases h0
        obtain ⟨ψ, hψ, k, h3⟩ := tryAll_some h2
        split at hψ <;> [skip; cases hψ]
        refine key h3 fun {M σ} hM hσ => ?_
        have := Sharpen.candidates_hold (M := M) hM hψ (σ := σ) (by simpa [List.map_map, Function.comp_def] using hσ)
        exact ⟨fun _ => this.1, this.2⟩
      · cases hr
  · simp [h1, Bind.bind, Pure.pure] at h0
    cases h0
    exact key h1 fun _ _ => ⟨id, id⟩

/-! ## The events -/

section
variable {py : Option String} {fs : Bool} {sg : Sig} {φ : MFOTL} {s : Efc.Sig} {f : Efc.F String Unit} {c : Efc.Core.Compiled}
  (h : Accepted py fs sg φ s f c)
include h

/-- The declared events of the new signature are today's, by names. -/
theorem decl_iff {n : String} {k : ℕ} :
    ((∃ d ∈ sg.events, d.event = n ∧ d.arity = k) ∨ (n, k) ∈ [("tp", 1), ("ts", 1), ("tick", 0)]) ↔ IsEvent s n k := by
  have hs := sigFacts h.compiles
  have hb := hs.builtin
  unfold Efc.Sizes.builtinEvents at hb
  constructor
  · rintro (⟨d, hd, rfl, rfl⟩ | h1)
    · obtain ⟨p, hp, hk, h1, h2, h3, -, -⟩ := mem_sigEvents.1 (h.events ▸ hd)
      by_cases ht : d.event = "tp"
      · rw [ht] at hp ⊢
        simp only [List.all_cons, hp, Bool.and_eq_true, beq_iff_eq] at hb
        right; rw [h3, hb.1.1.1.1]; simp
      by_cases ht' : d.event = "ts"
      · rw [ht'] at hp ⊢
        simp only [List.all_cons, hp, Bool.and_eq_true, beq_iff_eq] at hb
        right; rw [h3, hb.1.2.1.1.1]; simp
      have h4 : d.event ≠ "_tp" := fun e => hs.outTp p (e ▸ hp)
      exact .inl ⟨p, hp, hk, h3 ▸ (sigOk_pred h.sig hp).1.symm, by simp [*]⟩
    · exact .inr h1
  · rintro (⟨p, hp, hk, rfl, hn⟩ | h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      exact .inl ⟨⟨n, p.arity, _, _⟩, h.events ▸ mem_sigEvents.2 ⟨p, hp, hk, hn.1, hn.2.2.2.2, rfl, rfl, rfl⟩, rfl,
        (sigOk_pred h.sig hp).1⟩
    · exact .inr h1

theorem isEvent_fits {n : String} {k : ℕ} (he : IsEvent s n k) : Fits n := by
  rcases (decl_iff h).2 he with ⟨d, hd, rfl, -⟩ | h1
  · exact h.fits d hd
  · refine fits_builtin ?_
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
    tauto

/-- **The new `Sig.has` is today's `IsEvent`.** -/
theorem has_iff {e : Event} : sg.has e ↔ ∃ n, e.1 = str n ∧ IsEvent s n e.2.val.length := by
  simp only [← decl_iff h]
  unfold Sig.has
  constructor
  · rintro (⟨d, hd, h1, h2⟩ | h1)
    · exact ⟨d.event, h1.symm, .inl ⟨d, hd, rfl, h2⟩⟩
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨_, h1, .inr (by simp [h2])⟩
  · rintro ⟨n, h1, ⟨d, hd, rfl, h2⟩ | h2⟩
    · exact .inl ⟨d, hd, h1.symm, h2⟩
    · right
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2 ⊢
      rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> simp [h1, h2]

/-- The same for an event whose name has the bytes of `n`. -/
theorem has_name {n : String} {e : Event} (he : e.1.val = utf8 n) : sg.has e ↔ IsEvent s n e.2.val.length := by
  rw [has_iff h]
  constructor
  · rintro ⟨n', h1, h2⟩
    have : n = n' := utf8_inj (he.symm.trans (h1 ▸ str_val (isEvent_fits h h2)))
    exact this ▸ h2
  · exact fun h1 => ⟨n, (alloc.vec.Vec.eq_iff _ _).2 (he.trans (str_val (isEvent_fits h h1)).symm), h1⟩

/-- For clause 4 of `Enforces`: an event with a declared name is one of today's signature, by name. -/
theorem declared_name {e : Event} (he : ∃ d ∈ sg.events, str d.event = e.1) :
    ∃ n, e.1.val = utf8 n ∧ ∃ k, IsEvent s n k := by
  obtain ⟨d, hd, h1⟩ := he
  exact ⟨d.event, h1 ▸ str_val (h.fits d hd), d.arity, (decl_iff h).1 (.inl ⟨d, hd, rfl, rfl⟩)⟩

/-- For clause 3: an event that today's signature lets the tool cause or suppress is declared, with the same permissions. -/
theorem decl_of {n : String} {p : Efc.Pred} (hp : s.find? n = some (.pred p)) (hn : n ∈ c.names)
    (ha : p.enftype.isCausable = true ∨ p.enftype.isSuppressable = true) :
    ∃ d ∈ sg.events, d.event = n ∧ d.arity = p.arity ∧ d.causable = p.enftype.isCausable ∧
      d.suppressable = p.enftype.isSuppressable := by
  obtain ⟨hk, ht⟩ := (sigOk_pred h.sig hp).2 ha
  exact ⟨⟨n, p.arity, _, _⟩, h.events ▸ mem_sigEvents.2 ⟨p, hp, hk, fun e => h.noTp (e ▸ hn), ht, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The other way: what the new signature declares, today's does, with the same permissions. -/
theorem decl_find {d : EventDecl} (hd : d ∈ sg.events) : ∃ p, s.find? d.event = some (.pred p) ∧ d.arity = p.arity ∧
    d.causable = p.enftype.isCausable ∧ d.suppressable = p.enftype.isSuppressable := by
  obtain ⟨p, hp, -, -, -, h3, h4, h5⟩ := mem_sigEvents.1 (h.events ▸ hd)
  exact ⟨p, hp, h3, h4, h5⟩

/-! ## The policy -/

/-- The functions are as today's theorem asks. -/
theorem Accepted.meaning {M : Meaning} (hM : M.Ok) : (meaning M s).Ok s ∧ (Bridge.meaning M s).Geq63 :=
  ⟨gen_ok hM (sigFacts h.compiles).strict, gen_geq63 hM⟩

/-- **The trace that today's theorem gives satisfies the policy.** -/
theorem Accepted.trace {M : Meaning} {E : Finset (String × ℕ)} {φ' : UFormula (voc M (arityOf s) E)}
    (hf : Gen.formula (Bridge.meaning M s) E f = some φ') (hc : φ'.fv = ∅) {σ : EfRun.Trace (voc M (arityOf s) E).toSignature}
    (hσ : σ.length = ⊤) (hD : ∀ i, ∀ ev ∈ σ.D i, FitsEv ev) (hs : ∀ v i, φ'.satTr σ v i) :
    φ.fv = ∅ ∧ ∀ v i, φ.sat M (ofTrace σ hσ) v i :=
  accepted_trace h.resugar h.sized hf hc hσ hD hs

end

end EnfflashVerified.Bridge
#print axioms EnfflashVerified.Bridge.accepted
#print axioms EnfflashVerified.Bridge.has_iff
#print axioms EnfflashVerified.Bridge.has_name
#print axioms EnfflashVerified.Bridge.declared_name
#print axioms EnfflashVerified.Bridge.decl_of
#print axioms EnfflashVerified.Bridge.Accepted.meaning
#print axioms EnfflashVerified.Bridge.Accepted.trace
