/-
  **The enforcer of a file is EF's** (`run_draft`): `fileEnforcer`, whose events are those of the log, and the enforcer that EF gives
  the program (`Draft.Program.enforcer`), whose events are all names, have the same runs, up to the map `g` of events that keeps the
  name and the arguments. EF's enforcer fails if it causes or suppresses an event that it must not; the loader's checks
  exclude this (`rules_ok`).
-/
import Proof.Named.EfRun
import Proof.Named.EfEffects
import Proof.Named.EfRunSim

noncomputable section
namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead
open EnfflashVerified.EfNew.RunSim

/-! ### The numbers of arguments -/

/-- The number of arguments of an event of the file (as `evArity` of the new statement, on `Source`). -/
def arS (s : Source) (n : String) : ℕ :=
  match s.events.lookup n with
  | some ts => ts.length
  | none => if n = "tp" ∨ n = "ts" then 1 else 0

theorem lookup_of_mem {β : Type} : ∀ {L : List (String × β)} {a : String} {b : β}, (L.map (·.1)).Nodup → (a, b) ∈ L →
    L.lookup a = some b
  | [], _, _, _, h => by cases h
  | (a', b') :: L, a, b, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [List.lookup]
    · have hne : a ≠ a' := fun e => hn.1 (e ▸ List.mem_map.2 ⟨_, h, rfl⟩)
      simp only [List.lookup, beq_iff_eq, hne, ↓reduceIte]
      split
      · rename_i h'; exact absurd (beq_iff_eq.1 h') hne
      · exact lookup_of_mem hn.2 h

theorem lookup_none {β : Type} : ∀ {L : List (String × β)} {a : String}, a ∉ L.map (·.1) → L.lookup a = none
  | [], _, _ => rfl
  | (a', b') :: L, a, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup]
    split
    · rename_i h'; exact absurd (beq_iff_eq.1 h') h.1
    · exact lookup_none h.2

theorem pred_arity {s : Source} {l : Efc.Core.Loaded} (F : Facts s l) :
    ∀ y ∈ sig s, ∀ p, y.2 = .pred p → arS s y.1 = p.arity ∧ p.argTtts.length = p.arity := by
  have hnd : (s.events.map (·.1)).Nodup := by
    have := F.nodup
    unfold names at this
    exact (this.of_append_left).of_append_left
  have hres : ∀ n ∈ ["tp", "ts", "tick"], n ∉ s.events.map (·.1) := by
    intro n hn hm
    have := F.reserved n (List.mem_append_left _ (List.mem_append_left _ hm))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn this
    rcases hn with rfl | rfl | rfl <;> simp at this
  intro y hy p hp
  unfold sig at hy
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with (⟨⟨q, ts⟩, ⟨hq, -⟩, rfl⟩ | ⟨⟨f, ts, t⟩, -, rfl⟩) | rfl | rfl | rfl
  · simp only [Efc.SigEntry.pred.injEq] at hp
    subst hp
    simp [arS, lookup_of_mem hnd hq]
  · cases hp
  · simp only [Efc.SigEntry.pred.injEq] at hp; subst hp
    simp [arS, lookup_none (hres "tp" (by simp))]
  · simp only [Efc.SigEntry.pred.injEq] at hp; subst hp
    simp [arS, lookup_none (hres "ts" (by simp))]
  · simp only [Efc.SigEntry.pred.injEq] at hp; subst hp
    simp [arS, lookup_none (hres "tick" (by simp))]

/-- **One number of arguments per name**. -/
theorem one_arity {s : Source} {l : Efc.Core.Loaded} (F : Facts s l) :
    ∀ x ∈ EnfflashVerified.Gen.evT (sig s) [], arS s x.1 = x.2 := by
  have hP := pred_arity F
  have hres : ∀ n ∈ ["tp", "ts", "tick"], n ∉ s.events.map (·.1) := by
    intro n hn hm
    have := F.reserved n (List.mem_append_left _ (List.mem_append_left _ hm))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn this
    rcases hn with rfl | rfl | rfl <;> simp at this
  intro x hx
  simp only [EnfflashVerified.Gen.evT, EnfflashVerified.Gen.OnLoaded.evE, Finset.mem_union, List.mem_toFinset,
    List.mem_append, List.mem_filterMap, List.filterMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ⟨y, hy, hyx⟩ | (⟨y, hy, hyx⟩ | hx | hx | hx)
  · rcases hy2 : y.2 with p | fn <;> rw [hy2] at hyx <;> simp only [Option.some.injEq, reduceCtorEq] at hyx
    subst hyx
    exact (hP y hy p hy2).1
  · rcases hy2 : y.2 with p | fn <;> rw [hy2] at hyx <;> simp only [Option.some.injEq, reduceCtorEq] at hyx
    subst hyx
    rw [(hP y hy p hy2).2]; exact (hP y hy p hy2).1
  · subst hx; simp [arS, lookup_none (hres "tp" (by simp))]
  · subst hx; simp [arS, lookup_none (hres "ts" (by simp))]
  · subst hx; simp [arS, lookup_none (hres "tick" (by simp))]

/-- A name that the file's signature gives as an event is not one of the program's own (`Cau_…`, `Sup_…`). -/
theorem find_pred_not_hidden {s : Source} {n : String} {p : Efc.Pred}
    (h : (sigOf s).find? n = some (.pred p)) : hidden n = false := by
  unfold Efc.Sig.find? at h
  obtain ⟨⟨g, e⟩, hfd, he⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hfd
  have hg : g = n := by simpa using List.find?_some hfd
  simp only at he
  subst he hg
  unfold sigOf at hm
  simp only [List.mem_append, List.mem_map, List.mem_filter] at hm
  rcases hm with ⟨⟨q, ts⟩, ⟨-, hq⟩, h1⟩ | ⟨⟨f, ts, t⟩, -, h1⟩
  · simp only [Prod.mk.injEq] at h1
    rw [← h1.1]; simpa using hq
  · simp only [Prod.mk.injEq] at h1
    exact absurd h1.2 (by simp)

theorem allowed_not_hidden {V : Type} [Vals V] (M : Meaning V)
    (E : Finset (String × ℕ)) (s : Source) (ok : Efc.Enftype → Bool) :
    ∀ e ∈ allowed M E (sigOf s) ok,
      e.1.1 ∉ {n | hidden n = true} := by
  rintro e ⟨p, hp, -⟩ hh
  simp only [Set.mem_setOf_eq] at hh
  rw [find_pred_not_hidden hp] at hh
  cases hh

/-! ### The rules -/

section
variable {V : Type} [Vals V] (M : Meaning V) [NamesOf M]

/-- The file's events. -/
def evs (s : Source) : Set String := {n | n ∈ s.events.map (·.1)}

/-- The names that the output leaves out. -/
def hid : Set String := {n | hidden n = true}

/-- What the loader checks of the rules: each has as many arguments as the file declares for its event. -/
def RulesAr (s : Source) : Prop := ∀ cause p ts delay next c φ, SrcItem.rule cause p ts delay next c φ ∈ s.items →
  Efc.Arity.isInternal p = false → (s.events.lookup p).map List.length = some ts.length

/-- **Each rule causes and suppresses only what EF's enforcer accepts.** -/
theorem rules_ok {s : Source} {l : Efc.Core.Loaded} (F : Facts s l) (hAr : RulesAr s)
    (hι : ∀ p ∈ evs s, NamesOf.ι M p = arS s p) {Cau Sup : Set String} (hC : ∀ p ∈ evs s, p ∉ hid → p ∈ Cau ∧ p ∈ Sup) :
    ∀ d ∈ (prg M s.items).items, Draft.Effects.RuleOK (V := VE M) hid Cau Sup d := by
  intro d hd
  obtain ⟨d, hds, rfl⟩ := List.mem_map.1 hd
  cases d with
  | rule cause p ts delay next c φ =>
    have hdec := F.declared _ hds
    simp only [declared, Bool.and_eq_true, List.contains_iff_mem] at hdec
    have hmem : p ∈ evs s := hdec.2.1
    simp only [di, Draft.Effects.RuleOK, List.length_map]
    intro hp
    have har : ts.length = arS s p := by
      have := hAr cause p ts delay next c φ hds (by simpa [hid, Named.hidden, Efc.Arity.isInternal] using hp)
      obtain ⟨us, h1, h2⟩ := Option.map_eq_some_iff.1 this
      simp only [arS, h1, h2]
    refine ⟨?_, har.trans (hι p hmem).symm⟩
    cases cause
    · exact (hC p hmem hp).2
    · exact (hC p hmem hp).1
  | let_ f p cols c => cases f <;> trivial
  | _ => trivial

/-! ### The runs -/

variable (E : Finset (String × ℕ)) (hE : ∀ x ∈ E, NamesOf.ι M x.1 = x.2)

/-- The events of the log as events of EF: the same name and arguments. -/
def g (ev : Draft.Event (voc M E).toSignature) : Draft.Event (VE M).toSignature :=
  ⟨ev.e.1.1, ev.args, ev.arity.trans (hE _ ev.e.2).symm⟩

theorem g_inj : Function.Injective (g M E hE) := by
  intro a b h
  have h1 : a.e.1.1 = b.e.1.1 := congrArg (fun ev : Draft.Event (VE M).toSignature => ev.e) h
  have h2 : a.args = b.args := congrArg (fun ev : Draft.Event (VE M).toSignature => ev.args) h
  have he : a.e = b.e := by
    apply Subtype.ext
    apply Prod.ext h1
    rw [← hE _ a.e.2, ← hE _ b.e.2, h1]
  exact Draft.Event.ext he h2

/-- The names of the events of `A`. -/
def img (A : Set (voc M E).ℰ) : Set String := {n | ∃ e ∈ A, e.1.1 = n}

theorem shown_g (A : Set (voc M E).ℰ) (hH : ∀ e ∈ A, e.1.1 ∉ hid) (C : Set (Fact V))
    (h : Draft.InDB (V := VE M) hid (img M E A) C) :
    (Draft.shown (V := VE M) hid _ C h).1 = g M E hE '' (shownF M E A C).1 := by
  ext ev
  constructor
  · rintro ⟨hH', hC⟩
    obtain ⟨⟨e, he, hn⟩, -⟩ := h _ hC hH'
    have hn : e.1.1 = ev.e := hn
    refine ⟨⟨e, ev.args, ?_⟩, ⟨he, ?_⟩, ?_⟩
    · rw [ev.arity]
      show NamesOf.ι M ev.e = e.1.2
      rw [← hn, hE _ e.2]
    · show (e.1.1, ev.args) ∈ C
      rw [hn]; exact hC
    · exact Draft.Event.ext hn rfl
  · rintro ⟨ev0, ⟨he, hC⟩, rfl⟩
    exact ⟨hH _ he, hC⟩

variable (s : Source)

/-- EF's enforcer of the file. -/
abbrev draftEnforcer : Draft.Enforcer (VE M).toSignature (img M E (Causable M E (sigOf s))) (img M E (Suppressable M E (sigOf s))) :=
  Draft.Program.enforcer (V := VE M) (prg M s.items) (tpF M) hid _ _

/-- The same state, whose obligations are for events that the enforcer accepts. -/
def Rst : Option (Draft.EState (VE M)) → Option (Draft.EState (VE M)) → Prop
  | none, none => True
  | some a, some b => a = b ∧
      Draft.Effects.OInv (V := VE M) hid (img M E (Causable M E (sigOf s))) (img M E (Suppressable M E (sigOf s))) a.Ω
  | _, _ => False

variable (hRule : ∀ d ∈ (prg M s.items).items,
  Draft.Effects.RuleOK (V := VE M) hid (img M E (Causable M E (sigOf s))) (img M E (Suppressable M E (sigOf s))) d)

theorem raw_g (D : Draft.DB (voc M E).toSignature) :
    (fun ev : Draft.Event (VE M).toSignature => (ev.e, ev.args)) '' (g M E hE '' D) =
      (fun ev : Draft.Event (voc M E).toSignature => (ev.e.1.1, ev.args)) '' D := by
  rw [Set.image_image]; rfl

theorem shownF_empty (A : Set (voc M E).ℰ) : (shownF M E A ∅).1 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => h.2

include hRule

theorem sim_mu : SimMu (g M E hE) (fileEnforcer M E s) (draftEnforcer M E s) (Rst M E s) := by
  intro s1 s2 n τ D hR
  simp only [fileEnforcer, draftEnforcer, Draft.Program.enforcer, raw_g M E hE]
  rcases s1 with _ | a <;> rcases s2 with _ | b <;> simp only [Rst] at hR
  · simp [Rst, shownF_empty]
  · obtain ⟨rfl, hO⟩ := hR
    simp only [Option.bind_some]
    rcases hm : Draft.mu (V := VE M) (prg M s.items) (tpF M) a n τ ((fun ev => (ev.e.1.1, ev.args)) '' D) with _ | r
    · simp only [hm]
      simp [Rst, shownF_empty]
    · obtain ⟨hC, hS, hO'⟩ := Draft.Effects.mu_inDB (V := VE M) hid (img M E (Causable M E (sigOf s))) (img M E (Suppressable M E (sigOf s))) (prg M s.items) hRule (tpF M) a hO n τ _ r hm
      simp only [hm, dif_pos (And.intro hC hS)]
      exact ⟨⟨rfl, hO'⟩, shown_g M E hE _ (allowed_not_hidden M E s _) _ hC, shown_g M E hE _ (allowed_not_hidden M E s _) _ hS⟩

theorem sim_nu : SimNu (g M E hE) (fileEnforcer M E s) (draftEnforcer M E s) (Rst M E s) := by
  intro s1 s2 n τ hR
  simp only [fileEnforcer, draftEnforcer, Draft.Program.enforcer]
  rcases s1 with _ | a <;> rcases s2 with _ | b <;> simp only [Rst] at hR
  · simp [Rst]
  · obtain ⟨rfl, hO⟩ := hR
    simp only [Option.bind_some]
    rcases hm : Draft.nu (V := VE M) (prg M s.items) (tpF M) a n τ with _ | ⟨r, _ | C⟩
    · simp only [hm]
      simp [Rst]
    · have hg := Draft.Effects.nu_inDB (V := VE M) hid (img M E (Causable M E (sigOf s))) (img M E (Suppressable M E (sigOf s))) (prg M s.items) hRule (tpF M) a hO n τ _ hm
      simp only [hm]
      exact ⟨⟨rfl, hg.2⟩, rfl⟩
    · have hg := Draft.Effects.nu_inDB (V := VE M) hid (img M E (Causable M E (sigOf s))) (img M E (Suppressable M E (sigOf s))) (prg M s.items) hRule (tpF M) a hO n τ _ hm
      have hC : Draft.InDB (V := VE M) hid (img M E (Causable M E (sigOf s))) C := hg.1 C rfl
      simp only [hm, dif_pos hC]
      exact ⟨⟨rfl, hg.2⟩, congrArg some (shown_g M E hE _ (allowed_not_hidden M E s _) _ hC)⟩

/-- **EF's enforcer of the file has the runs of `fileEnforcer`**, mapped by `g`. -/
theorem run_draft (ρ : EnfflashVerified.EfNew.Trace (voc M E).toSignature) :
    ∀ k, Option.Rel (Same (g M E hE) (fileEnforcer M E s) (draftEnforcer M E s) (Rst M E s))
      (EnfflashVerified.EfNew.runA (fileEnforcer M E s) ρ k)
      (EnfflashVerified.EfNew.runA (draftEnforcer M E s) (mapT (g M E hE) ρ) k) :=
  run_sim (g M E hE) (g_inj M E hE) _ _ _ ⟨rfl, fun _ h => h.elim⟩ (sim_mu M E hE s hRule) (sim_nu M E hE s hRule) ρ

end

end EnfflashVerified.Gen.Ef.EfProof
end
