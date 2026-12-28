/-
  **From ideal hosts to real ones** (`enforces_of_ideal`). A real host may fail to return from a call (division
  by zero, an exception in Python). The ideal host for it (`idealHost`) gives the value that `M` says on every
  call. Where the engine returns with the real host, it returns the same with the ideal one (`keyLemma`), so
  the two enforcers run alike until the real one stops (`run_alike`).
-/
import Proof.Named.Engine
import Proof.Named.IdealHost
import Proof.Named.Monotone

namespace EnfflashVerified.Gen.OnLoaded
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore
open EnfflashVerified.EfNew (Trace runA proLoop proRange iter)
open Classical

variable {V : Type} [Vals V]

variable (M : Meaning V) (H : Host V) (sg : Efc.Sig) (l : Efc.Core.Loaded)

/-- The ideal host for `H`: every call of a function or a test returns, with the value that `M` gives;
    comparison and hashing are those of `H`, and so are aggregations, which fail with one fixed error where `H`
    gives no rows. -/
noncomputable def idealHost (num : Numbers) : (Host V) where
  F := H.F
  funs := H.funs
  const := H.const
  insp := H.insp
  key := H.key
  rowKey := H.rowKey
  calls :=
    { call := fun x f args => if num.dom.fn f.val then
        .ok (if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none) else H.calls.call x f args
      check := fun x f args => if num.dom.test f.val then
        .ok (decide (∃ op x y, l.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1))) else H.calls.check x f args
      aggregate := fun x f rows => if num.dom.op f.val then if h : ∃ out, H.calls.aggregate x f rows = .ok out then .ok h.choose
        else .fail .maximumSizeExceeded else H.calls.aggregate x f rows }

/-- **An ideal host exists for every real one.** -/
theorem idealHost_behaves {num : Numbers} (h : Behaves M H l num) : Ideal.Behaves M (idealHost M H l num) l num where
  call _ _ hd := if_pos hd
  check _ _ hd := ⟨_, if_pos hd, decide_eq_true_iff⟩
  aggregate f rows hX out ho := by
    change (if num.dom.op f.val then if h : ∃ out, H.calls.aggregate H.funs f rows = .ok out then Result.ok h.choose
      else .fail .maximumSizeExceeded else H.calls.aggregate H.funs f rows) = _ at ho
    split at ho
    swap
    · exact h.aggregate f rows hX _ ho
    split at ho
    · rename_i hx; cases Result.ok_injective ho; exact h.aggregate f rows hX _ hx.choose_spec
    · simp at ho
  returns f rows hd := by
    show Ret (if num.dom.op f.val then if h : ∃ out, H.calls.aggregate H.funs f rows = .ok out then Result.ok h.choose
      else .fail .maximumSizeExceeded else H.calls.aggregate H.funs f rows) _
    rw [if_pos hd]
    split
    · exact ret_ok.2 trivial
    · exact ret_fail

/-- `J` returns at least where `I` does, with the same result. -/
def CallsLe {F : Type} (I J : coll.Functions F V) (funs : F) : Prop :=
  (∀ f a r, I.call funs f a = .ok r → J.call funs f a = .ok r) ∧
  (∀ f a r, I.check funs f a = .ok r → J.check funs f a = .ok r) ∧
  (∀ f a r, I.aggregate funs f a = .ok r → J.aggregate funs f a = .ok r)

theorem idealHost_le {num : Numbers} (h : Behaves M H l num) : CallsLe H.calls (idealHost M H l num).calls H.funs :=
  ⟨fun f a r hr => by
     by_cases hd : num.dom.fn f.val
     · exact (if_pos hd).trans (congrArg Result.ok (h.call f a r hr).symm)
     · exact (if_neg hd).trans hr,
   fun f a r hr => by
     by_cases hd : num.dom.test f.val
     · exact (if_pos hd).trans (congrArg Result.ok (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (h.check f a r hr).symm)))
     · exact (if_neg hd).trans hr,
   fun f a r hr => by
     show (if num.dom.op f.val then if h : ∃ out, H.calls.aggregate H.funs f a = .ok out then Result.ok h.choose
       else .fail .maximumSizeExceeded else H.calls.aggregate H.funs f a) = _
     by_cases hd : num.dom.op f.val
     swap
     · rw [if_neg hd]; exact hr
     rw [if_pos hd]
     have hx : ∃ out, H.calls.aggregate H.funs f a = .ok out := ⟨r, hr⟩
     rw [dif_pos hx]
     exact congrArg Result.ok (Result.ok_injective (hx.choose_spec.symm.trans hr))⟩

/-- **The key lemma**: whenever the engine returns with the calls `I`, it returns the same with `J`. -/
def KeyLemma : Prop :=
  ∀ {F V R : Type} (K : coll.Key V) (T : coll.Tuple R V) (I J : coll.Functions F V) (funs : F),
    (∀ f a r, I.call funs f a = .ok r → J.call funs f a = .ok r) →
    (∀ f a r, I.check funs f a = .ok r → J.check funs f a = .ok r) →
    (∀ f a r, I.aggregate funs f a = .ok r → J.aggregate funs f a = .ok r) →
  ∀ (e : engine.Engine V R) (prog : engine.Program V) (now : U64) (D : alloc.vec.Vec (U32 × R)),
    (∀ e', engine.Engine.react K T I e prog funs now D = .ok e' → engine.Engine.react K T J e prog funs now D = .ok e') ∧
    (∀ x, engine.Engine.act K T I e prog funs now D = .ok x → engine.Engine.act K T J e prog funs now D = .ok x)

theorem keyLemma : KeyLemma := by
  intro F V R K T I J funs h1 h2 h3 e prog now D
  have h : HostMono.FunsLe ⟨Set.univ, True, true⟩ I J funs :=
    ⟨fun f a => .of (h1 f a), fun f a => .of (h2 f a), fun f a => .of (h3 f a)⟩
  exact ⟨fun _ hr => (HostMono.engine_Engine_react_le K T h _ _ _ _).eq_ok hr,
    fun _ hr => (HostMono.engine_Engine_act_le K T h _ _ _ _).eq_ok hr⟩

/-! ### The two enforcers run alike until the real one stops -/
section
variable (E : Finset (String × ℕ)) (ord : ℕ → DB (voc M E).toSignature → List (Draft.Event (voc M E).toSignature))
  {num : Numbers} (hb : Behaves M H l num)
include hb

theorem react_ideal {prog e n τ evs e'} (h : react M E H l prog e n τ evs = .ok e') :
    react M E (idealHost M H l num) l prog e n τ evs = .ok e' := by
  have hc := idealHost_le M H l hb
  refine May.eq_ok (p := fun e' => react M E (idealHost M H l num) l prog e n τ evs = .ok e') ?_ h
  unfold react
  refine May.bind (may_of_eq_ok fun _ h => h) fun now hnow => ?_
  refine May.bind (may_of_eq_ok fun _ h => h) fun D hD => ?_
  simp only [hnow, hD, Std.bind_ok]
  exact may_of_eq_ok fun _ hr => (keyLemma _ _ _ _ _ hc.1 hc.2.1 hc.2.2 _ _ _ _).1 _ hr

theorem act_ideal {prog e n τ x} (h : act M E H l prog e n τ = .ok x) :
    act M E (idealHost M H l num) l prog e n τ = .ok x := by
  have hc := idealHost_le M H l hb
  refine May.eq_ok (p := fun x => act M E (idealHost M H l num) l prog e n τ = .ok x) ?_ h
  unfold act
  refine May.bind (may_of_eq_ok fun _ h => h) fun now hnow => ?_
  refine May.bind (may_of_eq_ok fun _ h => h) fun D hD => ?_
  simp only [hnow, hD, Std.bind_ok]
  exact may_of_eq_ok fun _ hr => (keyLemma _ _ _ _ _ hc.1 hc.2.1 hc.2.2 _ _ _ _).2 _ hr

theorem mu_alike (s : State V) (n τ D) :
    (enforcer M E H sg l ord).μ s n τ D = (.stopped, visible M E l _ ∅, visible M E l _ ∅) ∨
    (enforcer M E H sg l ord).μ s n τ D = (enforcer M E (idealHost M H l num) sg l ord).μ s n τ D := by
  cases s with
  | stopped => exact .inr rfl
  | illegal => exact .inr rfl
  | running prog e =>
    by_cases hex : ∃ a, react M E H l prog e n τ (ord n D) = .ok a
    · obtain ⟨a, ha⟩ := hex
      right; simp only [enforcer, value?_ok ha, value?_ok (react_ideal M H l E hb ha)]
    · left; simp only [enforcer, value?_none hex]

theorem nu_alike (s : State V) (n t) :
    (enforcer M E H sg l ord).ν s n t = (.stopped, none) ∨
    (enforcer M E H sg l ord).ν s n t = (enforcer M E (idealHost M H l num) sg l ord).ν s n t := by
  cases s with
  | stopped => exact .inr rfl
  | illegal => exact .inr rfl
  | running prog e =>
    by_cases hex : ∃ a, act M E H l prog e n t = .ok a
    · obtain ⟨a, ha⟩ := hex
      right; simp only [enforcer, value?_ok ha, value?_ok (act_ideal M H l E hb ha)]
    · left; simp only [enforcer, value?_none hex]

theorem loop_alike : ∀ (ts : List ℕ) (s : State V) (σ : Trace (voc M E).toSignature) (st : (State V) × Trace (voc M E).toSignature),
    proLoop (enforcer M E (idealHost M H l num) sg l ord) ts (s, σ) = some st →
    ∃ st' : (State V) × Trace (voc M E).toSignature, proLoop (enforcer M E H sg l ord) ts (s, σ) = some st' ∧
      (st'.1 = .stopped ∨ st' = st)
  | [], s, σ, st, h => ⟨_, rfl, .inr (Option.some.inj h)⟩
  | t :: ts, s, σ, st, h => by
    rcases nu_alike M H sg l E ord hb s σ.len t with hs | hs
    · refine ⟨(.stopped, σ), ?_, .inl rfl⟩
      simp only [proLoop, hs]; exact enLoop_stopped M E H sg l ord ts σ
    · rcases hν : (enforcer M E (idealHost M H l num) sg l ord).ν s σ.len t with ⟨s1, _ | C⟩
      · simp only [proLoop, hν] at h
        simp only [proLoop, hs, hν]
        exact loop_alike ts s1 σ st h
      · simp only [proLoop, hν] at h
        obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        simp only [proLoop, hs, hν]; rw [h1]
        exact loop_alike ts s1 σ1 st h2

/-- **The real run is the ideal one, until the engine stops.** -/
theorem run_alike {ρ : Trace (voc M E).toSignature} (hρ : ρ.length = ⊤)
    (hrun : ∀ k, ∃ st, runA (enforcer M E (idealHost M H l num) sg l ord) ρ k = some st) :
    ∀ k, ∃ st : (State V) × Trace (voc M E).toSignature, runA (enforcer M E H sg l ord) ρ k = some st ∧
      (st.1 = .stopped ∨ runA (enforcer M E (idealHost M H l num) sg l ord) ρ k = some st)
  | 0 => ⟨_, rfl, .inr rfl⟩
  | k + 1 => by
    obtain ⟨⟨s, σ⟩, hk, hs⟩ := run_alike hρ hrun k
    obtain ⟨hfin, hlast⟩ := run_last _ hρ k _ hk
    rcases mu_alike M H sg l E ord hb s σ.len (ρ.τ k) (ρ.D k) with hμ | hμ
    · obtain ⟨σ', h⟩ := iter_stop M E H sg l ord hρ hμ hfin hlast
      exact ⟨_, (run_succ' _ hk).trans h, .inl rfl⟩
    · rcases hs with hs | hs
      · cases (show s = .stopped from hs)
        obtain ⟨σ', h⟩ := iter_stop M E H sg l ord hρ (s := .stopped) rfl hfin hlast
        exact ⟨_, (run_succ' _ hk).trans h, .inl rfl⟩
      · obtain ⟨st, h1⟩ := hrun (k + 1)
        have h2 := h1
        rw [run_succ' _ hs] at h2
        rcases hm : (enforcer M E (idealHost M H l num) sg l ord).μ s σ.len (ρ.τ k) (ρ.D k) with ⟨s1, C, S⟩
        simp only [iter, hm] at h2
        obtain ⟨σ1, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨st', h5, h6⟩ := loop_alike M H sg l E ord hb _ s1 σ1 st h4
        refine ⟨st', ?_, h6.imp id fun h => by rw [h]; exact h1⟩
        rw [run_succ' _ hk]; simp only [iter, hμ, hm]; rw [h3]; exact h5
end

/-- **The statement for ideal hosts implies the one for real hosts.** -/
theorem enforces_of_ideal (h : Ideal.Enforces V) : Enforces V := by
  intro py fs sg f l hc M hM hge hfl
  obtain ⟨E, hE, φ, h1, h2, num, h3, h4⟩ := h py fs sg f l hc M hM hge hfl
  refine ⟨E, hE, φ, h1, h2, num, h3, fun H hb ord hord ρ hρ hsig => ?_⟩
  obtain ⟨σ', hsat, hrun⟩ := h4 _ (idealHost_behaves M H l hb) ord hord ρ hρ hsig
  refine ⟨σ', hsat, fun k => ?_⟩
  obtain ⟨⟨s, σ⟩, hk, hs⟩ := run_alike M H sg l E ord hb hρ (fun k => let ⟨s, σ, h, _⟩ := hrun k; ⟨(s, σ), h⟩) k
  refine ⟨s, σ, hk, ?_⟩
  rcases hs with hs | hs
  · cases (show s = .stopped from hs); exact ⟨fun h => (by cases h), fun h => absurd rfl h⟩
  · obtain ⟨s2, σ2, h5, h6, h7⟩ := hrun k
    cases hs.symm.trans h5; exact ⟨h6, h7⟩

end EnfflashVerified.Gen.OnLoaded
