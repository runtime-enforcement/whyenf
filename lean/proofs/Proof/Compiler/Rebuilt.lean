/-
  **A let of the revalidated formula** that is not a held let is its let in the enforcement
  result made again: `rebuildTable`, then `rebuildNow` (`rebuilt_let`).
-/
import Proof.Compiler.SinceBody
import Proof.Compiler.NoNeg

namespace EnfflashVerified
open Efc

/-- A key-keeping `mapM` over a map: each entry found comes from the entry of its key. -/
theorem amap_mapM_find {α : Type} {F : String × α → Except String (String × α)}
    (hF : ∀ k a k' a', F (k, a) = .ok (k', a') → k' = k) :
    ∀ {m0 lm : List (String × α)}, m0.mapM F = .ok lm → ∀ {x : String} {a : α},
      AMap.find lm x = some a → ∃ a0, AMap.find m0 x = some a0 ∧ F (x, a0) = .ok (x, a)
  | [], lm, h, x, a, hf => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp [AMap.find] at hf
  | (k, a0) :: m0, lm, h, x, a, hf => by
    rw [List.mapM_cons] at h
    obtain ⟨⟨k', a'⟩, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hk := hF _ _ _ _ h1
    rw [hk] at h1
    by_cases hkx : k = x
    · subst hkx
      have : a' = a := by simpa [AMap.find, hk] using hf
      subst this
      exact ⟨a0, by simp [AMap.find], h1⟩
    · have hne : (k == x) = false := by simpa using hkx
      have hne' : (k' == x) = false := by rw [hk]; exact hne
      have hf' : AMap.find rest x = some a := by simpa [AMap.find, hne'] using hf
      obtain ⟨b, hb, hfb⟩ := amap_mapM_find hF h2 hf'
      exact ⟨b, by simpa [AMap.find, hne] using hb, hfb⟩

/-- `heldFix` leaves a let that is not held as it is. -/
theorem heldFix_find {held : List Enf.LetD} {lm : Efc.AMap Enf.TLet} {x : String}
    (hx : ∀ ld ∈ held, ld.name ≠ x) {tl : Enf.TLet}
    (hf : AMap.find (lm.map fun (k, tl) => (k, EF.heldFix held k tl)) x = some tl) :
    AMap.find lm x = some tl := by
  unfold AMap.find at hf ⊢
  rw [List.find?_map] at hf
  simp only [Option.map_map, Option.map_eq_some_iff] at hf
  obtain ⟨⟨k, tl0⟩, hfd, he⟩ := hf
  have hk : k = x := by
    have := List.find?_some hfd
    simpa [Function.comp_def] using this
  subst hk
  have hfd' : List.find? (fun p => p.1 == k) lm = some (k, tl0) := by
    simpa [Function.comp_def] using hfd
  rw [hfd']
  simp only [Function.comp_apply, EF.heldFix] at he
  cases hfl : held.find? (·.name == k) with
  | none => rw [hfl] at he; simpa using he
  | some ld' =>
    have := List.mem_of_find?_eq_some hfl
    have hn' : ld'.name = k := by simpa using List.find?_some hfl
    exact absurd hn' (hx ld' this)

/-- **The let of the revalidated formula**, for a let that is not held. -/
theorem rebuilt_let {sg : Efc.Sig} {tnf tnf' : Enf.TNFormula}
    {lm : Efc.AMap Enf.TLet}
    (hm : tnf.letMap.mapM (fun (k, tl) => do
        let tl ← EF.rebuildAgg sg tnf.aggReplays (true && (EF.letPols tnf).any (·.1 == tl.name)) tl
        let tl ← EF.rebuildTable sg tnf.tableReplays (EF.letCaused tnf tl.name || true &&
          (EF.letSuppressed tnf tl.name || true && (EF.letPols tnf).any (·.1 == tl.name))) tl
        pure (k, ← EF.rebuildNow sg tnf.nowReplays (EF.letCaused tnf)
        (EF.letSuppressed tnf) tl true (fun x => true && (EF.letPols tnf).any (·.1 == x))
        (fun x => true && (EF.letPols tnf).contains (x, true))
        (fun x => true && (EF.letPols tnf).contains (x, false)))) = .ok lm)
    {held : List Enf.LetD} (hlm : tnf'.letMap = lm.map fun (k, tl) => (k, EF.heldFix held k tl))
    {x : String} (hx : ∀ ld ∈ held, ld.name ≠ x) {tl : Enf.TLet} (hf : AMap.find tnf'.letMap x = some tl) :
    ∃ tlo tl0 tl1, AMap.find tnf.letMap x = some tlo ∧
      EF.rebuildAgg sg tnf.aggReplays (true && (EF.letPols tnf).any (·.1 == tlo.name)) tlo = .ok tl0 ∧
      EF.rebuildTable sg tnf.tableReplays (EF.letCaused tnf tl0.name || true &&
          (EF.letSuppressed tnf tl0.name || true && (EF.letPols tnf).any (·.1 == tl0.name))) tl0 = .ok tl1 ∧
      EF.rebuildNow sg tnf.nowReplays (EF.letCaused tnf) (EF.letSuppressed tnf) tl1 true
        (fun x => true && (EF.letPols tnf).any (·.1 == x))
        (fun x => true && (EF.letPols tnf).contains (x, true))
        (fun x => true && (EF.letPols tnf).contains (x, false)) = .ok tl := by
  rw [hlm] at hf
  have hf' := heldFix_find hx hf
  obtain ⟨tlo, h0, hF⟩ := amap_mapM_find (fun k a k' a' h => by
      obtain ⟨_, -, h⟩ := bind_ok' h
      obtain ⟨_, -, h⟩ := bind_ok' h
      obtain ⟨_, -, h⟩ := bind_ok' h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1.symm) hm hf'
  obtain ⟨tl0, ha, hF⟩ := bind_ok' hF
  obtain ⟨tl1, h1, hF⟩ := bind_ok' hF
  obtain ⟨tl2, h2, hF⟩ := bind_ok' hF
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hF
  obtain ⟨-, rfl⟩ := hF
  exact ⟨tlo, tl0, tl1, h0, ha, h1, h2⟩

end EnfflashVerified

namespace EnfflashVerified
open Efc

/-- What `replayBodiesOk` checks: a replay of a name has the (plain) body of its let in the
    formula's let map. -/
theorem replayBodiesOk_spec {tnf : Enf.TNFormula} (h : EF.replayBodiesOk tnf = true)
    {c : Efc.Span × Bool × List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some (c, m, f, d)) {reps : List Enf.NowReplay}
    (hreps : reps = tnf.nowReplays ∨ reps = tnf.tableReplays) {x : String}
    {r : (Efc.Span × Bool × List Enf.LetD) × Enf.LetMap × Option (List Efc.TVar) × Enf.TF}
    (hr : AMap.find reps x = some r) :
    ∃ ld, AMap.find m x = some ld ∧ F.beq ld.body r.2.2.2 = true ∧ ld.body.plain = true ∧
      r.2.2.2.plain = true ∧ (Enf.stripExists r.2.2.2).plain = true := by
  unfold EF.replayBodiesOk at h
  rw [hmr] at h
  simp only at h
  have hmem : (x, r) ∈ tnf.nowReplays ++ tnf.tableReplays := by
    have h1 := List.mem_of_find?_eq_some (l := reps) (p := fun p => p.1 == x) (a := (x, r)) (by
      unfold AMap.find at hr
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨⟨k, r'⟩, hf, rfl⟩ := hr
      have := List.find?_some hf
      simp only [beq_iff_eq] at this
      subst this; exact hf)
    rcases hreps with rfl | rfl
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ h1
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 _ hmem
  obtain ⟨b, a, hd, m', vs, body⟩ := r
  simp only at this ⊢
  split at this
  · rename_i ld hld
    simp only [Bool.and_eq_true] at this
    exact ⟨ld, hld, this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · cases this

/-- What `replayBodiesOk` checks of the aggregations: a replay of a name has the body of its let
    in the formula's let map, one aggregation of a plain formula. -/
theorem replayBodiesOk_agg {tnf : Enf.TNFormula} (h : EF.replayBodiesOk tnf = true)
    {c : Efc.Span × Bool × List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some (c, m, f, d)) {x : String}
    {r : (Efc.Span × Bool × List Enf.LetD) × Enf.LetMap × Option (List Efc.TVar) × Enf.TF}
    (hr : AMap.find tnf.aggReplays x = some r) :
    ∃ ld, AMap.find m x = some ld ∧ F.beq ld.body r.2.2.2 = true ∧ ld.body.aggPlain = true ∧
      r.2.2.2.aggPlain = true := by
  unfold EF.replayBodiesOk at h
  rw [hmr] at h
  simp only at h
  have hmem : (x, r) ∈ tnf.aggReplays := by
    unfold AMap.find at hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨⟨k, r'⟩, hf, rfl⟩ := hr
    have := List.find?_some hf
    simp only [beq_iff_eq] at this
    subst this; exact List.mem_of_find?_eq_some hf
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 _ hmem
  obtain ⟨b, a, hd, m', vs, body⟩ := r
  simp only at this ⊢
  split at this
  · rename_i ld hld
    simp only [Bool.and_eq_true] at this
    exact ⟨ld, hld, this.1.1, this.1.2, this.2⟩
  · cases this

end EnfflashVerified

namespace EnfflashVerified
open Efc

/-- What `letVarsOk` checks, for a let of `lf` and its let in the revalidated formula. -/
theorem letVarsOk_spec {sg : Efc.Sig} {lf : LFormula TVar} {tnf tnf' : Enf.TNFormula}
    (h : EF.letVarsOk sg lf tnf = true) (hrv : EF.revalidate sg tnf true = .ok tnf')
    {d : Efc.LetDef TVar} (hd : d ∈ lf.lets) {tl : Enf.TLet} (htl : AMap.find tnf'.letMap d.name = some tl)
    {r : Enf.NowReplay} (hr : r ∈ tnf.nowReplays ++ tnf.tableReplays) (hrn : r.1 = d.name) :
    EF.letVarsOne d.args r.2.2.2.2 tl = true := by
  unfold EF.letVarsOk at h
  rw [hrv] at h
  simp only at h
  have := List.all_eq_true.1 h d hd
  rw [htl] at this
  have := List.all_eq_true.1 this r hr
  simpa [hrn] using this

end EnfflashVerified

namespace EnfflashVerified
open Efc

/-- What `switchReservedOk` checks for a let of the map: its switch reads no obligation. -/
theorem switchReservedOk_spec {tnf : Enf.TNFormula} (h : EF.switchReservedOk tnf = true) {x : String}
    {tl : Enf.TLet} (hf : AMap.find tnf.letMap x = some tl) :
    (∀ t, tl.switchPos = some (.now t) → EF.trigNamesOk true t = true) ∧
    (∀ i t, tl.switchPos = some (.once i t) → EF.trigNamesOk true t = true) ∧
    (∀ i l r, tl.switchPos = some (.since i l r) → EF.trigNamesOk false l = true ∧ EF.trigNamesOk true r = true) := by
  have hm := amap_find_mem hf
  unfold EF.switchReservedOk at h
  have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h _ hm)).2
  simp only at this
  refine ⟨fun t ht => ?_, fun i t ht => ?_, fun i l r ht => ?_⟩ <;> rw [ht] at this <;> simpa using this

/-- `switchReservedOk` of a negative `.now` switch. -/
theorem switchReservedOk_neg {tnf : Enf.TNFormula} (h : EF.switchReservedOk tnf = true) {x : String}
    {tl : Enf.TLet} (hf : AMap.find tnf.letMap x = some tl) {t : Enf.Trigger} (ht : tl.switchNeg = some (.now t)) :
    EF.trigNamesOk true t = true := by
  have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h _ (amap_find_mem hf))).1
  rw [ht] at this; simpa using this

/-- `trigNamesOk` as the meaning lemmas read it. -/
theorem trigNamesOk_spec {pos : Bool} {t : Enf.Trigger} (h : EF.trigNamesOk pos t = true) :
    ∀ n ∈ Efc.fNames (t.toFormula pos), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true :=
  fun n hn => by simpa using List.all_eq_true.1 h n hn

end EnfflashVerified

namespace EnfflashVerified
open Efc

/-- `rebuildNow` keeps the let's name, parameters and filter flags. -/
theorem rebuildNow_flags {sg : Efc.Sig} {reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool}
    {tl tl' : Enf.TLet} (h : EF.rebuildNow sg reps caused suppressed tl true need needMinus needPlus = .ok tl') :
    tl'.forceFilter = tl.forceFilter ∧ tl'.probeFilter = tl.probeFilter := by
  unfold EF.rebuildNow at h
  repeat' (split at h <;> try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h)
  all_goals first
    | (cases h; done)
    | (injection h with h; subst h; exact ⟨rfl, rfl⟩)
    | (simp_all; done)

end EnfflashVerified
