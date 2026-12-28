import Proof.New.Mean
import Efc.LetNames

/-! # The names of the lets of a policy: other names mean the same (`apart_sat`) -/
namespace EnfflashVerified.Sharpen
open Draft.Formula Aeneas Aeneas.Std
open Efc.Pol (names okName mapNames)

variable {M : Meaning}

theorem str_ne {n q : String} (hn : okName n = true) (h : q ≠ n) : str q ≠ str n := by
  simp only [okName, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn
  have hb : ∀ s : String, (s.toByteArray.data.toList.map fun b => (UScalar.ofNatCore b.toNat b.toNat_lt : U8)).length =
      s.utf8ByteSize := fun s => by simp [← String.size_toByteArray]
  have h1 : n.utf8ByteSize ≤ Usize.max := by have := hn.2; scalar_tac
  have hv : ∀ s : String, s.utf8ByteSize ≤ Usize.max →
      (str s).val = s.toByteArray.data.toList.map fun b => (UScalar.ofNatCore b.toNat b.toNat_lt : U8) := fun s hs => by
    unfold str; exact (congrArg _ (dif_pos (by rw [hb]; exact hs))).trans (alloc.vec.Vec.from_val _ _)
  intro e
  by_cases hq : q.utf8ByteSize ≤ Usize.max
  · have h2 := (hv q hq).symm.trans ((congrArg _ e).trans (hv n h1))
    refine h (String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 (List.map_injective_iff.2 (fun a b hab => ?_) h2))))
    have := congrArg (fun x : U8 => x.val) hab
    simp only [UScalar.ofNatCore_val_eq] at this
    exact UInt8.toNat_inj.1 this
  · have h2 : (str q).val = [] := by
      unfold str; exact (congrArg _ (dif_neg (by rw [hb]; exact hq))).trans rfl
    have h3 : (str n).val.length = n.utf8ByteSize := by rw [hv n h1, hb]
    rw [← e, h2] at h3
    exact hn.1 (String.utf8ByteSize_eq_zero_iff.1 h3.symm)

/-- The formula has only names of `P`. -/
def Uses (P : Set String) (φ : MFOTL) : Prop := ∀ q ∈ names φ, q ∈ P

/-- `σ` with the events of a let. -/
def ext (M : Meaning) (σ : Read) (r : String) (xs : List String) (φ : MFOTL) (σ₀ : Read) : Read :=
  ⟨σ.τ, fun j => σ.D j ∪ {ev | ∃ v', ev = (r, xs.map v') ∧ φ.On M σ₀ v' j}, σ.mono⟩

theorem mem_ext {σ r xs φ σ₀ q a j} : (q, a) ∈ (ext M σ r xs φ σ₀).D j ↔
    (q, a) ∈ σ.D j ∨ q = r ∧ ∃ v', a = xs.map v' ∧ φ.On M σ₀ v' j := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨v', h, h'⟩; exact ⟨congrArg Prod.fst h, v', congrArg Prod.snd h, h'⟩
  · rintro ⟨h, v', h1, h2⟩; exact ⟨v', Prod.ext h h1, h2⟩

theorem uses_sat {P : Set String} : ∀ {φ : MFOTL}, Uses P φ → ∀ {σ σ' : Read}, σ.τ = σ'.τ →
    (∀ r ∈ P, ∀ a j, (r, a) ∈ σ.D j ↔ (r, a) ∈ σ'.D j) → ∀ v j, φ.On M σ v j ↔ φ.On M σ' v j
  | top, _, _, _, _, _, _, _ => Iff.rfl
  | eq _ _, _, _, _, _, _, _, _ => Iff.rfl
  | pred r _, h, _, _, _, hP, _, j => hP r (h r (by simp [names])) _ j
  | neg φ, h, _, _, ht, hP, v, j => not_congr (uses_sat (φ := φ) h ht hP v j)
  | note _ φ, h, _, _, ht, hP, v, j => uses_sat (φ := φ) h ht hP v j
  | .and φ ψ, h, _, _, ht, hP, v, j => and_congr (uses_sat (φ := φ) (fun q hq => h q (by simp [names, hq])) ht hP v j)
      (uses_sat (φ := ψ) (fun q hq => h q (by simp [names, hq])) ht hP v j)
  | ex _ φ, h, _, _, ht, hP, _, j => exists_congr fun _ => uses_sat (φ := φ) h ht hP _ j
  | next _ φ, h, _, _, ht, hP, v, j => by simp only [ops, ht, uses_sat (φ := φ) h ht hP]
  | prev _ φ, h, _, _, ht, hP, v, j => by simp only [ops, ht, uses_sat (φ := φ) h ht hP]
  | since _ φ ψ, h, _, _, ht, hP, v, j => by
      simp only [ops, ht, uses_sat (φ := φ) (fun q hq => h q (by simp [names, hq])) ht hP,
        uses_sat (φ := ψ) (fun q hq => h q (by simp [names, hq])) ht hP]
  | «until» _ φ ψ, h, _, _, ht, hP, v, j => by
      simp only [ops, ht, uses_sat (φ := φ) (fun q hq => h q (by simp [names, hq])) ht hP,
        uses_sat (φ := ψ) (fun q hq => h q (by simp [names, hq])) ht hP]
  | agg _ _ _ _ φ, h, _, _, ht, hP, v, j => by simp only [ops, Group, uses_sat (φ := φ) h ht hP]
  | letin e xs φ ψ, h, σ, σ', ht, hP, v, j =>
      uses_sat (φ := ψ) (σ := ext M σ e xs φ σ) (σ' := ext M σ' e xs φ σ') (fun q hq => h q (by simp [names, hq])) ht
        (fun q hq a j => by
          rw [mem_ext, mem_ext, hP q hq]
          simp only [uses_sat (φ := φ) (fun q hq => h q (by simp [names, hq])) ht hP]) v j

theorem frees_mapNames {g} : ∀ {φ : MFOTL}, (mapNames g φ).frees = φ.frees
  | top | pred _ _ | eq _ _ | agg _ _ _ _ _ => rfl
  | neg φ | next _ φ | prev _ φ | note _ φ => frees_mapNames (φ := φ)
  | .and φ ψ | since _ φ ψ | «until» _ φ ψ => by simp only [mapNames, ops, frees_mapNames (φ := φ), frees_mapNames (φ := ψ)]
  | ex _ φ => by simp only [mapNames, ops, frees_mapNames (φ := φ)]
  | letin _ _ _ ψ => frees_mapNames (φ := ψ)

/-- Other names for events and lets, which stay different. -/
theorem sat_mapNames {g : String → String} {P : Set String} (hg : ∀ q ∈ P, ∀ r ∈ P, g q = g r ↔ q = r) :
    ∀ {φ : MFOTL}, Uses P φ → ∀ {σ σ' : Read}, σ.τ = σ'.τ → (∀ r ∈ P, ∀ a j, (r, a) ∈ σ.D j ↔ (g r, a) ∈ σ'.D j) →
    ∀ v j, φ.On M σ v j ↔ (mapNames g φ).On M σ' v j
  | top, _, _, _, _, _, _, _ => Iff.rfl
  | eq _ _, _, _, _, _, _, _, _ => Iff.rfl
  | pred r _, h, _, _, _, hP, _, j => hP r (h r (by simp [names])) _ j
  | neg φ, h, _, _, ht, hP, v, j => not_congr (sat_mapNames hg (φ := φ) h ht hP v j)
  | note _ φ, h, _, _, ht, hP, v, j => sat_mapNames hg (φ := φ) h ht hP v j
  | .and φ ψ, h, _, _, ht, hP, v, j => and_congr (sat_mapNames hg (φ := φ) (fun q hq => h q (by simp [names, hq])) ht hP v j)
      (sat_mapNames hg (φ := ψ) (fun q hq => h q (by simp [names, hq])) ht hP v j)
  | ex _ φ, h, _, _, ht, hP, _, j => exists_congr fun _ => sat_mapNames hg (φ := φ) h ht hP _ j
  | next _ φ, h, _, _, ht, hP, v, j => by simp only [mapNames, ops, ht, sat_mapNames hg (φ := φ) h ht hP]
  | prev _ φ, h, _, _, ht, hP, v, j => by simp only [mapNames, ops, ht, sat_mapNames hg (φ := φ) h ht hP]
  | since _ φ ψ, h, _, _, ht, hP, v, j => by
      simp only [mapNames, ops, ht, sat_mapNames hg (φ := φ) (fun q hq => h q (by simp [names, hq])) ht hP,
        sat_mapNames hg (φ := ψ) (fun q hq => h q (by simp [names, hq])) ht hP]
  | «until» _ φ ψ, h, _, _, ht, hP, v, j => by
      simp only [mapNames, ops, ht, sat_mapNames hg (φ := φ) (fun q hq => h q (by simp [names, hq])) ht hP,
        sat_mapNames hg (φ := ψ) (fun q hq => h q (by simp [names, hq])) ht hP]
  | agg _ _ _ _ φ, h, _, _, ht, hP, v, j => by
      simp only [mapNames, ops, Group, sat_mapNames hg (φ := φ) h ht hP, frees_mapNames]
  | letin e xs φ ψ, h, σ, σ', ht, hP, v, j =>
      sat_mapNames hg (φ := ψ) (σ := ext M σ e xs φ σ) (σ' := ext M σ' (g e) xs (mapNames g φ) σ')
        (fun q hq => h q (by simp [names, hq])) ht
        (fun q hq a j => by
          rw [mem_ext, mem_ext, hP q hq, hg q hq e (h e (by simp [names]))]
          simp only [sat_mapNames hg (φ := φ) (fun q hq => h q (by simp [names, hq])) ht hP]) v j

/-- The events of the trace have names of `evs`. -/
def Named (evs : List String) (σ : Trace) : Prop := ∀ i, ∀ ev ∈ σ.D i, ∃ e ∈ evs, ev.1 = str e

theorem Named.not_mem {evs σ} (h : Named evs σ) {q} (hq : okName q = true) (hn : q ∉ evs) (a j) : (str q, a) ∉ σ.D j := fun hm => by
  obtain ⟨e, he, h1⟩ := h j _ hm
  exact str_ne hq (fun h : e = q => hn (h ▸ he)) h1.symm

theorem Named.not_on {evs σ} (h : Named evs σ) {q} (hq : okName q = true) (hn : q ∉ evs) (a j) : (q, a) ∉ σ.toRead.D j := by
  rintro ⟨⟨n, b⟩, hm, rfl, -⟩
  exact h.not_mem hq hn b j hm

/-- The policy with other names for its lets means the same. -/
theorem apart_sat {evs ls ns : List String} {φ φ' : MFOTL} (h : Efc.Pol.apart evs ls ns φ = some φ')
    {σ : Trace} (hσ : Named evs σ) {v j} : φ'.sat M σ v j ↔ φ.sat M σ v j := by
  unfold Efc.Pol.apart at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨hlen, hd, hl, hc⟩ := hc
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hl hc
    have hi : ∀ q ∈ ls, ∃ h : ls.idxOf q < ns.length, ns.getD (ls.idxOf q) q = ns[ls.idxOf q] :=
      fun q hq => ⟨(List.idxOf_lt_length_iff.2 hq).trans_le hlen, List.getD_eq_getElem _ _ _⟩
    refine sat_on.trans (Iff.trans ?_ sat_on.symm)
    refine (sat_mapNames (P := {q | q ∈ names φ}) (fun q hq r hr => ?_) (fun _ h => h) rfl (fun r hr a j => ?_) v j).symm
    · simp only [List.contains_iff_mem]
      by_cases h1 : q ∈ ls <;> by_cases h2 : r ∈ ls <;> simp only [h1, h2, if_true, if_false]
      · obtain ⟨a, ha⟩ := hi q h1; obtain ⟨b, hb⟩ := hi r h2
        rw [ha, hb]
        by_cases hqr : q = r
        · subst hqr; simp
        · refine iff_of_false (fun e => hqr ?_) hqr
          exact (List.idxOf_inj h1).1 ((List.Nodup.getElem_inj_iff hd).1 e)
      · obtain ⟨a, ha⟩ := hi q h1
        rw [ha]
        have h3 := hc _ (List.getElem_mem a)
        exact iff_of_false (fun e => h3.2 (e ▸ hr)) fun e => h2 (e ▸ h1)
      · obtain ⟨b, hb⟩ := hi r h2
        rw [hb]
        have h3 := hc _ (List.getElem_mem b)
        exact iff_of_false (fun e => h3.2 (e ▸ hq)) fun e => h1 (e ▸ h2)
    · simp only [List.contains_iff_mem]
      split
      · rename_i h1
        obtain ⟨a, ha⟩ := hi r h1
        rw [ha]
        exact iff_of_false (hσ.not_on (hl r h1).1 (hl r h1).2 _ _)
          (hσ.not_on (hc _ (List.getElem_mem a)).1.1 (hc _ (List.getElem_mem a)).1.2 _ _)
      · rfl
  · cases h

/-- New names for lets of obligations -/
theorem renameLets_sat {evs : List String} {φ φ' : MFOTL} (h : Efc.Pol.renameLets evs φ = some φ') {σ : Trace} (hσ : Named evs σ) {v j} :
    φ'.sat M σ v j ↔ φ.sat M σ v j := by
  unfold Efc.Pol.renameLets at h
  dsimp only at h
  split at h
  · cases h; rfl
  · exact apart_sat h hσ

theorem apart_fv {evs ls ns : List String} {φ φ' : MFOTL} (h : Efc.Pol.apart evs ls ns φ = some φ') : φ'.fv = φ.fv := by
  unfold Efc.Pol.apart at h
  split at h <;> cases h
  rw [fv_frees, fv_frees, frees_mapNames]

theorem renameLets_fv {evs : List String} {φ φ' : MFOTL} (h : Efc.Pol.renameLets evs φ = some φ') : φ'.fv = φ.fv := by
  unfold Efc.Pol.renameLets at h
  dsimp only at h
  split at h
  · cases h; rfl
  · exact apart_fv h

end EnfflashVerified.Sharpen
#print axioms EnfflashVerified.Sharpen.renameLets_sat
