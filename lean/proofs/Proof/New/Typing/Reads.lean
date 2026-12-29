/-
  **What `front` hands over** (F2, F3): a formula that `resugar` reads has only floats that keep their bits (it tests that), and the free variables of the
  policy; if each LET of the policy has exactly its free variables as parameters and each use the right number of arguments, so it is in the formula (`WL`). The first pass keeps all this.
-/
import Proof.New.Typing.Canon
import Proof.New.Bridge.Resugar
import Proof.New.LetNames
import Proof.Front.QuantFv
import Efc.First
import Proof.New.Checks.Passes
import Proof.Front.Chain
set_option linter.unusedVariables false
open Efc Efc.Pol
open EnfflashVerified (MFOTL)
open EnfflashVerified.Bridge (ok_bind not_no)
open EnfflashVerified.Passes (WL WLF WLL Params)
namespace Reads

mutual
/-- The constants of the formula are canonical (`Canon.dom`): floats keep their bits. -/
def CT {ν : Type} : Efc.Term ν → Prop
  | .var _ => True
  | .const d => Canon.dom d
  | .app _ ts => CTs ts
def CTs {ν : Type} : List (Efc.Term ν) → Prop
  | [] => True
  | t :: ts => CT t ∧ CTs ts
end
mutual
def CF {ν : Type} : F ν Unit → Prop
  | .mk f _ => CFo f
def CFo {ν : Type} : Form ν Unit → Prop
  | .TT | .FF => True
  | .eqConst t d => CT t ∧ Canon.dom d
  | .pred _ ts => CTs ts
  | .pred' _ ts f => CTs ts ∧ CF f
  | .flet _ _ _ f g | .flet' _ _ _ f g => CF f ∧ CF g
  | .agg _ _ x _ f => CT x ∧ CF f
  | .top _ _ x _ f => CTs x ∧ CF f
  | .type f _ | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .label _ f => CF f
  | .and _ fs | .or _ fs => CFs fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => CF f ∧ CF g
def CFs {ν : Type} : List (F ν Unit) → Prop
  | [] => True
  | f :: fs => CF f ∧ CFs fs
end

/-- **The LETs of the policy**: the parameters are different and are exactly the free variables of the formula, and a use has as many arguments as
    the LET has parameters (`K`: the LETs in scope). -/
def PX (K : List (String × ℕ)) : MFOTL → Prop
  | .top | .eq .. => True
  | .pred e ts => ∀ n, K.lookup e = some n → ts.length = n
  | .letin e xs φ ψ => (∀ x, x ∈ xs ↔ x ∈ φ.frees) ∧ xs.Nodup ∧ PX K φ ∧ PX ((e, xs.length) :: K) ψ
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ | .note _ φ => PX K φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => PX K φ ∧ PX K ψ

theorem lookup_map {g : String → String} {P : Set String} (hg : ∀ q ∈ P, ∀ r ∈ P, g q = g r → q = r) {e} (he : e ∈ P) :
    ∀ {K : List (String × ℕ)}, (∀ p ∈ K, p.1 ∈ P) → (K.map fun p => (g p.1, p.2)).lookup (g e) = K.lookup e
  | [], _ => rfl
  | (q, n) :: K, h => by
    rw [List.map_cons, List.lookup_cons, List.lookup_cons, lookup_map hg he fun p hp => h p (.tail _ hp)]
    by_cases h1 : e = q
    · subst h1; simp
    · have : g e ≠ g q := fun h2 => h1 (hg _ he _ (h _ (.head _)) h2)
      rw [beq_false_of_ne this, beq_false_of_ne h1]

/-- Other names for events and lets, which stay different. -/
theorem px_map {g : String → String} {P : Set String} (hg : ∀ q ∈ P, ∀ r ∈ P, g q = g r → q = r) : ∀ (φ : MFOTL) {K : List (String × ℕ)},
    (∀ q ∈ names φ, q ∈ P) → (∀ p ∈ K, p.1 ∈ P) → PX K φ → PX (K.map fun p => (g p.1, p.2)) (mapNames g φ)
  | .top, _, _, _, _ | .eq .., _, _, _, _ => by simp only [mapNames, PX]
  | .pred e ts, K, hn, hK, h => by
    simp only [mapNames, PX] at h ⊢; rw [lookup_map hg (hn e (by simp [names])) hK]; exact h
  | .letin e xs φ ψ, K, hn, hK, h => by
    simp only [mapNames, PX] at h ⊢
    refine ⟨by rw [EnfflashVerified.Sharpen.frees_mapNames]; exact h.1, h.2.1, px_map hg φ (fun q hq => hn q (by simp [names, hq])) hK h.2.2.1, ?_⟩
    exact px_map hg ψ (K := (e, xs.length) :: K) (fun q hq => hn q (by simp [names, hq]))
      (fun p hp => (List.mem_cons.1 hp).elim (fun h => h ▸ hn e (by simp [names])) (hK p)) h.2.2.2
  | .neg φ, K, hn, hK, h | .ex _ φ, K, hn, hK, h | .prev _ φ, K, hn, hK, h | .next _ φ, K, hn, hK, h | .agg _ _ _ _ φ, K, hn, hK, h
  | .note _ φ, K, hn, hK, h => by simp only [mapNames, PX] at h ⊢; exact px_map hg φ (fun q hq => hn q (by simpa [names] using hq)) hK h
  | .and φ ψ, K, hn, hK, h | .since _ φ ψ, K, hn, hK, h | .«until» _ φ ψ, K, hn, hK, h => by
    simp only [mapNames, PX] at h ⊢
    exact ⟨px_map hg φ (fun q hq => hn q (by simp [names, hq])) hK h.1, px_map hg ψ (fun q hq => hn q (by simp [names, hq])) hK h.2⟩

theorem px_apart {evs ls ns φ φ'} (h : Pol.apart evs ls ns φ = some φ') (hp : PX [] φ) : PX [] φ' := by
  unfold Pol.apart at h; split at h
  · rename_i hc
    cases h
    obtain ⟨hlen, hd, hl, hc⟩ := hc
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hl hc
    have hi : ∀ q ∈ ls, ∃ h : ls.idxOf q < ns.length, ns.getD (ls.idxOf q) q = ns[ls.idxOf q] :=
      fun q hq => ⟨(List.idxOf_lt_length_iff.2 hq).trans_le hlen, List.getD_eq_getElem _ _ _⟩
    refine px_map (P := {q | q ∈ names φ}) (fun q hq r hr => ?_) φ (K := []) (fun _ h => h) (fun _ h => nomatch h) hp
    simp only [List.contains_iff_mem]
    by_cases h1 : q ∈ ls <;> by_cases h2 : r ∈ ls <;> simp only [h1, h2, if_true, if_false]
    · obtain ⟨a, ha⟩ := hi q h1; obtain ⟨b, hb⟩ := hi r h2
      rw [ha, hb]
      exact fun e => (List.idxOf_inj h1).1 ((List.Nodup.getElem_inj_iff hd).1 e)
    · obtain ⟨a, ha⟩ := hi q h1
      rw [ha]
      exact fun e => ((hc _ (List.getElem_mem a)).2 (e ▸ hr)).elim
    · obtain ⟨b, hb⟩ := hi r h2
      rw [hb]
      exact fun e => ((hc _ (List.getElem_mem b)).2 (e ▸ hq)).elim
    · exact id
  · cases h

theorem px_rename {evs φ φ'} (h : renameLets evs φ = some φ') (hp : PX [] φ) : PX [] φ' := by
  unfold renameLets at h
  dsimp only at h
  split at h
  · cases h; exact hp
  · exact px_apart h hp

theorem dom_ok {c d} (h : Pol.dom c = .ok d) : Canon.dom d := by
  cases c with
  | Int i => cases h; trivial
  | Str s => cases h; trivial
  | Bool b => cases h
  | Float b =>
    simp only [Pol.dom] at h
    split at h
    · rename_i e; cases h; exact Canon.of_bits e
    · cases h

/-- The variables of a list of terms. -/
def TV (ts : List EnfflashVerified.Term) : Set String := {x | ∃ t ∈ ts, x ∈ t.frees}

mutual
theorem term_ok : ∀ (t : EnfflashVerified.Term) {t'}, unterm t = .ok t' → CT t' ∧ ∀ x, x ∈ Efc.Term.fvList [t'] ↔ x ∈ t.frees
  | .var x, t', h => by cases h; exact ⟨trivial, fun y => by rw [EnfflashVerified.frees_var]; simp [Efc.Term.fvList]⟩
  | .const c, t', h => by
    simp only [unterm, ok_bind] at h; obtain ⟨d, hd, h⟩ := h; cases h
    exact ⟨by simp only [CT]; exact dom_ok hd, fun y => by rw [EnfflashVerified.frees_const]; simp [Efc.Term.fvList]⟩
  | .app f ts, t', h => by
    simp only [unterm, ok_bind] at h; obtain ⟨us, hu, h⟩ := h; cases h
    have := terms_ok ts hu
    exact ⟨by simp only [CT]; exact this.1, fun y => by
      have e : Efc.Term.fvList [Efc.Term.app f us] = Efc.Term.fvList us := by rw [Efc.Term.fvList]; simp [Efc.Term.fvList]
      rw [e, EnfflashVerified.frees_app]; exact this.2 y⟩
theorem terms_ok : ∀ (ts : List EnfflashVerified.Term) {ts'}, unterms ts = .ok ts' → CTs ts' ∧ (∀ x, x ∈ Efc.Term.fvList ts' ↔ x ∈ TV ts)
  | [], _, h => by cases h; exact ⟨trivial, fun y => by simp [Efc.Term.fvList, TV]⟩
  | t :: ts, _, h => by
    simp only [unterms, ok_bind] at h; obtain ⟨u, hu, us, hus, h⟩ := h; cases h
    have h1 := term_ok t hu
    have h2 := terms_ok ts hus
    refine ⟨by simp only [CTs]; exact ⟨h1.1, h2.1⟩, fun y => ?_⟩
    rw [EnfflashVerified.Front.fvList_cons, List.mem_append, h1.2 y, h2.2 y]
    simp [TV]
end
theorem terms_len : ∀ (ts : List EnfflashVerified.Term) {ts'}, unterms ts = .ok ts' → ts'.length = ts.length
  | [], _, h => by cases h; rfl
  | t :: ts, _, h => by
    simp only [unterms, ok_bind] at h; obtain ⟨u, hu, us, hus, h⟩ := h; cases h
    rw [List.length_cons, List.length_cons, terms_len ts hus]

/-- What is known of a formula that is read from `φ`. -/
def Ok (φ : MFOTL) (f : F String Unit) : Prop := CF f ∧ (∀ x, x ∈ fv f ↔ x ∈ φ.frees) ∧ ∀ K, PX K φ → WL K f
def Oks (φ : MFOTL) (fs : List (F String Unit)) : Prop := CFs fs ∧ (∀ x, x ∈ fvs fs ↔ x ∈ φ.frees) ∧ ∀ K, PX K φ → WLL K fs
def Rd (φ : MFOTL) : Prop := ∀ {f}, resugar φ = .ok f → Ok φ f

macro "smaller" : tactic => `(tactic| first | (simp; done) | (simp; omega))

theorem unconj_rd (n : ℕ) (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ ≤ sizeOf φ → Rd ψ) {fs} (h : unconj n φ = .ok fs) : Oks φ fs := by
  unfold unconj at h
  split at h
  · cases h; exact ⟨trivial, fun x => by rw [EnfflashVerified.frees_top]; simp [fvs], fun _ _ => trivial⟩
  · obtain ⟨f₁, h₁, h⟩ := ok_bind.1 h; cases h
    have a := ih _ le_rfl h₁
    exact ⟨⟨a.1, trivial⟩, fun x => by simpa [fvs] using a.2.1 x, fun K hp => ⟨a.2.2 K hp, trivial⟩⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, fs, h₂, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    have b := unconj_rd _ _ (fun ψ hψ => ih ψ (hψ.trans (by smaller))) h₂
    refine ⟨⟨a.1, b.1⟩, fun x => ?_, fun K hp => ⟨a.2.2 K hp.1, b.2.2 K hp.2⟩⟩
    rw [fvs, List.mem_append]
    exact or_congr (a.2.1 x) (b.2.1 x)
  · exact absurd h not_no

theorem undisj_rd (n : ℕ) (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ ≤ sizeOf φ → Rd ψ) {fs} (h : undisj n φ = .ok fs) : Oks φ fs := by
  unfold undisj at h
  split at h
  · cases h; exact ⟨trivial, fun x => by rw [EnfflashVerified.frees_neg, EnfflashVerified.frees_top]; simp [fvs], fun _ _ => trivial⟩
  · obtain ⟨f₁, h₁, h⟩ := ok_bind.1 h; cases h
    have a := ih _ le_rfl h₁
    exact ⟨⟨a.1, trivial⟩, fun x => by simpa [fvs] using a.2.1 x, fun K hp => ⟨a.2.2 K hp, trivial⟩⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, fs, h₂, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    have b := undisj_rd _ _ (fun ψ hψ => ih ψ (hψ.trans (by smaller))) h₂
    refine ⟨⟨a.1, b.1⟩, fun x => ?_, fun K hp => ⟨a.2.2 K hp.1, b.2.2 K hp.2⟩⟩
    rw [fvs, List.mem_append]
    exact or_congr (a.2.1 x) (b.2.1 x)
  · exact absurd h not_no

open EnfflashVerified.Front (mem_setOfList mem_setUnion)

theorem two {φ ψ : MFOTL} {f g : F String Unit} (a : Ok φ f) (b : Ok ψ g) (x) : x ∈ setUnion (fv f) (fv g) ↔ x ∈ φ.frees ∪ ψ.frees :=
  (mem_setUnion x _ _).trans (or_congr (a.2.1 x) (b.2.1 x))
theorem without {φ : MFOTL} {f : F String Unit} (a : Ok φ f) (x y : String) :
    y ∈ (fv f).filter (fun y => VarLike.ident y != VarLike.ident x) ↔ y ∈ φ.frees \ {x} := by
  rw [List.mem_filter, a.2.1 y]
  exact and_congr Iff.rfl (bne_iff_ne (a := y) (b := x))
theorem past {φ : MFOTL} {f : F String Unit} (a : Ok φ f) (x) : x ∈ fv f ↔ x ∈ (∅ : Set String) ∪ φ.frees := by
  rw [Set.empty_union]; exact a.2.1 x

theorem resugar_step (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ < sizeOf φ → Rd ψ) : Rd φ := by
  intro f h
  unfold resugar at h
  split at h
  swap; · exact absurd h not_no
  rename_i hint φ
  rw [ok_bind] at h; obtain ⟨ws, -, h⟩ := h
  dsimp only at h
  suffices Ok φ f from this
  split at h
  · cases h; exact ⟨trivial, fun x => by rw [EnfflashVerified.frees_top]; simp [Pol.mk, fv, fvForm], fun _ _ => trivial⟩
  · cases h; exact ⟨trivial, fun x => by rw [EnfflashVerified.frees_neg, EnfflashVerified.frees_top]; simp [Pol.mk, fv, fvForm], fun _ _ => trivial⟩
  · simp only [ok_bind] at h; obtain ⟨t', ht, d, hd, h⟩ := h; cases h
    have a := term_ok _ ht
    exact ⟨⟨a.1, dom_ok hd⟩, fun x => (mem_setOfList x _).trans (a.2 x), fun _ _ => trivial⟩
  · simp only [ok_bind] at h; obtain ⟨ts', ht, h⟩ := h; cases h
    have a := terms_ok _ ht
    refine ⟨a.1, fun x => (mem_setOfList x _).trans (a.2 x), fun K hp => ?_⟩
    intro n hn; rw [terms_len _ ht]; exact hp n hn
  · split at h
    · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    rename_i hlen
    simp only [ok_bind] at h
    obtain ⟨_, -, tys, hty, _, -, _, -, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    have b := ih _ (by smaller) h₂
    have hl := EnfflashVerified.Bridge.mapM_length hty
    have hl2 := of_not_not fun e => hlen (bne_iff_ne.2 e)
    refine ⟨⟨a.1, b.1⟩, b.2.1, fun K hp => ⟨⟨fun x => ?_, ?_⟩, a.2.2 K hp.2.2.1, ?_⟩⟩
    · rw [List.map_fst_zip (by rw [hl, hl2])]
      exact (a.2.1 x).trans (hp.1 x).symm
    · rw [List.map_fst_zip (by rw [hl, hl2])]
      exact hp.2.1
    · have := b.2.2 _ hp.2.2.2
      have hz : ∀ xs : List String, tys.length = xs.length → (xs.zip tys).length = xs.length := fun xs h => by simp [h]
      rwa [← hz _ (hl.trans hl2)] at this
  · simp only [ok_bind] at h; obtain ⟨op, -, h⟩ := h
    split at h
    · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨_, -, t', ht, f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    refine ⟨⟨(term_ok _ ht).1, a.1⟩, fun x => (mem_setOfList x _).trans ?_, fun K hp => a.2.2 K hp⟩
    rw [EnfflashVerified.frees_agg]
    simp only [List.mem_cons, Set.mem_union, Set.mem_setOf_eq, List.not_mem_nil, or_false]; tauto
  · simp only [ok_bind] at h; obtain ⟨ts', ht, f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    refine ⟨⟨(terms_ok _ ht).1, a.1⟩, fun x => (mem_setOfList x _).trans ?_, fun K hp => a.2.2 K hp⟩
    rw [EnfflashVerified.frees_agg]
    simp only [List.mem_append, Set.mem_union, Set.mem_setOf_eq]; tauto
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, a.2.1, a.2.2⟩
  · split at h
    swap; · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨n, -, _, -, fs, h₁, h⟩ := h; cases h
    have a := unconj_rd n _ (fun ψ hψ => ih ψ (hψ.trans_lt (by smaller))) h₁
    exact ⟨a.1, fun x => (mem_setOfList x _).trans (a.2.1 x), a.2.2⟩
  · split at h
    swap; · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨n, -, _, -, fs, h₁, h⟩ := h; cases h
    have a := undisj_rd n _ (fun ψ hψ => ih ψ (hψ.trans_lt (by smaller))) h₁
    exact ⟨a.1, fun x => (mem_setOfList x _).trans (a.2.1 x), a.2.2⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    have b := ih _ (by smaller) h₂
    exact ⟨⟨a.1, b.1⟩, two a b, fun K hp => ⟨a.2.2 K hp.1, b.2.2 K hp.2⟩⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, without a _, a.2.2⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, without a _, a.2.2⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, a.2.1, a.2.2⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, a.2.1, a.2.2⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, past a, fun K hp => a.2.2 K hp.2⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, past a, fun K hp => a.2.2 K hp.2⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, past a, fun K hp => a.2.2 K hp.2⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, past a, fun K hp => a.2.2 K hp.2⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, _, -, i, hi, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    have b := ih _ (by smaller) h₂
    exact ⟨⟨a.1, b.1⟩, two a b, fun K hp => ⟨a.2.2 K hp.1, b.2.2 K hp.2⟩⟩
  · simp only [ok_bind] at h; obtain ⟨_, -, _, -, i, hi, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    have b := ih _ (by smaller) h₂
    exact ⟨⟨a.1, b.1⟩, two a b, fun K hp => ⟨a.2.2 K hp.1, b.2.2 K hp.2⟩⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, _, -, _, -, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, a.2.1, a.2.2⟩
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    have a := ih _ (by smaller) h₁
    exact ⟨a.1, a.2.1, a.2.2⟩
  · exact absurd h not_no

theorem resugar_ok (φ : MFOTL) : Rd φ := resugar_step φ fun ψ _ => resugar_ok ψ
termination_by sizeOf φ

/-- **What `front` hands over**, for a closed policy whose LETs have their free variables as parameters. -/
theorem front_ok {sg : EnfflashVerified.Sig} {φ : MFOTL} {s f} (h : front sg φ = .ok (s, f)) (hc : φ.fv = ∅) (hp : PX [] φ) :
    CF f ∧ fv f = [] ∧ WL [] f := by
  have key : ∃ ψ, renameLets (builtins ++ sg.events.map (·.event)) φ = some ψ ∧ resugar ψ = .ok f := by
    unfold front at h
    obtain ⟨s', -, h⟩ := ok_bind.1 h
    dsimp only at h
    split at h
    · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    split at h
    · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    split at h
    · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    split at h
    · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    split at h
    · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    split at h
    · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    split at h
    swap; · cases h
    rename_i ψ hψ
    split at h
    · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    split at h
    · exact absurd h (EnfflashVerified.Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    obtain ⟨f', hf, h⟩ := ok_bind.1 h
    cases h
    exact ⟨ψ, hψ, hf⟩
  obtain ⟨ψ, h1, h2⟩ := key
  obtain ⟨a, b, c⟩ := resugar_ok ψ h2
  refine ⟨a, List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_, c _ (px_rename h1 hp)⟩
  have := (b x).1 hx
  rw [← EnfflashVerified.fv_frees, EnfflashVerified.Sharpen.renameLets_fv h1, hc] at this
  exact this
end Reads
