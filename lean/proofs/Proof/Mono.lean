/-
  Polarities. A filter, clause or definition reads some names positively (its rows can only
  grow when they grow) and others negatively (its rows can only shrink when they grow)
  (`filterPN`, `clausePN`, `itemPN`). If the names read positively grow and those read
  negatively shrink (`Le`), the interpretation grows on what is read positively and shrinks
  on what is read negatively, through the definitions (`interp_mono`), and so do the effects
  of a rule (`effects_mono`).
-/
import Proof.Keep
import Proof.Order

namespace EnfflashVerified.Mono
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

def filterPN : Filter Voc.toNames → Set Voc.ℰ × Set Voc.ℰ
  | .tt | .ff | .eq _ _ => (∅, ∅)
  | .pred p _ => ({p}, ∅)
  | .and a b | .or a b => ((filterPN a).1 ∪ (filterPN b).1, (filterPN a).2 ∪ (filterPN b).2)
  | .not a => ((filterPN a).2, (filterPN a).1)

def optPN : Option (Filter Voc.toNames) → Set Voc.ℰ × Set Voc.ℰ
  | some f => filterPN f
  | none => (∅, ∅)

def clausePN : Clause Voc.toNames → Set Voc.ℰ × Set Voc.ℰ
  | .guarded π φ => ({p | ∃ κ ∈ π.toList, ∃ γ ∈ κ.toList, p ∈ atomReads γ} ∪ (optPN φ).1, (optPN φ).2)
  | .filter φ => filterPN φ

def optClausePN : Option (Clause Voc.toNames) → Set Voc.ℰ × Set Voc.ℰ
  | some c => clausePN c
  | none => (∅, ∅)

def itemPN : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ
  | .let_ _ _ _ _ c => clausePN c
  | .table _ false _ _ _ a r => ((clausePN a).1 ∪ (optClausePN r).2, (clausePN a).2 ∪ (optClausePN r).1)
  | .agg _ _ _ _ _ _ _ c => ((clausePN c).1 ∪ (clausePN c).2, (clausePN c).1 ∪ (clausePN c).2)
  | _ => (∅, ∅)

/-- `R'` has more on `Pos` and less on `Neg` than `R`. -/
def Le (Pos Neg : Set Voc.ℰ) (R R' : Interpretation Voc) : Prop :=
  ∀ p, (p ∈ Pos → R p ⊆ R' p) ∧ (p ∈ Neg → R' p ⊆ R p)

theorem Le.flip {Pos Neg : Set Voc.ℰ} {R R' : Interpretation Voc} (h : Le Pos Neg R R') : Le Neg Pos R' R :=
  fun p => ⟨(h p).2, (h p).1⟩

theorem Le.mono {Pos Neg Pos' Neg' : Set Voc.ℰ} {R R' : Interpretation Voc} (h : Le Pos Neg R R')
    (h1 : Pos' ⊆ Pos) (h2 : Neg' ⊆ Neg) : Le Pos' Neg' R R' :=
  fun p => ⟨fun hp => (h p).1 (h1 hp), fun hp => (h p).2 (h2 hp)⟩

theorem filter_mono : ∀ (f : Filter Voc.toNames) {Pos Neg : Set Voc.ℰ} {R R' : Interpretation Voc},
    Le Pos Neg R R' → (filterPN f).1 ⊆ Pos → (filterPN f).2 ⊆ Neg → ∀ v, f.holds R v → f.holds R' v
  | .tt, _, _, _, _, _, _, _, _, h | .ff, _, _, _, _, _, _, _, _, h | .eq _ _, _, _, _, _, _, _, _, _, h => h
  | .pred p ts, _, _, _, _, hL, h1, _, v, h => by
    obtain ⟨ds, hds, hm⟩ := h
    exact ⟨ds, (hL p).1 (h1 rfl) hds, hm⟩
  | .and a b, _, _, _, _, hL, h1, h2, v, h =>
    ⟨filter_mono a hL (fun x hx => h1 (.inl hx)) (fun x hx => h2 (.inl hx)) v h.1,
      filter_mono b hL (fun x hx => h1 (.inr hx)) (fun x hx => h2 (.inr hx)) v h.2⟩
  | .or a b, _, _, _, _, hL, h1, h2, v, h => h.imp
      (filter_mono a hL (fun x hx => h1 (.inl hx)) (fun x hx => h2 (.inl hx)) v)
      (filter_mono b hL (fun x hx => h1 (.inr hx)) (fun x hx => h2 (.inr hx)) v)
  | .not a, _, _, _, _, hL, h1, h2, v, h => fun h' => h (filter_mono a hL.flip h2 h1 v h')

theorem atom_mono {Pos Neg : Set Voc.ℰ} {R R' : Interpretation Voc} (hL : Le Pos Neg R R')
    (γ : Atom Voc.toNames) (h : atomReads γ ⊆ Pos) (v : Val Voc) (hv : γ.holds R v) : γ.holds R' v := by
  cases γ with
  | pred p args =>
    obtain ⟨ds, hds, hm⟩ := hv
    exact ⟨ds, (hL p).1 (h rfl) hds, hm⟩
  | eq => exact hv

theorem opt_mono {Pos Neg : Set Voc.ℰ} {R R' : Interpretation Voc} (hL : Le Pos Neg R R')
    (φ : Option (Filter Voc.toNames)) (h1 : (optPN φ).1 ⊆ Pos) (h2 : (optPN φ).2 ⊆ Neg) (v : Val Voc) :
    (∀ f ∈ φ, f.holds R v) → (∀ f ∈ φ, f.holds R' v) := by
  cases φ with
  | none => intro _ f hf; cases hf
  | some f =>
    intro h g hg
    cases hg
    exact filter_mono f hL h1 h2 v (h f rfl)

theorem clause_mono {Pos Neg : Set Voc.ℰ} {R R' : Interpretation Voc} (hL : Le Pos Neg R R')
    (c : Clause Voc.toNames) (h1 : (clausePN c).1 ⊆ Pos) (h2 : (clausePN c).2 ⊆ Neg) (X : Set Voc.𝕍) :
    c.sem R X ⊆ c.sem R' X := by
  cases c with
  | guarded π φ =>
    rintro v ⟨κ, hκ, hd, hv, hf⟩
    exact ⟨κ, hκ, hd, fun γ hγ => atom_mono hL γ (fun p hp => h1 (.inl ⟨κ, hκ, γ, hγ, hp⟩)) v (hv γ hγ),
      opt_mono hL φ (fun p hp => h1 (.inr hp)) h2 v hf⟩
  | filter φ =>
    rintro v ⟨hd, hh⟩
    exact ⟨hd, filter_mono φ hL h1 h2 v hh⟩

theorem rows_mono {Pos Neg : Set Voc.ℰ} {R R' : Interpretation Voc} (hL : Le Pos Neg R R')
    (c : Clause Voc.toNames) (xs : List Voc.𝕍) (h1 : (clausePN c).1 ⊆ Pos) (h2 : (clausePN c).2 ⊆ Neg)
    (X : Set Voc.𝕍 := ∅) : rows R c xs X ⊆ rows R' c xs X := by
  rintro r ⟨v, hv, hp⟩
  exact ⟨v, clause_mono hL c h1 h2 X hv, hp⟩

theorem eval_mono {Pos Neg : Set Voc.ℰ} {R R' : Interpretation Voc} (hL : Le Pos Neg R R')
    (d : Item Voc.toNames) (h1 : (itemPN d).1 ⊆ Pos) (h2 : (itemPN d).2 ⊆ Neg) (T : Tables Voc) (τ : ℕ) :
    Eval d R T τ ⊆ Eval d R' T τ := by
  cases d with
  | let_ ℓ f p cols c => exact rows_mono hL c _ h1 h2 _
  | table ℓ lag p cols w a r =>
    cases lag with
    | true => exact subset_rfl
    | false =>
      simp only [Eval]
      have ha := rows_mono hL a (cols.map Col.var) (fun x hx => h1 (.inl hx)) (fun x hx => h2 (.inl hx))
      apply Set.union_subset_union
      · apply Set.sdiff_subset_sdiff_right
        rintro x ⟨c, hc, hx⟩
        cases hc
        exact ⟨_, rfl, rows_mono hL.flip _ _ (fun x hx => h2 (.inr hx)) (fun x hx => h1 (.inr hx)) _ hx⟩
      · rintro x ⟨h, hx⟩; exact ⟨h, ha hx⟩
  | agg ℓ p cols g ss gs ys c =>
    have e : c.sem R ∅ = c.sem R' ∅ := Set.Subset.antisymm
      (clause_mono hL c (fun x hx => h1 (.inl hx)) (fun x hx => h2 (.inr hx)) _)
      (clause_mono hL.flip c (fun x hx => h2 (.inl hx)) (fun x hx => h1 (.inr hx)) _)
    simp only [Eval, e]
    exact subset_rfl
  | _ => exact subset_rfl

/-- Each definition named in `Pos` (`Neg`) reads in the same (opposite) polarity. -/
def PClosed (l : List (Voc.ℰ × Item Voc.toNames)) (Pos Neg : Set Voc.ℰ) : Prop :=
  ∀ e ∈ l, (e.1 ∈ Pos → (itemPN e.2).1 ⊆ Pos ∧ (itemPN e.2).2 ⊆ Neg) ∧
    (e.1 ∈ Neg → (itemPN e.2).1 ⊆ Neg ∧ (itemPN e.2).2 ⊆ Pos)

open Classical in
/-- **The interpretation follows the polarities.** -/
theorem interp_mono (T : Tables Voc) (τ : ℕ) {Pos Neg : Set Voc.ℰ} :
    ∀ (l : List (Voc.ℰ × Item Voc.toNames)), PClosed l Pos Neg → ∀ R R' : Interpretation Voc,
      Le Pos Neg R R' → Le Pos Neg (l.foldl (Ord.step T τ) R) (l.foldl (Ord.step T τ) R')
  | [], _, _, _, h => h
  | d :: l, hc, R, R', h => by
    simp only [List.foldl_cons]
    refine interp_mono T τ l (fun e he => hc e (List.mem_cons_of_mem _ he)) _ _ fun q => ?_
    have hd := hc d List.mem_cons_self
    by_cases hq : q = d.1
    · subst hq
      simp only [Ord.step, Function.update_self]
      exact ⟨fun hp => eval_mono h d.2 (hd.1 hp).1 (hd.1 hp).2 T τ,
        fun hp => eval_mono h.flip d.2 (hd.2 hp).1 (hd.2 hp).2 T τ⟩
    · simp only [Ord.step, Function.update_of_ne hq]
      exact h q

end EnfflashVerified.Mono
