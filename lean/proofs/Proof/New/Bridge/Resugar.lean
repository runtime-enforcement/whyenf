/-
  A policy that the compiler accepts is today's formula of the formula that the compiler reads from it (`resugar_sh`).
-/
import Proof.New.Bridge.Check

namespace EnfflashVerified.Bridge
open Aeneas Aeneas.Std
open Named (utf8)
open Efc.Pol (resugar unconj undisj unterm unterms dom sameIval ival mk aggName ok sized small)

variable {M : Meaning} {N : String → ℕ} {E : Finset (String × ℕ)}

theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    Bind.bind x f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem not_no {α : Type} {a : α} : ¬ Efc.Pol.no = .ok a := by simp [Efc.Pol.no]

/-! ## Constants and terms -/

theorem dom_value {c : Const} {d} (h : dom c = .ok d) : (Vals.of (Efc.EF.domToEf d) : Value) = c.value := by
  cases c with
  | Int i =>
    cases h
    show enfflash_core.value.Value.Int (New.i64 _) = enfflash_core.value.Value.Int _
    congr 1
    apply IScalar.eq_of_val_eq
    rw [New.i64_val ⟨by have := i.le_toInt; simpa using this, by have := i.toInt_lt; simpa using this⟩]
    rfl
  | Bool b => cases h
  | Float b =>
    simp only [dom] at h
    split at h
    · rename_i hb
      cases h
      show enfflash_core.value.Value.Float (UScalar.ofNatCore (Float.ofBits b).toBits.toNat _) = enfflash_core.value.Value.Float _
      congr 1
      apply UScalar.eq_of_val_eq
      simp only [beq_iff_eq.1 hb]
      rfl
    · cases h
  | Str s => cases h; rfl

mutual
theorem unterm_sh : ∀ {t : Term} {t'}, unterm t = .ok t' → ShT (M := M) (N := N) (E := E) t (Gen.term _ E t')
  | .var x, _, h => by cases h; exact .var x
  | .const c, _, h => by
    simp only [unterm, ok_bind] at h
    obtain ⟨d, hd, h⟩ := h
    cases h
    rw [Gen.term, dom_value hd]; exact .const c
  | .app f ts, _, h => by
    simp only [unterm, ok_bind] at h
    obtain ⟨ts', hs, h⟩ := h
    cases h
    exact .app (unterms_sh hs)
theorem unterms_sh : ∀ {ts : List Term} {ts'}, unterms ts = .ok ts' → ShTs (M := M) (N := N) (E := E) ts (Gen.terms _ E ts')
  | [], _, h => by cases h; exact .nil
  | t :: ts, _, h => by
    simp only [unterms, ok_bind] at h
    obtain ⟨t', ht, ts', hs, h⟩ := h
    cases h
    exact .cons (unterm_sh ht) (unterms_sh hs)
end

theorem unterms_length : ∀ {ts : List Term} {ts'}, unterms ts = .ok ts' → ts'.length = ts.length
  | [], _, h => by cases h; rfl
  | t :: ts, _, h => by
    simp only [unterms, ok_bind] at h
    obtain ⟨t', ht, ts', hs, h⟩ := h
    cases h
    simp [unterms_length hs]

/-! ## Intervals -/

theorem seconds_eq (s : Efc.Span) : Efc.Pol.seconds s = seconds s := by cases s <;> rfl

theorem interval_beq {I J : Interval} (h : (I == J) = true) : I = J := by
  cases I; cases J
  change (_ == _ && _ == _) = true at h
  simpa using h

theorem sameIval_mem {i j : Efc.Interval} {I : Interval} {I' : Paper.Interval} (h : sameIval i I = .ok j)
    (hi : interval j = some I') (n : ℕ) : n ∈ I ↔ n ∈ I' := by
  simp only [sameIval, ok_bind] at h
  obtain ⟨J, hJ, h⟩ := h
  split at h
  · rename_i hb
    cases h; cases interval_beq hb
    cases i with
    | B a b =>
      simp only [ival, seconds_eq] at hJ
      simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
      obtain ⟨a', ha, b', hb', hi⟩ := hi
      rw [ha, hb'] at hJ
      dsimp only at hJ
      split at hJ
      swap; · cases hJ
      rename_i hab
      rw [dif_pos hab] at hi
      cases hJ; cases hi
      show (a' ≤ n ∧ ∀ h ∈ some b', n ≤ h) ↔ a' ≤ n ∧ (n : ℕ∞) ≤ b'
      simp
    | U a =>
      simp only [ival, seconds_eq] at hJ
      simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
      obtain ⟨a', ha, hi⟩ := hi
      rw [ha] at hJ
      cases hJ; cases hi
      show (a' ≤ n ∧ ∀ h ∈ none, n ≤ h) ↔ a' ≤ n ∧ (n : ℕ∞) ≤ ⊤
      simp
  · exact absurd h not_no

theorem event_some {e : String} {n : ℕ} {e' : {e // e ∈ E}} (h : Gen.event E e n = some e') : e'.1 = (e, n) := by
  unfold Gen.event at h; split at h <;> cases h; rfl

theorem aggName_eq (op : Efc.AggOp) : aggName op = opName (.builtin (Efc.EF.aggOpOf op)) := by cases op <;> rfl

theorem mapM_length {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {l'}, l.mapM f = .ok l' → l'.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, _, h => by
    simp only [List.mapM_cons, ok_bind] at h
    obtain ⟨b, -, l', hl, h⟩ := h
    cases h
    simp [mapM_length hl]

/-! ## Formulas -/

theorem unconj_ne {n : ℕ} {φ : MFOTL} {fs} (h : unconj (n + 1) φ = .ok fs) : fs ≠ [] := by
  unfold unconj at h
  split at h
  · omega
  · obtain ⟨_, _, h⟩ := ok_bind.1 h; cases h; simp
  · simp only [ok_bind] at h; obtain ⟨_, _, _, _, h⟩ := h; cases h; simp
  · exact absurd h not_no

theorem undisj_ne {n : ℕ} {φ : MFOTL} {fs} (h : undisj (n + 1) φ = .ok fs) : fs ≠ [] := by
  unfold undisj at h
  split at h
  · omega
  · obtain ⟨_, _, h⟩ := ok_bind.1 h; cases h; simp
  · simp only [ok_bind] at h; obtain ⟨_, _, _, _, h⟩ := h; cases h; simp
  · exact absurd h not_no

theorem conj_cons {M' : Gen.Meaning Value} {f fs φ'} (hne : fs ≠ []) (h : Gen.conj M' E (f :: fs) = some φ') :
    ∃ φ₁ φ₂, Gen.formula M' E f = some φ₁ ∧ Gen.conj M' E fs = some φ₂ ∧ φ' = .and φ₁ φ₂ := by
  obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [Gen.conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
  obtain ⟨φ₁, h1, φ₂, h2, h⟩ := h
  exact ⟨φ₁, φ₂, h1, h2, h.symm⟩

theorem disj_cons {M' : Gen.Meaning Value} {f fs φ'} (hne : fs ≠ []) (h : Gen.disj M' E (f :: fs) = some φ') :
    ∃ φ₁ φ₂, Gen.formula M' E f = some φ₁ ∧ Gen.disj M' E fs = some φ₂ ∧ φ' = .neg (.and (.neg φ₁) (.neg φ₂)) := by
  obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [Gen.disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
  obtain ⟨φ₁, h1, φ₂, h2, h⟩ := h
  exact ⟨φ₁, φ₂, h1, h2, h.symm⟩

theorem sh_pred {e : String} {e' : {e // e ∈ E}} {ts ts'} {n : ℕ} (he : e'.1 = (e, n)) (hn : n = ts.length)
    (h : ShTs ts ts') : Sh M N E (.pred e ts) (.pred e' ts') := by
  obtain ⟨_, hm⟩ := e'; obtain rfl : _ = (e, n) := he; exact Sh.pred (e := ⟨(e, n), hm⟩) hn.symm h

theorem sh_let {e : String} {e' : {e // e ∈ E}} {xs : List String} {φ φ' ψ ψ'} (he : e'.1 = (e, xs.length))
    (h : Sh M N E φ φ') (h' : Sh M N E ψ ψ') : Sh M N E (.letin e xs φ ψ) (.letin e' xs φ' ψ') := by
  obtain ⟨_, hm⟩ := e'; obtain rfl : _ = (e, xs.length) := he; exact Sh.letin (e := ⟨(e, xs.length), hm⟩) rfl h h'

macro "smaller" : tactic => `(tactic| first | (simp; done) | (simp; omega))

/-- Split `hf : Gen.formula … = some …` into the formulas of the parts. -/
macro "read_parts" "at" h:ident : tactic => `(tactic| simp only [mk, Gen.formula, Gen.form, Option.bind_eq_bind,
  Option.bind_eq_some_iff, Option.some.injEq] at $h:ident)

variable (M N E) in
/-- The formula that `resugar` gives has the shape of `φ`. -/
def ShOk (φ : MFOTL) : Prop := ∀ {f φ'}, resugar φ = .ok f → Gen.formula _ E f = some φ' → Sh M N E φ φ'

theorem unconj_sh (n : ℕ) (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ ≤ sizeOf φ → ShOk M N E ψ) {fs φ'} (h : unconj n φ = .ok fs)
    (hf : Gen.conj _ E fs = some φ') : Sh M N E φ φ' := by
  unfold unconj at h
  split at h
  · cases h; cases hf; exact .top
  · obtain ⟨f₁, h₁, h⟩ := ok_bind.1 h; cases h
    exact ih _ le_rfl h₁ hf
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, fs, h₂, h⟩ := h; cases h
    obtain ⟨φ₁, φ₂, hf₁, hf₂, rfl⟩ := conj_cons (unconj_ne h₂) hf
    exact .and (ih _ (by smaller) h₁ hf₁) (unconj_sh _ _ (fun ψ hψ => ih ψ (hψ.trans (by smaller))) h₂ hf₂)
  · exact absurd h not_no

theorem undisj_sh (n : ℕ) (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ ≤ sizeOf φ → ShOk M N E ψ) {fs φ'} (h : undisj n φ = .ok fs)
    (hf : Gen.disj _ E fs = some φ') : Sh M N E φ φ' := by
  unfold undisj at h
  split at h
  · cases h; cases hf; exact .neg .top
  · obtain ⟨f₁, h₁, h⟩ := ok_bind.1 h; cases h
    exact ih _ le_rfl h₁ hf
  · simp only [ok_bind] at h; obtain ⟨f₁, h₁, fs, h₂, h⟩ := h; cases h
    obtain ⟨φ₁, φ₂, hf₁, hf₂, rfl⟩ := disj_cons (undisj_ne h₂) hf
    exact .neg (.and (.neg (ih _ (by smaller) h₁ hf₁)) (.neg (undisj_sh _ _ (fun ψ hψ => ih ψ (hψ.trans (by smaller))) h₂ hf₂)))
  · exact absurd h not_no

theorem resugar_step (φ : MFOTL) (ih : ∀ ψ, sizeOf ψ < sizeOf φ → ShOk M N E ψ) : ShOk M N E φ := by
  intro f φ' h hf
  unfold resugar at h
  split at h
  swap; · exact absurd h not_no
  rename_i hint φ
  refine .note ?_
  rw [ok_bind] at h; obtain ⟨ws, -, h⟩ := h
  dsimp only at h
  split at h
  · cases h; cases hf; exact .top
  · cases h; cases hf; exact .neg .top
  · -- eq
    simp only [ok_bind] at h; obtain ⟨t', ht, d, hd, h⟩ := h; cases h
    cases hf
    rw [dom_value hd]; exact .eq (unterm_sh ht)
  · -- pred
    simp only [ok_bind] at h; obtain ⟨ts', ht, h⟩ := h; cases h
    read_parts at hf; obtain ⟨e', he, rfl⟩ := hf
    exact sh_pred (event_some he) (unterms_length ht) (unterms_sh ht)
  · -- let
    split at h
    · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    rename_i hl
    simp only [ok_bind] at h
    obtain ⟨_, -, tys, hty, _, -, _, -, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    read_parts at hf; obtain ⟨e', he, φ₁, hf₁, φ₂, hf₂, rfl⟩ := hf
    have hl' := (mapM_length hty).trans (by simpa using hl)
    rw [List.map_fst_zip hl'.ge]
    rw [List.length_zip, hl', min_self] at he
    exact sh_let (event_some he) (ih _ (by smaller) h₁ hf₁) (ih _ (by smaller) h₂ hf₂)
  · -- agg
    simp only [ok_bind] at h; obtain ⟨op, -, h⟩ := h
    split at h
    · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    rename_i hn
    obtain rfl : _ = aggName op := by simpa using hn
    simp only [ok_bind] at h; obtain ⟨_, -, t', ht, f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨φ₁, hf₁, rfl⟩ := hf
    rw [aggName_eq]
    exact .agg (ts := [_]) (ys := [_]) (.cons (unterm_sh ht) .nil) (ih _ (by smaller) h₁ hf₁)
  · -- table
    simp only [ok_bind] at h; obtain ⟨ts', ht, f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨φ₁, hf₁, rfl⟩ := hf
    rw [unterms_length ht]
    exact .agg (op := .python _) (unterms_sh ht) (ih _ (by smaller) h₁ hf₁)
  · -- neg
    simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨φ₁, hf₁, rfl⟩ := hf
    exact .neg (ih _ (by smaller) h₁ hf₁)
  · -- and
    split at h
    swap; · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨n, -, _, -, fs, h₁, h⟩ := h; cases h
    exact unconj_sh n _ (fun ψ hψ => ih ψ (hψ.trans_lt (by smaller))) h₁ hf
  · -- or
    split at h
    swap; · obtain ⟨_, h, -⟩ := ok_bind.1 h; exact absurd h not_no
    simp only [ok_bind] at h; obtain ⟨n, -, _, -, fs, h₁, h⟩ := h; cases h
    exact undisj_sh n _ (fun ψ hψ => ih ψ (hψ.trans_lt (by smaller))) h₁ hf
  · -- imp
    simp only [ok_bind] at h; obtain ⟨_, -, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    read_parts at hf; obtain ⟨φ₁, hf₁, φ₂, hf₂, rfl⟩ := hf
    exact .neg (.and (ih _ (by smaller) h₁ hf₁) (.neg (ih _ (by smaller) h₂ hf₂)))
  · -- ex
    simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨φ₁, hf₁, rfl⟩ := hf
    exact .ex (ih _ (by smaller) h₁ hf₁)
  · -- all
    simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨φ₁, hf₁, rfl⟩ := hf
    exact .neg (.ex (.neg (ih _ (by smaller) h₁ hf₁)))
  · -- prev
    simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨I', hI, φ₁, hf₁, rfl⟩ := hf
    exact .prev (sameIval_mem hi hI) (ih _ (by smaller) h₁ hf₁)
  · -- next
    simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨I', hI, φ₁, hf₁, rfl⟩ := hf
    exact .next (sameIval_mem hi hI) (ih _ (by smaller) h₁ hf₁)
  · -- once
    simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨I', hI, φ₁, hf₁, rfl⟩ := hf
    exact .since (sameIval_mem hi hI) .top (ih _ (by smaller) h₁ hf₁)
  · -- eventually
    simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨I', hI, φ₁, hf₁, rfl⟩ := hf
    exact .until (sameIval_mem hi hI) .top (ih _ (by smaller) h₁ hf₁)
  · -- historically
    simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨I', hI, φ₁, hf₁, rfl⟩ := hf
    exact .neg (.since (sameIval_mem hi hI) .top (.neg (ih _ (by smaller) h₁ hf₁)))
  · -- always
    simp only [ok_bind] at h; obtain ⟨_, -, i, hi, f₁, h₁, h⟩ := h; cases h
    read_parts at hf; obtain ⟨I', hI, φ₁, hf₁, rfl⟩ := hf
    exact .neg (.until (sameIval_mem hi hI) .top (.neg (ih _ (by smaller) h₁ hf₁)))
  · -- since
    simp only [ok_bind] at h; obtain ⟨_, -, _, -, i, hi, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    read_parts at hf; obtain ⟨I', hI, φ₁, hf₁, φ₂, hf₂, rfl⟩ := hf
    exact .since (sameIval_mem hi hI) (ih _ (by smaller) h₁ hf₁) (ih _ (by smaller) h₂ hf₂)
  · -- until
    simp only [ok_bind] at h; obtain ⟨_, -, _, -, i, hi, f₁, h₁, f₂, h₂, h⟩ := h; cases h
    read_parts at hf; obtain ⟨I', hI, φ₁, hf₁, φ₂, hf₂, rfl⟩ := hf
    exact .until (sameIval_mem hi hI) (ih _ (by smaller) h₁ hf₁) (ih _ (by smaller) h₂ hf₂)
  · -- type
    simp only [ok_bind] at h; obtain ⟨f₁, h₁, _, -, _, -, h⟩ := h; cases h
    exact ih _ (by smaller) h₁ hf
  · -- label
    simp only [ok_bind] at h; obtain ⟨f₁, h₁, h⟩ := h; cases h
    exact ih _ (by smaller) h₁ hf
  · exact absurd h not_no

/-- **The formula that `resugar` gives has the shape of `φ`.** -/
theorem resugar_sh (φ : MFOTL) : ShOk M N E φ := resugar_step φ fun ψ _ => resugar_sh ψ
termination_by sizeOf φ

end EnfflashVerified.Bridge
#print axioms EnfflashVerified.Bridge.resugar_sh
