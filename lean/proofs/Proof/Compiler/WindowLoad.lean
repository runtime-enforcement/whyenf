/-
  The engine's window of a table is the table's (`winOf_table`): the loader gives the engine one
  window per table without lag that has one, with its number (`items_windows`), and the numbers
  of distinct names differ.
-/
import Proof.Compiler.LoadRules
import Proof.Compiler.Window
import Proof.Basics

namespace EnfflashVerified
open LoadProof Efc Aeneas.Std

theorem liftWindow_eq {w : ℕ × ℕ × Option ℕ} {w' : U32 × U64 × Option U64}
    (h : liftWindow w = some w') :
    u32 w.1 = some w'.1 ∧ w'.2.1.val = w.2.1 ∧ w'.2.2.map (·.val) = w.2.2 := by
  simp only [liftWindow, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨p, hp, a, ha, b, hb, rfl⟩ := h
  refine ⟨hp, u64_some ha, ?_⟩
  cases hw : w.2.2 with
  | none => rw [hw] at hb; simp [liftOpt] at hb; subst hb; rfl
  | some b0 =>
    rw [hw] at hb
    simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at hb
    obtain ⟨b1, hb1, rfl⟩ := hb
    simp [u64_some hb1]

/-- **The engine's window of a table is the table's window.** -/
theorem winOf_table {pg : EF.Program} {sf : Load.St} (hoksf : Ok sf)
    (hnd : (pg.items.map EF.Item.defName).Nodup)
    {ws : List (U32 × U64 × Option U64)} {wl : List (ℕ × ℕ × Option ℕ)}
    (hwl : wl = pg.items.flatMap (winEntries sf)) (hw : wl.mapM liftWindow = some ws)
    {td : EF.TableDef} (hit : .table td ∈ pg.items) (hlag : td.lagged = false)
    {p : ℕ} (hnum : sf.numbers.find td.name = some p) {p' : U32} (hp' : u32 p = some p') :
    winOf ws p' = winNat td.window := by
  have hf := mapM_some hw
  have key : ∀ w' ∈ ws, w'.1 = p' → ∃ a b, td.window = some (a, b) ∧ w'.2.1.val = a.toNat ∧
      w'.2.2.map (·.val) = b.map Int.toNat := by
    intro w' hw' he
    obtain ⟨w, hwm, hlw⟩ := forall₂_mem_right hf hw'
    obtain ⟨h1, h2, h3⟩ := liftWindow_eq hlw
    have hwp : w.1 = p := (u32_inj h1 hp').1 he
    rw [hwl] at hwm
    obtain ⟨it2, hit2, hwe⟩ := List.mem_flatMap.1 hwm
    cases it2 with
    | table td2 =>
      simp only [winEntries] at hwe
      split at hwe
      · cases hwe
      split at hwe
      · rename_i a b q hwin2 hq
        simp only [List.mem_singleton] at hwe
        subst hwe
        simp only at hwp; subst hwp
        have hn1 := hoksf.numName _ _ hq
        have hn2 := hoksf.numName _ _ hnum
        rw [hn1, Option.some.injEq] at hn2
        have heq : EF.Item.table td2 = .table td :=
          List.inj_on_of_nodup_map hnd hit2 hit (by simp [EF.Item.defName, hn2])
        cases heq
        exact ⟨a, b, hwin2, h2, h3⟩
      · cases hwe
    | _ => simp [winEntries] at hwe
  unfold winOf
  cases hwin : td.window with
  | none =>
    have hn : ws.find? (·.1 == p') = none := by
      rw [List.find?_eq_none]
      intro w' hw' hb
      obtain ⟨a, b, hs, -⟩ := key w' hw' (by simpa using hb)
      rw [hwin] at hs; cases hs
    rw [hn]; rfl
  | some ab =>
    obtain ⟨a, b⟩ := ab
    cases hfd : ws.find? (·.1 == p') with
    | none =>
      exfalso
      have he : (p, a.toNat, b.map Int.toNat) ∈ wl := by
        rw [hwl]
        exact List.mem_flatMap.2 ⟨.table td, hit, by simp [winEntries, hlag, hwin, hnum]⟩
      obtain ⟨w', hw', hl⟩ := forall₂_mem_left hf he
      have h1 := (liftWindow_eq hl).1
      have : w'.1 = p' := (u32_inj h1 hp').2 rfl
      have := List.find?_eq_none.1 hfd w' hw'
      simp_all
    | some w' =>
      have hm := List.mem_of_find?_eq_some hfd
      have he := List.find?_some hfd
      obtain ⟨a2, b2, hs, h2, h3⟩ := key w' hm (by simpa using he)
      rw [hwin, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨ha2, hb2⟩ := hs
      subst ha2; subst hb2
      simp only [winNat, h2]
      congr 1
      cases hb : w'.2.2 with
      | none =>
        rw [hb] at h3
        cases hbb : b with
        | none => rfl
        | some _ => rw [hbb] at h3; cases h3
      | some c =>
        rw [hb] at h3
        cases hbb : b with
        | none => rw [hbb] at h3; cases h3
        | some b3 => rw [hbb] at h3; simp only [Option.map_some, Option.some.injEq] at h3; simp [← h3]

end EnfflashVerified
