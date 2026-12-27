/-
  **The lets of the front end are in order, and their names fit** (`front_namesOk`): what `letMap_inOrder` asks holds of the lets
  that `pullLetsRun` gives, simplified as in `lformula`, if in the formula no let `r` has a name `r_pos` or `r_neg` beside it and
  no name is `Held` with a number.
-/
import Proof.New.LetOrder
import Proof.New.InOrder

namespace EnfflashVerified.FrontOrder
open Efc EnfflashVerified.Front EnfflashVerified.FreshNames EnfflashVerified.EnfNames
open EnfflashVerified.LetOrder (own_held own_stems lnames Made made_inj san_made pull_inv fresh_startAt scoped_of letNames_fNames freeEv_fNames Reads)
open EnfflashVerified.LetMapOrder (NamesOk heldName allRead pos_ne_neg cancel digits)
open Efc.EF (startAt stems san)

mutual
/-- `stripAlways` adds no names. -/
theorem strip_one {P : String → Prop} : ∀ (f : G TVar), NF P f → NF P (stripAlways f)
  | .mk f u, h => by
    have h0 := parts.1 (nf_mk.1 h)
    cases f with
    | and s fs => simp only [stripAlways]; exact nf_mk.2 (parts.2 (strip_list fs h0))
    | always i g =>
      simp only [stripAlways, stripOne, F.form]
      split
      · exact h0
      · exact h
    | _ => simpa only [stripAlways, stripOne, F.form] using h
theorem strip_list {P : String → Prop} : ∀ (fs : List (G TVar)), NL P fs → NL P (stripAlwaysL fs)
  | [], _ => by simp only [stripAlwaysL]; exact nl_nil
  | f :: fs, h => by simp only [stripAlwaysL]; rw [nl_cons] at h ⊢; exact ⟨strip_one f h.1, strip_list fs h.2⟩
end

/-- `pull_inv` for `pullLets`. -/
theorem pullLets_inv {f g : G TVar} {lets : List (LetDef TVar)} {used : List String}
    (h : (pullLets true [] f).run' (startAt used) = .ok (lets, g)) (hp : F.hasPrime f = false) (hn : (F.letNames f).Nodup)
    (hL : ∀ x ∈ F.letNames f, x ∈ used) :
    ∃ n', LetOrder.Inv (F.freeEv f) (F.letNames f) (startAt used) n' lets (fNames g) := by
  obtain ⟨n', h'⟩ : ∃ n', PullOk (1000 + 16 * height f) [] f (startAt used) lets g n' := by
    simp only [StateT.run', pullLets, Functor.map, Except.map] at h
    split at h
    · cases h
    · rename_i v hv
      obtain ⟨⟨l, g0⟩, n'⟩ := v
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨n', hv⟩
  exact ⟨n', pull_inv _ f _ lets g n' h' hp hn ((fresh_startAt used).mono le_rfl hL)⟩

theorem reads_mem : ∀ {l : List (LetDef TVar)} {F : String → Prop}, Reads F l → ∀ d ∈ l, ∀ x ∈ fNames d.body, F x ∨ x ∈ lnames l
  | [], _, _, d, hd, _, _ => by cases hd
  | a :: l, F, ⟨h1, h2⟩, d, hd, x, hx => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact .inl (h1 x hx)
    · rcases reads_mem h2 d hd x hx with (h | rfl) | h
      · exact .inl h
      · exact .inr (by simp)
      · exact .inr (List.mem_cons_of_mem _ h)

/-- A made name ends in a digit. -/
theorem digit_end {a r e : String} {k : ℕ} (he : e = "_pos" ∨ e = "_neg") : a ++ toString k ≠ r ++ e := by
  intro h
  have h := congrArg (fun s => s.toList.getLast?) h
  have hne : (toString k).toList ≠ [] := by
    rw [show toString k = k.repr from rfl, Nat.toList_repr]; exact Nat.toDigits_ne_nil
  have h1 : (a ++ toString k).toList.getLast? = some ((toString k).toList.getLast hne) := by
    rw [String.toList_append, List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne]
  have hd := digits k _ (List.getLast_mem hne)
  rw [h1] at h
  generalize (toString k).toList.getLast hne = c at h hd
  rcases he with rfl | rfl <;> simp [String.toList_append] at h <;> subst h <;> revert hd <;> decide

theorem san_part {stem e : String} (hs : stem ∈ stems) (k : ℕ) (he : e = "_pos" ∨ e = "_neg") :
    san (stem ++ toString k ++ e) = stem ++ toString k ++ e := by
  unfold san
  rw [if_pos]
  rw [String.toList_append, String.toList_append, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, List.all_eq_true.2 fun c hc => ?_⟩, ?_⟩
  · simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h : c.isDigit = true := digits k c hc
    have h1 : c.toNat ≤ 57 := by
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    simp only [EF.plainChar, EF.isAlnum, Char.isAlphanum, h, Bool.or_true, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
    exact .inl (by omega)
  · rcases he with rfl | rfl <;> decide

theorem held_ne_made {n n' i : ℕ} {e : String} : ¬Made n n' (heldName i ++ e) := by
  rintro ⟨stem, hs, k, -, -, h⟩
  have hs' := own_held hs
  have hs := own_stems hs
  have h := congrArg (fun s => s.toList.take 2) h
  simp only [LetMapOrder.heldName_eq, String.toList_append, List.append_assoc] at h
  simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hs' rfl | (simp at h; done)

/-- **The front end's lets are in order and their names fit.** -/
theorem front_namesOk {n0 : ℕ} {f g origin : G TVar} {lets : List (LetDef TVar)} {evs : List String} {drop : Bool}
    (h : pullLetsRun evs f = .ok (lets, g)) (hs : ∃ r, (pullLets true [] f).run' (startAt (evs ++ fNames f)) = .ok r)
    (hp : F.hasPrime f = false) (hn : (F.letNames f).Nodup) (hd : ∀ d ∈ lets, d.name ∉ F.freeEv f)
    (hP : ∀ r ∈ F.letNames f, r ++ "_pos" ∉ fNames f ∧ r ++ "_neg" ∉ fNames f)
    (hH : ∀ i, n0 ≤ i → ∀ e ∈ ["", "_pos", "_neg"], heldName i ++ e ∉ fNames f) :
    let lf : LFormula TVar := { lets := lets.map fun le => { le with body := acIf drop le.body },
                                formula := stripAlways (acIf drop g), origin }
    letsScoped lf.lets = true ∧ NamesOk n0 lf := by
  intro lf
  obtain ⟨sc, nd, md⟩ := LetOrder.pullLetsRun_scoped h hs hp hn hd
  refine ⟨letsScoped_acIf sc, ?_⟩
  obtain ⟨r, hr⟩ := hs
  simp only [pullLetsRun, hr, Except.ok.injEq] at h; subst h
  set used := evs ++ fNames f with hu
  have hLu : ∀ x ∈ F.letNames f, x ∈ fNames f := letNames_fNames f
  -- the names read
  obtain ⟨n', I⟩ := pullLets_inv hr hp hn (fun x hx => List.mem_append_right _ (hLu x hx))
  have rd : ∀ x, allRead lf x → x ∈ fNames f ∨ ∃ n, Made (startAt used) n x := by
    intro x hx
    have : x ∈ F.freeEv f ∨ x ∈ lnames lets := by
      rcases hx with hx | ⟨d, hd, hx⟩
      · exact I.out x (names_acIf x (strip_one (P := (· ∈ fNames (acIf drop g))) _ (fun _ h => h) x hx))
      · obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd
        exact reads_mem I.reads d0 h0 x (names_acIf x hx)
    rcases this with h | h
    · exact .inl (freeEv_fNames f x h)
    · exact (md x h).imp_left (hLu x)
  have nm : ∀ d ∈ lf.lets, d.name ∈ lnames lets := by
    intro d hd; obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd; exact List.mem_map_of_mem (f := (·.name)) h0
  -- a name of a part of a let is no name of the formula and no made one
  have part : ∀ d ∈ lf.lets, ∀ e, e = "_pos" ∨ e = "_neg" → ¬(d.name ++ e ∈ fNames f ∨ ∃ n, Made (startAt used) n (d.name ++ e)) := by
    rintro d hd e he (hx | ⟨n, a, ha, k, -, -, hx⟩)
    · rcases md _ (nm d hd) with h | ⟨n, a, ha, k, hk, -, h⟩
      · rcases he with rfl | rfl
        · exact (hP _ h).1 hx
        · exact (hP _ h).2 hx
      · rw [h] at hx
        exact startAt_fresh (e := e) (own_stems ha) hk (by rcases he with rfl | rfl <;> simp [ends]) (List.mem_append_right evs hx) (san_part (own_stems ha) k he)
    · exact digit_end he hx.symm
  have names : ∀ d ∈ lf.lets, d.name ∈ fNames f ∨ ∃ n, Made (startAt used) n d.name := fun d hd =>
    (md _ (nm d hd)).imp_left (hLu _)
  refine ⟨?_, fun d hd e he => ⟨fun s hs h => part d hd e he (h ▸ names s hs), fun h => part d hd e he (rd _ h)⟩, fun i hi e he => ⟨fun s hs h => ?_, fun h => ?_⟩⟩
  · simpa only [lf, List.map_map, Function.comp_def] using nd
  · rcases h ▸ names s hs with h | ⟨n, h⟩
    · exact hH i hi e he h
    · exact held_ne_made h
  · rcases rd _ h with h | ⟨n, h⟩
    · exact hH i hi e he h
    · exact held_ne_made h

end EnfflashVerified.FrontOrder
#print axioms EnfflashVerified.FrontOrder.front_namesOk
