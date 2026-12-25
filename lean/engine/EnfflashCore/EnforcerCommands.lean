/-
  The enforcer (`enfflash/core/src/enforcer.rs`): `commands`, what the tool prints after a step of the engine: the
  events that were caused and did not happen, and those that were suppressed, happened and were not caused, without
  the program's own.
-/
import EnfflashCore.EnforcerNames
import EnfflashCore.EngineMain

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-! ### The rows of one event -/

/-- A loop over `rs` that adds `(p, r)` to the output for the rows `r` with `q r`. -/
theorem push_rows (p : U32) (q : R → Prop) [DecidablePred q] (rs : alloc.vec.Vec R) (n : ℕ) (hn : n < rs.val.length) (l₀ l l' : List (U32 × R))
    (h : l = l₀ ++ ((rs.val.take n).filter fun r => q r).map fun r => (p, r))
    (h' : l' = l ++ if q rs.val[n] then [(p, rs.val[n])] else []) :
    l' = l₀ ++ ((rs.val.take (n + 1)).filter fun r => q r).map fun r => (p, r) := by
  rw [h', h, ← List.take_append_getElem hn, List.filter_append, List.map_append, List.append_assoc]
  by_cases hq : q rs.val[n] <;> simp [hq]

/-- What such a loop gives. -/
theorem pushed (p : U32) (q : R → Prop) [DecidablePred q] (rs l l' : _) (h : l' = l ++ ((rs : List R).filter fun r => q r).map fun r => (p, r)) :
    (∀ x : U32 × R, x ∈ l' ↔ x ∈ l ∨ (x.1 = p ∧ x.2 ∈ rs ∧ q x.2)) ∧
      (rs.Nodup → l.Nodup → (∀ x ∈ l, x.1 ≠ p) → l'.Nodup) := by
  subst h
  constructor
  · rintro ⟨p', r⟩
    simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨r', ⟨h₁, h₂⟩, rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨rfl, h₁, h₂⟩
    · rintro (h | ⟨rfl, h₁, h₂⟩)
      · exact .inl h
      · exact .inr ⟨r, ⟨h₁, h₂⟩, rfl, rfl⟩
  · intro hr hl hp
    refine List.nodup_append'.2 ⟨hl, (hr.filter _).map fun a b hab => (Prod.mk.inj hab).2, ?_⟩
    intro x hx hx'
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx'
    exact hp _ hx rfl

theorem causes_spec (K : coll.Key R) (p : U32) (added : alloc.vec.Vec R) (input : coll.Rows R)
    (out : alloc.vec.Vec (U32 × R)) :
    Ret (enforcer.causes K p added input out) fun out' =>
      (∀ x, x ∈ out'.val ↔ x ∈ out.val ∨ (x.1 = p ∧ x.2 ∈ added.val ∧ x.2 ∉ input)) ∧
        (added.val.Nodup → out.val.Nodup → (∀ x ∈ out.val, x.1 ≠ p) → out'.val.Nodup) := by
  refine Ret.mono (p := fun out' : alloc.vec.Vec (U32 × R) =>
    out'.val = out.val ++ (added.val.filter fun r => r ∉ input).map fun r => (p, r)) ?_ fun o h => pushed p (· ∉ input) _ _ _ h
  unfold enforcer.causes enforcer.causes_loop
  refine Ret.vec_loop added (fun n (o : alloc.vec.Vec (U32 × R)) =>
    o.val = out.val ++ ((added.val.take n).filter fun r => r ∉ input).map fun r => (p, r)) _ ?_ ?_ (by simp)
  · intro o i hi ho
    unfold enforcer.causes_loop.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine rgo (index_eq _ i hi) (rgo (x := decide (added.val[i.val] ∈ input)) rfl ?_)
    refine Ret.bind (p := fun o' : alloc.vec.Vec (U32 × R) => o'.val = o.val ++
        if added.val[i.val] ∉ input then [(p, added.val[i.val])] else []) ?_ fun o' ho' => ?_
    · refine rgo_if (fun h => ret_ok.2 ?_) (fun h => ?_)
      · have h : added.val[i.val] ∈ input := by simpa using h
        simp [h]
      · have h : added.val[i.val] ∉ input := by simpa using h
        exact rgo (x := added.val[i.val]) rfl ((ret_push _ _).mono fun o' ho' => by rw [ho']; simp [h])
    · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
      exact push_rows p (· ∉ input) added i.val hi _ _ _ ho ho'
  · intro o i ho hi
    unfold enforcer.causes_loop.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    exact ret_ok.2 (by simpa using ho)

theorem suppresses_spec (K : coll.Key R) (p : U32) (removed : alloc.vec.Vec R) (input caused : coll.Rows R)
    (out : alloc.vec.Vec (U32 × R)) :
    Ret (enforcer.suppresses K p removed input caused out) fun out' =>
      (∀ x, x ∈ out'.val ↔ x ∈ out.val ∨ (x.1 = p ∧ x.2 ∈ removed.val ∧ x.2 ∈ input ∧ x.2 ∉ caused)) ∧
        (removed.val.Nodup → out.val.Nodup → (∀ x ∈ out.val, x.1 ≠ p) → out'.val.Nodup) := by
  refine Ret.mono (p := fun out' : alloc.vec.Vec (U32 × R) =>
    out'.val = out.val ++ (removed.val.filter fun r => r ∈ input ∧ r ∉ caused).map fun r => (p, r)) ?_
    fun o h => pushed p (fun r => r ∈ input ∧ r ∉ caused) _ _ _ h
  unfold enforcer.suppresses enforcer.suppresses_loop
  refine Ret.vec_loop removed (fun n (o : alloc.vec.Vec (U32 × R)) =>
    o.val = out.val ++ ((removed.val.take n).filter fun r => r ∈ input ∧ r ∉ caused).map fun r => (p, r)) _ ?_ ?_ (by simp)
  · intro o i hi ho
    unfold enforcer.suppresses_loop.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine rgo (index_eq _ i hi) (rgo (x := decide (removed.val[i.val] ∈ input)) rfl ?_)
    refine Ret.bind (p := fun o' : alloc.vec.Vec (U32 × R) => o'.val = o.val ++
        if removed.val[i.val] ∈ input ∧ removed.val[i.val] ∉ caused then [(p, removed.val[i.val])] else []) ?_ fun o' ho' => ?_
    · refine rgo_if (fun h => ?_) (fun h => ret_ok.2 ?_)
      · have h : removed.val[i.val] ∈ input := by simpa using h
        refine rgo (x := decide (removed.val[i.val] ∈ caused)) rfl (rgo_if (fun h' => ret_ok.2 ?_) (fun h' => ?_))
        · have h' : removed.val[i.val] ∈ caused := by simpa using h'
          simp [h']
        · have h' : removed.val[i.val] ∉ caused := by simpa using h'
          exact rgo (x := removed.val[i.val]) rfl ((ret_push _ _).mono fun o' ho' => by rw [ho']; simp [h, h'])
      · have h : removed.val[i.val] ∉ input := by simpa using h
        simp [h]
    · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
      exact push_rows p (fun r => r ∈ input ∧ r ∉ caused) removed i.val hi _ _ _ ho ho'
  · intro o i ho hi
    unfold enforcer.suppresses_loop.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    exact ret_ok.2 (by simpa using ho)

theorem to_vec_spec (K : coll.Key R) (s : coll.Rows R) :
    Ret (coll.Rows.to_vec K s) fun v => (∀ r, r ∈ v.val ↔ r ∈ s) ∧ v.val.Nodup := by
  unfold coll.Rows.to_vec
  split_ifs
  · exact ret_ok.2 ⟨fun r => by simp, by simpa using s.nodup_toList⟩
  · exact ret_fail

/-! ### All events -/

theorem evSet_row {cells : R → List V} (hinj : Function.Injective cells) {l : List (Finset R)} {p : U32} {r : R} :
    (p, cells r) ∈ evSet cells l ↔ ∃ s, l[p.val]? = some s ∧ r ∈ s := by
  constructor
  · rintro ⟨s, hs, r', hr', he⟩; exact ⟨s, hs, hinj he ▸ hr'⟩
  · rintro ⟨s, hs, hr⟩; exact ⟨s, hs, r, hr, rfl⟩

/-- `out` lists the rows of the events in `A` that are not hidden. -/
def Lists (cells : R → List V) (hidden : List Bool) (A : Set (U32 × List V)) (out : List (U32 × R)) : Prop :=
  ∀ x, x ∈ out ↔ hidden[x.1.val]? = some false ∧ (x.1, cells x.2) ∈ A

theorem commands_spec (K : coll.Key V) (C : load.Constant V) (I : coll.Tuple R V) {cells : R → List V}
    (hinj : Function.Injective cells) (self : enforcer.Enforcer V R) (time : U64) (pro ins : Bool) (n : ℕ)
    (hseen : self.seen.val = List.replicate n false) (hhid : self.hidden.val.length = n)
    (hlen : self.engine.input.val.length = n ∧ self.engine.caused.val.length = n ∧ self.engine.suppressed.val.length = n)
    (hrange : ∀ q ∈ self.engine.eventful.val, q.val < n)
    (hlist : ∀ x ∈ evSet cells self.engine.caused.val ∪ evSet cells self.engine.suppressed.val,
      x.1 ∈ self.engine.eventful.val) :
    Ret (enforcer.Enforcer.commands K C I self time pro ins) fun r => r.2 = self ∧
      r.1.time = time ∧ r.1.proactive = pro ∧ r.1.inserted = ins ∧
      Lists cells self.hidden.val (evSet cells self.engine.caused.val \ evSet cells self.engine.input.val) r.1.cause.val ∧
      Lists cells self.hidden.val ((evSet cells self.engine.suppressed.val ∩ evSet cells self.engine.input.val) \
        evSet cells self.engine.caused.val) r.1.suppress.val ∧ r.1.cause.val.Nodup ∧ r.1.suppress.val.Nodup := by
  unfold enforcer.Enforcer.commands
  refine rgo (x := self.engine.eventful) rfl ?_
  set ev := self.engine.eventful with hev
  refine Ret.bind (p := fun x : engine.Engine V R × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × R) × alloc.vec.Vec (U32 × R) =>
      x.1 = self.engine ∧ x.2.1.val.length = n ∧ (∀ q : ℕ, x.2.1.val[q]? = some true → ∃ p ∈ ev.val, p.val = q) ∧
      Lists cells self.hidden.val (evSet cells self.engine.caused.val \ evSet cells self.engine.input.val) x.2.2.1.val ∧
      Lists cells self.hidden.val ((evSet cells self.engine.suppressed.val ∩ evSet cells self.engine.input.val) \
        evSet cells self.engine.caused.val) x.2.2.2.val ∧ x.2.2.1.val.Nodup ∧ x.2.2.2.val.Nodup) ?_ ?_
  · -- the first loop
    unfold enforcer.Enforcer.commands_loop0
    let inv : ℕ → engine.Engine V R → alloc.vec.Vec Bool → alloc.vec.Vec (U32 × R) → alloc.vec.Vec (U32 × R) → Prop :=
      fun k e v ca su => e = self.engine ∧ v.val.length = n ∧
        (∀ q : U32, q.val < n → (v.val[q.val]? = some true ↔ q ∈ ev.val.take k ∧ self.hidden.val[q.val]? = some false)) ∧
        (∀ q : ℕ, v.val[q]? = some true → ∃ p ∈ ev.val, p.val = q) ∧
        (∀ x, x ∈ ca.val ↔ x.1 ∈ ev.val.take k ∧ self.hidden.val[x.1.val]? = some false ∧
          (x.1, cells x.2) ∈ evSet cells self.engine.caused.val \ evSet cells self.engine.input.val) ∧
        (∀ x, x ∈ su.val ↔ x.1 ∈ ev.val.take k ∧ self.hidden.val[x.1.val]? = some false ∧
          (x.1, cells x.2) ∈ (evSet cells self.engine.suppressed.val ∩ evSet cells self.engine.input.val) \
            evSet cells self.engine.caused.val) ∧ ca.val.Nodup ∧ su.val.Nodup
    refine Ret.loop (fun x => x.2.2.2.2.val ≤ ev.val.length ∧ inv x.2.2.2.2.val x.1 x.2.1 x.2.2.1 x.2.2.2.1)
      (fun x => ev.val.length - x.2.2.2.2.val) _ ?_ ?_
    · rintro ⟨e, v, ca, su, i⟩ ⟨hi, rfl, hv, hvt, hve, hca, hsu, hcn, hsn⟩
      dsimp only at hi hv hvt hve hca hsu hcn hsn ⊢
      unfold enforcer.Enforcer.commands_loop0.body
      refine rgo_if (fun h => ?_) (fun h => ?_)
      · have h := (lt_len _ i).1 h
        refine rgo (index_eq ev i h) ?_
        have hpm : ev.val[i.val] ∈ ev.val := List.getElem_mem h
        generalize hp : ev.val[i.val] = p at hpm ⊢
        have hpn := hrange p hpm
        have hq : (UScalar.cast .Usize p).val = p.val := cast_val p
        refine rgo (x := UScalar.cast .Usize p) rfl ?_
        have htake : ∀ q, q ∈ ev.val.take (i.val + 1) ↔ q ∈ ev.val.take i.val ∨ q = p := by
          intro q; rw [← List.take_append_getElem h, hp]; simp
        refine rgo (index_eq v _ (by rw [hq, hv]; exact hpn)) ?_
        refine Ret.bind (p := fun x : engine.Engine V R × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × R) × alloc.vec.Vec (U32 × R) =>
          inv (i.val + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) ?_ ?_
        · -- nothing to do for this event
          have hskip : (∀ q : U32, q = p → self.hidden.val[q.val]? = some false → q ∈ ev.val.take i.val) →
              inv (i.val + 1) self.engine v ca su := by
            intro hs
            have hs' : ∀ q : U32, self.hidden.val[q.val]? = some false → (q ∈ ev.val.take (i.val + 1) ↔ q ∈ ev.val.take i.val) :=
              fun q hh => (htake q).trans ⟨fun h => h.elim id fun h => hs q h hh, .inl⟩
            refine ⟨rfl, hv, fun q hqn => (hvt q hqn).trans ?_, hve, fun x => (hca x).trans ?_, fun x => (hsu x).trans ?_, hcn, hsn⟩
            · exact ⟨fun h => ⟨(hs' q h.2).2 h.1, h.2⟩, fun h => ⟨(hs' q h.2).1 h.1, h.2⟩⟩
            · exact ⟨fun h => ⟨(hs' _ h.2.1).2 h.1, h.2⟩, fun h => ⟨(hs' _ h.2.1).1 h.1, h.2⟩⟩
            · exact ⟨fun h => ⟨(hs' _ h.2.1).2 h.1, h.2⟩, fun h => ⟨(hs' _ h.2.1).1 h.1, h.2⟩⟩
          have hvget : v.val[p.val]? = some v.val[(UScalar.cast .Usize p : Usize).val] := by
            simp only [hq]; exact List.getElem?_eq_getElem (by rw [hv]; exact hpn)
          refine rgo_if (fun hb => ret_ok.2 ?_) (fun hb => ?_)
          · refine hskip fun q hqp _ => ?_
            subst hqp
            exact ((hvt q hpn).1 (by rw [hvget, hb])).1
          · refine rgo (index_eq self.hidden _ (by rw [hq, hhid]; exact hpn)) ?_
            have hhget : self.hidden.val[p.val]? = some self.hidden.val[(UScalar.cast .Usize p : Usize).val] := by
              simp only [hq]; exact List.getElem?_eq_getElem (by rw [hhid]; exact hpn)
            refine rgo_if (fun hh => ret_ok.2 ?_) (fun hh => ?_)
            · refine hskip fun q hqp hf => ?_
              subst hqp
              rw [hhget, hh] at hf; cases hf
            · have hh : self.hidden.val[p.val]? = some false := by rw [hhget]; simpa using hh
              have hnot : p ∉ ev.val.take i.val := by
                intro hin
                have := (hvt p hpn).2 ⟨hin, hh⟩
                rw [hvget] at this; exact hb (Option.some.inj this)
              refine (index_mut_ret v _ (by rw [hq, hv]; exact hpn)).bind ?_
              rintro ⟨_, back⟩ ⟨-, hback⟩
              dsimp only at hback ⊢
              rw [hq] at hback
              refine rgo (index_eq self.engine.caused _ (by rw [hq, hlen.2.1]; exact hpn)) ?_
              refine (to_vec_spec _ _).bind fun v₃ ⟨hv₃, hn₃⟩ => ?_
              refine rgo (index_eq self.engine.input _ (by rw [hq, hlen.1]; exact hpn)) ?_
              refine (causes_spec _ p v₃ _ ca).bind fun ca' ⟨hca', hcn'⟩ => ?_
              refine rgo (index_eq self.engine.suppressed _ (by rw [hq, hlen.2.2]; exact hpn)) ?_
              refine (to_vec_spec _ _).bind fun v₄ ⟨hv₄, hn₄⟩ => ?_
              refine (suppresses_spec _ p v₄ _ _ su).bind fun su' ⟨hsu', hsn'⟩ => ret_ok.2 ?_
              have hget : ∀ (l : List (Finset R)) (hl : l.length = n) (r : R),
                  (p, cells r) ∈ evSet cells l ↔ r ∈ l[(UScalar.cast .Usize p : Usize).val]'(by rw [hq, hl]; exact hpn) := by
                intro l hl r
                rw [evSet_row hinj, List.getElem?_eq_getElem (by rw [hl]; exact hpn)]
                simp only [Option.some.injEq, hq]
                exact ⟨fun ⟨s, hs, hr⟩ => hs ▸ hr, fun h => ⟨_, rfl, h⟩⟩
              refine ⟨rfl, by dsimp only; rw [hback, List.length_set, hv], fun q hqn => ?_, fun q hqt => ?_, fun x => ?_, fun x => ?_,
                hcn' hn₃ hcn fun x hx he => hnot (he ▸ ((hca x).1 hx).1), hsn' hn₄ hsn fun x hx he => hnot (he ▸ ((hsu x).1 hx).1)⟩
              · dsimp only
                rw [hback, htake]
                by_cases hqp : q = p
                · subst hqp
                  rw [List.getElem?_set_self (by rw [hv]; exact hpn)]
                  exact iff_of_true rfl ⟨.inr rfl, hh⟩
                · rw [List.getElem?_set_ne (fun h => hqp (UScalar.eq_of_val_eq h.symm)), hvt q hqn]
                  simp [hqp]
              · dsimp only at hqt
                rw [hback] at hqt
                by_cases hqp : p.val = q
                · exact ⟨p, hpm, hqp⟩
                · rw [List.getElem?_set_ne hqp] at hqt; exact hve q hqt
              · dsimp only
                rw [hca', hca, htake, hv₃]
                constructor
                · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩)
                  · exact ⟨.inl h₁, h₂⟩
                  · obtain ⟨q, r⟩ := x
                    dsimp only at h₁ h₂ h₃ ⊢; subst h₁
                    exact ⟨.inr rfl, hh, (hget _ hlen.2.1 r).2 h₂, fun h => h₃ ((hget _ hlen.1 r).1 h)⟩
                · rintro ⟨h₁ | h₁, h₂, h₃, h₄⟩
                  · exact .inl ⟨h₁, h₂, h₃, h₄⟩
                  · obtain ⟨q, r⟩ := x
                    dsimp only at h₁ h₂ h₃ h₄ ⊢; subst h₁
                    exact .inr ⟨rfl, (hget _ hlen.2.1 r).1 h₃, fun h => h₄ ((hget _ hlen.1 r).2 h)⟩
              · dsimp only
                rw [hsu', hsu, htake, hv₄]
                constructor
                · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃, h₄⟩)
                  · exact ⟨.inl h₁, h₂⟩
                  · obtain ⟨q, r⟩ := x
                    dsimp only at h₁ h₂ h₃ h₄ ⊢; subst h₁
                    exact ⟨.inr rfl, hh, ⟨(hget _ hlen.2.2 r).2 h₂, (hget _ hlen.1 r).2 h₃⟩,
                      fun h => h₄ ((hget _ hlen.2.1 r).1 h)⟩
                · rintro ⟨h₁ | h₁, h₂, ⟨h₃, h₄⟩, h₅⟩
                  · exact .inl ⟨h₁, h₂, ⟨h₃, h₄⟩, h₅⟩
                  · obtain ⟨q, r⟩ := x
                    dsimp only at h₁ h₂ h₃ h₄ h₅ ⊢; subst h₁
                    exact .inr ⟨rfl, (hget _ hlen.2.2 r).1 h₃, (hget _ hlen.1 r).1 h₄, fun h => h₅ ((hget _ hlen.2.1 r).2 h)⟩
        · rintro ⟨e', v', ca', su'⟩ hinv
          refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by dsimp only; omega, by dsimp only; rw [hj]; exact hinv⟩, by dsimp only; omega⟩
      · have h := (lt_len _ i).not.1 h
        have hall : ev.val.take i.val = ev.val := List.take_of_length_le (by omega)
        rw [hall] at hca hsu
        refine ret_ok.2 ⟨rfl, hv, hve, fun x => (hca x).trans ?_, fun x => (hsu x).trans ?_, hcn, hsn⟩
        · exact ⟨And.right, fun h => ⟨hlist (x.1, cells x.2) (.inl h.2.1), h⟩⟩
        · exact ⟨And.right, fun h => ⟨hlist (x.1, cells x.2) (.inr h.2.1.1), h⟩⟩
    · dsimp only
      refine ⟨by simp, rfl, by rw [hseen]; simp, fun q hq => ?_, fun q hq => ?_, fun x => by simp, fun x => by simp, by simp, by simp⟩
      · rw [hseen, List.getElem?_replicate]; split_ifs <;> simp
      · rw [hseen, List.getElem?_replicate] at hq; split_ifs at hq; cases hq
  · -- the second loop
    rintro ⟨e, v, ca, su⟩ ⟨rfl, hv, hve, hca, hsu, hcn, hsn⟩
    dsimp only at hv hve hca hsu hcn hsn ⊢
    refine Ret.bind (p := fun v' : alloc.vec.Vec Bool => v'.val = List.replicate n false) ?_ fun v' hv' => ret_ok.2 ?_
    · unfold enforcer.Enforcer.commands_loop1
      refine Ret.vec_loop ev (fun k (w : alloc.vec.Vec Bool) => w.val.length = n ∧
        ∀ q : ℕ, w.val[q]? = some true → ∃ p ∈ ev.val.drop k, p.val = q) _ ?_ ?_ ⟨hv, by simpa using hve⟩
      · rintro w i hi ⟨hw, hwt⟩
        unfold enforcer.Enforcer.commands_loop1.body
        simp only [(lt_len _ i).2 hi, if_true]
        refine rgo (index_eq ev i hi) ?_
        have hpn := hrange _ (List.getElem_mem hi)
        have hdrop := List.drop_eq_getElem_cons hi
        generalize ev.val[i.val] = p at hpn hdrop ⊢
        have hq : (UScalar.cast .Usize p).val = p.val := cast_val p
        refine rgo (x := UScalar.cast .Usize p) rfl ((index_mut_ret w _ (by rw [hq, hw]; exact hpn)).bind ?_)
        rintro ⟨_, back⟩ ⟨-, hback⟩
        dsimp only at hback ⊢
        rw [hq] at hback
        refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, by rw [hback, List.length_set, hw], fun q hqt => ?_⟩
        rw [hback] at hqt
        by_cases hqp : p.val = q
        · subst hqp
          rw [List.getElem?_set_self (by rw [hw]; exact hpn)] at hqt; cases hqt
        · rw [List.getElem?_set_ne hqp] at hqt
          obtain ⟨p', hp', he⟩ := hwt q hqt
          rw [hdrop] at hp'
          rcases List.mem_cons.1 hp' with rfl | hp'
          · exact absurd he hqp
          · exact ⟨p', hp', he⟩
      · rintro w i ⟨hw, hwt⟩ hi
        unfold enforcer.Enforcer.commands_loop1.body
        simp only [(lt_len _ i).not.2 hi, if_false]
        refine ret_ok.2 (List.eq_replicate_iff.2 ⟨hw, fun b hb => ?_⟩)
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hb
        cases hb' : w.val[q] with
        | false => rfl
        | true =>
          obtain ⟨p, hp, -⟩ := hwt q (by rw [List.getElem?_eq_getElem hq, hb'])
          rw [List.drop_length] at hp; cases hp
    · have : v' = self.seen := alloc.vec.Vec.ext _ _ (by rw [hv', hseen])
      subst this
      exact ⟨rfl, rfl, rfl, rfl, hca, hsu, hcn, hsn⟩

end EnfflashCore
