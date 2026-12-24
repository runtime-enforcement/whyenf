import Std.Data.HashSet
namespace Efc

/-- No string twice, with a hash set (`decide l.Nodup` compares all pairs). -/
def nodupStrGo : List String → Std.HashSet String → Bool
  | [], _ => true
  | a :: t, s => !s.contains a && nodupStrGo t (s.insert a)

def nodupStr (l : List String) : Bool := nodupStrGo l {}

theorem nodupStrGo_eq : ∀ (l : List String) (s : Std.HashSet String) (seen : List String),
    (∀ x, s.contains x = true ↔ x ∈ seen) →
    (nodupStrGo l s = true ↔ l.Nodup ∧ ∀ x ∈ l, x ∉ seen)
  | [], s, seen, _ => by simp [nodupStrGo]
  | a :: t, s, seen, h => by
    have ih := nodupStrGo_eq t (s.insert a) (a :: seen) (fun x => by
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, h x, beq_iff_eq, List.mem_cons, eq_comm])
    simp only [nodupStrGo, Bool.and_eq_true, Bool.not_eq_true', ih, List.nodup_cons,
      List.mem_cons]
    have ha : s.contains a = false ↔ a ∉ seen := by
      rw [← h a]; simp
    rw [ha]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun hm => h3 a hm (.inl rfl), h2⟩, fun x hx => hx.elim (fun e => e ▸ h1)
        (fun hx hs => h3 x hx (.inr hs))⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      exact ⟨h4 a (.inl rfl), h2, fun x hx hs => hs.elim (fun e => h1 (e ▸ hx)) (h4 x (.inr hx))⟩

theorem nodupStr_eq (l : List String) : nodupStr l = decide l.Nodup := by
  have := nodupStrGo_eq l {} [] (fun x => by simp)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, nodupStr, this]; simp

end Efc
