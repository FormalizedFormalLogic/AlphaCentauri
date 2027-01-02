module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Supplementary lemmas on lists
-/

@[expose] public section

namespace List

variable {α β : Type*}

section

variable [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}

lemma mem_of_lookup_eq_some (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := lookup_eq_some_iff.mp h
  simp

lemma isSome_lookup_iff_mem_map_fst : (l.lookup a).isSome ↔ a ∈ l.map Prod.fst := by
  rw [lookup_isSome_iff, mem_map]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦ beq_iff_eq.trans eq_comm

end

lemma exists_le_length_notMem (L : List α) {f : ℕ → α}
    (hf : Set.InjOn f (Set.Iic L.length)) : ∃ k ≤ L.length, f k ∉ L := by
  classical
  by_contra! h
  have h₁ := Finset.card_le_card_of_injOn f (s := Finset.Iic L.length) (t := L.toFinset)
    (by simpa [Set.MapsTo] using h) (by simpa using hf)
  rw [Nat.card_Iic] at h₁
  exact Nat.not_succ_le_self _ (h₁.trans L.toFinset_card_le)

end List
