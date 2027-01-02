module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Values of an injective function outside a list
-/

@[expose] public section

variable {α : Type*}

lemma List.exists_le_length_notMem (L : List α) {f : ℕ → α}
    (hf : Set.InjOn f (Set.Iic L.length)) : ∃ k ≤ L.length, f k ∉ L := by
  classical
  by_contra! h
  have h₁ := Finset.card_le_card_of_injOn f (s := Finset.Iic L.length) (t := L.toFinset)
    (by simpa [Set.MapsTo] using h) (by simpa using hf)
  rw [Nat.card_Iic] at h₁
  exact Nat.not_succ_le_self _ (h₁.trans L.toFinset_card_le)
