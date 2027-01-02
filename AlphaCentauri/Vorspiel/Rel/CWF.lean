module

public import Foundation.Vorspiel.Rel.CWF

/-!
# Conversely well-founded relations
-/

@[expose] public section

open Relation

variable {κ : Type*} {r : κ → κ → Prop} [Fintype κ]

lemma cwfHeight_lt_card [IsConverseWellFounded _ r] (x : κ) : cwfHeight r x < Fintype.card κ := by
  classical
  have h : ∀ n x, cwfHeight r x = n → ∀ m ≤ n, ∃ y, cwfHeight r y = m := by
    intro n
    induction n with
    | zero => exact fun x hx m hm ↦ ⟨x, by omega⟩
    | succ n ih =>
      intro x hx m hm
      obtain ⟨y, _, hy⟩ := exists_cwfHeight_eq_succ (R := r) (a := x) (by omega)
      rcases Nat.le_succ_iff.mp hm with hm | rfl
      · exact ih y (by omega) m hm
      · exact ⟨x, hx⟩
  have h₁ : Finset.range (cwfHeight r x + 1) ⊆ Finset.univ.image (cwfHeight r) := by
    intro m hm
    simpa using h _ x rfl m <| Nat.lt_succ_iff.mp <| Finset.mem_range.mp hm
  exact Nat.lt_of_succ_le <| by simpa using (Finset.card_le_card h₁).trans Finset.card_image_le

/-- Reachability along a conversely well-founded decidable relation on a finite type. -/
def decidableTransGen [IsConverseWellFounded _ r] [DecidableRel r] [DecidableEq κ] (x y : κ) :
    Decidable (TransGen r x y) :=
  have (z : κ) : Decidable (∃ _ : r x z, y = z ∨ TransGen r z y) :=
    @exists_prop_decidable _ _ _ fun _ ↦
      have := decidableTransGen z y
      inferInstance
  decidable_of_iff (∃ z, ∃ _ : r x z, y = z ∨ TransGen r z y) <| by
    apply Iff.trans _ TransGen.head'_iff.symm
    simp only [reflTransGen_iff_eq_or_transGen, exists_prop]
termination_by (IsConverseWellFounded.cwf (rel := r)).wrap x

end
