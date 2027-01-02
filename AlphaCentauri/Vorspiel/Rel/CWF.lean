module

public import Foundation.Vorspiel.Rel.CWF

/-!
# Conversely well-founded relations
-/

@[expose] public section

open Relation

variable {κ : Type*} {r : κ → κ → Prop} [Fintype κ]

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
