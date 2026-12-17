module

public import Foundation.ProvabilityLogic.Kripke.Rank

/-!
# Numbering the worlds of a finite `𝐆𝐋` model
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Kripke.Model

open World

variable {κ α : Type*} [Nonempty κ] {M : Model κ α} [Finite M.World] [M.IsGL]

lemma exists_injective_lt_of_rel :
    ∃ e : M.World → ℕ, Function.Injective e ∧ ∀ ⦃x y : M.World⦄, x ≺ y → e y < e x := by
  have : Fintype M.World := Fintype.ofFinite _
  use fun x ↦ x.rank * Fintype.card M.World + Fintype.equivFin M.World x
  constructor
  · intro x y h
    have : (Fintype.equivFin M.World x : ℕ) = Fintype.equivFin M.World y := by
      simpa [Nat.mod_eq_of_lt] using congrArg (· % Fintype.card M.World) h
    exact (Fintype.equivFin M.World).injective (Fin.ext this)
  · intro x y h
    have h₁ : (y.rank + 1) * Fintype.card M.World ≤ x.rank * Fintype.card M.World :=
      Nat.mul_le_mul_right _ (rank_lt_of_rel h)
    have h₂ := (Fintype.equivFin M.World y).isLt
    rw [Nat.add_mul, one_mul] at h₁
    omega

end FFL.ProvabilityLogic.Kripke.Model

end
