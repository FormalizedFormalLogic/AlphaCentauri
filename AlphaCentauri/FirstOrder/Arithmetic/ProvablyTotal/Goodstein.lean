module

public import AlphaCentauri.FirstOrder.Arithmetic.ProvablyTotal.Growth
public import AlphaCentauri.ToMathlib.Goodstein
/-!
# Unprovability of Goodstein's theorem

The length of Goodstein sequences is not provably total in `𝗣𝗔`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

/-- The function sending `m` to the length of the Goodstein sequence starting at `m` is not provably
total in `𝗣𝗔`.
- [Kay91, Exercise 14.12] -/
theorem Peano.not_isProvablyTotalFunction_goodsteinLength :
    ¬𝗣𝗔.IsProvablyTotalFunction₁ Goodstein.goodsteinLength := by
  intro h
  obtain ⟨o, ho, N₁, h₁⟩ := exists_eventually_le_fastGrowing_of_isProvablyTotalFunction₁ h
  obtain ⟨N₂, h₂⟩ := Goodstein.eventually_fastGrowing_lt_goodsteinLength ho
  exact (h₁ (max N₁ N₂) (le_max_left _ _)).not_gt <| h₂ _ (le_max_right _ _)

end FFL.FirstOrder.Arithmetic
