module

public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-!
# Comparison of fragments of arithmetic
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

lemma ISigma1_weakerThan_BSigma_add_two (n : ℕ) : 𝗜𝚺₁ ⪯ 𝗕𝚺(n + 2) :=
  (InductionOnPrenexHierarchy_weakerThan_of_le <| Nat.le_add_left 1 n).trans <|
    ISigma_weakerThan_BSigma_succ (n := n + 1)

end FFL.FirstOrder.Arithmetic
