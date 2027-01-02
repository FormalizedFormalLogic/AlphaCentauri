module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Lemma

/-!
# The recursion equation of the integer square root
-/

@[expose] public section

namespace Nat

lemma sqrt_add_one (n : ℕ) :
    sqrt (n + 1) = if n + 1 < (sqrt n + 1) * (sqrt n + 1) then sqrt n else sqrt n + 1 := by
  have h₁ := sqrt_le n
  have h₂ := lt_succ_sqrt n
  symm
  apply eq_sqrt.mpr
  split <;> constructor <;> grind

end Nat
