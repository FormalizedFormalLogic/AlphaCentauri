import BoundedPrimes.Paths
import Foundation.FirstOrder.Arithmetic.Exponential.Log

/-!
Numerical estimates for choosing the state and record widths. Powers
with standard natural exponents use multiplication. Every power with a
model exponent has an explicit witness in the partial Exponential graph.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m w h S X H : V}

/-- Multiplication of exponents by a standard natural number. -/
theorem power_scale (hw : Exponential m w) (a : ℕ) :
    Exponential (m * (a : V)) (w ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
    exact ih.add_mul hw

/-- Above four the square fits within the corresponding binary power. -/
theorem square_le_power (hw : Exponential m w) (hm : 4 ≤ m) : m ^ 2 ≤ w := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ i ≤ m, 4 ≤ i → ∀ u ≤ w, Exponential i u → i ^ 2 ≤ u from
    this m le_rfl hm w le_rfl hw
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ h
    exact False.elim (not_lt_of_ge h (by simp))
  case succ i ih =>
    intro hi h u hu he
    rcases lt_or_eq_of_le h with lt | eq
    · have h4 : 4 ≤ i := lt_succ_iff_le.mp lt
      have h2 : (2 : V) < i := lt_of_lt_of_le Exponential.two_lt_four h4
      obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp he
      have bound := ih (succ_le_iff_lt.mp hi).le h4 v (le_trans le_two_mul_left hu) hv
      calc
        (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) := by
          rw [sq, add_mul_self_eq, mul_one, mul_one, add_assoc, sq]
        _ ≤ i ^ 2 + i ^ 2 := add_le_add_right (lt_iff_succ_le.mp (two_mul_lt_sq h2)) _
        _ = 2 * (i ^ 2) := (two_mul _).symm
        _ ≤ 2 * v := Arithmetic.mul_le_mul_left bound
    · rw [← eq] at he ⊢
      have h16 : Exponential (4 : V) (4 ^ 2) := by
        simpa [two_mul_two_eq_four] using
          (Exponential.bit_zero (V := V) Exponential.exponential_two_four)
      exact (h16.uniq he).le

/-- The conservative threshold guarantees h^a < S without appealing to a
limit or to total exponentiation in the model. -/
theorem polynomial_lt_power (hs : Exponential h S) (a : ℕ) (ha : a ≠ 0)
    (big : (a : V) * (2 * (a : V) + 4) ≤ h) : h ^ a < S := by
  have pos : 0 < (a : V) := by
    cases a with
    | zero => exact (ha rfl).elim
    | succ a => rw [Nat.cast_succ]; exact lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)
  let m := h / (a : V)
  have lower : 2 * (a : V) + 4 ≤ m := by
    have e := div_monotone big (a : V)
    rwa [div_mul_right _ pos] at e
  have h4 : 4 ≤ m := le_trans le_add_self lower
  have hm : 1 ≤ m := le_trans (by simp : (1 : V) ≤ 4) h4
  have h2 : 2 * (a : V) ≤ m := le_trans le_self_add lower
  have hm' : m + 1 ≤ 2 * m := by rw [two_mul]; exact add_le_add_right hm _
  have small : h < m ^ 2 := calc
    h < (a : V) * (m + 1) := lt_mul_div h pos
    _ ≤ (a : V) * (2 * m) := Arithmetic.mul_le_mul_left hm'
    _ = 2 * (a : V) * m := by rw [← mul_assoc, mul_comm (a : V) 2]
    _ ≤ m * m := Arithmetic.mul_le_mul_right h2
    _ = m ^ 2 := (sq _).symm
  obtain ⟨w, ⟨_, hw⟩, _⟩ := power_initial_segment hs (show m ≤ h from div_le _ _)
  have lt := lt_of_lt_of_le small (square_le_power hw h4)
  exact lt_of_lt_of_le (pow_lt_pow_left₀ lt (Arithmetic.zero_le _) ha)
    ((power_scale hw a).monotone_le hs (div_mul_le h (a : V)))

/-- A square-root block width is enough for any fixed power of H. -/
theorem log_length_bound (hh : 1 < h) (small : H < (h + 1) ^ 2) (a : ℕ) :
    H ^ a ≤ h ^ (4 * a) := by
  have e : h + 1 ≤ h ^ 2 := lt_iff_succ_le.mp (lt_square_of_lt hh)
  have e' : H ≤ h ^ 4 := by
    rw [pow_four_eq_sq_sq]
    exact small.le.trans (Arithmetic.sq_le_sq.mpr e)
  rw [pow_mul]
  exact pow_le_pow_left₀ (Arithmetic.zero_le H) e' a

end FFL.FirstOrder.Arithmetic.BoundedPrimes
