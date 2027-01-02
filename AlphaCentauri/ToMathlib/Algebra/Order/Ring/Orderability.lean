module

public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.NormNum.IsSquare

/-!
# Orderability of rings

A ring that can be ordered but not discretely ordered, and an integral domain of characteristic `0`
that cannot be ordered.

- [Kay91]
-/

@[expose] public section

open Polynomial

/-- The ring `ℤ[X] / (2 X² - 1)`. -/
abbrev HalfSqrtRing : Type := ℤ[X] ⧸ Ideal.span {(2 * X ^ 2 - 1 : ℤ[X])}

namespace HalfSqrtRing

lemma aeval_inv_sqrt_two_eq_zero_iff {p : ℤ[X]} : aeval (√2)⁻¹ p = 0 ↔ 2 * X ^ 2 - 1 ∣ p := by
  constructor
  · intro hp
    have h₁ : (2 * X ^ 2 - 1 : ℤ[X]).IsPrimitive := by
      intro r hr
      simpa using isUnit_of_dvd_unit (C_dvd_iff_dvd_coeff _ _ |>.mp hr 0) (by simp)
    have h₂ : X ^ 2 - C (1 / 2 : ℚ) = minpoly ℚ (√2)⁻¹ := by
      apply minpoly.eq_of_irreducible_of_monic
      · apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
        intro b hb
        have : ¬IsSquare (1 / 2 : ℚ) := by norm_num
        exact this ⟨b, by rw [← hb, sq]⟩
      · simp
      · exact monic_X_pow_sub_C _ two_ne_zero
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ h₁).mpr
    calc
      (2 * X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℚ) = C 2 * (X ^ 2 - C (1 / 2 : ℚ)) := by
        rw [mul_sub, ← C_mul, map_ofNat C 2]
        simp
      _ ∣ p.map (Int.castRingHom ℚ) := by
        rw [C_mul_dvd two_ne_zero, h₂]
        exact minpoly.dvd ℚ _ <| (aeval_map_algebraMap ℚ _ p).trans hp
  · rintro ⟨q, rfl⟩
    simp [aeval_def, eval₂_ofNat]

/-- `ℤ[X] / (2 X² - 1)` can be made an ordered ring.
- [Kay91, Exercise 2.7] -/
theorem exists_isStrictOrderedRing :
    ∃ _ : LinearOrder HalfSqrtRing, IsStrictOrderedRing HalfSqrtRing := by
  let f : HalfSqrtRing →+* ℝ := Ideal.Quotient.lift _ (aeval (√2)⁻¹ : ℤ[X] →ₐ[ℤ] ℝ).toRingHom <| by
    intro p hp
    exact aeval_inv_sqrt_two_eq_zero_iff.mpr <| Ideal.mem_span_singleton.mp hp
  have hf : Function.Injective f := by
    apply RingHom.lift_injective_of_ker_le_ideal
    intro p hp
    exact Ideal.mem_span_singleton.mpr <| aeval_inv_sqrt_two_eq_zero_iff.mp hp
  let : LinearOrder HalfSqrtRing := LinearOrder.lift' f hf
  use this
  exact Function.Injective.isStrictOrderedRing f (map_zero f) (map_one f) (map_add f) (map_mul f)
    Iff.rfl Iff.rfl

/-- In every order of the ring `ℤ[X] / (2 X² - 1)`, some element lies strictly between `0` and `1`:
the order is not discrete.
- [Kay91, Exercise 2.7] -/
theorem exists_pos_lt_one (_ : LinearOrder HalfSqrtRing) (_ : IsStrictOrderedRing HalfSqrtRing) :
    ∃ a : HalfSqrtRing, 0 < a ∧ a < 1 := by
  let x : HalfSqrtRing := Ideal.Quotient.mk _ X
  have h₁ : Ideal.Quotient.mk (Ideal.span {(2 * X ^ 2 - 1 : ℤ[X])}) (2 * X ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton_self _
  rw [map_sub, map_mul, map_pow, map_one, map_ofNat] at h₁
  have h₂ : 2 * (|x| * |x|) = 1 := by
    rw [abs_mul_abs_self]
    linear_combination h₁
  exact ⟨|x|, by grind [abs_nonneg x], by nlinarith [abs_nonneg x]⟩

end HalfSqrtRing

/-- `ℂ` cannot be made an ordered ring.
- [Kay91, Exercise 2.6] -/
theorem Complex.not_isStrictOrderedRing (_ : LinearOrder ℂ) : ¬IsStrictOrderedRing ℂ := by
  intro
  linarith [mul_self_nonneg I, I_mul_I, one_pos (α := ℂ)]
