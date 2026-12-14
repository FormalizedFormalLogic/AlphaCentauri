import BoundedPrimes.PrimeRouting

/-! The capacity estimates for the two target blocks, including the separate code for the prime two. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma six_two (ha : 6 ≤ a) : 2 ≤ a := by
  exact le_trans (by simpa only [Nat.cast_ofNat] using
    (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 6)) ha

lemma gap_positive (ha : 6 ≤ a) : 0 < a ∧ 0 < log a ∧ 0 < 9*log a := by
  have two := six_two ha
  have pos := zero_lt_two.trans_le two
  have lp := zero_lt_one.trans_le (Exponential.exponential_one_two.le_log.trans (log_monotone two))
  have pp : (0 : V) < 9 := pos_iff_one_le.mpr (by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using (Nat.cast_le (α := V)).mpr (by decide : 1 ≤ 9))
  exact ⟨pos,lp,mul_pos pp lp⟩

theorem gap_capacity (ha : 6 ≤ a) : boundary a + a*(2*log a) ≤ 8*(a*log a) := by
  apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
  calc
    _ = (9*(2*(a/2))+3*6+4*a)*log a := by unfold boundary; grind only
    _ ≤ (9*a+3*a+4*a)*log a := Arithmetic.mul_le_mul_right
      (add_le_add_left (add_le_add (Arithmetic.mul_le_mul_left (mul_div_le a 2))
        (Arithmetic.mul_le_mul_left ha)) _)
    _ = 2*(8*(a*log a)) := by grind only

lemma row_room (ha : 6 ≤ a) (i : V) : 9*log a ≤ log (a^10+i) := by
  have hp := (gap_positive ha).1
  have low := (power_scale (level_pow a) 9).le_log
  rw [Nat.cast_ofNat,mul_comm] at low
  have top : level a^9 ≤ a^10+i :=
    (pow_le_pow_left₀ (Arithmetic.zero_le _) (level_spec hp).1 9).trans
      ((pow_le_pow_right₀ (pos_iff_one_le.mp hp) (by decide : 9 ≤ 10)).trans le_self_add)
  exact low.trans (log_monotone top)

lemma row_high (ha : 6 ≤ a) (li : i < a) : a^10+i ≤ a^11 := by
  have one := one_lt_two.le.trans (six_two ha)
  have l : a ≤ a^10 := by simpa only [pow_one] using pow_le_pow_right₀ one (by decide : 1 ≤ 10)
  calc
    _ ≤ a^10+a^10 := add_le_add_right (li.le.trans l) _
    _ = 2*a^10 := (two_mul _).symm
    _ ≤ a*a^10 := Arithmetic.mul_le_mul_right (six_two ha)
    _ = a^11 := by rw [mul_comm,pow_succ a 10]

lemma split_input (ha : 6 ≤ a) (lz : z < 9*(a*log a)) :
    ∃ i < a, ∃ j < 9*log a, z = i*(9*log a)+j := by
  rw [mul_left_comm] at lz
  exact ⟨z/(9*log a),div_lt_of_lt_mul lz,z%(9*log a),mod_lt _ (gap_positive ha).2.2,
    by rw [mul_comm,div_add_mod]⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
