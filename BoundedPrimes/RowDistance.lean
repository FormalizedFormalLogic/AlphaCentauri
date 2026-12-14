import BoundedPrimes.PrimeSlots

/-! A cyclic distance to the prime's distinguished row, avoiding progression ranks. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


def Wrapped (a u i k d : V) : Prop :=
  0 < d ∧ d ≤ a ∧ u ∣ d ∧ (i=k+d ∨ u*(a/u+1)+i=k+d)

lemma divisor_offset (pos : 0 < u) (l : i ≤ k) (hi : u ∣ x+i) (hk : u ∣ x+k) :
    u ∣ k-i := by
  apply mod_eq_zero_iff_dvd.mp
  rw [← mod_add_remove_left_of_dvd hi pos,add_assoc,add_tsub_self_of_le l]
  exact mod_eq_zero_iff_dvd.mpr hk

lemma difference_pos (lt : x < y) : 0 < y-x := by
  apply (add_lt_add_iff_left x).mp
  rw [add_zero,add_tsub_self_of_le lt.le]
  exact lt

lemma wrap_exists (pos : 0 < u) (li : i < a) (lk : k < a) (ne : i ≠ k)
    (di : u ∣ x+i) (dk : u ∣ x+k) : ∃ d, Wrapped a u i k d := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · let t := u*(a/u+1)
    have at' : a < t := lt_mul_div a pos
    have bottom : k < t+i := ((lk.trans at').trans_le le_self_add)
    have diff : 0 < k-i := difference_pos lt
    have dv := divisor_offset pos lt.le di dk
    have low : u ≤ k-i := Arithmetic.le_of_dvd diff dv
    have ui : u+i ≤ k := (add_le_add_left low i).trans_eq (sub_add_self_of_le lt.le)
    have eq := add_tsub_self_of_le bottom.le
    refine ⟨t+i-k,difference_pos bottom,?_,?_,.inr eq.symm⟩
    · apply (add_le_add_iff_left k).mp
      rw [eq]
      calc
        _ = u*(a/u)+u+i := by rw [show t = u*(a/u+1) from rfl,mul_add,mul_one]
        _ ≤ a+k := by rw [add_assoc]; exact add_le_add (mul_div_le _ _) ui
        _ = k+a := add_comm _ _
    · have de : k-i+(t+i-k) = t := by
        apply add_left_cancel (a := i)
        rw [← add_assoc,add_tsub_self_of_le lt.le,eq,add_comm]
      apply mod_eq_zero_iff_dvd.mp
      rw [← mod_add_remove_left_of_dvd dv pos,de]
      exact mod_eq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  · exact ⟨i-k,difference_pos lt,(sub_le_self _ _).trans li.le,divisor_offset pos lt.le dk di,
      .inl (add_tsub_self_of_le lt.le).symm⟩

theorem Wrapped.unique (pos : 0 < u) (li : i < a) (lj : j < a)
    (hi : Wrapped a u i k d) (hj : Wrapped a u j k d) : i=j := by
  have large := lt_mul_div a pos
  rcases hi.2.2.2 with e|e <;> rcases hj.2.2.2 with f|f
  · exact e.trans f.symm
  · exact ((li.trans_le (large.le.trans le_self_add)).ne (e.trans f.symm)).elim
  · exact ((lj.trans_le (large.le.trans le_self_add)).ne (f.trans e.symm)).elim
  · exact add_left_cancel (e.trans f.symm)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
