import BoundedPrimes.PrimeCut

/-! Use a logarithmic interval for each prime step. A double width accommodates any offset after transport. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma log_product_low (hx : 0 < x) (hy : 0 < y) : log x+log y ≤ log (x*y) := by
  have e := (level_pow x).add_mul (level_pow y)
  exact e.le_log.trans (log_monotone ((Arithmetic.mul_le_mul_right (level_spec hx).1).trans (Arithmetic.mul_le_mul_left (level_spec hy).1)))

lemma log_product_high (hx : 0 < x) (hy : 0 < y) : log (x*y) ≤ log x+log y+1 := by
  have e := (level_pow x).succ.add_mul (level_pow y).succ
  have lt : x*y < (2*level x)*(2*level y) :=
    (mul_lt_mul_of_pos_right (level_spec hx).2 hy).trans
      (mul_lt_mul_of_pos_left (level_spec hy).2 (level_pow x).succ.range_pos)
  have l := (e.lt_iff_log_lt (mul_pos hx hy)).mp lt
  rw [show log x+1+(log y+1) = log x+log y+1+1 by ac_rfl] at l
  exact lt_succ_iff_le.mp l

lemma slot_cover (pos : 0 < y) (low : j < log y) :
    ∃ p ≤ y, ∃ v ≤ y, ∃ M ≤ y, ∃ h ≤ log p, PrimeStep y p v M ∧ j = log (M*v)+h := by
  obtain ⟨p,lp,v,lv,M,lM,s,lo,hi⟩ := step_cover pos low
  have e := add_tsub_self_of_le lo
  rw [mul_comm p v,← mul_assoc] at hi
  have cap := hi.trans_le (log_product_high (mul_pos s.2.1.1 s.2.2.1.1) (zero_lt_one.trans s.1.1))
  refine ⟨p,lp,v,lv,M,lM,j-log (M*v),?_,s,e.symm⟩
  apply (add_le_add_iff_left (log (M*v))).mp
  rw [e]
  exact lt_succ_iff_le.mp cap

lemma PrimeStep.end_le (s : PrimeStep y p v M) (pos : 0 < y) : M*(p*v) ≤ y :=
  Arithmetic.le_of_dvd pos (prior_extend s.1 s.2.1 (s.2.2.1.step s.1) s.2.2.2)

lemma PrimeStep.slot_bound (s : PrimeStep y p v M) (lh : h ≤ log p) :
    2*log (M*v)+h < 2*log (M*(p*v)) := by
  have pos : 0 < log p := lt_of_lt_of_le zero_lt_one
    (Exponential.exponential_one_two.le_log.trans (log_monotone (by
      simpa only [one_add_one_eq_two] using succ_le_iff_lt.mpr s.1.1)))
  have low := log_product_low (mul_pos s.2.1.1 s.2.2.1.1) (zero_lt_one.trans s.1.1)
  rw [mul_assoc,mul_comm v] at low
  calc
    _ ≤ 2*log (M*v)+log p := add_le_add_right lh _
    _ < 2*log (M*v)+log p+log p := lt_add_of_pos_right _ pos
    _ = 2*(log (M*v)+log p) := by grind only
    _ ≤ _ := Arithmetic.mul_le_mul_left low

lemma PrimeStep.ordered (a : PrimeStep y p v M) (b : PrimeStep y q w N)
    (pos : 0 < y) (earlier : p < q ∨ p=q ∧ v < w) : M*(p*v) ≤ N*w := by
  rcases earlier with lt|⟨rfl,lt⟩
  · exact (prior_before pos a.1 a.2.1 b.2.1 lt (a.2.2.1.step a.1) a.2.2.2).trans
      (le_mul_of_one_le_right (Arithmetic.zero_le _) (pos_iff_one_le.mp b.2.2.1.1))
  · rw [a.2.1.unique pos b.2.1]
    exact Arithmetic.mul_le_mul_left (a.2.2.1.grow a.1 b.2.2.1 lt)

theorem prime_slot_injective (pos : 0 < y)
    (a : PrimeStep y p v M) (b : PrimeStep y q w N) (lh : h ≤ log p) (lk : k ≤ log q)
    (e : 2*log (M*v)+h = 2*log (N*w)+k) : p=q ∧ v=w ∧ h=k := by
  have f (l : p < q ∨ p=q ∧ v < w) : False :=
    (a.slot_bound lh).not_ge ((Arithmetic.mul_le_mul_left (log_monotone (a.ordered b pos l))).trans
      (le_self_add.trans_eq e.symm))
  have g (l : q < p ∨ q=p ∧ w < v) : False := by
    apply (b.slot_bound lk).not_ge
    exact (Arithmetic.mul_le_mul_left (log_monotone (b.ordered a pos l))).trans
      (le_self_add.trans_eq e)
  have ep : p=q := le_antisymm (le_of_not_gt fun l => g (.inl l))
    (le_of_not_gt fun l => f (.inl l))
  have ev : v=w := le_antisymm (le_of_not_gt fun l => g (.inr ⟨ep.symm,l⟩))
    (le_of_not_gt fun l => f (.inr ⟨ep,l⟩))
  subst q w
  rw [a.2.1.unique pos b.2.1] at e
  exact ⟨rfl,rfl,add_left_cancel e⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
