import BoundedPrimes.PrimePowers

/-! Two bounded order inductions for divisibility of prime powers. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma PurePower.chain (hp : IsPrime p) (hu : PurePower p u) (hv : PurePower p v)
    (h : u ≤ v) : u ∣ v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices PurePower p u → ∀ w ≤ v, PurePower p w → u ≤ w → u ∣ w from
    this hu v le_rfl hv h
  clear h hu
  induction u using ISigma0.order_induction
  · unfold PurePower
    definability
  case ind u ih =>
    intro pu w lw pw l
    rcases (pos_iff_one_le.mp pu.1).eq_or_lt with e|high
    · rw [← e]; exact one_dvd _
    obtain ⟨s,es,ps,ls⟩ := pu.peel hp high
    obtain ⟨t,et,pt,lt⟩ := pw.peel hp (high.trans_le l)
    rw [es,et] at l ⊢
    have st := (mul_le_mul_iff_right₀ (zero_lt_one.trans hp.1)).mp l
    exact mul_dvd_mul_left p (ih _ ls ps _ (lt.le.trans lw) pt st)

lemma PurePower.remove (hp : IsPrime p) (hu : PurePower p u)
    (nx : ¬p ∣ x) (d : u ∣ x*y) : u ∣ y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices PurePower p u → ∀ z ≤ y, u ∣ x*z → u ∣ z from this hu y le_rfl d
  clear d hu
  induction u using ISigma0.order_induction
  · unfold PurePower
    definability
  case ind u ih =>
    intro pu z lz h
    rcases (pos_iff_one_le.mp pu.1).eq_or_lt with e|high
    · rw [← e]; exact one_dvd _
    obtain ⟨s,es,ps,ls⟩ := pu.peel hp high
    have dz := (prime_product hp (dvd_trans (pu.dvd high) h)).resolve_left nx
    obtain ⟨t,et⟩ := dz
    have lt : t ≤ z := by
      rw [et]; exact le_mul_of_one_le_left (Arithmetic.zero_le _) hp.1.le
    rw [es,et,mul_left_comm x p] at h
    rw [es,et]
    exact mul_dvd_mul_left p (ih _ ls ps _ (lt.trans lz)
      (cancel_divisor (zero_lt_one.trans hp.1) h))

lemma PurePower.combine (hp : IsPrime p) (hu : PurePower p u)
    (nx : ¬p ∣ x) (dx : x ∣ y) (du : u ∣ y) : x*u ∣ y := by
  obtain ⟨z,rfl⟩ := dx
  exact mul_dvd_mul_left x (hu.remove hp nx du)

lemma PurePower.grow (hp : IsPrime p) (hu : PurePower p u) (hv : PurePower p v)
    (h : u < v) : p*u ≤ v := by
  obtain ⟨w,e⟩ := hu.chain hp hv h.le
  have l : 1 < w := (mul_lt_mul_iff_right₀ hu.1).mp (by rw [mul_one,← e]; exact h)
  have ds : w ∣ v := by rw [e]; exact dvd_mul_left _ _
  have pw := (hv.factor ds).dvd l
  exact Arithmetic.le_of_dvd hv.1 (by rw [mul_comm,e]; exact mul_dvd_mul_left _ pw)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
