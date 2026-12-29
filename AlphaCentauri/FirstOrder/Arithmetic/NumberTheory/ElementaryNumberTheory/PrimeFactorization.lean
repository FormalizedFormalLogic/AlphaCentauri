module

public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Seq
public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.Prime

/-!
# Prime factorization in `𝗜𝚺₁`

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Every positive number is the product of a nondecreasing sequence of primes.
- [HP98] -/
theorem exists_primeFactorization {x : V} (hx : 0 < x) :
    ∃ s, Seq s ∧ (∀ i < lh s, IsPrime (znth s i)) ∧
      (∀ i, i + 1 < lh s → znth s i ≤ znth s (i + 1)) ∧ seqProd s = x := by
  suffices 0 < x → ∃ s, Seq s ∧ (∀ i < lh s, IsPrime (znth s i)) ∧
      (∀ i < lh s, i + 1 < lh s → znth s i ≤ znth s (i + 1)) ∧ seqProd s = x by
    obtain ⟨s, hs, hp, hle, h⟩ := this hx
    exact ⟨s, hs, hp, fun i hi ↦ hle i ((lt_add_one i).trans hi) hi, h⟩
  clear hx
  induction x using ISigma1.sigma1_order_induction
  · definability
  case ind x ih =>
    intro hx
    rcases (one_le_of_zero_lt x hx).eq_or_lt with rfl | hx₁
    · exact ⟨∅, by simp⟩
    -- The largest prime divisor `p` is the one whose cofactor `y` is least.
    obtain ⟨q, hq, z, hz⟩ := exists_isPrime_dvd hx₁
    obtain ⟨y, ⟨p, -, hp, rfl⟩, hmin⟩ := ISigma0.least_number
      (P := fun y ↦ ∃ p ≤ x, IsPrime p ∧ x = p * y) (by definability)
      ⟨q, le_of_dvd hx ⟨z, hz⟩, hq, hz⟩
    have hy : 0 < y := pos_of_mul_pos_right hx zero_le
    obtain ⟨s, hs, hsp, hle, rfl⟩ := ih y (lt_mul_of_one_lt_left hy hp.1) hy
    have hsp' : ∀ i < lh s, znth s i ≤ p := by
      intro i hi
      by_contra! h
      obtain ⟨w, hw⟩ := znth_dvd_seqProd hi
      have hw₀ : 0 < w := pos_of_mul_pos_right (hw ▸ hy) zero_le
      have h₁ : p * seqProd s = znth s i * (p * w) := by rw [hw, mul_left_comm]
      refine hmin (p * w) ?_ ⟨znth s i, le_of_dvd hx ⟨_, h₁⟩, hsp i hi, h₁⟩
      rw [hw]
      exact mul_lt_mul_of_pos_right h hw₀
    use s ⁀' p, hs.seqCons p
    rw [hs.lh_seqCons]
    and_intros
    · intro i hi
      rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
      · simpa [hs.znth_seqCons_of_lt hi] using hsp i hi
      · simpa [hs.znth_seqCons_lh] using hp
    · intro i _ hi
      replace hi : i < lh s := lt_of_add_lt_add_right hi
      rw [hs.znth_seqCons_of_lt hi]
      rcases (succ_le_iff_lt.mpr hi).lt_or_eq with h | h
      · rw [hs.znth_seqCons_of_lt h]
        exact hle i hi h
      · rw [h, hs.znth_seqCons_lh]
        exact hsp' i hi
    · rw [hs.seqProd_seqCons, mul_comm]

end FFL.FirstOrder.Arithmetic
