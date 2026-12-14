import BoundedPrimes.Target

/-! The least-divisor step in §1.2, over an arbitrary model of bounded induction. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- Least nontrivial divisors are prime. Only the bounded least-number principle is used. -/
theorem exists_prime_divisor {n : V} (hn : 1 < n) :
    ∃ p ≤ n, IsPrime p ∧ p ∣ n := by
  have hd : 𝚺ᴬ₀.DefinablePred (fun d : V => 1 < d ∧ d ∣ n) := by definability
  obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ := ISigma0.least_number hd (x := n) ⟨hn, dvd_refl n⟩
  have hpprime : IsPrime p := by
    refine ⟨hp, ?_⟩
    intro d hdp hdvd
    rcases lt_or_eq_of_le hdp with hlt | heq
    · have hsmall : d ≤ 1 := le_of_not_gt fun h => hmin d hlt ⟨h, dvd_trans hdvd hpn⟩
      rcases le_one_iff_eq_zero_or_one.mp hsmall with hz | ho
      · have : p = 0 := by simpa [hz] using hdvd
        simp [this] at hp
      · exact Or.inl ho
    · exact Or.inr heq
  exact ⟨p, Arithmetic.le_of_dvd (lt_trans zero_lt_one hn) hpn, hpprime, hpn⟩

/-- An actual first-order consequence, separate from unbounded primes. -/
def primeDivisorSentence : ArithmeticSentence :=
  “∀ n, 1 < n → ∃ p <⁺ n, !isPrime.val p ∧ p ∣ n”

theorem primeDivisor_provable : 𝗜𝚺₀ ⊢ primeDivisorSentence := by
  apply Arithmetic.complete.{0}
  intro V _ _
  simpa [models_iff, primeDivisorSentence, isPrime, IsPrime, Semiformula.eval_substs,
    le_iff_lt_succ] using (fun (n : V) (hn : 1 < n) => exists_prime_divisor hn)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
