import BoundedPrimes.UnboundedPrimes
import BoundedPrimes.IterationFormula

/-! Expanded arithmetic statement, and the first-order bound on the next prime. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]


theorem primes_expanded :
    𝗜𝚫₀ ⊢ “∀ x, ∃ p, x < p ∧ (1 < p ∧
      ∀ d < p+1, (∃ t < p+1, p = d*t) → d = 1 ∨ d = p)” := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro V _ _
  simpa [models_iff, IsPrime, dvd_iff_bounded, le_iff_lt_succ] using
    (fun x : V => primes_in_every_model x)

def primeBoundFormula : ArithmeticFormula ℕ :=
  “∀ x, ↑(6 : ℕ) < x+1 → ∃ p <⁺ (!(powerTerm 11) x), x < p ∧ !isPrime.val p”

def primeBoundSentence : ArithmeticSentence := .univCl primeBoundFormula

theorem models_primeBound_iff : V↓[ℒₒᵣ] ⊧ primeBoundSentence ↔
    ∀ x : V, 6 ≤ x → ∃ p ≤ x^11, x < p ∧ IsPrime p := by
  simp [models_iff, Semiformula.eval_univCl, primeBoundSentence, primeBoundFormula,
    Semiformula.eval_substs, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    numeral_eq_natCast, isPrime, IsPrime, le_iff_lt_succ]

theorem prime_bound_idelta0 : 𝗜𝚫₀ ⊢ primeBoundSentence := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro V _ _
  exact models_primeBound_iff.mpr (fun _ h => prime_above_six h)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
