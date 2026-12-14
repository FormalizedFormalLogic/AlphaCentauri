import BoundedPrimes.PrimeCompression
import BoundedPrimes.Schema

/-! The prime theorem in arbitrary models, for the original Target, and in Foundation's literal IΔ₀ notation. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]


theorem primes_in_every_model (x : V) : ∃ p : V, x < p ∧ IsPrime p := by
  obtain ⟨p,_,l,hp⟩ := prime_above_six (show (6 : V) ≤ x+6 from le_add_self)
  exact ⟨p,le_self_add.trans_lt l,hp⟩

theorem all_models_primes : AllModels := by
  intro V _ _ x
  exact primes_in_every_model x

theorem primes_target : Target :=
  target_iff_allModels.mpr all_models_primes

theorem unbounded_primes_idelta0 : 𝗜𝚫₀ ⊢ unboundedPrimes :=
  idelta0_iff_target.mpr primes_target

theorem primes_explicit : 𝗜𝚫₀ ⊢ “∀ x, ∃ p, x < p ∧ !isPrime.val p” :=
  unbounded_primes_idelta0

end FFL.FirstOrder.Arithmetic.BoundedPrimes
