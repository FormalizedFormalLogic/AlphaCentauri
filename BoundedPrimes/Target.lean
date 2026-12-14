import Foundation.FirstOrder.Arithmetic.Schemata

/-!
The proposed theorem in the first-order language of arithmetic.
Foundation uses IΣ₀ for induction on bounded formulas. The statement of
the open goal is a definition. None of the theorems below assumes it.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Primality here is the bounded divisor predicate from Foundation. -/
def unboundedPrimes : ArithmeticSentence :=
  “∀ x, ∃ p, x < p ∧ !isPrime.val p”

/-- This is the project's goal. A definition alone does not prove it. -/
def Target : Prop := 𝗜𝚺₀ ⊢ unboundedPrimes

/-- The semantic form includes arbitrary models, also nonstandard ones. -/
def AllModels : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], ∀ x : V, ∃ p : V, x < p ∧ IsPrime p

theorem models_unboundedPrimes_iff (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
    V↓[ℒₒᵣ] ⊧ unboundedPrimes ↔ ∀ x : V, ∃ p : V, x < p ∧ IsPrime p := by
  simp [models_iff, unboundedPrimes, isPrime, IsPrime, Semiformula.eval_substs,
    le_iff_lt_succ]

/-- Reduces the syntactic goal to the model argument in the draft. -/
theorem target_iff_allModels : Target ↔ AllModels := by
  constructor
  · intro h V _ hV
    exact (models_unboundedPrimes_iff V).mp (Theory.Proof.sound h hV)
  · intro h
    exact Arithmetic.complete.{0} 𝗜𝚺₀ unboundedPrimes fun V _ _ =>
      (models_unboundedPrimes_iff V).mpr (h V)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
