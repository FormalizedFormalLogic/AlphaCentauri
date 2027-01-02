module

public import AlphaCentauri.FirstOrder.Tarski.CountableModels
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Functions
public import Foundation.FirstOrder.Arithmetic.TA.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Countable models of true arithmetic

- [Kay91]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder.Arithmetic

/-- `𝗧𝗔` has continuum many countable models, no two of which are isomorphic.
- [Kay91] -/
theorem exists_continuum_countable_models_trueArithmetic :
    ∃ S : Set ℕ → Tarski.Struc.{0, 0} ℒₒᵣ, (∀ A, Countable (S A)) ∧
      (∀ A, Tarski.Structure.Eq ℒₒᵣ (S A)) ∧ (∀ A, S A ⊧* 𝗧𝗔) ∧
        ∀ A B, Nonempty (S A ≃ₛ[ℒₒᵣ] S B) → A = B := by
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  have hp (n : ℕ) : (p n).Prime := Nat.prime_nth_prime n
  obtain ⟨S, hcount, heq, hS, hinj⟩ := exists_continuum_countable_elementaryEquiv (M := ℕ) (k := 1)
    (φ := fun n ↦ “x. ↑(p n) ∣ x”) <| by
      intro s t
      use ![∏ m ∈ t, p m]
      intro n _
      have h₁ (m : ℕ) : p n ∣ p m ↔ n = m := by
        rw [Nat.prime_dvd_prime_iff_eq (hp n) (hp m),
          (Nat.nth_injective Nat.infinite_setOfPred_prime).eq_iff]
      simp [(hp n).prime.dvd_finsetProd_iff, h₁]
  exact ⟨S, hcount, heq, fun A ↦ (hS A).modelsTheory.mpr inferInstance, hinj⟩

end FFL.FirstOrder.Arithmetic
