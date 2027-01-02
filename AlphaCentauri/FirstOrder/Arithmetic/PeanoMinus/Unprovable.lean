module

public import AlphaCentauri.FirstOrder.Arithmetic.IOpen.Model
public import AlphaCentauri.FirstOrder.Arithmetic.IOpen.Unprovable

/-!
# What `𝗣𝗔⁻` does not prove

Statements about the theory `𝗣𝗔⁻` that it does not prove.
-/

@[expose] public section

section

open Polynomial OpenPredicate FFL FirstOrder
open scoped LeadingCoeffOrder

/-- The rational polynomials whose constant and linear coefficients are integers. -/
private def integerLowCoeffs : Subring ℚ[X] where
  carrier := {p | (∃ n : ℤ, p.coeff 0 = n) ∧ ∃ n : ℤ, p.coeff 1 = n}
  zero_mem' := ⟨⟨0, by simp⟩, 0, by simp⟩
  one_mem' := ⟨⟨1, by simp⟩, 0, by simp [coeff_one]⟩
  add_mem' := by
    rintro p q ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
    exact ⟨⟨a + c, by simp [ha, hc]⟩, b + d, by simp [hb, hd]⟩
  neg_mem' := by
    rintro p ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨⟨-a, by simp [ha]⟩, -b, by simp [hb]⟩
  mul_mem' := by
    rintro p q ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
    exact ⟨⟨a * c, by simp [mul_coeff_zero, ha, hc]⟩, a * d + b * c,
      by simp [mul_coeff_one, ha, hb, hc, hd]⟩

private instance : DiscretelyOrdered integerLowCoeffs :=
  LeadingCoeffOrder.discretelyOrdered fun p ⟨⟨n, hn⟩, _⟩ hd ↦ by
    use n
    rw [eq_C_of_natDegree_eq_zero hd, hn, C_eq_intCast]

private lemma exists_models_mul_self_eq_add_self :
    ∃ (M : Type) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ ∧
      ∃ x y : M, x * x = y + y ∧ ∀ z, x ≠ z + z := by
  use Nonneg integerLowCoeffs, inferInstance, inferInstance
  use ⟨⟨X, ⟨0, by simp⟩, 1, by simp⟩, LeadingCoeffOrder.nonneg_iff.mpr (by simp)⟩
  use ⟨⟨C (1 / 2) * X ^ 2, ⟨0, by simp⟩, 0, by simp [coeff_X_pow]⟩,
    LeadingCoeffOrder.nonneg_iff.mpr (by simp [leadingCoeff_mul])⟩
  and_intros
  · apply Nonneg.ext
    apply Subtype.ext
    change (X * X : ℚ[X]) = C (1 / 2) * X ^ 2 + C (1 / 2) * X ^ 2
    rw [← add_mul, ← C_add, add_halves, C_1, one_mul, sq]
  · intro z h
    obtain ⟨-, n, hn⟩ := z.val.property
    replace h : X = (z.val.val : ℚ[X]) + z.val.val := congrArg (fun p ↦ (p.val.val : ℚ[X])) h
    have : (1 : ℚ) = n + n := by simpa [hn] using congrArg (fun p ↦ p.coeff 1) h
    norm_cast at this
    omega

end

namespace FFL.FirstOrder.Arithmetic

/-- `𝗣𝗔⁻` does not prove that `2` divides a factor of every product it divides, although it proves
`isPrime 2`.
- [Kay91, Exercise 5.3] -/
theorem not_provable_twoDvdMul_PeanoMinus :
    𝗣𝗔⁻ ⊬ (“∀ a b, 2 ∣ a * b → 2 ∣ a ∨ 2 ∣ b” : ArithmeticSentence) := by
  intro h
  obtain ⟨M, _, _, x, y, hxy, hx⟩ := exists_models_mul_self_eq_add_self
  replace h : ∀ a b : M, 2 ∣ a * b → 2 ∣ a ∨ 2 ∣ b := by
    simpa [models_iff] using models_of_provable (M := M) inferInstance h
  obtain ⟨z, hz⟩ := or_self_iff.mp <| h x x ⟨y, hxy.trans (two_mul y).symm⟩
  exact hx z <| hz.trans (two_mul z)

/-- `𝗣𝗔⁻` does not prove Euclid's lemma: an element satisfying `isPrime`, that is, an irreducible
one, need not divide a factor of every product it divides.
- [Kay91, Exercise 2.8] -/
theorem not_provable_primeDvdMul_PeanoMinus : 𝗣𝗔⁻ ⊬ primeDvdMul := by
  intro h
  apply not_provable_twoDvdMul_PeanoMinus
  apply complete
  intro (V : Type) _ _
  replace h : ∀ p a b : V, IsPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b := by
    simpa [models_iff, primeDvdMul] using models_of_provable (M := V) inferInstance h
  have h₂ : IsPrime (2 : V) := ⟨one_lt_two, by
    intro b hb hd
    rcases le_two_iff_eq_zero_or_one_or_two.mp hb with rfl | rfl | rfl <;> simp_all⟩
  simpa [models_iff] using fun a b ↦ h 2 a b h₂

end FFL.FirstOrder.Arithmetic
