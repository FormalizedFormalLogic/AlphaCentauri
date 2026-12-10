module

public import AlphaCentauri.ToMathlib.Algebra.Polynomial.LeadingCoeffOrder
public import Mathlib.Algebra.Polynomial.Lifts

/-!
# Discretely ordered ring of polynomials with integer coefficients

The discretely ordered ring $\mathbb{Z}[X]$, as the polynomials over a field with integer
coefficients.
-/

@[expose] public noncomputable section

open Polynomial OpenPredicate

/-- The polynomials over `K` with integer coefficients.
- [Kay91, §2.1] -/
def IntegerPolynomial (K : Type*) [Field K] : Subring K[X] := liftsRing (Int.castRingHom K)

namespace IntegerPolynomial

variable {K : Type*} [Field K]

lemma mem_iff {p : K[X]} : p ∈ IntegerPolynomial K ↔ ∀ n, ∃ m : ℤ, p.coeff n = m := by
  simp [IntegerPolynomial, ← lifts_iff_liftsRing, lifts_iff_coeff_lifts, eq_comm]

variable (K) in
def X : IntegerPolynomial K := ⟨Polynomial.X, (lifts_iff_liftsRing _ _).mp (X_mem_lifts _)⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

open scoped LeadingCoeffOrder

instance : LinearOrder (IntegerPolynomial K) := inferInstance

instance : IsStrictOrderedRing (IntegerPolynomial K) := inferInstance

instance : DiscretelyOrdered (IntegerPolynomial K) :=
  LeadingCoeffOrder.discretelyOrdered fun p hp hd ↦ by
    obtain ⟨n, hn⟩ := mem_iff.mp hp 0
    use n
    rw [eq_C_of_natDegree_eq_zero hd, hn, C_eq_intCast]

lemma zero_le_X : 0 ≤ X K := by
  rw [LeadingCoeffOrder.nonneg_iff]
  simp [X]

/-- `X` is neither even nor odd.
- [Kay91, §2.1] -/
lemma X_ne_two_mul_add {q r : IntegerPolynomial K} (hr₀ : 0 ≤ r) (hr : r < 2) :
    X K ≠ 2 * q + r := by
  intro e
  have hr' : r = 0 ∨ r = 1 := by
    rcases hr₀.eq_or_lt with h | h
    · exact Or.inl h.symm
    · have := DiscretelyOrdered.one_le_of_pos r h
      have := DiscretelyOrdered.one_le_of_pos (2 - r) (sub_pos.mpr hr)
      exact Or.inr (by linarith)
  obtain ⟨m, hm⟩ := mem_iff.mp q.2 1
  have h₂ : ((2 : IntegerPolynomial K) : K[X]) = 2 := map_ofNat (IntegerPolynomial K).subtype 2
  have h := congrArg (fun p : IntegerPolynomial K ↦ (p : K[X]).coeff 1) e
  have : (1 : K) = 2 * m := by
    rcases hr' with rfl | rfl <;> simpa [X, hm, h₂, coeff_one] using h
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega

end IntegerPolynomial
