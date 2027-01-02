module

public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Terms of arithmetic as polynomials

Terms of `ℒₒᵣ` up to provable equality in `𝗣𝗔⁻` are the polynomials over `ℕ`.
-/

@[expose] public section

namespace FFL.FirstOrder

open MvPolynomial Arithmetic

variable {n : ℕ}

namespace Semiterm

/-- The polynomial over `ℕ` that a term of `ℒₒᵣ` denotes, `#i` being the variable `X i`. -/
noncomputable def toMvPolynomial : ClosedSemiterm ℒₒᵣ n → MvPolynomial (Fin n) ℕ
  | #i => X i
  | func Language.Zero.zero _ => 0
  | func Language.One.one _ => 1
  | func Language.Add.add v => (v 0).toMvPolynomial + (v 1).toMvPolynomial
  | func Language.Mul.mul v => (v 0).toMvPolynomial * (v 1).toMvPolynomial

variable {t u : ClosedSemiterm ℒₒᵣ n}

@[simp]
lemma toMvPolynomial_bvar (i : Fin n) : (#i : ClosedSemiterm ℒₒᵣ n).toMvPolynomial = X i := rfl

@[simp]
lemma toMvPolynomial_zero : (‘0’ : ClosedSemiterm ℒₒᵣ n).toMvPolynomial = 0 := rfl

@[simp]
lemma toMvPolynomial_one : (‘1’ : ClosedSemiterm ℒₒᵣ n).toMvPolynomial = 1 := rfl

@[simp]
lemma toMvPolynomial_add :
    (‘!!t + !!u’ : ClosedSemiterm ℒₒᵣ n).toMvPolynomial = t.toMvPolynomial + u.toMvPolynomial := rfl

@[simp]
lemma toMvPolynomial_mul :
    (‘!!t * !!u’ : ClosedSemiterm ℒₒᵣ n).toMvPolynomial = t.toMvPolynomial * u.toMvPolynomial := rfl

/-- The value of a term in a commutative semiring is that of its polynomial. -/
lemma aeval_toMvPolynomial {M : Type*} [CommSemiring M] [LT M] (v : Fin n → M) :
    ∀ t : ClosedSemiterm ℒₒᵣ n, aeval v t.toMvPolynomial = t.valb v
  | #i => by simp
  | func Language.Zero.zero _ => by simp [toMvPolynomial]
  | func Language.One.one _ => by simp [toMvPolynomial]
  | func Language.Add.add w => by simp [toMvPolynomial, aeval_toMvPolynomial v (w _)]
  | func Language.Mul.mul w => by simp [toMvPolynomial, aeval_toMvPolynomial v (w _)]

/-- Every polynomial over `ℕ` is denoted by a term.
- [Kay91, Exercise 2.1] -/
theorem toMvPolynomial_surjective :
    Function.Surjective (toMvPolynomial : ClosedSemiterm ℒₒᵣ n → MvPolynomial (Fin n) ℕ) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    induction a with
    | zero => exact ⟨‘0’, by simp⟩
    | succ a ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨‘!!t + 1’, by simp [ht]⟩
  | add p q hp hq =>
    obtain ⟨t, rfl⟩ := hp
    obtain ⟨u, rfl⟩ := hq
    exact ⟨‘!!t + !!u’, toMvPolynomial_add⟩
  | mul_X p i hp =>
    obtain ⟨t, rfl⟩ := hp
    exact ⟨‘!!t * #i’, toMvPolynomial_mul⟩

end Semiterm

/-- Two terms are provably equal in `𝗣𝗔⁻` if and only if they denote the same polynomial.
- [Kay91, Exercise 2.1] -/
theorem Arithmetic.provable_allClosure_eq_iff {t u : ClosedSemiterm ℒₒᵣ n} :
    𝗣𝗔⁻ ⊢ ∀¹* “!!t = !!u” ↔ t.toMvPolynomial = u.toMvPolynomial := by
  constructor
  · intro h
    replace h : ∀ v : Fin n → ℕ, t.valb v = u.valb v := by
      simpa [models_iff] using models_of_provable (M := ℕ) inferInstance h
    apply map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    apply funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℤ))
      fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective
    intro x hx
    choose v hv using fun i ↦ hx i trivial
    obtain rfl : (fun i ↦ (v i : ℤ)) = x := funext hv
    have e (t : ClosedSemiterm ℒₒᵣ n) :
        eval (fun i ↦ (v i : ℤ)) (map (Nat.castRingHom ℤ) t.toMvPolynomial) = t.valb v := by
      rw [eval_map, ← Semiterm.aeval_toMvPolynomial]
      exact (map_aeval v (Nat.castRingHom ℤ) _).symm
    rw [e, e, h]
  · intro h
    apply complete
    intro (V : Type) _ _
    suffices ∀ v : Fin n → V, t.valb v = u.valb v by simpa [models_iff] using this
    intro v
    rw [← Semiterm.aeval_toMvPolynomial, h, Semiterm.aeval_toMvPolynomial]

end FFL.FirstOrder
