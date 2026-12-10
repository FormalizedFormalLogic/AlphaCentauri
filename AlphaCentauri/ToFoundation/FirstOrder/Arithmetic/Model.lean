module

public import Foundation.FirstOrder.Arithmetic.Basic.Model
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-!
# Models of arithmetic

Homomorphisms and embeddings of models of arithmetic, and models refuting unprovable sentences.
-/

@[expose] public section

namespace FFL.FirstOrder
namespace Arithmetic

/-- A sentence unprovable in `T` fails in some model of `T`. -/
lemma exists_countermodel_of_unprovable {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T]
    {σ : ArithmeticSentence} (h : T ⊬ σ) :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* T), ¬M↓[ℒₒᵣ] ⊧ σ := by
  by_contra! hc
  exact h (complete T σ fun M _ _ ↦ hc M ‹_› ‹_›)

/-- Formulas provably equivalent in `T` are equivalent in a model of `T`. -/
lemma models_iff_of_provable_allClosure {T : ArithmeticTheory} {M : Type*} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* T] {k : ℕ} {φ ψ : ArithmeticSemisentence k} (h : T ⊢ ∀¹* (φ 🡘 ψ)) (v : Fin k → M) :
    M ⊧/v φ ↔ M ⊧/v ψ := by
  have h₁ : ∀ v, M ⊧/v φ ↔ M ⊧/v ψ := by
    simpa [models_iff] using models_of_provable (M := M) inferInstance h
  exact h₁ v

end Arithmetic

namespace Semiterm

open Arithmetic

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- In a model of $\mathsf{PA}^-$, the value of a term is at most a standard power of $b + 2$,
where $b$ bounds the values of its variables. -/
lemma exists_val_le_pow {ξ n} (t : Semiterm ℒₒᵣ ξ n) :
    ∃ k : ℕ, ∀ (b : M) (v : Fin n → M) (ε : ξ → M), (∀ i, v i ≤ b) → (∀ x, ε x ≤ b) →
      t.val v ε ≤ (b + 2) ^ k := by
  induction t with
  | bvar x =>
    use 1
    intro b v ε hv _
    simpa using (hv x).trans le_self_add
  | fvar x =>
    use 1
    intro b v ε _ hε
    simpa using (hε x).trans le_self_add
  | func f w ih =>
    choose k hk using ih
    cases f with
    | zero =>
      use 0
      intro b v ε _ _
      exact zero_le_one
    | one =>
      use 0
      intro b v ε _ _
      exact (pow_zero _).ge
    | add =>
      use max (k 0) (k 1) + 1
      intro b v ε hv hε
      change (w 0).val v ε + (w 1).val v ε ≤ _
      have hb : 1 ≤ b + 2 := one_le_two.trans le_add_self
      calc
        _ ≤ (b + 2) ^ max (k 0) (k 1) + (b + 2) ^ max (k 0) (k 1) :=
          add_le_add ((hk 0 b v ε hv hε).trans (pow_le_pow_right₀ hb (le_max_left _ _)))
            ((hk 1 b v ε hv hε).trans (pow_le_pow_right₀ hb (le_max_right _ _)))
        _ = (b + 2) ^ max (k 0) (k 1) * 2 := (mul_two _).symm
        _ ≤ (b + 2) ^ (max (k 0) (k 1) + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left le_add_self zero_le
    | mul =>
      use k 0 + k 1
      intro b v ε hv hε
      change (w 0).val v ε * (w 1).val v ε ≤ _
      rw [pow_add]
      exact mul_le_mul (hk 0 b v ε hv hε) (hk 1 b v ε hv hε) zero_le zero_le

end Semiterm

namespace Tarski.Structure

open Arithmetic

variable {M N F : Type*} [ORingStructure M] [ORingStructure N] [FunLike F M N]

namespace HomClass

variable [HomClass F ℒₒᵣ M N] (f : F)

@[simp]
lemma map_zero : f 0 = 0 := by
  simpa [Function.comp_def] using HomClass.func f Language.Zero.zero ![]

@[simp]
lemma map_one : f 1 = 1 := by
  simpa [Function.comp_def] using HomClass.func f Language.One.one ![]

@[simp]
lemma map_add (x y : M) : f (x + y) = f x + f y := by
  simpa [Function.comp_def] using HomClass.func f Language.Add.add ![x, y]

@[simp]
lemma map_mul (x y : M) : f (x * y) = f x * f y := by
  simpa [Function.comp_def] using HomClass.func f Language.Mul.mul ![x, y]

end HomClass

@[simp]
lemma EmbeddingClass.map_lt_map_iff [EmbeddingClass F ℒₒᵣ M N] (f : F) {x y : M} :
    f x < f y ↔ x < y := by
  simpa [Function.comp_def] using EmbeddingClass.rel f Language.LT.lt ![x, y]

end Tarski.Structure

end FFL.FirstOrder
