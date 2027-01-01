module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.DefinableElements
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Saturation
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint

/-!
# The standard system of a prime model

The prime model of the theory of a model `M` of `𝗣𝗔` consists of the elements of `M` definable
without parameters.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping Encodable Tarski.Structure definableClosure

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {S : Set ℕ}

/-- A set coded in the prime model consists of the standard numbers satisfying some formula without
parameters. -/
lemma exists_eq_setOf_of_mem_standardSystem_definableElements
    (hS : S ∈ standardSystem (definableElements ℒₒᵣ M)) :
    ∃ θ : ArithmeticSemisentence 1, S = {n : ℕ | M ⊧/![(n : M)] θ} := by
  obtain ⟨a, rfl⟩ := hS
  obtain ⟨φ, hφ⟩ := mem_definableElements_iff.mp a.property
  use “x. ∃ a, !φ a ∧ x ∈ a”
  ext n
  have h := evalb_iff “#0 ∈ #1” ![(n : definableElements ℒₒᵣ M), a]
  simpa [Semiformula.Operator.operator, Matrix.fun_eq_vec_two, operator_mem_def, hφ] using h

/-- If `M` is not elementarily equivalent to `ℕ`, the standard system of the prime model of its
theory consists of the sets of the standard numbers satisfying a formula without parameters.
- [Kay91, Exercise 13.6] -/
theorem standardSystem_definableElements (hM : ¬M ≡ₑ[ℒₒᵣ] ℕ) :
    standardSystem (definableElements ℒₒᵣ M) =
      {S | ∃ θ : ArithmeticSemisentence 1, S = {n : ℕ | M ⊧/![(n : M)] θ}} := by
  have h := ElementaryEquiv.of_elementarySubstructure (elementarySubstructure (∅ : Set M))
  have : IsNonstandard (definableElements ℒₒᵣ M) :=
    isNonstandard_of_not_elementaryEquiv_nat fun h' ↦ hM (h.symm.trans h')
  apply Set.Subset.antisymm fun S ↦ exists_eq_setOf_of_mem_standardSystem_definableElements
  rintro _ ⟨θ, rfl⟩
  apply mem_standardSystem_iff_exists_definable.mpr
  use fun x ↦ (definableElements ℒₒᵣ M) ⊧/![x] θ
  and_intros
  · exact Defined.to_definable (φ := θ) ⟨fun v ↦ by simp [← Matrix.fun_eq_vec_one]⟩
  · ext n
    simp [evalb_iff, Matrix.comp_vecCons'', Matrix.empty_eq]

/-- The set of the codes of the sentences true in a model of `𝗣𝗔` is not in the standard system of
the prime model of its theory.
- [Kay91, Exercise 13.4] -/
theorem theory_not_mem_standardSystem_definableElements :
    encode '' {σ : ArithmeticSentence | M↓[ℒₒᵣ] ⊧ σ} ∉
      standardSystem (definableElements ℒₒᵣ M) := by
  intro h
  obtain ⟨θ, hθ⟩ := exists_eq_setOf_of_mem_standardSystem_definableElements h
  have h₁ (σ : ArithmeticSentence) : M↓[ℒₒᵣ] ⊧ σ ↔ M ⊧/![⌜σ⌝] θ := by
    rw [Sentence.quote_eq_encode]
    exact encode_injective.mem_set_image.symm.trans <| Set.ext_iff.mp hθ (encode σ)
  have h₂ : M↓[ℒₒᵣ] ⊧ fixedpoint (∼θ) 🡘 (∼θ)/[⌜fixedpoint (∼θ)⌝] :=
    models_of_provable (T := 𝗣𝗔) inferInstance (diagonal _)
  have h₃ : M↓[ℒₒᵣ] ⊧ fixedpoint (∼θ) ↔ ¬M ⊧/![⌜fixedpoint (∼θ)⌝] θ := by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using h₂
  exact iff_not_self <| (h₁ _).symm.trans h₃

end FFL.FirstOrder.Arithmetic
