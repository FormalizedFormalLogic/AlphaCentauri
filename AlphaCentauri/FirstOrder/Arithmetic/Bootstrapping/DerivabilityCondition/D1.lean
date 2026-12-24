module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FefermanProvability

/-!
# The derivability condition D1 of Feferman provability
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic ProvabilityAbstraction Theoryᵢ

variable {T : ArithmeticTheoryᵢ} {σ : Sentenceᵢ ℒₒᵣ}

lemma provable_fefermanProvabilityPredᵢ [T.Presentation 𝚺 1] (h : T ⊢ σ) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ (Presentation.formula T).val σ :=
  sigma_one_completeness (hierarchy_fefermanProvabilityPredᵢ T σ) <| by
    simpa [models_iff] using fefermanProvableᵢ_formula_iff.mpr h

instance (τ : T.Presentation 𝚺 1) : (fefermanProvability τ).HBL1 where
  D1 {σ} h := by
    rw [fefermanProvability_apply]
    apply provable_of_models_sigma1 (hierarchy_fefermanProvabilityPredᵢ T σ)
    simpa [models_iff] using fefermanProvableᵢ_formula_iff.mpr h

end FFL.FirstOrder.Arithmetic.Bootstrapping
