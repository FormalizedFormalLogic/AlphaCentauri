module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DepthNegativeTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvability
public import Foundation.FirstOrder.Incompleteness.StandardProvability

/-!
# The Gödel–Gentzen translation of coded derivations

Inside every model of `𝗜𝚺₁`, the Gödel–Gentzen translation maps the codes of the theorems of `𝗣𝗔`
to codes of theorems of `𝗛𝗔`. Hence `𝗛𝗔` proves that provability of `σ` in `𝗣𝗔` implies
provability of `σᴺ` in `𝗛𝗔`.

- [Iem01A]
- [Fri78]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The Gödel–Gentzen translation of a theorem of `𝗣𝗔`, inside a model of `𝗜𝚺₁`, is a theorem of
`𝗛𝗔`.

- [Iem01A] -/
theorem fefermanProvableᵢ_doubleNegationᵢ_of_provable_peano {p : V} (h : Provable 𝗣𝗔 p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (doubleNegationᵢ ℒₒᵣ p) := by
  obtain ⟨n, h⟩ := provable_iff_exists_boundedProvable.mp h
  obtain ⟨k, hk⟩ := exists_forall_depthDerivableᵢ_doubleNegationᵢ_of_boundedProvable_peano
  exact fefermanProvableᵢ_iff_exists_depthDerivableᵢ.mpr ⟨_, hk V n p h⟩

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open Bootstrapping ProvabilityAbstraction

private lemma provable_provabilityPred_imp (σ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ provabilityPred 𝗣𝗔 σ 🡒 fefermanProvabilityPredᵢ isAxiom.val σᴺ :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [Sentence.quote_doubleNegation] using
      fun h ↦ fefermanProvableᵢ_doubleNegationᵢ_of_provable_peano (V := V) (p := ⌜σ⌝) h

/-- `𝗛𝗔` proves that a sentence provable in `𝗣𝗔` has its Gödel–Gentzen translation provable in
`𝗛𝗔`.

- [Iem01A]
- [Fri78] -/
theorem provable_standardProvability_doubleNegation (σ : ArithmeticSentence) :
    𝗛𝗔 ⊢ (𝗣𝗔.standardProvability σ)ⁱ 🡒 𝗛𝗔.standardProvability σᴺ := by
  have h : 𝗣𝗔 ⊢ provabilityPred 𝗣𝗔 σ 🡒 fefermanProvabilityPredᵢ isAxiom.val σᴺ :=
    Entailment.weakening inferInstance (provable_provabilityPred_imp σ)
  rw [Theoryᵢ.standardProvability, fefermanProvability_apply]
  exact provable_imp_of_peano (k := 0)
    (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 σᴺ) h

/-- `𝗛𝗔` proves that the consistency of `𝗛𝗔` implies that of `𝗣𝗔`. -/
theorem provable_consistent_imp_consistent_peano_heyting :
    𝗛𝗔 ⊢ ∼𝗛𝗔.standardProvability ⊥ 🡒 ∼(𝗣𝗔.standardProvability ⊥)ⁱ := by
  have h := provable_standardProvability_doubleNegation ⊥
  simp only [Semiformula.doubleNegation_falsum] at h
  exact Entailment.contra h

/-- `𝗜𝚺₁` proves that the consistency of `𝗛𝗔` implies that of `𝗣𝗔`. -/
theorem provable_consistent_imp_consistent_peano :
    𝗜𝚺₁ ⊢ ∼fefermanProvabilityPredᵢ isAxiom.val ⊥ 🡒 𝗣𝗔.standardProvability.con := by
  have h := provable_provabilityPred_imp ⊥
  simp only [Semiformula.doubleNegation_falsum] at h
  exact complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have := models_of_provable (M := V) inferInstance h
    simp only [Semantics.Imp.models_imply, Semantics.Not.models_not, models_iff,
      Semiformula.eval_substs, Matrix.comp_vecCons'', Sentenceᵢ.val_quote,
      Sentenceᵢ.quote_falsum, Matrix.comp₀, models_fefermanProvableᵢ_iff, Provability.con,
      standardProvability_def] at this ⊢
    exact mt this

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
