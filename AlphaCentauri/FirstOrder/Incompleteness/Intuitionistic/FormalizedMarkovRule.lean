module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Sigma1

/-!
# Formalized Markov's rule for `𝗛𝗔`

`𝗛𝗔` proves that its theorems are closed under Markov's rule for `𝚺ᴬ₁` sentences and for
implications between them, and that it proves the excluded middle for every `𝚺ᴬ₁` sentence for which
it proves Markov's principle.

- [Vis82]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open FFL.Entailment ProvabilityAbstraction Semiformulaᵢ

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {σ π : ArithmeticSentence}

/-- For a `𝚺ᴬ₁` sentence `σ`, `𝗛𝗔` proves that if `∼∼σⁱ` is provable in `𝗛𝗔`, then so is `σⁱ`.

- [Vis82] -/
@[grind .]
theorem provable_standardProvability_dne (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (∼∼σⁱ) 🡒 𝗛𝗔.standardProvability σⁱ := by
  have h : 𝗛𝗔 ⊢ (σⁱ)^[σⁱ] 🡒 σⁱ := by
    int_prover [provable_friedmanTranslation_toIntuitionistic_iff hσ σⁱ]
  apply C_trans (provable_standardProvability_friedmanTranslation σⁱ _)
  apply Provabilityᵢ.mono
  simp only [neg_def, friedmanTranslation_imp, friedmanTranslation_falsum]
  int_prover [h]

/-- For a `𝚺ᴬ₁` sentence `σ`, `𝗛𝗔` proves that if Markov's principle for `σⁱ` is provable in `𝗛𝗔`,
then so is the excluded middle for `σⁱ`.

- [Vis82] -/
@[grind .]
theorem provable_standardProvability_lem_of_dne (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (∼∼σⁱ 🡒 σⁱ) 🡒 𝗛𝗔.standardProvability (σⁱ ⋎ ∼σⁱ) := by
  have h₁ := provable_friedmanTranslation_toIntuitionistic_iff hσ (∼σⁱ)
  have h₂ : 𝗛𝗔 ⊢ ((σⁱ)^[∼σⁱ] 🡒 ∼σⁱ) 🡒 ∼σⁱ := by int_prover [h₁]
  apply C_trans (provable_standardProvability_friedmanTranslation (∼σⁱ) _)
  apply Provabilityᵢ.mono
  exact C_trans (C_swap C_id ⨀ h₂) (K_left h₁)

/-- For `𝚺ᴬ₁` sentences `σ` and `π`, `𝗛𝗔` proves that if `∼∼(σⁱ 🡒 πⁱ)` is provable in `𝗛𝗔`, then
so is `σⁱ 🡒 πⁱ`. -/
@[grind .]
theorem provable_standardProvability_dne_imp (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 π) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (∼∼(σⁱ 🡒 πⁱ)) 🡒 𝗛𝗔.standardProvability (σⁱ 🡒 πⁱ) := by
  have h₁ : 𝗛𝗔 ⊢ σⁱ 🡒 (σⁱ)^[πⁱ] := by
    int_prover [provable_friedmanTranslation_toIntuitionistic_iff hσ πⁱ]
  have h₂ : 𝗛𝗔 ⊢ (πⁱ)^[πⁱ] 🡒 πⁱ := by
    int_prover [provable_friedmanTranslation_toIntuitionistic_iff hπ πⁱ]
  have h₃ : 𝗛𝗔 ⊢ σⁱ 🡒 ((σⁱ)^[πⁱ] 🡒 (πⁱ)^[πⁱ]) 🡒 πⁱ := by int_prover [h₁, h₂]
  apply C_trans (provable_standardProvability_friedmanTranslation πⁱ _)
  apply Provabilityᵢ.mono
  exact C_swap <| C_trans h₃ <| C_swap C_id

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
