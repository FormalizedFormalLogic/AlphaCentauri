module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.NegativeTranslation

/-!
# Formalized conservativity of `𝗣𝗔` over `𝗛𝗔`

`𝗛𝗔` proves that a `Σ₁` sentence provable in `𝗣𝗔` is provable in `𝗛𝗔`.

- [Fri78]
- [Iem01A]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open FFL.Entailment ProvabilityAbstraction

private lemma provable_standardProvability_of_friedmanTranslation {σ : ArithmeticSentence}
    {A π : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σᴺ^[A] 🡒 π) :
    𝗛𝗔 ⊢ (𝗣𝗔.standardProvability σ)ⁱ 🡒 𝗛𝗔.standardProvability π :=
  C_trans (provable_standardProvability_doubleNegation σ) <|
    C_trans (provable_standardProvability_friedmanTranslation A σᴺ) <| Provabilityᵢ.mono h

/-- `𝗛𝗔` proves that if `𝗣𝗔` proves `φ 🡒 ψ` for a `Σ₁` sentence `ψ`, then `𝗛𝗔` proves
`φⁱ 🡒 ψⁱ`.

- [Fri78]
- [Iem01A] -/
@[grind .]
theorem provable_standardProvability_imp_of_peano {φ ψ : ArithmeticSentence}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) :
    𝗛𝗔 ⊢ (𝗣𝗔.standardProvability (φ 🡒 ψ))ⁱ 🡒 𝗛𝗔.standardProvability (φⁱ 🡒 ψⁱ) :=
  provable_standardProvability_of_friedmanTranslation <|
    provable_toIntuitionistic_imp_of_friedmanTranslation hψ

/-- `𝗛𝗔` proves that a `Σ₁` sentence provable in `𝗣𝗔` is provable in `𝗛𝗔`.

- [Fri78]
- [Iem01A] -/
@[grind .]
theorem provable_standardProvability_of_peano_sigma1 {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗛𝗔 ⊢ (𝗣𝗔.standardProvability σ)ⁱ 🡒 𝗛𝗔.standardProvability σⁱ :=
  provable_standardProvability_of_friedmanTranslation <|
    provable_toIntuitionistic_of_friedmanTranslation hσ

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
