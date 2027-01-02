module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.FixedPoint
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.WitnessComparison
public import Foundation.Meta.IntProver

@[expose] public section
/-!
# Gödel's first incompleteness theorem for intuitionistic theories of arithmetic

Every consistent theory containing `𝗛𝗔` with a `𝚺ᴬ₁`-presentation is incomplete. Its soundness
is not assumed.
-/

namespace FFL.FirstOrder

open FFL.Entailment ProvabilityAbstraction Arithmetic Bootstrapping HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Theoryᵢ

variable (T : ArithmeticTheoryᵢ) [𝗛𝗔 ⪯ T] [T.Presentation 𝚺 1] [Consistent T]

/-- There is a `𝚺ᴬ₁` sentence that `T` neither proves nor refutes.

- [Ros36] -/
theorem exists_sigma1_independent :
    ∃ ρ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ ∧ T ⊬ ρⁱ ∧ T ⊬ ∼ρⁱ := by
  obtain ⟨α, β, h⟩ := exists_sigma1_comparison T
  obtain ⟨σ, τ, eσ, eτ⟩ := exists_fixedpoint_pair α.valⁱ (∼α.valⁱ)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h σ τ
  simp only [Rewriting.subst, LogicalConnective.HomClass.map_neg,
    ← Semiformula.toIntuitionistic_rew] at eσ eτ h₁ h₂ h₃ h₄
  use Rew.subst ![⌜σ⌝, ⌜τ⌝] ▹ α.val, α.sigma_prop.rew _
  generalize (Rew.subst ![⌜σ⌝, ⌜τ⌝] ▹ α.val)ⁱ = φ at *
  generalize (Rew.subst ![⌜σ⌝, ⌜τ⌝] ▹ β.val)ⁱ = ψ at *
  constructor
  · by_contra hφ
    have h₅ : 𝗛𝗔 ⊢ 𝔅[T] σ :=
      provable_standardProvability_iff.mpr <| WeakerThan.pbl (K_right eσ) ⨀ hφ
    have h₆ : 𝗛𝗔 ⊢ φ ⋎ ψ := h₄ ⨀ (or₂ ⨀ h₅)
    have h₇ : T ⊢ ∼φ := by
      rcases disjunctive h₆ with h | h
      · have h₇ : T ⊢ τ := provable_standardProvability_iff.mp <| h₁ ⨀ h
        exact WeakerThan.pbl (K_left eτ) ⨀ h₇
      · have h₇ : 𝗛𝗔 ⊢ ∼φ := by int_prover [h, h₃]
        exact WeakerThan.pbl h₇
    exact unprovable_bot <| h₇ ⨀ hφ
  · by_contra hφ
    have h₅ : 𝗛𝗔 ⊢ 𝔅[T] τ :=
      provable_standardProvability_iff.mpr <| WeakerThan.pbl (K_right eτ) ⨀ hφ
    have h₆ : 𝗛𝗔 ⊢ φ ⋎ ψ := h₄ ⨀ (or₁ ⨀ h₅)
    have h₇ : T ⊢ φ := by
      rcases disjunctive h₆ with h | h
      · exact WeakerThan.pbl h
      · have h₇ : T ⊢ σ := provable_standardProvability_iff.mp <| h₂ ⨀ h
        exact WeakerThan.pbl (K_left eσ) ⨀ h₇
    exact unprovable_bot <| hφ ⨀ h₇

/-- Rosser's incompleteness theorem. -/
alias rosser_incompleteness := exists_sigma1_independent

end Theoryᵢ

end FFL.FirstOrder
