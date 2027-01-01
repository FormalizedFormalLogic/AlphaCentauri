module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.HA.FixedPoint
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Sigma1
public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

@[expose] public section
/-!
# Markov's principle in `𝗛𝗔`

`𝗛𝗔` does not prove Markov's principle for its own provability predicate at an unprovable sentence,
hence not for every bounded formula.
-/

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment ProvabilityAbstraction Bootstrapping

namespace HeytingArithmetic

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {σ : Sentenceᵢ ℒₒᵣ}

/-- `𝗛𝗔` proves Markov's principle for the sentence saying that `T` proves `σ` if and only if `T`
proves `σ`. -/
@[grind =]
theorem provable_dne_standardProvability_iff [𝗛𝗔 ⪯ T] :
    𝗛𝗔 ⊢ ∼∼T.standardProvability σ 🡒 T.standardProvability σ ↔ T ⊢ σ := by
  constructor
  · intro h
    have hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1
        (fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula T).val σ) :=
      hierarchy_fefermanProvabilityPredᵢ T σ
    have e : T.standardProvability σ =
        (fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula T).val σ)ⁱ :=
      fefermanProvability_apply _
    have hd : 𝗛𝗔 ⊢ T.standardProvability σ ⋎ ∼T.standardProvability σ := by
      rw [e] at h ⊢
      exact provable_lem_of_provable_dne_sigma1 hσ h
    rcases Entailment.Disjunctive.disjunctive hd with h | h
    · exact Provabilityᵢ.Reflection.refl (𝔅 := T.standardProvability) h
    · apply Provabilityᵢ.löb_theorem (𝔅 := T.standardProvability)
      have h' : T ⊢ ∼T.standardProvability σ := WeakerThan.pbl h
      int_prover [h']
  · intro h
    have h' : 𝗛𝗔 ⊢ T.standardProvability σ := Provabilityᵢ.D1 h
    int_prover [h']

/-- Markov's principle fails in `𝗛𝗔`: there is a bounded formula `δ` such that `𝗛𝗔` does not prove
`∼∼(∃¹ δ)ⁱ 🡒 (∃¹ δ)ⁱ`.

- [Tro73] -/
theorem exists_unprovable_dne_exs_bounded :
    ∃ δ : ArithmeticSemisentence 1,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 δ ∧ 𝗛𝗔 ⊬ ∼∼(∃¹ δ)ⁱ 🡒 (∃¹ δ)ⁱ := by
  set π : ArithmeticSentence :=
    fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula 𝗛𝗔).val ⊥
  have hπ₁ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 π := hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 ⊥
  obtain ⟨δ, hδ⟩ := ISigma1.exists_matrix_provable_of_sentence hπ₁
  have hδ₀ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 δ.val := Bounding.Hierarchy.zero_iff_bounded.mpr δ.bounded
  use δ.val, hδ₀
  have hδ₁ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (∃¹ δ.val) := (hδ₀.mono (by simp)).exs
  have hPA : 𝗣𝗔 ⊢ π 🡘 ∃¹ δ.val := WeakerThan.pbl hδ
  have h₁ : 𝗛𝗔 ⊢ πⁱ 🡒 (∃¹ δ.val)ⁱ :=
    provable_imp_of_peano (k := 0) hδ₁ (Entailment.K_left hPA)
  have h₂ : 𝗛𝗔 ⊢ (∃¹ δ.val)ⁱ 🡒 πⁱ :=
    provable_imp_of_peano (k := 0) hπ₁ (Entailment.K_right hPA)
  by_contra h
  have e : 𝗛𝗔.standardProvability ⊥ = πⁱ := fefermanProvability_apply _
  have hM : 𝗛𝗔 ⊢ ∼∼πⁱ 🡒 πⁱ := by
    generalize πⁱ = p at h₁ h₂ ⊢
    generalize (∃¹ δ.val)ⁱ = q at h h₁ h₂
    int_prover [h, h₁, h₂]
  rw [← e] at hM
  exact Entailment.unprovable_bot (𝓢 := 𝗛𝗔) (provable_dne_standardProvability_iff.mp hM)

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
