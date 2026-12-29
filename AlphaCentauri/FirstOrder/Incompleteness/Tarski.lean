module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.FixedPoint
public import AlphaCentauri.FirstOrder.Incompleteness.Binumeration

/-!
# Undefinability of truth

Tarski's theorem for the consistent extensions of `𝗥₀` and for the models of `𝗥₀`.

- [Lin97]
- [HP98]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic
open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic

private lemma exists_liar (𝕋 : ArithmeticSemisentence 1) :
    ∃ σ : ArithmeticSentence, 𝗥₀ ⊢ σ 🡘 ∼𝕋/[⌜σ⌝] :=
  ⟨_, by simpa using R0.diagonal (∼𝕋) 𝚺⟩

section theory

variable (T : ArithmeticTheory) [𝗥₀ ⪯ T] [Consistent T]

/-- A consistent extension of `𝗥₀`, not necessarily r.e., has no truth definition.
- [Lin97]
- [HP98]
-/
theorem exists_unprovable_tSchema (𝕋 : ArithmeticSemisentence 1) :
    ∃ σ : ArithmeticSentence, T ⊬ σ 🡘 𝕋/[⌜σ⌝] := by
  obtain ⟨σ, hσ⟩ := exists_liar 𝕋
  use σ
  intro h
  replace hσ : T ⊢ σ 🡘 ∼𝕋/[⌜σ⌝] := WeakerThan.pbl hσ
  exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h, hσ]

/-- Tarski's theorem on the undefinability of truth. -/
alias tarski_undefinability := exists_unprovable_tSchema

/-- No formula binumerates in `T` the set of the theorems of `T`.
- [Lin97]
-/
theorem isEmpty_binumeration_theory : IsEmpty (T.Binumeration T.theory) := by
  constructor
  intro b
  obtain ⟨σ, hσ⟩ := exists_liar b.formula
  replace hσ : T ⊢ σ 🡘 ∼b.formula/[⌜σ⌝] := WeakerThan.pbl hσ
  have h₁ : T ⊬ σ := by
    intro h
    have h₂ := b.provable σ h
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h, hσ, h₂]
  have h₂ := b.provable_neg σ h₁
  exact h₁ <| by cl_prover [hσ, h₂]

end theory

/-- No formula without parameters defines in a model of `𝗥₀` the set of the sentences true in it.
- [Lin97]
-/
theorem exists_not_models_tSchema (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀]
    (𝕋 : ArithmeticSemisentence 1) :
    ∃ σ : ArithmeticSentence, ¬(M↓[ℒₒᵣ] ⊧ σ ↔ M↓[ℒₒᵣ] ⊧ (𝕋/[⌜σ⌝] : ArithmeticSentence)) := by
  obtain ⟨σ, hσ⟩ := exists_liar 𝕋
  have h : M↓[ℒₒᵣ] ⊧ σ ↔ ¬M↓[ℒₒᵣ] ⊧ (𝕋/[⌜σ⌝] : ArithmeticSentence) := by
    simpa using models_of_provable (M := M) inferInstance hσ
  exact ⟨σ, by tauto⟩

end FFL.FirstOrder.Arithmetic
