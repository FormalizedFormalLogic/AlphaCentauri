module

public import Foundation.ProvabilityLogic.Arithmetic.Interpret

/-! # `𝚺ᴬ₁` realizations -/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder Arithmetic ProvabilityAbstraction

structure Sigma1Realization (α : Type*) extends Realization α ℒₒᵣ where
  sigma1 : ∀ a, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (val a)

namespace Formula

variable {α : Type*} {L : Language} [L.ReferenceableBy L] {T₀ T : Theory L} [T₀ ⪯ T]
  {𝔅 : Provability T₀ T} [𝔅.Ext]

lemma interpret_iff_of_atoms [DecidableEq α] {f₁ f₂ : Realization α L} {A : Formula α}
    (h : ∀ a ∈ A.atoms, T₀ ⊢ f₁.val a 🡘 f₂.val a) :
    T₀ ⊢ A.interpret f₁ 𝔅 🡘 A.interpret f₂ 𝔅 := by
  induction A with
  | atom a => exact h a (by simp)
  | falsum => exact E_id
  | imp A B ihA ihB =>
    replace ihA := ihA fun a ha ↦ h a (by simp [ha])
    replace ihB := ihB fun a ha ↦ h a (by simp [ha])
    dsimp only [interpret]
    cl_prover [ihA, ihB]
  | box A ih => exact 𝔅.ext' (ih h)

end Formula

end FFL.ProvabilityLogic

end
