module

public import Foundation.Propositional.Entailment.Minimal

/-!
# Derivability from a set of formulas and finite conjunctions
-/

@[expose] public section

namespace FFL.Entailment.Context

variable {F G S T : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]
  [Entailment T G] {𝓢 : S} {𝓣 : T} [Entailment.Minimal 𝓢] {f : F → G} {Γ : Set F} {φ : F}

/-- A map of formulas that respects modus ponens and sends the theorems of `𝓢` and the formulas in
`Γ` to theorems of `𝓣` sends the consequences of `Γ` in `𝓢` to theorems of `𝓣`. -/
lemma provable_map (hf : ∀ φ ψ, 𝓣 ⊢ f (φ 🡒 ψ) → 𝓣 ⊢ f φ → 𝓣 ⊢ f ψ)
    (h𝓢 : ∀ φ, 𝓢 ⊢ φ → 𝓣 ⊢ f φ) (hΓ : ∀ φ ∈ Γ, 𝓣 ⊢ f φ) (h : Γ *⊢[𝓢] φ) : 𝓣 ⊢ f φ := by
  obtain ⟨Δ, hΔ, h⟩ := h
  induction Δ generalizing φ with
  | nil => exact h𝓢 _ <| FiniteContext.emptyPrf h
  | cons ψ Δ ih =>
    exact hf ψ φ (ih (fun χ hχ ↦ hΔ χ <| .tail _ hχ) <| FiniteContext.deduct h) <|
      hΓ ψ <| hΔ ψ <| .head _

end FFL.Entailment.Context

namespace FFL.Entailment

variable {F S ι : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F] {𝓢 : S}
  [Entailment.Minimal 𝓢] {s : Finset ι} {φ ψ : ι → F}

lemma CFconj'Fconj'_of_C (h : ∀ i ∈ s, 𝓢 ⊢ φ i 🡒 ψ i) :
    𝓢 ⊢ (⩕ i ∈ s, φ i) 🡒 ⩕ i ∈ s, ψ i :=
  right_Fconj'_intro _ _ _ fun i hi ↦ C_trans (left_Fconj'_intro φ hi) (h i hi)

@[simp]
lemma EFconj'KKFconj'Fconj' :
    𝓢 ⊢ (⩕ i ∈ s, φ i ⋏ ψ i) 🡘 (⩕ i ∈ s, φ i) ⋏ ⩕ i ∈ s, ψ i :=
  E_intro
    (CK_of_C_of_C (CFconj'Fconj'_of_C fun _ _ ↦ and₁) (CFconj'Fconj'_of_C fun _ _ ↦ and₂))
    (right_Fconj'_intro _ _ _ fun _ hi ↦
      CKK_of_C_of_C (left_Fconj'_intro φ hi) (left_Fconj'_intro ψ hi))

end FFL.Entailment

end
