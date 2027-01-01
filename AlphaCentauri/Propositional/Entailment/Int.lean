module

public import Foundation.Meta.IntProver

/-!
# Case distinction on exclusive formulas

- [Moj22]
-/

@[expose] public section

namespace FFL.Entailment

variable {F S ι : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F] {𝓢 : S}
  [Entailment.Int 𝓢] {s : Finset ι} {φ ψ : ι → F} {χ ρ : F}

/-- - [Moj22] -/
theorem CEAFdisj'K (h : ∀ i ∈ s, 𝓢 ⊢ ρ ⋏ φ i 🡒 ψ i 🡒 χ) :
    𝓢 ⊢ ρ 🡒 ((⩖ i ∈ s, φ i ⋏ ψ i) ⋎ (ρ ⋏ χ) 🡘 χ) := by
  classical
  have h₁ : 𝓢 ⊢ (⩖ i ∈ s, φ i ⋏ ψ i) 🡒 ρ 🡒 χ := by
    apply left_Fdisj'_intro
    intro i hi
    have := h i hi
    int_prover [this]
  int_prover [h₁]

/-- - [Moj22] -/
theorem CKEAFdisj'K {δ : F} {i : ι} (hi : i ∈ s)
    (hδ : ∀ j ∈ s, j ≠ i → 𝓢 ⊢ δ 🡒 ∼(φ i ⋏ φ j)) (h : 𝓢 ⊢ ρ ⋏ φ i 🡒 χ 🡒 ψ i) :
    𝓢 ⊢ δ ⋏ φ i 🡒 ((⩖ j ∈ s, φ j ⋏ ψ j) ⋎ (ρ ⋏ χ) 🡘 ψ i) := by
  classical
  have h₁ : 𝓢 ⊢ (⩖ j ∈ s, φ j ⋏ ψ j) 🡒 δ ⋏ φ i 🡒 ψ i := by
    apply left_Fdisj'_intro
    intro j hj
    by_cases hij : j = i
    · subst hij
      int_prover
    · have := hδ j hj hij
      int_prover [this]
  have h₂ : 𝓢 ⊢ φ i ⋏ ψ i 🡒 ⩖ j ∈ s, φ j ⋏ ψ j :=
    right_Fdisj'_intro _ (fun j ↦ φ j ⋏ ψ j) hi
  have h₃ : 𝓢 ⊢ ρ ⋏ χ 🡒 δ ⋏ φ i 🡒 ψ i := by int_prover [h]
  have h₄ : 𝓢 ⊢ ψ i 🡒 δ ⋏ φ i 🡒 (⩖ j ∈ s, φ j ⋏ ψ j) ⋎ (ρ ⋏ χ) := by int_prover [h₂]
  exact CK_of_C_of_C (C_swap <| left_A_intro h₁ h₃) (C_swap h₄)

end FFL.Entailment

end
