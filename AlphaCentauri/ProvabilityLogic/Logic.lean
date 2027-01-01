module

public import Foundation.ProvabilityLogic.Logic

/-!
# Sums of logics closed under modus ponens
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic

open Entailment

variable {α : Type*} {L L₁ L₂ X Y : Logic α}

namespace sumMdp

lemma weakerThan_iff [ModusPonens L] : L₁.sumMdp X ⪯ L ↔ L₁ ⪯ L ∧ ∀ A ∈ X, L ⊢ A := by
  constructor
  · exact fun h ↦ ⟨⟨fun _ hA ↦ h.pbl <| mem₁ hA⟩, fun _ hA ↦ h.pbl <| mem₂ hA⟩
  · rintro ⟨h₁, h₂⟩
    constructor
    intro A hA
    induction (hA : SumMdp _ _ A) with
    | mem₁ hA => exact h₁.pbl hA
    | mem₂ hA => exact h₂ _ hA
    | mdp _ _ ih₁ ih₂ => exact (show L ⊢ _ 🡒 _ from ih₁) ⨀ (show L ⊢ _ from ih₂)

lemma inter_eq [Entailment.Cl L] :
    L.sumMdp X ∩ L.sumMdp Y = L.sumMdp {A ⋎ B | (A ∈ X) (B ∈ Y)} := by
  set L' := L.sumMdp {A ⋎ B | (A ∈ X) (B ∈ Y)}
  apply weakerThan_antisymm
  · have h₁ {Z : Logic α} {A B} (h : ∀ A ∈ Z, L' ⊢ A ⋎ B) (hA : L.sumMdp Z ⊢ A) : L' ⊢ A ⋎ B := by
      induction (hA : SumMdp _ _ A) with
      | mem₁ hA => exact A_intro_left <| mem₁ hA
      | mem₂ hA => exact h _ hA
      | mdp _ _ ih₁ ih₂ => cl_prover [ih₁, ih₂]
    constructor
    rintro A ⟨hA, hB⟩
    have h₂ : ∀ B ∈ X, L' ⊢ B ⋎ A :=
      fun B hB' ↦ A_symm <| h₁ (fun C hC ↦ A_symm <| mem₂ ⟨B, hB', C, hC, rfl⟩) hB
    exact A_cases C_id C_id <| h₁ h₂ hA
  · have h₁ : L' ⪯ L.sumMdp X := by
      apply weakerThan_iff.mpr ⟨⟨fun _ ↦ mem₁⟩, _⟩
      rintro _ ⟨A, hA, B, -, rfl⟩
      exact A_intro_left <| mem₂ hA
    have h₂ : L' ⪯ L.sumMdp Y := by
      apply weakerThan_iff.mpr ⟨⟨fun _ ↦ mem₁⟩, _⟩
      rintro _ ⟨A, -, B, hB, rfl⟩
      exact A_intro_right <| mem₂ hB
    exact ⟨Set.subset_inter h₁.subset h₂.subset⟩

end sumMdp

end FFL.ProvabilityLogic.Logic
