module

public import AlphaCentauri.Logic.MaximalConsistentTheory
public import Foundation.ProvabilityLogic.Logic

/-!
# Successors of maximal consistent sets of modal formulas
-/

@[expose] public section

namespace FFL.MaximalConsistentTheory

open Entailment ProvabilityLogic Logic

variable {α : Type*} {𝔸 : Set (Formula α)} {Γ Δ : MaximalConsistentTheory (normalOf 𝔸)}
  {X : Set (Formula α)} {A : Formula α}

/-- `Δ` contains every `A` with `□A ∈ Γ`. -/
def Successor (Γ Δ : MaximalConsistentTheory (normalOf 𝔸)) : Prop := ∀ A, □A ∈ Γ → A ∈ Δ

lemma box_mem_of_provable (hX : ∀ B ∈ X, □B ∈ Γ) (h : X *⊢[normalOf 𝔸] A) : □A ∈ Γ := by
  classical
  obtain ⟨Θ, hΘ, h⟩ := Context.provable_iff_finset.mp h
  have h₁ : normalOf 𝔸 ⊢ Θ.conj 🡒 A := FConj_DT.mpr h
  apply mem_of_imp <| C_trans normalOf.box_conj <| normalOf.box_mono h₁
  apply mem_of_provable
  apply FConj_iff_forall_provable.mpr
  intro B hB
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
  exact Context.by_axm <| hX C <| hΘ hC

/-- Every formula not derivable from `X` is missing from a maximal consistent set containing
`X`. -/
lemma exists_not_mem_of_unprovable (h : X *⊬[normalOf 𝔸] A) :
    ∃ Γ : MaximalConsistentTheory (normalOf 𝔸), X ⊆ Γ.set ∧ A ∉ Γ := by
  have h₁ : (insert (∼A) X) *⊬[normalOf 𝔸] ⊥ := by
    intro h₁
    have h₂ : X *⊢[normalOf 𝔸] ∼A 🡒 ⊥ := Context.deduct h₁
    exact h <| by cl_prover [h₂]
  obtain ⟨Γ, hΓ⟩ := exists_superset h₁
  exact ⟨Γ, (Set.subset_insert _ _).trans hΓ, not_mem_of_neg_mem <| hΓ <| Set.mem_insert _ _⟩

lemma box_mem_iff : □A ∈ Γ ↔ ∀ Δ, Successor Γ Δ → A ∈ Δ := by
  constructor
  · exact fun h Δ hΔ ↦ hΔ A h
  · contrapose!
    intro h
    have h₁ : {B | □B ∈ Γ} *⊬[normalOf 𝔸] A := mt (box_mem_of_provable fun _ ↦ id) h
    obtain ⟨Δ, hΔ, hA⟩ := exists_not_mem_of_unprovable h₁
    exact ⟨Δ, hΔ, hA⟩

end FFL.MaximalConsistentTheory

end
