module

public import AlphaCentauri.Propositional.Entailment.Preservativity
public import Foundation.Logic.LindenbaumAlgebra
public import Mathlib.Order.SupClosed

/-!
# Sets of formulas that are finite up to provable equivalence

- [Moj22]
-/

@[expose] public section

namespace FFL.Entailment

variable {F S : Type*} [LogicalConnective F] [Entailment S F]

/-- `Γ` has a finite subset such that every formula in `Γ` is equivalent in `𝓢` to one in this
subset.

- [Moj22] -/
def FiniteModulo (𝓢 : S) (Γ : Set F) : Prop :=
  ∃ Δ : Finset F, ↑Δ ⊆ Γ ∧ ∀ φ ∈ Γ, ∃ ψ ∈ Δ, 𝓢 ⊢ φ 🡘 ψ

variable {𝓢 : S} {Γ Δ : Set F}

lemma FiniteModulo.image {G S' : Type*} [LogicalConnective G] [Entailment S' G] {𝓣 : S'}
    {f : F → G} (hf : ∀ φ ∈ Γ, ∀ ψ ∈ Γ, 𝓢 ⊢ φ 🡘 ψ → 𝓣 ⊢ f φ 🡘 f ψ) (h : FiniteModulo 𝓢 Γ) :
    FiniteModulo 𝓣 (f '' Γ) := by
  classical
  obtain ⟨Δ, hΔ, h⟩ := h
  use Δ.image f, by simpa using Set.image_mono hΔ
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, h⟩ := h φ hφ
  exact ⟨f ψ, Finset.mem_image_of_mem f hψ, hf φ hφ ψ (hΔ hψ) h⟩

variable [LogicalNeutral F] [Entailment.Minimal 𝓢]

lemma finiteModulo_iff_finite_image :
    FiniteModulo 𝓢 Γ ↔ ((⟦·⟧ : F → LindenbaumAlgebra 𝓢) '' Γ).Finite := by
  classical
  constructor
  · rintro ⟨Δ, -, h⟩
    apply (Δ.finite_toSet.image (⟦·⟧)).subset
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨ψ, hψ, h⟩ := h φ hφ
    exact ⟨ψ, hψ, (Quotient.sound h).symm⟩
  · intro h
    obtain ⟨Δ, hΔ, e⟩ := Finset.subset_set_image_iff.mp h.coe_toFinset.subset
    use Δ, hΔ
    intro φ hφ
    have h₁ := h.mem_toFinset.mpr <| Set.mem_image_of_mem _ hφ
    rw [← e] at h₁
    obtain ⟨ψ, hψ, h₂⟩ := Finset.mem_image.mp h₁
    exact ⟨ψ, hψ, (LindenbaumAlgebra.of_eq_of _).mp h₂.symm⟩

lemma _root_.Set.Finite.finiteModulo (h : Γ.Finite) : FiniteModulo 𝓢 Γ :=
  finiteModulo_iff_finite_image.mpr <| h.image _

namespace FiniteModulo

@[grind →]
lemma subset (h : FiniteModulo 𝓢 Δ) (hΓ : Γ ⊆ Δ) : FiniteModulo 𝓢 Γ :=
  finiteModulo_iff_finite_image.mpr <|
    (finiteModulo_iff_finite_image.mp h).subset <| Set.image_mono hΓ

@[grind ←]
lemma union (h₁ : FiniteModulo 𝓢 Γ) (h₂ : FiniteModulo 𝓢 Δ) : FiniteModulo 𝓢 (Γ ∪ Δ) := by
  rw [finiteModulo_iff_finite_image] at *
  rw [Set.image_union]
  exact h₁.union h₂

@[grind ←]
lemma conjClosure (h : FiniteModulo 𝓢 Γ) : FiniteModulo 𝓢 (conjClosure Γ) := by
  classical
  apply finiteModulo_iff_finite_image.mpr
  apply (finiteModulo_iff_finite_image.mp h).infClosure.subset
  rintro _ ⟨φ, hφ, rfl⟩
  induction hφ with
  | of_mem h => exact subset_infClosure <| Set.mem_image_of_mem _ h
  | and _ _ ih₁ ih₂ => exact infClosed_infClosure ih₁ ih₂

end FiniteModulo

end FFL.Entailment

end
