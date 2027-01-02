module

public import Foundation.Meta.ClProver
public import Foundation.Propositional.Entailment.Cl

/-!
# Boolean combinations of finitely many formulas
-/

@[expose] public section

namespace FFL

open Entailment

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]

/-- Representatives, up to provable equivalence in classical logic, of the Boolean combinations of
the members of a list. -/
def booleanCombinations : List F → List F
  | [] => [⊥, ⊤]
  | φ :: Γ => (booleanCombinations Γ).product (booleanCombinations Γ) |>.map
      fun ψ ↦ (φ 🡒 ψ.1) ⋏ (∼φ 🡒 ψ.2)

namespace booleanCombinations

variable {𝓢 : S} {φ ψ χ : F} {Γ : List F}

lemma mem_cons_iff : χ ∈ booleanCombinations (φ :: Γ) ↔ ∃ ψ₁ ∈ booleanCombinations Γ,
    ∃ ψ₂ ∈ booleanCombinations Γ, (φ 🡒 ψ₁) ⋏ (∼φ 🡒 ψ₂) = χ := by
  simp [booleanCombinations, and_assoc]

lemma forall_mem {p : F → Prop} (hbot : p ⊥) (htop : p ⊤)
    (h : ∀ φ ∈ Γ, ∀ ψ₁ ψ₂, p ψ₁ → p ψ₂ → p ((φ 🡒 ψ₁) ⋏ (∼φ 🡒 ψ₂))) :
    ∀ ψ ∈ booleanCombinations Γ, p ψ := by
  induction Γ with
  | nil => simp [booleanCombinations, hbot, htop]
  | cons φ Γ ih =>
    intro ψ hψ
    obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩ := mem_cons_iff.mp hψ
    replace ih := ih fun χ hχ ↦ h χ <| by simp [hχ]
    exact h φ (by simp) _ _ (ih _ hψ₁) (ih _ hψ₂)

variable (𝓢) [Entailment.Cl 𝓢]

lemma exists_iff_bot (Γ : List F) : ∃ ψ ∈ booleanCombinations Γ, 𝓢 ⊢ ⊥ 🡘 ψ := by
  induction Γ with
  | nil => exact ⟨⊥, by simp [booleanCombinations], by cl_prover⟩
  | cons φ Γ ih =>
    obtain ⟨ψ, hψ, h⟩ := ih
    exact ⟨_, mem_cons_iff.mpr ⟨ψ, hψ, ψ, hψ, rfl⟩, by cl_prover [h]⟩

lemma exists_iff_top (Γ : List F) : ∃ ψ ∈ booleanCombinations Γ, 𝓢 ⊢ ⊤ 🡘 ψ := by
  induction Γ with
  | nil => exact ⟨⊤, by simp [booleanCombinations], by cl_prover⟩
  | cons φ Γ ih =>
    obtain ⟨ψ, hψ, h⟩ := ih
    exact ⟨_, mem_cons_iff.mpr ⟨ψ, hψ, ψ, hψ, rfl⟩, by cl_prover [h]⟩

lemma exists_iff_of_mem (h : φ ∈ Γ) : ∃ ψ ∈ booleanCombinations Γ, 𝓢 ⊢ φ 🡘 ψ := by
  induction Γ with
  | nil => simp at h
  | cons χ Γ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨ψ₁, hψ₁, h₁⟩ := exists_iff_top 𝓢 Γ
      obtain ⟨ψ₂, hψ₂, h₂⟩ := exists_iff_bot 𝓢 Γ
      exact ⟨_, mem_cons_iff.mpr ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩, by cl_prover [h₁, h₂]⟩
    · obtain ⟨ψ, hψ, h⟩ := ih h
      exact ⟨_, mem_cons_iff.mpr ⟨ψ, hψ, ψ, hψ, rfl⟩, by cl_prover [h]⟩

lemma exists_iff_imp (hφ : φ ∈ booleanCombinations Γ) (hψ : ψ ∈ booleanCombinations Γ) :
    ∃ χ ∈ booleanCombinations Γ, 𝓢 ⊢ (φ 🡒 ψ) 🡘 χ := by
  induction Γ generalizing φ ψ with
  | nil =>
    simp only [booleanCombinations, List.mem_cons, List.not_mem_nil, or_false] at *
    rcases hψ with rfl | rfl
    · rcases hφ with rfl | rfl
      · exact ⟨⊤, by simp, by cl_prover⟩
      · exact ⟨⊥, by simp, by cl_prover⟩
    · exact ⟨⊤, by simp, by cl_prover⟩
  | cons θ Γ ih =>
    obtain ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩ := mem_cons_iff.mp hφ
    obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩ := mem_cons_iff.mp hψ
    obtain ⟨χ₁, hχ₁, h₁⟩ := ih hφ₁ hψ₁
    obtain ⟨χ₂, hχ₂, h₂⟩ := ih hφ₂ hψ₂
    exact ⟨_, mem_cons_iff.mpr ⟨χ₁, hχ₁, χ₂, hχ₂, rfl⟩, by cl_prover 64 [h₁, h₂]⟩

end booleanCombinations

end FFL

end
