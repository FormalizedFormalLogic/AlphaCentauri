module

public import Foundation.Propositional.Entailment.Cl

/-!
# Entailment systems given by classical valuations
-/

@[expose] public section

namespace FFL

open Entailment

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [ŁukasiewiczAbbrev F]
  {v : F → Prop}

/-- `v` respects `⊥` and `🡒`, and hence the other connectives. -/
structure IsClassicalValuation (v : F → Prop) : Prop where
  bot : ¬v ⊥
  imp_iff {φ ψ : F} : v (φ 🡒 ψ) ↔ (v φ → v ψ)

namespace IsClassicalValuation

variable (hv : IsClassicalValuation v) {φ ψ : F}

include hv

lemma neg_iff : v (∼φ) ↔ ¬v φ := by
  rw [NegAbbrev.neg, hv.imp_iff]
  exact imp_congr_right fun _ ↦ iff_false_intro hv.bot

lemma top : v ⊤ := by
  rw [ŁukasiewiczAbbrev.top, hv.neg_iff]
  exact hv.bot

lemma or_iff : v (φ ⋎ ψ) ↔ v φ ∨ v ψ := by
  rw [ŁukasiewiczAbbrev.or, hv.imp_iff, hv.neg_iff]
  tauto

lemma and_iff : v (φ ⋏ ψ) ↔ v φ ∧ v ψ := by
  rw [ŁukasiewiczAbbrev.and, hv.neg_iff, hv.imp_iff, hv.neg_iff]
  tauto

lemma conj₂_iff : {Γ : List F} → (v (⋀Γ) ↔ ∀ φ ∈ Γ, v φ)
  | [] => by simpa using hv.top
  | [φ] => by simp
  | φ :: ψ :: Γ => by simp [hv.and_iff, conj₂_iff (Γ := ψ :: Γ)]

end IsClassicalValuation

variable (F) in
/-- The formulas true under all classical valuations. -/
def tautologies : Set F := {φ | ∀ v, IsClassicalValuation v → v φ}

/-- `I φ` is the weakest formula in `Φ` that implies `φ` in classical logic. -/
structure IsPreInterpolant (Φ : Set F) (I : F → F) : Prop where
  mem (φ : F) : I φ ∈ Φ
  imp_mem (φ : F) : I φ 🡒 φ ∈ tautologies F
  imp_of_imp {φ ψ : F} : ψ ∈ Φ → ψ 🡒 φ ∈ tautologies F → ψ 🡒 I φ ∈ tautologies F

namespace Entailment.Cl

variable [Entailment S F] {𝓢 : S}

/-- An entailment system that proves the tautologies and is closed under modus ponens contains
classical logic. -/
lemma of_tautologies (hmdp : ∀ φ ψ, 𝓢 ⊢ φ 🡒 ψ → 𝓢 ⊢ φ → 𝓢 ⊢ ψ)
    (h : ∀ φ ∈ tautologies F, 𝓢 ⊢ φ) : Entailment.Cl 𝓢 := by
  replace h (φ : F) (hφ : ∀ v : F → Prop, IsClassicalValuation v →
      (∀ φ ψ, v (φ 🡒 ψ) ↔ v φ → v ψ) → (∀ φ, v (∼φ) ↔ ¬v φ) →
      (∀ φ ψ, v (φ ⋏ ψ) ↔ v φ ∧ v ψ) → (∀ φ ψ, v (φ ⋎ ψ) ↔ v φ ∨ v ψ) → v φ) : 𝓢 ⊢ φ :=
    h φ fun v hv ↦ hφ v hv (fun _ _ ↦ hv.imp_iff) (fun _ ↦ hv.neg_iff) (fun _ _ ↦ hv.and_iff)
      fun _ _ ↦ hv.or_iff
  have h₁ : ModusPonens 𝓢 := ⟨hmdp _ _⟩
  have h₂ : HasAxiomImplyK 𝓢 := ⟨h _ <| by grind⟩
  have h₃ : HasAxiomImplyS 𝓢 := ⟨h _ <| by grind⟩
  have h₄ : HasAxiomAndInst 𝓢 := ⟨h _ <| by grind⟩
  exact {
    verum := h _ fun _ hv _ _ _ _ ↦ hv.top
    and₁ := h _ <| by grind
    and₂ := h _ <| by grind
    or₁ := h _ <| by grind
    or₂ := h _ <| by grind
    or₃ := h _ <| by grind
    dne := h _ <| by grind }

/-- If exactly the formulas true under all `v i` are provable in `𝓢`, and the `v i` are classical
valuations, then `𝓢` contains classical logic. -/
lemma of_forall_iff {ι : Sort*} {v : ι → F → Prop} (hv : ∀ i, IsClassicalValuation (v i))
    (h : ∀ φ, 𝓢 ⊢ φ ↔ ∀ i, v i φ) : Entailment.Cl 𝓢 := by
  apply of_tautologies
  · intro φ ψ h₁ h₂
    exact (h ψ).mpr fun i ↦ (hv i).imp_iff.mp ((h _).mp h₁ i) ((h _).mp h₂ i)
  · exact fun φ hφ ↦ (h φ).mpr fun i ↦ hφ _ (hv i)

end Entailment.Cl

end FFL

end
