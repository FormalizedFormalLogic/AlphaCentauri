module

public import Foundation.Logic.Disjunctive
public import Foundation.Propositional.Entailment.Int

/-!
# Prime formulas and prime factorization

Formulas that imply a disjunction only through one of its disjuncts, and sets of formulas whose
members are finite disjunctions of prime members.

- [Moj22]
-/

@[expose] public section

namespace FFL.Entailment

variable {F S : Type*} [LogicalConnective F] [Entailment S F]

/-- Whenever `φ` implies a disjunction in `𝓢`, it implies one of the disjuncts.

- [Moj22] -/
def IsPrime (𝓢 : S) (φ : F) : Prop := ∀ ⦃ψ χ⦄, 𝓢 ⊢ φ 🡒 ψ ⋎ χ → 𝓢 ⊢ φ 🡒 ψ ∨ 𝓢 ⊢ φ 🡒 χ

variable [LogicalNeutral F]

/-- Every formula in `Γ` is equivalent in `𝓢` to a finite disjunction of formulas in `Γ` that are
prime in `𝓢`.

- [Moj22] -/
def HasPrimeFactorization (𝓢 : S) (Γ : Set F) : Prop :=
  ∀ φ ∈ Γ, ∃ l : List F, (∀ ψ ∈ l, ψ ∈ Γ ∧ IsPrime 𝓢 ψ) ∧ 𝓢 ⊢ φ 🡘 ⋁l

variable {𝓢 : S} {φ ψ χ : F}

section

variable [Entailment.Minimal 𝓢]

@[grind =>]
lemma IsPrime.provable_imp_or_iff (hφ : IsPrime 𝓢 φ) :
    𝓢 ⊢ φ 🡒 ψ ⋎ χ ↔ 𝓢 ⊢ φ 🡒 ψ ∨ 𝓢 ⊢ φ 🡒 χ :=
  ⟨(hφ ·), fun h ↦ h.elim (C_trans · or₁) (C_trans · or₂)⟩

lemma isPrime_congr (h : 𝓢 ⊢ φ 🡘 ψ) : IsPrime 𝓢 φ ↔ IsPrime 𝓢 ψ := by
  have h₁ (χ : F) : 𝓢 ⊢ φ 🡒 χ ↔ 𝓢 ⊢ ψ 🡒 χ := ⟨C_trans <| K_right h, C_trans <| K_left h⟩
  simp [IsPrime, h₁]

lemma isPrime_verum_iff_disjunctive : IsPrime 𝓢 ⊤ ↔ Disjunctive 𝓢 := by
  have h (ψ : F) : 𝓢 ⊢ ⊤ 🡒 ψ ↔ 𝓢 ⊢ ψ := ⟨(· ⨀ verum), C_of_conseq⟩
  simp [IsPrime, iff_disjunctive, h]

end

@[simp, grind .]
lemma isPrime_bot [Entailment.Int 𝓢] : IsPrime 𝓢 ⊥ := fun _ _ _ ↦ .inl efq

end FFL.Entailment

end
