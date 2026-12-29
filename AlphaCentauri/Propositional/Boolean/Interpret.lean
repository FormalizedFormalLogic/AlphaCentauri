module

public import Foundation.Meta.ClProver
public import Foundation.Propositional.Boolean.Basic

/-!
# Interpretation of propositional formulas by formulas of another logic
-/

@[expose] public section

namespace FFL.Propositional.Formula

open Entailment
open Tarski (Valuation)

variable {α F : Type*} [LogicalConnective F] [LogicalNeutral F]

/-- The formula obtained from a propositional formula by replacing every atom `a` by `f a`. -/
def interpret (f : α → F) : Formula α → F
  | #a    => f a
  | ⊥     => ⊥
  | φ ⋏ ψ => φ.interpret f ⋏ ψ.interpret f
  | φ ⋎ ψ => φ.interpret f ⋎ ψ.interpret f
  | φ 🡒 ψ => φ.interpret f 🡒 ψ.interpret f

section

variable {f : α → F} {φ ψ : Formula α}

@[simp] lemma interpret_atom {a : α} : (#a).interpret f = f a := rfl
@[simp] lemma interpret_bot : (⊥ : Formula α).interpret f = ⊥ := rfl
@[simp] lemma interpret_and : (φ ⋏ ψ).interpret f = φ.interpret f ⋏ ψ.interpret f := rfl
@[simp] lemma interpret_or : (φ ⋎ ψ).interpret f = φ.interpret f ⋎ ψ.interpret f := rfl
@[simp] lemma interpret_imp : (φ 🡒 ψ).interpret f = φ.interpret f 🡒 ψ.interpret f := rfl

end

/-- If `𝓢` decides every `f a` as the valuation `v` says, it decides the interpretation of every
propositional formula in this way. -/
lemma provable_interpret_or_provable_neg {S : Type*} [Entailment S F] {𝓢 : S} [Entailment.Cl 𝓢]
    {f : α → F} {v : Valuation α} (h : ∀ a, v a ∧ 𝓢 ⊢ f a ∨ ¬v a ∧ 𝓢 ⊢ ∼f a) (φ : Formula α) :
    v ⊧ φ ∧ 𝓢 ⊢ φ.interpret f ∨ ¬v ⊧ φ ∧ 𝓢 ⊢ ∼φ.interpret f := by
  induction φ with
  | atom a => exact h a
  | falsum => exact .inr ⟨by simp, by simp⟩
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | imp φ ψ ihφ ihψ =>
    simp only [interpret_and, interpret_or, interpret_imp]
    rcases ihφ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases ihψ with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
      first
      | exact .inl ⟨by simp [h₁, h₃], by cl_prover [h₂, h₄]⟩
      | exact .inr ⟨by simp [h₁, h₃], by cl_prover [h₂, h₄]⟩

end FFL.Propositional.Formula
