module

public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew

@[expose] public section
/-!
# Inversion of rewriting of intuitionistic formulas
-/

namespace FFL.FirstOrder.Semiformulaᵢ

variable {L : Language} {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} {ω : Rew L ξ₁ n₁ ξ₂ n₂}
  {φ : Semiformulaᵢ L ξ₁ n₁}

lemma eq_rel_iff {k : ℕ} {r : L.Rel k} {v : Fin k → Semiterm L ξ₂ n₂} :
    ω ▹ φ = rel r v ↔ ∃ v', ω ∘ v' = v ∧ φ = rel r v' := by
  cases φ using cases' with
  | hRel r' v' =>
    constructor
    · intro h
      obtain ⟨rfl, h₁, h₂⟩ := rel.inj h
      obtain rfl := eq_of_heq h₁
      exact ⟨v', eq_of_heq h₂, rfl⟩
    · rintro ⟨v, rfl, h⟩
      rw [h, rew_rel_eq_comp]
  | _ => simp

lemma eq_and_iff {ψ₁ ψ₂ : Semiformulaᵢ L ξ₂ n₂} :
    ω ▹ φ = ψ₁ ⋏ ψ₂ ↔ ∃ φ₁ φ₂, ω ▹ φ₁ = ψ₁ ∧ ω ▹ φ₂ = ψ₂ ∧ φ = φ₁ ⋏ φ₂ := by
  cases φ using cases' <;> simp [rew_rel]

lemma eq_or_iff {ψ₁ ψ₂ : Semiformulaᵢ L ξ₂ n₂} :
    ω ▹ φ = ψ₁ ⋎ ψ₂ ↔ ∃ φ₁ φ₂, ω ▹ φ₁ = ψ₁ ∧ ω ▹ φ₂ = ψ₂ ∧ φ = φ₁ ⋎ φ₂ := by
  cases φ using cases' <;> simp [rew_rel]

lemma eq_imp_iff {ψ₁ ψ₂ : Semiformulaᵢ L ξ₂ n₂} :
    ω ▹ φ = ψ₁ 🡒 ψ₂ ↔ ∃ φ₁ φ₂, ω ▹ φ₁ = ψ₁ ∧ ω ▹ φ₂ = ψ₂ ∧ φ = φ₁ 🡒 φ₂ := by
  cases φ using cases' <;> simp [rew_rel]

lemma eq_all_iff {ψ : Semiformulaᵢ L ξ₂ (n₂ + 1)} :
    ω ▹ φ = ∀¹ ψ ↔ ∃ φ', ω.q ▹ φ' = ψ ∧ φ = ∀¹ φ' := by
  cases φ using cases' <;> simp [rew_rel]

lemma eq_exs_iff {ψ : Semiformulaᵢ L ξ₂ (n₂ + 1)} :
    ω ▹ φ = ∃¹ ψ ↔ ∃ φ', ω.q ▹ φ' = ψ ∧ φ = ∃¹ φ' := by
  cases φ using cases' <;> simp [rew_rel]

end FFL.FirstOrder.Semiformulaᵢ
