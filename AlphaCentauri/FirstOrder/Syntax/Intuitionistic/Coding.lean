module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables
public import Foundation.FirstOrder.Syntax.Classical.Coding

@[expose] public section
/-!
# Countability of intuitionistic formulas
-/

namespace FFL.FirstOrder.Semiformulaᵢ

variable {L : Language} {ξ : Type*} {n : ℕ}

/-- An injection into classical formulas, marking implications by a `⊤` conjunct. -/
private def tag {n} : Semiformulaᵢ L ξ n → Semiformula L ξ n
  | .rel R v => .rel R v
  |        ⊥ => ⊥
  |    φ ⋏ ψ => tag φ ⋏ tag ψ
  |    φ ⋎ ψ => tag φ ⋎ tag ψ
  |    φ 🡒 ψ => ⊤ ⋏ (tag φ ⋎ tag ψ)
  |     ∀¹ φ => ∀¹ tag φ
  |     ∃¹ φ => ∃¹ tag φ

private lemma tag_ne_verum (φ : Semiformulaᵢ L ξ n) : tag φ ≠ ⊤ := by
  intro h
  cases φ using cases' <;> cases h

private lemma tag_injective {n} :
    Function.Injective (tag : Semiformulaᵢ L ξ n → Semiformula L ξ n) := by
  intro φ ψ h
  induction φ using rec' with
  | hRel R v =>
    cases ψ using cases' <;> cases h
    rfl
  | hFalsum => cases ψ using cases' <;> cases h; rfl
  | hAnd φ₁ φ₂ ih₁ ih₂ =>
    cases ψ using cases' with
    | hAnd ψ₁ ψ₂ =>
      injection h with _ h₁ h₂
      rw [ih₁ h₁, ih₂ h₂]
    | hImp ψ₁ ψ₂ =>
      injection h with _ h₁
      exact (tag_ne_verum _ h₁).elim
    | _ => cases h
  | hOr φ₁ φ₂ ih₁ ih₂ =>
    cases ψ using cases' with
    | hOr ψ₁ ψ₂ =>
      injection h with _ h₁ h₂
      rw [ih₁ h₁, ih₂ h₂]
    | _ => cases h
  | hImp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ using cases' with
    | hAnd ψ₁ ψ₂ =>
      injection h with _ h₁
      exact (tag_ne_verum _ h₁.symm).elim
    | hImp ψ₁ ψ₂ =>
      injection h with _ _ h
      injection h with _ h₁ h₂
      rw [ih₁ h₁, ih₂ h₂]
    | _ => cases h
  | hAll φ ih =>
    cases ψ using cases' with
    | hAll ψ =>
      injection h with _ h
      rw [ih h]
    | _ => cases h
  | hExs φ ih =>
    cases ψ using cases' with
    | hExs ψ =>
      injection h with _ h
      rw [ih h]
    | _ => cases h

instance countable [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)] [Countable ξ] :
    Countable (Semiformulaᵢ L ξ n) := by
  let : L.Encodable := ⟨fun _ ↦ Encodable.ofCountable _, fun _ ↦ Encodable.ofCountable _⟩
  exact tag_injective.countable

end FFL.FirstOrder.Semiformulaᵢ
