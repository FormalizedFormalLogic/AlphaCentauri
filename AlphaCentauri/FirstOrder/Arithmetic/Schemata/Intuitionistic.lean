module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.BinderNotation
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Induction axioms of intuitionistic arithmetic
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ

variable {L : Language} [L.ORing]

/-- The induction axiom of `φ`, the free variables of `φ` being parameters. -/
def succIndᵢ {ξ} (φ : Semiformulaᵢ L ξ 1) : Formulaᵢ L ξ :=
  ᵢ“!φ 0 ∧ (∀ x, !φ x → !φ (x + 1)) → ∀ x, !φ x”

@[grind =]
lemma succIndᵢ_eq {ξ} (φ : Semiformulaᵢ L ξ 1) :
    succIndᵢ φ = (φ/[‘0’] ⋏ (∀¹ (φ 🡒 φ/[‘#0 + 1’]))) 🡒 ∀¹ φ := by
  simp [succIndᵢ]

variable (L)

/-- The universal closures of the induction axioms of the formulas in `Γ`. -/
def InductionSchemeᵢ (Γ : Semiformulaᵢ L ℕ 1 → Prop) : Theoryᵢ L :=
  { ψ | ∃ φ : Semiformulaᵢ L ℕ 1, Γ φ ∧ ψ = (succIndᵢ φ).univCl }

end FFL.FirstOrder.Arithmetic
