import BoundedPrimes.Relativized.Models
import BoundedPrimes.IterationFormula
import Foundation.FirstOrder.Arithmetic.Exponential.Log

/-! First-order WPHP in the expanded language. Both sentences use the
relation symbol itself and allow several outputs for a given input.
Main.lean applies the model equivalences below to prove both sentences. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def doubling : Sentence lang :=
  “∀ b, 0 < b →
    (∀ x < b+b, ∃ y < b, !atom x y) →
    ∃ x < b+b, ∃ z < b+b, ∃ y < b, !atom x y ∧ !atom z y ∧ x ≠ z”

/-- The exponent is fixed outside the language. The logarithm graph and
the power term are lifted from the original language using the inclusion. -/
def quantitative (a : ℕ) : Sentence lang := .univCl
  “∀ m, ∀ b, ∀ X, ∀ H, 1 < X → !(Semiformula.lMap embed logDef.val) H X →
    (∀ x < m, ∃ y < b, !atom x y) →
    (∀ x < m, ∀ z < m, ∀ y < b, !atom x y → !atom z y → x = z) →
    !((powerTerm a).lMap embed) H * m < (!((powerTerm a).lMap embed) H + 1) * b + 1”

variable {V : Type*} [ORingStructure V] [Oracle V]

def Total (m b : V) : Prop := ∀ x < m, ∃ y < b, rel x y

def Collision (m b : V) : Prop :=
  ∃ x < m, ∃ z < m, ∃ y < b, rel x y ∧ rel z y ∧ x ≠ z

theorem models_doubling :
    V↓[lang] ⊧ doubling ↔ ∀ b : V, 0 < b → Total (b+b) b → Collision (b+b) b := by
  simp [models_iff, doubling, Total, Collision, Semiformula.eval_substs]

theorem models_quantitative [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (a : ℕ) :
    V↓[lang] ⊧ quantitative a ↔ ∀ m b X : V, 1 < X → Total m b → ¬Collision m b →
      (log X)^a*m ≤ ((log X)^a+1)*b := by
  simp [models_iff, Semiformula.eval_univCl, quantitative, Total, Collision,
    Semiformula.eval_substs, Semiterm.val_substs, eval_embed, val_embed, val_powerTerm,
    Matrix.comp_vecCons'', ← le_iff_lt_succ]

theorem doubling_iff :
    theory ⊢ doubling ↔ ∀ (V : Type) [ORingStructure V] [Oracle V]
      [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme],
      ∀ b : V, 0 < b → Total (b+b) b → Collision (b+b) b := by
  simp only [provable_iff, models_doubling]

theorem quantitative_iff (a : ℕ) :
    theory ⊢ quantitative a ↔ ∀ (V : Type) [ORingStructure V] [Oracle V]
      [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme],
      ∀ m b X : V, 1 < X → Total m b → ¬Collision m b →
        (log X)^a*m ≤ ((log X)^a+1)*b := by
  simp only [provable_iff, models_quantitative]

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
