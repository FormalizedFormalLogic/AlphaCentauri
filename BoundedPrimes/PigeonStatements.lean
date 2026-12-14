import BoundedPrimes.ShortIntervals
import BoundedPrimes.Schema
import BoundedPrimes.IterationFormula

/-! The arithmetic statements and their semantics, independent of the proof.
Universal closure binds every parameter of the given graph. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

structure Compression (m p : V) (f : V → V) : Prop where
  graph : DefinableBoundedFunction₁ f
  range : ∀ x < m, f x < p
  inj : ∀ x < m, ∀ y < m, f x = f y → x = y

def pigeonFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticFormula ℕ :=
  “∀ m, ∀ b, ∀ X, ∀ H, !logDef H X →
      (∀ x < m, ∃ y < b, !φ x y) →
      (∀ x < m, ∀ z < m, ∀ y < b, !φ x y → !φ z y → x = z) →
      !(powerTerm d) H * m < (!(powerTerm d) H + 1) * b + 1”

def pigeonSentence (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticSentence :=
  .univCl (pigeonFormula φ d)

theorem models_pigeonSentence_iff (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    V↓[ℒₒᵣ] ⊧ pigeonSentence φ d ↔ ∀ (e : ℕ → V) (m b X : V),
      (∀ x < m, ∃ y < b, φ.Eval ![x,y] e) →
      (∀ x < m, ∀ z < m, ∀ y < b, φ.Eval ![x,y] e → φ.Eval ![z,y] e → x = z) →
      (log X)^d*m ≤ ((log X)^d+1)*b := by
  simp [models_iff, Semiformula.eval_univCl, pigeonSentence, pigeonFormula,
    Semiformula.eval_substs, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    ← le_iff_lt_succ]

def doublePigeon (φ : ArithmeticSemiformula ℕ 2) : ArithmeticSentence :=
  .univCl “∀ b, 0 < b →
    (∀ x < b+b, ∃ y < b, !φ x y) →
    ∃ x < b+b, ∃ z < b+b, ∃ y < b, !φ x y ∧ !φ z y ∧ x ≠ z”

end FFL.FirstOrder.Arithmetic.BoundedPrimes
