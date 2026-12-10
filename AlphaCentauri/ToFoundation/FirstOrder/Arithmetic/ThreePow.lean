module

public import Foundation.FirstOrder.Arithmetic.HFS

/-!
# Powers of three in models of $\mathsf{I}\Sigma_1$

The function $x \mapsto 3^x$, defined by primitive recursion.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def threePowBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 1”
  succ := .mkSigma “y z i. y = 3 * z”

noncomputable def threePowConstruction : PR.Construction V threePowBlueprint where
  zero _ := 1
  succ _ _ z := 3 * z
  zero_defined := .mk fun v ↦ by simp [threePowBlueprint]
  succ_defined := .mk fun v ↦ by simp [threePowBlueprint]

/-- `threePow x` is $3^x$. -/
noncomputable def threePow (x : V) : V := threePowConstruction.result ![] x

variable {x y : V}

@[simp]
lemma threePow_zero : threePow (0 : V) = 1 := by simp [threePow, threePowConstruction]

lemma threePow_succ (x : V) : threePow (x + 1) = 3 * threePow x := by
  simp [threePow, threePowConstruction]

def _root_.FFL.FirstOrder.Arithmetic.threePowDef : 𝚺ᴬ₁.Semisentence 2 := threePowBlueprint.resultDef

instance threePow_defined : 𝚺ᴬ₁-Function₁ (threePow : V → V) via threePowDef := .mk fun v ↦ by
  simp [threePowDef, threePow, threePowConstruction.result_defined_iff, Matrix.empty_eq]

instance threePow_definable : 𝚺ᴬ₁-Function₁ (threePow : V → V) := threePow_defined.to_definable

lemma one_le_threePow (x : V) : 1 ≤ threePow x := by
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ x ih =>
    rw [threePow_succ]
    exact le_trans ih (le_mul_of_one_le_left (by simp) (by simp))

lemma threePow_ne_zero (x : V) : threePow x ≠ 0 := (pos_iff_one_le.mpr (one_le_threePow x)).ne'

lemma threePow_le_threePow (h : x ≤ y) : threePow x ≤ threePow y := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ d ih =>
    rw [← add_assoc, threePow_succ]
    exact le_trans (ih (by simp)) (le_mul_of_one_le_left (by simp) (by simp))

end FFL.FirstOrder.Arithmetic
