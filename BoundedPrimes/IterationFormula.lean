import BoundedPrimes.Iteration

/-!
Explicit syntax of the iteration graph in §1.1. The input formula has
positions (time, old state, new state). The result has positions
(k, S, K, h, start time, number of steps, input, output). Its only free
parameters are those of the input formula.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- This is a fixed product term. Its exponent is external. -/
def powerTerm (d : ℕ) : ArithmeticSemiterm ℕ 1 :=
  (Semiterm.Operator.npow ℒₒᵣ d).operator ![#0]

lemma val_powerTerm (d : ℕ) (v : Fin 1 → V) (e : ℕ → V) :
    (powerTerm d).val v e = v 0 ^ d := by
  simp [powerTerm]

def slotFormula : ArithmeticSemiformula ℕ 4 :=
  “y c u S. ∃ q <⁺ c, !divDef q c u ∧ !remDef y q S”

lemma eval_slotFormula (v : Fin 4 → V) (e : ℕ → V) :
    slotFormula.Eval v e ↔ v 0 = v 1 / v 2 % v 3 := by
  simp [slotFormula, Semiformula.eval_substs]

def blockFormula (δ : ArithmeticSemiformula ℕ 8) : ArithmeticSemiformula ℕ 8 :=
  “k S K h a j x y. ∃ w <⁺ K, !exponentialDef (k * j) w ∧
    ∃ c < w * S, (!remDef x c S ∧
      ∀ t < j, ∀ u <⁺ K, !exponentialDef (k * t) u →
        ∃ r <⁺ c, ∃ s <⁺ c, !slotFormula r c u S ∧ !slotFormula s c (u * S) S ∧
          !δ k S K h a t r s) ∧ !slotFormula y c w S”

theorem block_bounded {δ : ArithmeticSemiformula ℕ 8}
    (hd : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 δ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (blockFormula δ) := by
  simp [blockFormula, slotFormula, hd]

lemma eval_blockFormula (δ : ArithmeticSemiformula ℕ 8) (v : Fin 8 → V) (e : ℕ → V) :
    (blockFormula δ).Eval v e ↔
      Block (fun t r s => δ.Eval ![v 0, v 1, v 2, v 3, v 4, t, r, s] e)
        (v 0) (v 1) (v 2) 0 (v 5) (v 6) (v 7) := by
  have bound : ∀ c u S : V, c / u % S ≤ c :=
    fun c u S => (mod_le (c / u) S).trans (div_le c u)
  simp [blockFormula, Block, BlockRun, eval_slotFormula, Semiformula.eval_substs,
    Matrix.comp_vecCons'', eq_comm (a := v 6), eq_comm (a := v 7), bound]

def basicStep (φ : ArithmeticSemiformula ℕ 3) : ArithmeticSemiformula ℕ 8 :=
  “k S K h a t r s. !φ (a + t) r s”

def jumpFormula (I : ArithmeticSemiformula ℕ 8) (d : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “k S K h a t r s. !I k S K h (a + !(powerTerm d) h * t) (!(powerTerm d) h) r s”

def joinFormula (I : ArithmeticSemiformula ℕ 8) (d : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “k S K h a j x y. ∃ q <⁺ j, ∃ r <⁺ j, !divDef q j (!(powerTerm d) h) ∧
    !remDef r j (!(powerTerm d) h) ∧ ∃ v < S,
      !(blockFormula (jumpFormula I d)) k S K h a q x v ∧
      !I k S K h (a + !(powerTerm d) h * q) r v y”

theorem join_bounded {I : ArithmeticSemiformula ℕ 8}
    (hi : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 I) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (joinFormula I d) := by
  have hj : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (jumpFormula I d) := by simp [jumpFormula, hi]
  simp [joinFormula, hi, block_bounded hj]

def iterationFormula (φ : ArithmeticSemiformula ℕ 3) : ℕ → ArithmeticSemiformula ℕ 8
  | 0 => blockFormula (basicStep φ)
  | d + 1 => joinFormula (iterationFormula φ d) (d + 1)

theorem iteration_bounded {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (iterationFormula φ d) := by
  induction d with
  | zero =>
    rw [iterationFormula]
    apply block_bounded
    simp [basicStep, hφ]
  | succ d ih =>
    rw [iterationFormula]
    exact join_bounded ih _

/-- Evaluation is uniform in the widths, sizes, initial time and state. -/
theorem eval_iterationFormula (φ : ArithmeticSemiformula ℕ 3) (d : ℕ)
    (v : Fin 8 → V) (e : ℕ → V) :
    (iterationFormula φ d).Eval v e ↔
      iterGraph (fun t x y => φ.Eval ![t, x, y] e)
        (v 0) (v 1) (v 2) (v 3) d (v 4) (v 5) (v 6) (v 7) := by
  induction d generalizing v with
  | zero =>
    rw [iterationFormula, iterGraph, eval_blockFormula]
    simp [basicStep, Block, BlockRun, Semiformula.eval_substs]
  | succ d ih =>
    rw [iterationFormula, iterGraph]
    simp [joinFormula, ComposeBlocks, Boundary, eval_blockFormula, jumpFormula,
      Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', ih]
    rfl

end FFL.FirstOrder.Arithmetic.BoundedPrimes
