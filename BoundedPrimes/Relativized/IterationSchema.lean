import BoundedPrimes.Relativized.Iteration
import BoundedPrimes.Relativized.Schema
import BoundedPrimes.IterationSchema

/-!
The syntactic transformation for a three-place oracle transition.
The output predicate is uniform in k, S, K, h, start time, number of
steps, input and output. Depth d is an external natural number.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

private theorem lifted_graph {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

def slotFormula : Semiformula lang ℕ 4 :=
  “y c u S. ∃ q <⁺ c, !(Semiformula.lMap embed divDef.val) q c u ∧ !(Semiformula.lMap embed remDef.val) y q S”

lemma eval_slotFormula (v : Fin 4 → V) (e : ℕ → V) :
    slotFormula.Eval v e ↔ v 0 = v 1 / v 2 % v 3 := by
  simp [slotFormula, eval_embed, Semiformula.eval_substs, lt_succ_iff_le]

def blockFormula (δ : Semiformula lang ℕ 8) : Semiformula lang ℕ 8 :=
  “k S K h a j x y. ∃ w <⁺ K, !(Semiformula.lMap embed exponentialDef.val) (k * j) w ∧
    ∃ c < w * S, (!(Semiformula.lMap embed remDef.val) x c S ∧
      ∀ t < j, ∀ u <⁺ K, !(Semiformula.lMap embed exponentialDef.val) (k * t) u →
        ∃ r <⁺ c, ∃ s <⁺ c, !slotFormula r c u S ∧ !slotFormula s c (u * S) S ∧
          !δ k S K h a t r s) ∧ !slotFormula y c w S”

theorem block_bounded {δ : Semiformula lang ℕ 8}
    (hd : ℬ[<, lang].Hierarchy 𝚺 0 δ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (blockFormula δ) := by
  simp [blockFormula, slotFormula, hd, lifted_graph, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

lemma eval_blockFormula (δ : Semiformula lang ℕ 8) (v : Fin 8 → V) (e : ℕ → V) :
    (blockFormula δ).Eval v e ↔
      Block (fun t r s => δ.Eval ![v 0, v 1, v 2, v 3, v 4, t, r, s] e)
        (v 0) (v 1) (v 2) 0 (v 5) (v 6) (v 7) := by
  have bound : ∀ c u S : V, c / u % S ≤ c :=
    fun c u S => (mod_le (c / u) S).trans (div_le c u)
  simp [blockFormula, eval_embed, lt_succ_iff_le, Block, BlockRun, eval_slotFormula, Semiformula.eval_substs,
    Matrix.comp_vecCons'', eq_comm (a := v 6), eq_comm (a := v 7), bound]

def basicStep (φ : Semiformula lang ℕ 3) : Semiformula lang ℕ 8 :=
  “k S K h a t r s. !φ (a + t) r s”

def jumpFormula (I : Semiformula lang ℕ 8) (d : ℕ) : Semiformula lang ℕ 8 :=
  “k S K h a t r s. !I k S K h (a + !((powerTerm d).lMap embed) h * t) (!((powerTerm d).lMap embed) h) r s”

def joinFormula (I : Semiformula lang ℕ 8) (d : ℕ) : Semiformula lang ℕ 8 :=
  “k S K h a j x y. ∃ q <⁺ j, ∃ r <⁺ j, !(Semiformula.lMap embed divDef.val) q j (!((powerTerm d).lMap embed) h) ∧
    !(Semiformula.lMap embed remDef.val) r j (!((powerTerm d).lMap embed) h) ∧ ∃ v < S,
      !(blockFormula (jumpFormula I d)) k S K h a q x v ∧
      !I k S K h (a + !((powerTerm d).lMap embed) h * q) r v y”

theorem join_bounded {I : Semiformula lang ℕ 8}
    (hi : ℬ[<, lang].Hierarchy 𝚺 0 I) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (joinFormula I d) := by
  have hj : ℬ[<, lang].Hierarchy 𝚺 0 (jumpFormula I d) := by simp [jumpFormula, hi]
  simp [joinFormula, lifted_graph, hi, block_bounded hj]

def iterationFormula (φ : Semiformula lang ℕ 3) : ℕ → Semiformula lang ℕ 8
  | 0 => blockFormula (basicStep φ)
  | d + 1 => joinFormula (iterationFormula φ d) (d + 1)

theorem iteration_bounded {φ : Semiformula lang ℕ 3}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (iterationFormula φ d) := by
  induction d with
  | zero =>
    rw [iterationFormula]
    apply block_bounded
    simp [basicStep, hφ]
  | succ d ih =>
    rw [iterationFormula]
    exact join_bounded ih _

/-- Evaluation is uniform in the widths, sizes, initial time and state. -/
theorem eval_iterationFormula (φ : Semiformula lang ℕ 3) (d : ℕ)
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
    simp [joinFormula, eval_embed, val_embed, lt_succ_iff_le, ComposeBlocks, Boundary, eval_blockFormula, jumpFormula,
      Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', ih]
    rfl


def iterationSpec (φ : Semiformula lang ℕ 3) (I : Semiformula lang ℕ 8)
    (d : ℕ) : Formula lang ℕ :=
  “∀ k, ∀ S, ∀ K, ∀ h,
    0 < h → !(Semiformula.lMap embed exponentialDef.val) k S → !(Semiformula.lMap embed exponentialDef.val) (k * h) K →
    (∀ t, ∀ x < S, ∃ y < S, !φ t x y ∧ ∀ z < S, !φ t x z → z = y) →
    (∀ a, ∀ j <⁺ (!((powerTerm (d + 1)).lMap embed) h), ∀ x < S, ∃ y < S,
      !I k S K h a j x y ∧ ∀ z < S, !I k S K h a j x z → z = y) ∧
    (∀ a, ∀ x < S, !I k S K h a 0 x x) ∧
    (∀ a, ∀ j < (!((powerTerm (d + 1)).lMap embed) h), ∀ x < S, ∀ y < S, ∀ z < S,
      !I k S K h a j x y → !φ (a + j) y z → !I k S K h a (j + 1) x z)”

def iterationSentence (φ : Semiformula lang ℕ 3) (d : ℕ) : Sentence lang :=
  .univCl (iterationSpec φ (iterationFormula φ d) d)

theorem models_iterationSentence_iff (φ : Semiformula lang ℕ 3) (d : ℕ) :
    V↓[lang] ⊧ iterationSentence φ d ↔ ∀ (e : ℕ → V) (k S K h : V),
      0 < h → Exponential k S → Exponential (k * h) K →
      Transition (fun t x y => φ.Eval ![t, x, y] e) S →
      Iteration (fun t x y => φ.Eval ![t, x, y] e) S (h ^ (d + 1))
        (iterGraph (fun t x y => φ.Eval ![t, x, y] e) k S K h d) := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, iterationSentence, iterationSpec,
    Semiterm.val_substs, val_embed, lt_succ_iff_le, val_powerTerm, Matrix.comp_vecCons'', eval_iterationFormula,
    Semiformula.eval_substs, iteration_iff, Transition, bounded_unique_iff]

theorem iteration_provable {φ : Semiformula lang ℕ 3}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    theory ⊢ iterationSentence φ d := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_iterationSentence_iff φ d).mpr
  intro e k S K h hh hs hK ht
  have := graph_definable hφ e
  exact short_iteration ht hh hs hK d


end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
