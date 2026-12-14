import BoundedPrimes.IterationFormula
import BoundedPrimes.Schema

/-!
First-order statement of the short iteration theorem of §1.1. Here d is a
standard number used to construct the formula, outside the arithmetic theory.
The two displayed powers in the hypotheses are supplied by their graphs.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma bounded_unique_iff (S : V) (P : V → Prop) :
    (∃! y, y < S ∧ P y) ↔ (∃ y < S, P y ∧ ∀ z < S, P z → z = y) := by
  constructor
  · rintro ⟨y, ⟨hy, h⟩, hu⟩
    exact ⟨y, hy, h, fun z hz hp => hu z ⟨hz, hp⟩⟩
  · rintro ⟨y, hy, h, hu⟩
    exact ⟨y, ⟨hy, h⟩, fun z hz => hu z hz.1 hz.2⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma iteration_iff (R : V → V → V → Prop) (S n : V) (I : V → V → V → V → Prop) :
    Iteration R S n I ↔
      (∀ a, ∀ j ≤ n, ∀ x < S, ∃! y, y < S ∧ I a j x y) ∧
      (∀ a, ∀ x < S, I a 0 x x) ∧
      (∀ a, ∀ j < n, ∀ x < S, ∀ y < S, ∀ z < S,
        I a j x y → R (a + j) y z → I a (j + 1) x z) :=
  ⟨fun h => ⟨h.total, h.zero, h.step⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

def iterationSpec (φ : ArithmeticSemiformula ℕ 3) (I : ArithmeticSemiformula ℕ 8)
    (d : ℕ) : ArithmeticFormula ℕ :=
  “∀ k, ∀ S, ∀ K, ∀ h,
    0 < h → !exponentialDef k S → !exponentialDef (k * h) K →
    (∀ t, ∀ x < S, ∃ y < S, !φ t x y ∧ ∀ z < S, !φ t x z → z = y) →
    (∀ a, ∀ j <⁺ (!(powerTerm (d + 1)) h), ∀ x < S, ∃ y < S,
      !I k S K h a j x y ∧ ∀ z < S, !I k S K h a j x z → z = y) ∧
    (∀ a, ∀ x < S, !I k S K h a 0 x x) ∧
    (∀ a, ∀ j < (!(powerTerm (d + 1)) h), ∀ x < S, ∀ y < S, ∀ z < S,
      !I k S K h a j x y → !φ (a + j) y z → !I k S K h a (j + 1) x z)”

def iterationSentence (φ : ArithmeticSemiformula ℕ 3) (d : ℕ) : ArithmeticSentence :=
  .univCl (iterationSpec φ (iterationFormula φ d) d)

theorem models_iterationSentence_iff (φ : ArithmeticSemiformula ℕ 3) (d : ℕ) :
    V↓[ℒₒᵣ] ⊧ iterationSentence φ d ↔ ∀ (e : ℕ → V) (k S K h : V),
      0 < h → Exponential k S → Exponential (k * h) K →
      Transition (fun t x y => φ.Eval ![t, x, y] e) S →
      Iteration (fun t x y => φ.Eval ![t, x, y] e) S (h ^ (d + 1))
        (iterGraph (fun t x y => φ.Eval ![t, x, y] e) k S K h d) := by
  simp [models_iff, Semiformula.eval_univCl, iterationSentence, iterationSpec,
    Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', eval_iterationFormula,
    iteration_iff, Transition, bounded_unique_iff]

theorem iteration_provable {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚺₀ ⊢ iterationSentence φ d := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_iterationSentence_iff φ d).mpr
  intro e k S K h hh hs hK ht
  have := graph_definable hφ e
  exact short_iteration ht hh hs hK d

/-- Uniform short iteration for a bounded, time-dependent transition. -/
theorem iteration_idelta0 {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚫₀ ⊢ iterationSentence φ d :=
  (idelta0_iff_isigma0 _).mpr (iteration_provable hφ d)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
