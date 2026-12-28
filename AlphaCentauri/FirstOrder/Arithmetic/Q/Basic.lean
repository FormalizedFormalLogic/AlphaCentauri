module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import Foundation.FirstOrder.Arithmetic.Q.Basic
public import Foundation.FirstOrder.LK.FiniteModel
/-!
# Robinson's arithmetic `𝗤`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

namespace RobinsonQ

noncomputable instance sigma1_presentation : 𝗤.Presentation 𝚺 1 :=
  Theory.Presentation.ofFinite _ finite

/--
`𝗤` has no finite models.
- [Hor11, §3, Proposition 3.2]
-/
lemma not_hasFiniteModel : ¬(𝗤 : ArithmeticTheory).HasFiniteModel := by
  intro h
  obtain ⟨V, _, _, _, _, hV⟩ := h.exists_eq
  apply not_injective_infinite_finite fun n : ℕ ↦ (Semiterm.Operator.numeral ℒₒᵣ n).val (M := V) ![]
  intro n m hnm
  by_contra h
  have : 𝗤 ⊢ “↑n ≠ ↑m” := complete.{0} _ _ fun _ _ _ ↦ by simp [models_iff, h]
  simpa [models_iff, hnm] using models_of_provable hV this

end RobinsonQ

section model

open ORingStructure

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗤]

lemma lt_numeral_or_numeral_lt_add_one (n : ℕ) (x : M) : x < numeral n ∨ numeral n < x + 1 := by
  induction n generalizing x with
  | zero => exact .inr <| Arithmetic.lt_def.mpr ⟨x, by simp⟩
  | succ n ih =>
    have h {a b : M} (hab : a < b) : a + 1 < b + 1 := by
      obtain ⟨c, rfl⟩ := Arithmetic.lt_def.mp hab
      exact Arithmetic.lt_def.mpr ⟨c, Arithmetic.add_succ _ _⟩
    rcases zero_or_succ x with rfl | ⟨y, rfl⟩
    · exact .inl <| numeral_lt_of_lt (n := 0) n.succ_pos
    · rw [← numeral_add_one]
      exact (ih y).imp h h

end model

end FFL.FirstOrder.Arithmetic
