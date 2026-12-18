module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import Foundation.FirstOrder.Arithmetic.R0.Undecidability
public import Foundation.FirstOrder.Arithmetic.Q.Basic
public import Foundation.FirstOrder.LK.FiniteModel
/-!
# Robinson's arithmetic `𝗤`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

namespace RobinsonQ

noncomputable instance delta1 : 𝗤.Δ₁ := Theory.Δ₁.ofFinite _ finite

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

/--
`𝗤` is essentially undecidable.
- [Sve08, §2]
-/
instance : Entailment.EssentiallyUndecidable 𝗤 fun _ ↦ True := .of_weakerThan 𝗥₀ 𝗤

end FFL.FirstOrder.Arithmetic
