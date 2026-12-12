module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.Interpretability
/-!
# `𝗥₀` is not finitely axiomatizable
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

namespace R0

/--
`𝗥₀` has no finite models.
- [Hor11, §3, Proposition 3.2]
-/
lemma not_hasFiniteModel : ¬(𝗥₀ : ArithmeticTheory).HasFiniteModel := by
  intro h
  obtain ⟨V, _, _, _, _, hV⟩ := h.exists_eq
  apply not_injective_infinite_finite fun n : ℕ ↦ (Semiterm.Operator.numeral ℒₒᵣ n).val (M := V) ![]
  intro n m hnm
  by_contra h
  have : 𝗥₀ ⊢ “↑n ≠ ↑m” := complete.{0} _ _ fun W _ _ ↦ by
    simpa [models_iff] using numeral_ne_numeral_of_ne (M := W) h
  simpa [models_iff, hnm] using models_of_provable hV this

/--
`𝗥₀` is not finitely axiomatizable.
- [Hor11, §3, Proposition 3.2]
-/
theorem not_finiteAxiomatizable : ¬FiniteAxiomatizable (𝗥₀ : ArithmeticTheory) :=
  locallyFinitelySatisfiable.not_finiteAxiomatizable not_hasFiniteModel

end R0

end FFL.FirstOrder.Arithmetic
