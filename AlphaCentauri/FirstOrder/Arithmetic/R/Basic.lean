module

public import Foundation.FirstOrder.Arithmetic.R.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.R0.Basic
/-!
# `𝗥` is not finitely axiomatizable
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

namespace R

/--
`𝗥` is locally finitely satisfiable.
-/
theorem locallyFinitelySatisfiable : (𝗥 : ArithmeticTheory).LocallyFinitelySatisfiable := by
  apply Theory.LocallyFinitelySatisfiable.of_eventually fun N ↦ Fin (N + 1)
  rintro σ (⟨_, hσ⟩ | n)
  · exact R0.eventually_models hσ
  · exact .of_forall fun N ↦ by
      simp [models_iff, Semiformula.Operator.LE.sentence_eq, Semiformula.Operator.val,
        Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.LT.sentence_eq]
      grind

/--
`𝗥` has no finite models.
- [Hor11, §3, Proposition 3.2]
-/
lemma not_hasFiniteModel : ¬(𝗥 : ArithmeticTheory).HasFiniteModel := by
  intro ⟨V, _, _, _, hV⟩
  exact R0.not_hasFiniteModel ⟨V, inferInstance, inferInstance, inferInstance,
    models_theory_iff.mpr fun σ hσ ↦
      models_of_provable hV ((inferInstance : 𝗥₀ ⪯ 𝗥).pbl <| by_axm hσ)⟩

/--
`𝗥` is not finitely axiomatizable.
- [Hor11, §3, Proposition 3.2]
-/
theorem not_finiteAxiomatizable : ¬FiniteAxiomatizable (𝗥 : ArithmeticTheory) :=
  locallyFinitelySatisfiable.not_finiteAxiomatizable not_hasFiniteModel

end R

end FFL.FirstOrder.Arithmetic
