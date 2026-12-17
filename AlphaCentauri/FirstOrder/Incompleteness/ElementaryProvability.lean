module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.D3
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.ElementaryProvable

/-! # Provability over `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.ElementaryArithmetic

open EA EA.Bootstrapping EA.Bootstrapping.Arithmetic Theory.ElementaryPresented

attribute [local instance] toΔ₁ locallyDelta0Axioms

variable {T : ArithmeticTheory} [T.ElementaryPresented]

/-- Provable `𝚺₁`-completeness over `𝗘𝗔`.
- [AB05, Proposition 16 (i)] -/
theorem provable_sigma1_complete [𝗣𝗔⁻ ⪯ T] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ) : 𝗘𝗔 ⊢ σ 🡒 T.elementaryProvable.val/[⌜σ⌝] :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    apply Semantics.Imp.models_imply.mpr
    intro h
    suffices Provable T ((⌜σ⌝ : ℕ) : V) by
      rw [← exists_elementaryProvableMatrix_iff_provable T V] at this
      rw [models_iff, Theory.elementaryProvable_val]
      simp only [Semiformula.eval_rew, Function.comp_def]
      simpa [val_quote_eq_natCast, Matrix.constant_eq_singleton] using this
    have := sigma1_complete_of_prenexHierarchy (T := T) hσ (v := ![])
      (by simpa [models_iff] using h)
    rwa [substNumerals, EA.matrixToVec_nil,
      subst_eq_self (by simpa using isSemiformula_natCast_quote (V := V) σ) (by simp) (by simp)]
      at this

end FFL.FirstOrder.Arithmetic.ElementaryArithmetic
