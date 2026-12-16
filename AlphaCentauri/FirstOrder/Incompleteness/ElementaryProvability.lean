module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.D3
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.ElementaryProvable

/-! # Provability over `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.ElementaryArithmetic

open EA EA.Bootstrapping EA.Bootstrapping.Arithmetic

section matrix

variable {T : ArithmeticTheory} [T.Δ₁]
  [∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔], LocallyDelta0Axioms T V]
  (θ : ℬ[<, ℒₒᵣ].Semisentence 2)
  (hθ : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (x : V),
    (∃ y, θ.val.Evalb ![y, x]) ↔ Provable T x)

include hθ in
lemma models_provable_iff {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
    (σ : ArithmeticSentence) :
    V ⊧/![] ((∃¹ θ.val : ArithmeticSemisentence 1)/[⌜σ⌝]) ↔ Provable T ((⌜σ⌝ : ℕ) : V) := by
  rw [← hθ V]
  simp only [Semiformula.eval_rew, Function.comp_def]
  simp [val_quote_eq_natCast, Matrix.constant_eq_singleton]

include hθ in
theorem provable_sigma1_complete_of_matrix [𝗣𝗔⁻ ⪯ T] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ) :
    𝗘𝗔 ⊢ σ 🡒 (∃¹ θ.val : ArithmeticSemisentence 1)/[⌜σ⌝] :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    apply Semantics.Imp.models_imply.mpr
    intro h
    rw [models_iff]
    apply (models_provable_iff θ hθ σ).mpr
    have := sigma1_complete_of_prenexHierarchy (T := T) hσ (v := ![])
      (by simpa [models_iff] using h)
    rwa [substNumerals, EA.matrixToVec_nil,
      subst_eq_self (by simpa using isSemiformula_natCast_quote (V := V) σ) (by simp) (by simp)]
      at this

end matrix

open Theory.ElementaryPresented

variable {T : ArithmeticTheory} [T.ElementaryPresented]

/-- Provable `𝚺₁`-completeness over `𝗘𝗔`.
- [AB05, Proposition 16 (i)] -/
theorem provable_sigma1_complete [𝗣𝗔⁻ ⪯ T] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ) : 𝗘𝗔 ⊢ σ 🡒 T.elementaryProvable.val/[⌜σ⌝] :=
  letI := toΔ₁ T
  haveI := fun V [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] ↦ locallyDelta0Axioms T (V := V)
  provable_sigma1_complete_of_matrix _ (exists_elementaryProvableMatrix_iff_provable T) hσ

end FFL.FirstOrder.Arithmetic.ElementaryArithmetic
