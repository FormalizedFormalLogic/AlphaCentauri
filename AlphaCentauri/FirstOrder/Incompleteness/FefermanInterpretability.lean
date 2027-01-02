module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DefinableAxiomsCompletion
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Completion
public import AlphaCentauri.FirstOrder.Incompleteness.FefermanProvability

/-!
# Interpretation from a consistency statement of an arbitrary formula

- [Lin97]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping FFL.Entailment

lemma fefermanProvable_iff_derivableFrom {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {τ : ArithmeticSemisentence 1} {φ : V} :
    FefermanProvable τ φ ↔ DerivableFrom (∅ : ArithmeticTheory) (fun a ↦ V ⊧/![a] τ) {φ} := by
  simp [FefermanProvable, DerivableFrom]

/-- An extension `T` of `𝗣𝗔` interprets `S` if it proves the consistency of the sentences
satisfying `τ`, where `τ` numerates in `T` a set that contains `S`.
- [Lin97, Theorem 6.4] -/
theorem interpretable_of_provable_fefermanCon {T S : ArithmeticTheory} [𝗣𝗔 ⪯ T] [𝗘𝗤 ℒₒᵣ ⪯ S]
    {τ : ArithmeticSemisentence 1} (hτ : ∀ σ ∈ S, T ⊢ τ/[⌜σ⌝]) (h : T ⊢ fefermanCon τ) :
    T ⊳ S := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔).trans inferInstance
  constructor
  apply Completion.interpretation.{0} (U := (∅ : ArithmeticTheory))
    (η := completionDef (∅ : ArithmeticTheory) τ)
  intro V _ _ hT
  obtain ⟨C, hC, hτC⟩ := exists_completion_of_not_derivableFrom (T := (∅ : ArithmeticTheory))
    (A := fun a : V ↦ V ⊧/![a] τ) (α := τ)
    (hA := .mk fun v ↦ by simp [← Matrix.fun_eq_vec_one]) fun hd ↦
      models_fefermanCon_iff.mp (models_of_provable hT h) <|
        fefermanProvable_iff_derivableFrom.mpr <| hd.mono (by simp)
  use C, hC
  intro σ hσ
  exact hτC ⌜σ⌝ (by simp) (by simpa [models_iff] using models_of_provable hT (hτ σ hσ))

end FFL.FirstOrder.Arithmetic
