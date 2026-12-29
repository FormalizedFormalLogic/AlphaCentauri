module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-!
# Computability of operations and predicates on formulas

Substitution of a numeral, equivalence of two formulas, and membership in the prenex hierarchy.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Sentence

open Arithmetic Bootstrapping Bootstrapping.Arithmetic

lemma computable₂_subst_numeral_params {k : ℕ} :
    Computable₂ fun (σ : ArithmeticSemisentence (k + 1)) (x : ℕ) ↦
      ((Rew.subst (↑x :> fun i ↦ #i)) ▹ σ : ArithmeticSemisentence k) := by
  apply computable₂_iff_sigma1_simulate (f := substNumeralParams k)
    ssnumParams.defined.to_definable
  intro σ x
  have h : (matrixToVec fun i : Fin k ↦ (qqBvar i : ℕ)) = SemitermVec.val fun i ↦
      (⌜(Rew.emb (#i : ArithmeticSemiterm Empty k) : ArithmeticSemiterm ℕ k)⌝ :
        Bootstrapping.Semiterm ℕ ℒₒᵣ k) := by
    congr
    funext i
    simp
  simp [substNumeralParams, ← Sentence.quote_eq_encode_nat, Sentence.quote_def,
    Semiformula.quote_def, Rewriting.emb_subst_eq_subst_emb, Matrix.vecHead, h]
  rfl

lemma computable₂_subst_numeral :
    Computable₂ fun (σ : ArithmeticSemisentence 1) (x : ℕ) ↦ (σ/[x] : ArithmeticSentence) :=
  computable₂_subst_numeral_params.of_eq <| by simp [Matrix.empty_eq]

lemma computable₂_all_iff : Computable₂ fun φ ψ : ArithmeticSemisentence 1 ↦
    (“∀ x, !φ x ↔ !ψ x” : ArithmeticSentence) := by
  apply computable₂_iff_sigma1_simulate
    (f := fun x y ↦ ^∀ (imp ℒₒᵣ x y ^⋏ imp ℒₒᵣ y x)) (by definability)
  intro φ ψ
  simp [← Sentence.quote_eq_encode_nat, Sentence.quote_def, Semiformula.quote_def,
    LogicalConnective.iff]

lemma computablePred_prenexHierarchy (Γ : Polarity) (s : ℕ) {n : ℕ} :
    ComputablePred fun φ : ArithmeticSemisentence n ↦ ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s φ := by
  have h : ComputablePred (IsPrenexHierarchy (V := ℕ) Γ s) :=
    computablePred_iff_delta1.mpr inferInstance
  obtain ⟨_, h⟩ := h
  apply (h.comp .encode).computablePred.of_eq
  intro φ
  rw [← Sentence.quote_eq_encode_nat]
  exact isPrenexHierarchy_quote_iff φ

end FFL.FirstOrder.Sentence
