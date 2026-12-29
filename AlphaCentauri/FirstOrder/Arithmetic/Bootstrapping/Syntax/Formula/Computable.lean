module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-!
# Computability of negation and of the substitution of a numeral
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder

open Arithmetic Bootstrapping Bootstrapping.Arithmetic

lemma Semisentence.computable_neg {L : Language} [L.Encodable] [L.LORDefinable] [L.Primcodable]
    {n : ℕ} : Computable fun σ : Semisentence L n ↦ ∼σ :=
  computable_iff_sigma1_simulate (f := neg (V := ℕ) L) (by definability) fun σ ↦ by
    simp [← Sentence.quote_eq_encode_nat, Sentence.quote_def, Semiformula.quote_def]

namespace Sentence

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

end Sentence

end FFL.FirstOrder
