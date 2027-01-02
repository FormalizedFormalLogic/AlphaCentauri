module

public import Foundation.FirstOrder.Incompleteness.Reflexive
public import Foundation.FirstOrder.Incompleteness.Definability
public import AlphaCentauri.FirstOrder.Axiomatizability
public import AlphaCentauri.FirstOrder.Arithmetic.Schemata
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Soundness
/-!
# Reflexivity of `𝗣𝗔`

Reflexivity of `𝗣𝗔` and the failure of finite axiomatizability of its extensions.
-/

@[expose] public section

open FFL.Entailment

namespace FFL.FirstOrder

namespace Arithmetic

variable {T : ArithmeticTheory}

open Bootstrapping in
/-- In a model of `𝗣𝗔`, a finite set of true sentences is consistent.
- [HP98, Corollary I.4.34] -/
private lemma Peano.consistent_of_models {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (U : ArithmeticTheory) (hU : U.Finite) (h : ∀ σ ∈ U, V↓[ℒₒᵣ] ⊧ σ) :
    let _ : U.Presentation 𝚺 1 := Theory.Presentation.ofFinite U hU
    U.Consistent V := by
  intro _ hp
  let l := hU.toFinset.toList
  have hl : ∀ σ ∈ l, V↓[ℒₒᵣ] ⊧ σ := by simpa [l] using h
  have hd := Derivation.provable_deduction (V := V) l hp
  let N := hU.toFinset.sup fun σ : ArithmeticSentence ↦ σ.complexity
  have hN : ∀ σ ∈ l, σ.complexity ≤ N := fun σ hσ ↦
    Finset.le_sup (f := fun σ : ArithmeticSentence ↦ σ.complexity) (by simpa [l] using hσ)
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(N + 1) := ModelsTheory.of_provably_subtheory V _ 𝗣𝗔 inferInstance
  obtain ⟨σ, hσ, hmodel⟩ := hd.exists_models (N := N) fun r hr ↦ by
    rcases mem_bitInsert_iff.mp hr with rfl | hr
    · exact ⟨⊥, by simp, rfl⟩
    · obtain ⟨φ, hφ, rfl⟩ := LK2.Derivation.Sequent.mem_quote_iff'.mp hr
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hφ
      exact ⟨∼τ, by simpa using hN τ (List.mem_toFinset.mp hτ), by simp [Sentence.quote_def]⟩
  have hσ' := LK2.Derivation.Sequent.mem_quote_iff.mp (by simpa [Sentence.quote_def] using hσ :
    (⌜(σ : Proposition ℒₒᵣ)⌝ : V) ∈
      (⌜insert (⊥ : Proposition ℒₒᵣ) (Derivation.negatedAxioms l)⌝ : V))
  rcases Finset.mem_insert.mp hσ' with hσ' | hσ'
  · obtain rfl : σ = ⊥ := by simpa using hσ'
    simp at hmodel
  · obtain ⟨τ, hτ, hτσ⟩ := Finset.mem_image.mp hσ'
    obtain rfl : σ = ∼τ := Rewriting.emb_injective (by simpa using hτσ.symm)
    simp [hl τ (List.mem_toFinset.mp hτ)] at hmodel

/-- `𝗣𝗔` is essentially reflexive.
- [Lin97, Corollary 1.8]
- [HP98, Theorem III.2.35] -/
theorem Peano.essentiallyReflexive : 𝗣𝗔.EssentiallyReflexive := by
  intro U hPA W hW hfin
  let _ : W.Presentation 𝚺 1 := Theory.Presentation.ofFinite W hfin
  have : 𝗣𝗔 ⪯ U := WeakerThan.ofSubset hPA
  apply Arithmetic.complete.{0} U _
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := ModelsTheory.of_provably_subtheory V 𝗣𝗔 U inferInstance
  exact (Bootstrapping.consistent.defined W).mpr <|
    Peano.consistent_of_models (V := V) W hfin fun σ hσ ↦ Theory.models V U (hW hσ)

/-- `𝗣𝗔` is reflexive.
- [Lin97, Corollary 1.8]
- [HP98, Theorem III.2.35] -/
theorem Peano.reflexive : 𝗣𝗔.Reflexive := Peano.essentiallyReflexive.reflexive

/-- Every extension of `𝗣𝗔` is reflexive. -/
lemma reflexive_of_Peano_le [𝗣𝗔 ⪯ T] : T.Reflexive := by
  intro W hW hfin
  have h : 𝗣𝗔 ∪ T ⪯ T := WeakerThan.ofAxm! <| by
    rintro σ (hσ | hσ)
    · exact ‹𝗣𝗔 ⪯ T›.wk <| by_axm hσ
    · exact by_axm hσ
  exact h.pbl <| Peano.essentiallyReflexive _ Set.subset_union_left W
    (hW.trans Set.subset_union_right) hfin

/-- `𝗣𝗔` is not finitely axiomatizable.
- [Lin97, Corollary 2.1]
- [HP98, Corollary III.2.24] -/
theorem Peano.not_finiteAxiomatizable : ¬FiniteAxiomatizable 𝗣𝗔 :=
  not_finiteAxiomatizable_of_reflexive Peano.reflexive

/-- Every consistent extension of `𝗣𝗔` is not finitely axiomatizable.
- [Lin97, Corollary 2.1] -/
theorem not_finiteAxiomatizable_of_Peano_le [𝗣𝗔 ⪯ T] [Consistent T] : ¬FiniteAxiomatizable T := by
  have : 𝗜𝚺₁ ⪯ T := WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔) inferInstance
  exact not_finiteAxiomatizable_of_reflexive reflexive_of_Peano_le

end Arithmetic
end FFL.FirstOrder
