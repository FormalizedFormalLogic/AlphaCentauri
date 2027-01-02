module

public import AlphaCentauri.FirstOrder.Incompleteness.FefermanProvability
public import AlphaCentauri.FirstOrder.Syntax.Classical.BoundingHierarchy
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# Niebergall arithmetic

A consistent extension of `𝗣𝗔` that proves its own consistency.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Niebergall

open FFL.Entailment Bootstrapping

/-- The representation of `paTruePi1`: `x` is an axiom of `𝗣𝗔` or a true `𝚷₁`-sentence.
- [Nie05, §2.1] -/
noncomputable def paTruePi1Representation : ArithmeticSemisentence 1 :=
  “x. !(Theory.Presentation.prenex (𝗣𝗔 : ArithmeticTheory)).val x ∨
    !(isSentence ℒₒᵣ).sigma x ∧ !(partialTrue 𝚷 0).val x”

/-- `𝗣𝗔` together with the true `𝚷₁`-sentences.
- [Nie05, §2.1] -/
def paTruePi1 : ArithmeticTheory := 𝗣𝗔 ∪ ℬ[<, ℒₒᵣ].trueSentencesOn 𝚷 1 ℕ

/-- `𝗣𝗔` together with the consistency of `paTruePi1`.
- [Nie05, §2.1] -/
noncomputable def paConTruePi1 : ArithmeticTheory := 𝗣𝗔 ∪ {fefermanCon paTruePi1Representation}

/-- The representation of `paConTruePi1`: `x` is an axiom of `𝗣𝗔` or the sentence
`fefermanCon paTruePi1Representation`.
- [Nie05, §2.1] -/
noncomputable def paConTruePi1Representation : ArithmeticSemisentence 1 :=
  “x. !(Theory.Presentation.prenex (𝗣𝗔 : ArithmeticTheory)).val x ∨
    x = !!⌜fefermanCon paTruePi1Representation⌝”

/-- Niebergall arithmetic: the intersection of the theories `paTruePi1` and `paConTruePi1`.
- [Nie05, §2.2, Example 1] -/
noncomputable def NiebergallArithmetic : ArithmeticTheory :=
  Entailment.theory paTruePi1 ∩ Entailment.theory paConTruePi1

@[inherit_doc]
notation "𝗡𝗶𝗲" => NiebergallArithmetic

/-- The representation of `𝗡𝗶𝗲`: `x` is provable from both `paTruePi1Representation` and
`paConTruePi1Representation`.
- [Nie05, §2.2] -/
noncomputable def niebergallRepresentation : ArithmeticSemisentence 1 :=
  fefermanProvable paTruePi1Representation ⋏ fefermanProvable paConTruePi1Representation

variable {σ : ArithmeticSentence}

private lemma models_prenex_peano_iff :
    ℕ ⊧/![⌜σ⌝] (Theory.Presentation.prenex (𝗣𝗔 : ArithmeticTheory)).val ↔ σ ∈ 𝗣𝗔 := by
  change (⌜σ⌝ : ℕ) ∈ (𝗣𝗔 : ArithmeticTheory).axiomClass ↔ _
  exact Theory.quote_mem_axiomClass_iff

@[simp]
lemma models_paTruePi1Representation_iff :
    ℕ ⊧/![⌜σ⌝] paTruePi1Representation ↔ σ ∈ paTruePi1 := by
  have h : PartialTrue 𝚷 1 (⌜σ⌝ : ℕ) ↔ σ ∈ ℬ[<, ℒₒᵣ].trueSentencesOn 𝚷 1 ℕ := by
    constructor
    · intro h
      have hσ : IsPrenexHierarchy 𝚷 1 (⌜σ⌝ : ℕ) := by
        obtain ⟨θ, -, hσ, hθ⟩ := h
        apply isPrenexHierarchy_iff_exists_qqToPrenex.mpr
        exact ⟨θ, hσ, not_imp_not.mp not_prenexSatisfied_of_not_isBounded hθ⟩
      obtain ⟨φ, rfl⟩ := (isPrenexHierarchy_quote_iff σ).mp hσ
      exact ⟨φ.val_prenexHierarchy, (partialTrue_quote_iff φ).mp h⟩
    · rintro ⟨⟨φ, rfl⟩, h⟩
      exact (partialTrue_quote_iff φ).mpr h
  simp [paTruePi1Representation, paTruePi1, (PartialTrue.pi_defined 0).df, h,
    models_prenex_peano_iff, -Bounding.Prenex.val_sigmaInv]

@[simp]
lemma models_paConTruePi1Representation_iff :
    ℕ ⊧/![⌜σ⌝] paConTruePi1Representation ↔ σ ∈ paConTruePi1 := by
  simp [paConTruePi1Representation, paConTruePi1, or_comm, models_prenex_peano_iff,
    -Bounding.Prenex.val_sigmaInv]

@[simp]
lemma models_niebergallRepresentation_iff : ℕ ⊧/![⌜σ⌝] niebergallRepresentation ↔ σ ∈ 𝗡𝗶𝗲 := by
  simp [niebergallRepresentation, FefermanProvable.standard_iff, NiebergallArithmetic,
    Entailment.theory]

instance : 𝗣𝗔 ⪯ paTruePi1 := WeakerThan.ofSubset Set.subset_union_left

instance : 𝗣𝗔 ⪯ paConTruePi1 := WeakerThan.ofSubset Set.subset_union_left

instance models_paTruePi1 : ℕ↓[ℒₒᵣ] ⊧* paTruePi1 :=
  Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, inferInstance⟩

instance models_paConTruePi1 : ℕ↓[ℒₒᵣ] ⊧* paConTruePi1 := by
  have : Entailment.Consistent paTruePi1 := consistent_of_model _ ℕ
  apply Semantics.ModelsSet.union_iff.mpr
  constructor
  · infer_instance
  · simp [FefermanProvable.standard_iff, -models_iff]

/-- `paTruePi1` proves every true sentence in `Hierarchy 𝚷 1`. -/
lemma paTruePi1_provable_of_hierarchy (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 σ) (h : ℕ↓[ℒₒᵣ] ⊧ σ) :
    paTruePi1 ⊢ σ := by
  have hPA : 𝗣𝗔 ⊢ σ 🡘 hσ.prenex.val := hσ.provable_prenex 𝗣𝗔
  have h₁ : paTruePi1 ⊢ σ 🡘 hσ.prenex.val := WeakerThan.pbl hPA
  have h₂ : paTruePi1 ⊢ hσ.prenex.val := by
    apply by_axm
    exact Or.inr ⟨hσ.prenex.val_prenexHierarchy,
      (by simpa using models_of_provable (M := ℕ) inferInstance hPA : _ ↔ _).mp h⟩
  cl_prover [h₁, h₂]

/-- - [Nie05, §2.1] -/
lemma paTruePi1_proves_con : paTruePi1 ⊢ fefermanCon paConTruePi1Representation := by
  apply paTruePi1_provable_of_hierarchy
  · apply hierarchy_fefermanCon (m := 0)
    have : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (Theory.Presentation.prenex (𝗣𝗔 : ArithmeticTheory)).val :=
      Bounding.Prenex.val_hierarchy
    simp [paConTruePi1Representation, this, -Bounding.Prenex.val_sigmaInv]
  · have : Entailment.Consistent paConTruePi1 := consistent_of_model _ ℕ
    simp [FefermanProvable.standard_iff, -models_iff]

/-- - [Nie05, §2.1] -/
lemma paConTruePi1_proves_con : paConTruePi1 ⊢ fefermanCon paTruePi1Representation :=
  by_axm <| Or.inr rfl

/-- Niebergall arithmetic proves its own consistency.
- [Nie05, §2.2, Example 1] -/
theorem niebergallArithmetic_proves_con : 𝗡𝗶𝗲 ⊢ fefermanCon niebergallRepresentation := by
  have h : 𝗣𝗔 ⊢ fefermanCon paTruePi1Representation ⋎ fefermanCon paConTruePi1Representation 🡘
      fefermanCon niebergallRepresentation := provable_fefermanCon_and_iff _ _
  have hS : paTruePi1 ⊢ fefermanCon niebergallRepresentation := by
    have h₁ : paTruePi1 ⊢ _ := WeakerThan.pbl h
    have h₂ := paTruePi1_proves_con
    cl_prover [h₁, h₂]
  have hT : paConTruePi1 ⊢ fefermanCon niebergallRepresentation := by
    have h₁ : paConTruePi1 ⊢ _ := WeakerThan.pbl h
    have h₂ := paConTruePi1_proves_con
    cl_prover [h₁, h₂]
  exact by_axm (And.intro hS hT)

lemma niebergallArithmetic_consistent : Entailment.Consistent 𝗡𝗶𝗲 := by
  have h : Entailment.Consistent paTruePi1 := consistent_of_model _ ℕ
  have : 𝗡𝗶𝗲 ⪯ paTruePi1 := WeakerThan.ofAxm! And.left
  exact h.of_le this

end FFL.FirstOrder.Arithmetic.Niebergall
