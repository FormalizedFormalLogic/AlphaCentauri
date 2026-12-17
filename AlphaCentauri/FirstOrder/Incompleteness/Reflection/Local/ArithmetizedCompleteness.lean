module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.ArithmetizedCompleteness
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Henkin
public import AlphaCentauri.FirstOrder.Arithmetic.Model.CodedTheory
public import AlphaCentauri.FirstOrder.Incompleteness.Definability
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local

/-!
# Local reflection over `𝗣𝗔` and the arithmetized completeness theorem
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding
open FFL.Entailment ProvabilityAbstraction Bootstrapping

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {Rcl Hcl : ArithmeticSentence → Prop}

lemma models_union_localReflectionOn_of_completion (hneg : ∀ σ, Rcl σ → Hcl (∼σ))
    (C : Completion 𝗣𝗔 M) (hC : ∀ σ, Hcl σ → M↓[ℒₒᵣ] ⊧ σ → C.Model↓[ℒₒᵣ] ⊧ σ) :
    M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∪ 𝗥𝗳𝗻[Rcl] 𝗣𝗔 := by
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · infer_instance
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨σ, hσ, rfl⟩
  apply Semantics.Imp.models_imply.mpr
  intro hpr
  by_contra hn
  have h₁ : M↓[ℒₒᵣ] ⊧ ∼σ := Semantics.Not.models_not.mpr hn
  have h₂ := hC _ (hneg σ hσ) h₁
  have h₃ : (⌜σ⌝ : Bootstrapping.Formula M ℒₒᵣ).val ∈ C :=
    C.mem_of_provable (Semiformula.isSemiformula_zero _)
      (models_standardProvability_iff_provable.mp hpr)
  exact Semantics.Not.models_not.mp h₂ ((C.models_iff σ).mpr h₃)

section disjunction

variable {N : Type} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The coded set of the negations of the sentences in `l`. -/
private noncomputable def negSet (l : List ArithmeticSentence) : N :=
  l.foldr (fun σ s ↦ insert (⌜∼σ⌝ : N) s) ∅

/-- The disjunction of the negations of the sentences in `l`. -/
private abbrev disjNeg (l : List ArithmeticSentence) : ArithmeticSentence :=
  l.foldr (fun σ θ ↦ ∼σ ⋎ θ) ⊥

@[simp]
private lemma mem_negSet {l : List ArithmeticSentence} {y : N} :
    y ∈ (negSet l : N) ↔ ∃ σ ∈ l, y = ⌜∼σ⌝ := by
  induction l with
  | nil => simp [negSet]
  | cons σ l ih =>
    simp only [negSet, List.foldr_cons, mem_bitInsert_iff] at ih ⊢
    grind

private lemma isFormulaSet_negSet (l : List ArithmeticSentence) :
    IsFormulaSet ℒₒᵣ (negSet l : N) := by
  intro y hy
  obtain ⟨σ, -, rfl⟩ := mem_negSet.mp hy
  exact Sentence.quote_isSemiformula₀ _

private lemma derivable_insert_disjNeg (l : List ArithmeticSentence) :
    ∀ s : N, IsFormulaSet ℒₒᵣ s → Derivable 𝗣𝗔 (negSet l ∪ s) →
      Derivable 𝗣𝗔 (insert (⌜disjNeg l⌝ : N) s) := by
  induction l with
  | nil =>
    intro s hs hd
    apply hd.wk (by simp [hs, Sentence.quote_falsum])
    intro y hy
    rcases mem_cup_iff.mp hy with h | h
    · simp [negSet] at h
    · exact mem_bitInsert_iff.mpr (Or.inr h)
  | cons σ l ih =>
    intro s hs hd
    have hσ : IsFormula ℒₒᵣ (⌜∼σ⌝ : N) := Sentence.quote_isSemiformula₀ _
    have e : (⌜disjNeg (σ :: l)⌝ : N) = (⌜∼σ⌝ : N) ^⋎ ⌜disjNeg l⌝ := rfl
    rw [e]
    apply Derivable.or
    apply Derivable.exchange
    apply ih (insert (⌜∼σ⌝ : N) s) (by simp [hσ, hs])
    apply hd.ofSetEq
    intro y
    simp only [mem_cup_iff, mem_bitInsert_iff, mem_negSet, List.mem_cons, exists_eq_or_imp]
    grind

end disjunction

end FFL.FirstOrder.Arithmetic
