module

public import AlphaCentauri.FirstOrder.ConstantExtension
public import AlphaCentauri.Logic.Compact
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic

/-! # Models coding their own theory -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Semantics Semiformula Tarski.Structure

variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def codingTheory (n : ℕ) : Theory (Language.oringConst 1) :=
  𝗘𝗤 _ ∪ Semiformula.lMap (Language.Hom.add₁ ℒₒᵣ _) '' Semantics.theory M↓[ℒₒᵣ]
    ∪ (fun σ : ArithmeticSentence ↦ lift (“↑(Encodable.encode σ) ∈ #0” : ArithmeticSemisentence 1))
        '' {σ | Encodable.encode σ < n ∧ M↓[ℒₒᵣ] ⊧ σ}
    ∪ (fun σ : ArithmeticSentence ↦ lift (∼“↑(Encodable.encode σ) ∈ #0” : ArithmeticSemisentence 1))
        '' {σ | Encodable.encode σ < n ∧ ¬M↓[ℒₒᵣ] ⊧ σ}
    ∪ (fun m : ℕ ↦ lift (“↑m < #0” : ArithmeticSemisentence 1)) '' {m | m < n}

private lemma codingTheory_cumulative : Cumulative (codingTheory M) := by
  intro n
  rintro _ ((((h | h) | ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩) | ⟨m, hm, rfl⟩)
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl h
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inr h
  · exact Or.inl <| Or.inl <| Or.inr ⟨σ, ⟨hσ.1.trans n.lt_succ_self, hσ.2⟩, rfl⟩
  · exact Or.inl <| Or.inr ⟨σ, ⟨hσ.1.trans n.lt_succ_self, hσ.2⟩, rfl⟩
  · exact Or.inr ⟨m, hm.trans n.lt_succ_self, rfl⟩

private lemma evalb_mem_iff (m : ℕ) (v : Fin 1 → M) :
    (“↑m ∈ #0” : ArithmeticSemisentence 1).Evalb v ↔ (m : M) ∈ v 0 := by
  simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two, operator_mem_def, numeral_eq_natCast]

private lemma evalb_lt_iff (m : ℕ) (v : Fin 1 → M) :
    (“↑m < #0” : ArithmeticSemisentence 1).Evalb v ↔ (m : M) < v 0 := by
  simp [numeral_eq_natCast]

private lemma satisfiable_codingTheory (n : ℕ) : Satisfiable (codingTheory M n) := by
  obtain ⟨a, ha⟩ := mem_standardSystem_of_finite (V := M)
    (S := {m | ∃ σ : ArithmeticSentence, Encodable.encode σ < n ∧ M↓[ℒₒᵣ] ⊧ σ ∧
      m = Encodable.encode σ} ∪ {n}) ((Set.finite_Iic (α := ℕ) n).subset (by
        rintro _ (⟨σ, hσ, -, rfl⟩ | rfl)
        · exact Set.mem_Iic.mpr hσ.le
        · exact Set.mem_Iic.mpr le_rfl))
  use strucOfTuple M ![a]
  apply modelsSet_iff.mpr
  rintro _ ((((h | h) | ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩) | ⟨m, hm, rfl⟩)
  · exact modelsSet_iff.mp (strucOfTuple_models_eq M ![a]) h
  · exact modelsSet_iff.mp (strucOfTuple_models_lMap_image M ![a] ⟨fun _ h ↦ h⟩) h
  · rw [strucOfTuple_models_lift_iff, evalb_mem_iff, Matrix.cons_val_zero, ← mem_codedSet, ha]
    exact Or.inl ⟨σ, hσ.1, hσ.2, rfl⟩
  · rw [strucOfTuple_models_lift_iff]
    have h : ¬(“↑(Encodable.encode σ) ∈ #0” : ArithmeticSemisentence 1).Evalb ![a] := by
      rw [evalb_mem_iff, Matrix.cons_val_zero, ← mem_codedSet, ha]
      rintro (⟨τ, -, hτ, he⟩ | he)
      · exact hσ.2 (Encodable.encode_injective he ▸ hτ)
      · exact hσ.1.ne he
    simpa using h
  · rw [strucOfTuple_models_lift_iff, evalb_lt_iff, Matrix.cons_val_zero]
    have hn : (n : M) < a := lt_of_mem <| by rw [← mem_codedSet, ha]; exact Or.inr rfl
    exact lt_trans (by exact_mod_cast hm) hn

/-- Every model of `𝗣𝗔` is elementarily equivalent to a model with a nonstandard element
coding the set of codes of the sentences true in it. -/
theorem exists_model_codedTheory :
    ∃ (N : Type) (_ : ORingStructure N) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      (∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ N↓[ℒₒᵣ] ⊧ σ) ∧ ∃ c : N, (∀ m : ℕ, (m : N) < c) ∧
        ∀ σ : ArithmeticSentence, (Encodable.encode σ : N) ∈ c ↔ N↓[ℒₒᵣ] ⊧ σ := by
  have sat : Satisfiable (⋃ n, codingTheory M n) :=
    Compact.satisfiable_iUnion (codingTheory_cumulative M) (satisfiable_codingTheory M)
  have : 𝗘𝗤 (Language.oringConst 1) ⪯ ⋃ n, codingTheory M n := Entailment.WeakerThan.ofSubset <|
    Set.subset_iUnion_of_subset 0 fun _ hx ↦ Or.inl <| Or.inl <| Or.inl <| Or.inl hx
  have hT : (ModelOfSatEq sat)↓[ℒₒᵣ] ⊧* Semantics.theory M↓[ℒₒᵣ] :=
    models_of_lMap_image_subset sat <| Set.subset_iUnion_of_subset 0 fun _ hx ↦
      Or.inl <| Or.inl <| Or.inl <| Or.inr hx
  have hPA : (ModelOfSatEq sat)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := modelsSet_iff.mpr fun σ hσ ↦
    modelsSet_iff.mp hT (modelsSet_iff.mp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) hσ : M↓[ℒₒᵣ] ⊧ σ)
  have e (σ : ArithmeticSentence) : M↓[ℒₒᵣ] ⊧ σ ↔ (ModelOfSatEq sat)↓[ℒₒᵣ] ⊧ σ := by
    constructor
    · exact fun h ↦ modelsSet_iff.mp hT (h : σ ∈ Semantics.theory M↓[ℒₒᵣ])
    · intro h
      by_contra hn
      have h₁ : M↓[ℒₒᵣ] ⊧ ∼σ := by simpa using hn
      have h₂ := modelsSet_iff.mp hT (h₁ : ∼σ ∈ Semantics.theory M↓[ℒₒᵣ])
      exact Semantics.Not.models_not.mp h₂ h
  use ModelOfSatEq sat, inferInstance, hPA
  and_intros
  · exact e
  use cstVal sat 0
  and_intros
  · intro m
    have h := modelsSet_iff.mp (ModelOfSatEq.models sat) <| Set.mem_iUnion_of_mem (m + 1)
      (Or.inr ⟨m, m.lt_succ_self, rfl⟩ : _ ∈ codingTheory M (m + 1))
    exact (evalb_lt_iff _ m _).mp ((models_lift_iff sat _).mp h)
  · intro σ
    constructor
    · intro hσ
      by_contra hn
      have h := modelsSet_iff.mp (ModelOfSatEq.models sat) <|
        Set.mem_iUnion_of_mem (Encodable.encode σ + 1)
          (Or.inl <| Or.inr ⟨σ, ⟨(Encodable.encode σ).lt_succ_self, fun h ↦ hn ((e σ).mp h)⟩, rfl⟩ :
            _ ∈ codingTheory M (Encodable.encode σ + 1))
      have h' := (models_lift_iff sat _).mp h
      simp only [LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq] at h'
      exact h' ((evalb_mem_iff _ _ _).mpr hσ)
    · intro hσ
      have h := modelsSet_iff.mp (ModelOfSatEq.models sat) <|
        Set.mem_iUnion_of_mem (Encodable.encode σ + 1)
          (Or.inl <| Or.inl <| Or.inr ⟨σ, ⟨(Encodable.encode σ).lt_succ_self, (e σ).mpr hσ⟩, rfl⟩ :
            _ ∈ codingTheory M (Encodable.encode σ + 1))
      exact (evalb_mem_iff _ _ _).mp ((models_lift_iff sat _).mp h)

end FFL.FirstOrder.Arithmetic
