module

public meta import AlphaCentauri.Zoo.Attribute
public import AlphaCentauri.FirstOrder.Arithmetic.Model.BSigma
public import AlphaCentauri.FirstOrder.Arithmetic.Collection.FromDeltaInduction
public import AlphaCentauri.FirstOrder.Arithmetic.Omega1.Strictness
/-! # Strictness of the fragment hierarchy -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

/-- `𝗜𝚺 n` is strictly weaker than `𝗕𝚺 (n + 1)`.

- [HP98, Theorem IV.1.29(1)]
-/
theorem ISigma_strictlyWeakerThan_BSigma_succ (n : ℕ) : 𝗜𝚺 n ⪱ 𝗕𝚺 (n + 1) := by
  obtain ⟨M, _, _, a, ha⟩ := exists_model_nonstandard_sigmaDefinableElement
  have : (sigmaDefinableElements (n + 1) M)↓[ℒₒᵣ] ⊧* 𝗜𝚺 n := sigmaDefinableClosure.models_ISigma n ∅
  constructor
  · exact ISigma_weakerThan_BSigma_succ
  · intro h
    exact sigmaDefinableElements.not_models_BSigma a
      (definableElementsOver_mono (fun _ hφ ↦ hφ.mono (by omega)) ha)
      (models_of_subtheory (T := 𝗕𝚺 (n + 1)) (U := 𝗜𝚺 n) this)

@[zoo]
instance : 𝗜𝚺₁ ⪱ 𝗕𝚺 2 := ISigma_strictlyWeakerThan_BSigma_succ 1

/-- `𝗕𝚺 (n + 1)` is strictly weaker than `𝗜𝚺 (n + 1)`.

- [HP98, Theorem IV.1.29(1)]
- [Bus98A, Theorem 3.4.2]
-/
theorem BSigma_strictlyWeakerThan_ISigma (n : ℕ) : 𝗕𝚺 (n + 1) ⪱ 𝗜𝚺 (n + 1) := by
  obtain ⟨M, _, _, a, ha⟩ := exists_model_nonstandard_sigmaDefinableElement
  constructor
  · exact BSigma_weakerThan_ISigma
  · have ha' : (a : M) ∈ sigmaDefinableElements (n + 1) M :=
      definableElementsOver_mono (fun _ hφ ↦ hφ.mono (by omega)) ha
    have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1) := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺(n + 1))
    intro h
    exact definableCut.not_models_ISigma a ha'
      (models_of_subtheory (T := 𝗜𝚺 (n + 1)) (U := 𝗕𝚺 (n + 1)) <|
        definableCut.models_BSigma n ∅)

@[zoo]
instance : 𝗕𝚺 2 ⪱ 𝗜𝚺 2 := BSigma_strictlyWeakerThan_ISigma 1

/-- `𝗘𝗔` is strictly weaker than `𝗘𝗔 ∪ 𝗕𝚺₁`.

- [HP98, Theorem IV.1.33]
-/
@[zoo]
theorem ElementaryArithmetic_strictlyWeakerThan_ElementaryArithmetic_union_BSigma1 :
    𝗘𝗔 ⪱ 𝗘𝗔 ∪ 𝗕𝚺₁ := by
  obtain ⟨M, _, _, a, ha⟩ := exists_model_nonstandard_sigmaDefinableElement
  have : (sigmaDefinableElements 1 M)↓[ℒₒᵣ] ⊧* 𝗘𝗔 :=
    sigmaDefinableClosure.models_ElementaryArithmetic 0 ∅
  constructor
  · exact WeakerThan.ofSubset Set.subset_union_left
  · intro h
    exact sigmaDefinableElements.not_models_BSigma a ha <|
      models_of_ss (models_of_subtheory (T := 𝗘𝗔 ∪ 𝗕𝚺₁) (U := 𝗘𝗔) this) Set.subset_union_right

/-- `𝗕𝚺₁` is strictly weaker than `𝗘𝗔 ∪ 𝗕𝚺₁`.

- [HP98, Theorem IV.1.59, Theorem V.1.4]
-/
@[zoo]
theorem BSigma1_strictlyWeakerThan_ElementaryArithmetic_union_BSigma1 : 𝗕𝚺₁ ⪱ 𝗘𝗔 ∪ 𝗕𝚺₁ := by
  constructor
  · exact WeakerThan.ofSubset Set.subset_union_right
  · intro h
    have : 𝗜𝚺₀ ∪ 𝝮₁ ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁ :=
      WeakerThan.trans inferInstance (WeakerThan.ofSubset Set.subset_union_left)
    apply not_provable_omega1_BSigma1_union ∅ (by simp)
    apply (WeakerThan.ofSubset Set.subset_union_left).pbl
    exact h.pbl <| this.pbl <| by_axm <| Set.mem_union_right _ .omega

/-- `𝗘𝗔 ∪ 𝗕𝚺₁` is strictly weaker than `𝗜𝚺₁`.

- [HP98, Theorem IV.1.33]
-/
@[zoo]
theorem ElementaryArithmetic_union_BSigma1_strictlyWeakerThan_ISigma1 : 𝗘𝗔 ∪ 𝗕𝚺₁ ⪱ 𝗜𝚺₁ := by
  obtain ⟨M, _, _, a, ha⟩ := exists_model_nonstandard_sigmaDefinableElement
  constructor
  · apply WeakerThan.ofAxm!
    rintro φ (hφ | hφ)
    · exact (inferInstance : 𝗘𝗔 ⪯ 𝗜𝚺₁).pbl (by_axm hφ)
    · exact (BSigma_weakerThan_ISigma (n := 0)).pbl (by_axm hφ)
  · intro h
    have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
    have : (definableCut 0 (∅ : Set M)).carrier↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁ :=
      Semantics.ModelsSet.union_iff.mpr
        ⟨definableCut.models_ElementaryArithmetic 0 ∅, definableCut.models_BSigma 0 ∅⟩
    exact definableCut.not_models_ISigma a ha <|
      models_of_subtheory (T := 𝗜𝚺₁) (U := 𝗘𝗔 ∪ 𝗕𝚺₁) this

/-- `𝗜𝚺₀` is strictly weaker than `𝗜𝚫₁`.

- [HP98, Theorem IV.1.33]
-/
@[zoo]
theorem ISigma0_strictlyWeakerThan_IDelta1 : 𝗜𝚺₀ ⪱ 𝗜𝚫₁ := by
  obtain ⟨M, _, _, a, ha⟩ := exists_model_nonstandard_sigmaDefinableElement
  have hEA : (sigmaDefinableElements 1 M)↓[ℒₒᵣ] ⊧* 𝗘𝗔 :=
    sigmaDefinableClosure.models_ElementaryArithmetic 0 ∅
  constructor
  · infer_instance
  · intro h
    have : 𝗘𝗔 ∪ 𝗕𝚺₁ ⪯ 𝗘𝗔 ∪ 𝗜𝚫₁ := BSigma_one_weakerThan_EA_IDelta_one
    have : (sigmaDefinableElements 1 M)↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗜𝚫₁ :=
      Semantics.ModelsSet.union_iff.mpr
        ⟨hEA, models_of_subtheory (T := 𝗜𝚫₁) (U := 𝗜𝚺₀) inferInstance⟩
    exact sigmaDefinableElements.not_models_BSigma a ha <|
      models_of_ss (models_of_subtheory (T := 𝗘𝗔 ∪ 𝗕𝚺₁) (U := 𝗘𝗔 ∪ 𝗜𝚫₁) this)
        Set.subset_union_right


end FFL.FirstOrder.Arithmetic
