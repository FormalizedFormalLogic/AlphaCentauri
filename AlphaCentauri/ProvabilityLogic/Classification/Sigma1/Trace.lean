module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Provability.LocalReflectionConservativity
public import AlphaCentauri.ProvabilityLogic.Classification.Sigma1.Truth
public import AlphaCentauri.ProvabilityLogic.Trace

/-!
# Provability logics of `𝚺ᴬ₁` realizations of arbitrary persistent trace

Which persistent traces and which logics occur depends on whether the height of `T` is finite.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic Formula

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] {α : Type u}
  {L : Logic α} {n : ℕ} {X : Set ℕ}

/-! ### Realization of the logics `𝐆𝐋𝐕α X` and `𝐆𝐋𝐕β X` -/

/-- Adding the interpretations of letterless formulas to `U` adds their trace to the persistent
trace of the provability logic. -/
theorem persistentTrace_provabilityLogicOn_Sigma1_union_letterlessInterpret
    {Y : LetterlessFormulaSet} :
    (T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' Y) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace = (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
        (α := α)).persistentTrace ∪ Y.trace := by
  ext n
  simp [persistentTrace_provabilityLogicOn_Sigma1_eq, provable_union_letterlessInterpret_alpha_iff]

theorem provabilityLogicOn_Sigma1_union_eq_GLVAlpha (h : ((T.provabilityLogicRelativeToOn U
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace ∪ X)ᶜ.Infinite) :
    T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' (alpha '' X))
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐆𝐋𝐕α ((T.provabilityLogicRelativeToOn U
        (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace ∪ X) := by
  have h₁ : (T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' (alpha '' X))
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace = (T.provabilityLogicRelativeToOn U
        (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace ∪ X := by
    rw [persistentTrace_provabilityLogicOn_Sigma1_union_letterlessInterpret,
      Logic.GLAlpha.trace_alpha_image]
  rw [provabilityLogicOn_Sigma1_eq_GLVAlpha (h₁ ▸ h), h₁]

theorem provabilityLogicOn_Sigma1_union_eq_GLVBeta (hX : Xᶜ.Finite)
    (h : (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace ⊆ X) :
    T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' {beta X hX})
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐆𝐋𝐕β X hX := by
  apply (provabilityLogicOn_Sigma1_eq_GLVBeta <|
    not_provabilityLogicRelativeToOn_union_beta_weakerThan_SV hX).trans
  congr 1
  rw [persistentTrace_provabilityLogicOn_Sigma1_union_letterlessInterpret]
  simpa [LetterlessFormulaSet.trace] using h

/-! ### The logics which occur -/

/-- `𝐀𝐕` is the provability logic for `𝚺ᴬ₁` realizations relative to the iterated consistency
statements. -/
theorem provabilityLogicOn_Sigma1_turingOmega_eq_AV (hC : Consistent (T ∪ T.Conω)) :
    T.provabilityLogicRelativeToOn (T ∪ T.Conω) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐀𝐕 := by
  have hT : (T.provabilityLogicRelativeToOn (T ∪ T.Conω) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace = .univ := by
    rw [persistentTrace_provabilityLogicOn_Sigma1_eq_trace, provabilityLogic_turingOmega_eq_A hC]
    exact Logic.trace_eq_univ_of_A_weakerThan <| .refl _
  by_contra h
  exact not_provable_localReflectionOn_Sigma1_union_Conω hC <|
    provable_localReflectionOn_Sigma1_of_ne_AV hT h

/-- If the height of `T` is finite, then the provability logics for `𝚺ᴬ₁` realizations of `T`
relative to the extensions of `U` are the logics `𝐆𝐋𝐕β X` where `X` contains the persistent trace
for `U`. -/
theorem exists_provabilityLogicOn_Sigma1_eq_iff_of_height_ne_top (hT : T.height ≠ ⊤) :
    (∃ U' : ArithmeticTheory, U ⪯ U' ∧
      T.provabilityLogicRelativeToOn U' (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) = L) ↔
      ∃ X, ∃ hX : Xᶜ.Finite, (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
        (α := α)).persistentTrace ⊆ X ∧ L = 𝐆𝐋𝐕β X hX := by
  constructor
  · rintro ⟨U', hU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U' := (inferInstance : 𝗜𝚺₁ ⪯ U).trans hU
    exact ⟨_, _, Logic.persistentTrace_mono provabilityLogicRelativeToOn_weakerThan_of_weakerThan,
      provabilityLogicOn_Sigma1_eq_GLVBeta <|
        not_provabilityLogicRelativeToOn_weakerThan_SV_of_height_ne_top hT⟩
  · rintro ⟨X, hX, h, rfl⟩
    exact ⟨_, inferInstance, provabilityLogicOn_Sigma1_union_eq_GLVBeta hX h⟩

/-- If `T` has finite height `n`, then the provability logics for `𝚺ᴬ₁` realizations of `T` relative
to the extensions of `𝗜𝚺₁` are the logics `𝐆𝐋𝐕β X` where `X` contains every number above `n`. -/
theorem exists_provabilityLogicOn_Sigma1_eq_iff_of_height_eq (hT : T.height = n) :
    (∃ U : ArithmeticTheory, 𝗜𝚺₁ ⪯ U ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) = L) ↔
      ∃ X, ∃ hX : Xᶜ.Finite, Set.Ioi n ⊆ X ∧ L = 𝐆𝐋𝐕β X hX := by
  rw [exists_provabilityLogicOn_Sigma1_eq_iff_of_height_ne_top (by simp [hT])]
  simp [persistentTrace_provabilityLogicOn_Sigma1_eq,
    ISigma1_provable_letterlessInterpret_alpha_iff, hT, Set.Ioi_def]

/-- If the height of `T` is infinite, then the provability logics for `𝚺ᴬ₁` realizations of `T`
relative to its extensions are the logics `𝐆𝐋𝐕α X`, `𝐆𝐋𝐕β X` and `𝐒𝐕 ∩ 𝐆𝐋𝐕β X`. -/
theorem exists_provabilityLogicOn_Sigma1_eq_iff_of_height_eq_top (hT : T.height = ⊤) :
    (∃ U : ArithmeticTheory, T ⪯ U ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) = L) ↔
      (∃ X, L = 𝐆𝐋𝐕α X) ∨ ∃ X, ∃ hX : Xᶜ.Finite, L = 𝐆𝐋𝐕β X hX ∨ L = 𝐒𝐕 ∩ 𝐆𝐋𝐕β X hX := by
  constructor
  · rintro ⟨U, hTU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    exact provabilityLogicOn_Sigma1_classification.imp (⟨_, ·⟩) (⟨_, ·⟩)
  · have hC := consistent_union_localReflection_iff.mpr hT
    have h₀ : (T.provabilityLogicOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace = ∅ := by
      simp [persistentTrace_provabilityLogicOn_Sigma1_eq, provable_letterlessInterpret_alpha_iff,
        hT]
    have h₁ {X : Set ℕ} (hX : Xᶜ.Finite) :=
      provabilityLogicOn_Sigma1_union_eq_GLVBeta hX <| h₀.trans_subset <| Set.empty_subset X
    have h₂ {X} (hX : Xᶜ.Finite) {U : ArithmeticTheory} (hTU : T ⪯ U) :
        ∃ U' : ArithmeticTheory, T ⪯ U' ∧
          T.provabilityLogicRelativeToOn U' (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) =
            T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) ∩ 𝐆𝐋𝐕β X hX := by
      rw [← h₁ hX, ← provabilityLogicRelativeToOn_theory_inter]
      exact ⟨_, weakerThan_theory_inter_iff.mpr ⟨hTU, inferInstance⟩, rfl⟩
    rintro (⟨X, rfl⟩ | ⟨X, hX, rfl | rfl⟩)
    · rcases Xᶜ.finite_or_infinite with hX | hX
      · rw [Logic.GLVAlpha.eq_inter_GLVBeta hX, ← provabilityLogicOn_Sigma1_turingOmega_eq_AV <|
          consistent_union_Conω_iff.mpr hT]
        exact h₂ hX inferInstance
      · have h₃ := provabilityLogicOn_Sigma1_union_eq_GLVAlpha (T := T) (U := T) (α := α) (X := X)
          (by simpa [h₀] using hX)
        exact ⟨_, inferInstance, by simpa [h₀] using h₃⟩
    · exact ⟨_, inferInstance, h₁ hX⟩
    · rw [← provabilityLogicOn_Sigma1_add_localReflectionOn_Sigma1_eq_SV <|
        hC.of_le <| union_localReflectionOn_weakerThan_union_localReflection _]
      exact h₂ hX inferInstance

end FFL.ProvabilityLogic
