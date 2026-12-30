module

public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Sigma

/-!
# Provability logics of arbitrary trace for realizations in a lattice class

Which traces and which logics occur depends on whether the height of `T` is finite.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder Formula

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] {α : Type u}
  {L : Logic α} {n : ℕ} {X : Set ℕ}

section

variable {C : ArithmeticSentence → Prop} [IsLatticeClass C]

/-! ### Realization of the logics `𝐆𝐋α X` and `𝐆𝐋β X` -/

/-- Adding the interpretations of letterless formulas to `U` adds their trace to that of the
provability logic for realizations in a lattice class. -/
theorem trace_provabilityLogicRelativeToOn_union_letterlessInterpret {Y : LetterlessFormulaSet} :
    (T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' Y) C (α := α)).trace =
      (T.provabilityLogicRelativeToOn U C (α := α)).trace ∪ Y.trace := by
  ext n
  simp [trace_provabilityLogicRelativeToOn_eq, provable_union_letterlessInterpret_alpha_iff]

theorem provabilityLogicRelativeToOn_union_eq_GLAlpha
    (h : ((T.provabilityLogicRelativeToOn U C (α := α)).trace ∪ X)ᶜ.Infinite) :
    T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' (alpha '' X)) C (α := α) =
      𝐆𝐋α ((T.provabilityLogicRelativeToOn U C (α := α)).trace ∪ X) := by
  have h₁ : (T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' (alpha '' X)) C
      (α := α)).trace = (T.provabilityLogicRelativeToOn U C (α := α)).trace ∪ X := by
    rw [trace_provabilityLogicRelativeToOn_union_letterlessInterpret,
      Logic.GLAlpha.trace_alpha_image]
  rw [provabilityLogicRelativeToOn_eq_GLAlpha (h₁ ▸ h), h₁]

theorem provabilityLogicRelativeToOn_union_eq_GLBeta (hX : Xᶜ.Finite)
    (h : (T.provabilityLogicRelativeToOn U C (α := α)).trace ⊆ X) :
    T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' {beta X hX}) C (α := α) =
      𝐆𝐋β X hX := by
  apply (provabilityLogicRelativeToOn_eq_GLBeta fun hS ↦
    not_provabilityLogicRelativeToOn_union_beta_weakerThan_SV hX <| hS.trans inferInstance).trans
  congr 1
  rw [trace_provabilityLogicRelativeToOn_union_letterlessInterpret]
  simpa [LetterlessFormulaSet.trace] using h

/-! ### The logics which occur -/

/-- If the height of `T` is finite, then the provability logics of `T` relative to the extensions of
`U` for realizations in a lattice class are the logics `𝐆𝐋β X` where `X` contains the trace for
`U`. -/
theorem exists_provabilityLogicRelativeToOn_eq_iff_of_height_ne_top (hT : T.height ≠ ⊤) :
    (∃ U' : ArithmeticTheory, U ⪯ U' ∧ T.provabilityLogicRelativeToOn U' C = L) ↔
      ∃ X, ∃ hX : Xᶜ.Finite,
        (T.provabilityLogicRelativeToOn U C (α := α)).trace ⊆ X ∧ L = 𝐆𝐋β X hX := by
  constructor
  · rintro ⟨U', hU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U' := (inferInstance : 𝗜𝚺₁ ⪯ U).trans hU
    exact ⟨_, _, Logic.trace_mono provabilityLogicRelativeToOn_weakerThan_of_weakerThan,
      provabilityLogicRelativeToOn_eq_GLBeta fun hS ↦
        not_provabilityLogicRelativeToOn_weakerThan_SV_of_height_ne_top hT <|
          hS.trans inferInstance⟩
  · rintro ⟨X, hX, h, rfl⟩
    exact ⟨_, inferInstance, provabilityLogicRelativeToOn_union_eq_GLBeta hX h⟩

/-- If `T` has finite height `n`, then the provability logics of `T` relative to the extensions of
`𝗜𝚺₁` for realizations in a lattice class are the logics `𝐆𝐋β X` where `X` contains every number
above `n`. -/
theorem exists_provabilityLogicRelativeToOn_eq_iff_of_height_eq (hT : T.height = n) :
    (∃ U : ArithmeticTheory, 𝗜𝚺₁ ⪯ U ∧ T.provabilityLogicRelativeToOn U C = L) ↔
      ∃ X, ∃ hX : Xᶜ.Finite, Set.Ioi n ⊆ X ∧ L = 𝐆𝐋β X hX := by
  rw [exists_provabilityLogicRelativeToOn_eq_iff_of_height_ne_top (by simp [hT])]
  simp [trace_provabilityLogicRelativeToOn_eq, ISigma1_provable_letterlessInterpret_alpha_iff, hT,
    Set.Ioi_def]

end

/-- If the height of `T` is infinite, then the provability logics for realizations by `𝚺ᴬ_[n + 2]`
sentences of `T` relative to its extensions are the logics `𝐆𝐋α X`, `𝐆𝐋β X` and `L' ∩ 𝐆𝐋β X` for
one of six logics `L'`. -/
theorem exists_provabilityLogicRelativeToOn_Sigma_eq_iff_of_height_eq_top [𝗕𝚺(n + 2) ⪯ T]
    (hT : T.height = ⊤) :
    (∃ U : ArithmeticTheory, T ⪯ U ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = L) ↔
      (∃ X, L = 𝐆𝐋α X) ∨ ∃ X, ∃ hX : Xᶜ.Finite, L = 𝐆𝐋β X hX ∨
        ∃ L' ∈ ({𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷, 𝐒} : Set (Logic α)), L = L' ∩ 𝐆𝐋β X hX := by
  constructor
  · rintro ⟨U, hTU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    exact provabilityLogicRelativeToOn_classification.imp (⟨_, ·⟩) (⟨_, ·⟩)
  · have h₀ : (T.provabilityLogicOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α)).trace = ∅ := by
      simp [trace_provabilityLogicRelativeToOn_eq, provable_letterlessInterpret_alpha_iff, hT]
    have h₁ {X : Set ℕ} (hX : Xᶜ.Finite) :=
      provabilityLogicRelativeToOn_union_eq_GLBeta hX <| h₀.trans_subset <| Set.empty_subset X
    have h₂ {X} (hX : Xᶜ.Finite) {L' : Logic α}
        (h : L' ∈ ({𝐀, 𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷, 𝐒} : Set (Logic α))) :
        ∃ U : ArithmeticTheory, T ⪯ U ∧
          T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = L' ∩ 𝐆𝐋β X hX := by
      obtain ⟨-, U, hTU, -, rfl⟩ :=
        (exists_provabilityLogicRelativeToOn_Sigma_eq_iff_of_trace (n := n) hT).mpr h
      rw [← h₁ hX, ← provabilityLogicRelativeToOn_theory_inter]
      exact ⟨_, weakerThan_theory_inter_iff.mpr ⟨hTU, inferInstance⟩, rfl⟩
    rintro (⟨X, rfl⟩ | ⟨X, hX, rfl | ⟨L', hL', rfl⟩⟩)
    · rcases Xᶜ.finite_or_infinite with hX | hX
      · exact Logic.GLAlpha.eq_inter_GLBeta hX ▸ h₂ hX (.inl rfl)
      · have h₃ := provabilityLogicRelativeToOn_union_eq_GLAlpha (T := T) (U := T)
          (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) (X := X) (by simpa [h₀] using hX)
        exact ⟨_, inferInstance, by simpa [h₀] using h₃⟩
    · exact ⟨_, inferInstance, h₁ hX⟩
    · exact h₂ hX (.inr hL')

end FFL.ProvabilityLogic
