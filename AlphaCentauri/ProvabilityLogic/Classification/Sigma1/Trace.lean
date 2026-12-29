module

public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Trace
public import AlphaCentauri.ProvabilityLogic.Classification.Sigma1.Truth

/-!
# Provability logics of `𝚺ᴬ₁` realizations of arbitrary persistent trace

Which persistent traces and which logics occur, depending on the height of `T`.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula

universe u

variable {T S : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {X : Set ℕ} {α : Type u}

/-! ### Realization of the logics `𝐆𝐋𝐕α X` and `𝐆𝐋𝐕β X` -/

section

variable [𝗜𝚺₁ ⪯ S]

lemma persistentTrace_provabilityLogicOn_Sigma1_union {Y : Set LetterlessFormula}
    (hS : ∀ n ∉ X, S ⊬ letterlessInterpret T (alpha n)) (hY : ∀ A ∈ Y, A.trace ⊆ X)
    (hX : ∀ n ∈ X, ∃ A ∈ Y, n ∈ A.trace) :
    (T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' Y) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace = X := by
  have : 𝗜𝚺₁ ⪯ S ∪ letterlessInterpret T '' Y :=
    (inferInstance : 𝗜𝚺₁ ⪯ S).trans (WeakerThan.ofSubset Set.subset_union_left)
  have hC : ∃ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ := ⟨⊥, by simp⟩
  ext n
  constructor
  · intro h
    by_contra hn
    refine unprovable_letterlessInterpret_alpha_of_union (hS n hn) (fun A hA h ↦ hn (hY A hA h)) ?_
    rw [← lift_mem_provabilityLogicRelativeToOn_iff_provable (α := α) hC]
    simpa using mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mp h
  · intro hn
    obtain ⟨A, hA, hnA⟩ := hX n hn
    have h : A.lift ∈ T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' Y)
        (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
      (lift_mem_provabilityLogicRelativeToOn_iff_provable hC).mpr <|
        by_axm (Set.mem_union_right _ ⟨A, hA, rfl⟩)
    exact Logic.persistentTrace_subset_of_mem h (by simpa using hnA)

/-- `𝐆𝐋𝐕α X` for a coinfinite `X` is the provability logic for `𝚺ᴬ₁` realizations relative to the
interpretations of `alpha n` for `n ∈ X`. -/
theorem provabilityLogicOn_Sigma1_union_eq_GLVAlpha (hX : Xᶜ.Infinite)
    (hS : ∀ n ∉ X, S ⊬ letterlessInterpret T (alpha n)) :
    T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' (alpha '' X))
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐆𝐋𝐕α X := by
  have : 𝗜𝚺₁ ⪯ S ∪ letterlessInterpret T '' (alpha '' X) :=
    (inferInstance : 𝗜𝚺₁ ⪯ S).trans (WeakerThan.ofSubset Set.subset_union_left)
  have h := persistentTrace_provabilityLogicOn_Sigma1_union (α := α) (Y := alpha '' X) hS
    (by rintro _ ⟨n, hn, rfl⟩; simpa using hn) (fun n hn ↦ ⟨_, ⟨n, hn, rfl⟩, by simp⟩)
  have h' := provabilityLogicOn_Sigma1_eq_GLVAlpha (h.symm ▸ hX)
  rwa [h] at h'

/-- `𝐆𝐋𝐕β X` is the provability logic for `𝚺ᴬ₁` realizations relative to the interpretation of
`beta X`. -/
theorem provabilityLogicOn_Sigma1_union_eq_GLVBeta (hX : Xᶜ.Finite)
    (hS : ∀ n ∉ X, S ⊬ letterlessInterpret T (alpha n)) :
    T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' {beta X hX})
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐆𝐋𝐕β X hX := by
  have : 𝗜𝚺₁ ⪯ S ∪ letterlessInterpret T '' {beta X hX} :=
    (inferInstance : 𝗜𝚺₁ ⪯ S).trans (WeakerThan.ofSubset Set.subset_union_left)
  have h := persistentTrace_provabilityLogicOn_Sigma1_union (α := α) (Y := {beta X hX}) hS
    (by simp) (by simp)
  set L := T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' {beta X hX})
    (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
  have hL : ¬L ⪯ 𝐒𝐕 := fun hL ↦ by
    have h₁ : LetterlessFormula.lift (beta X hX) ∈ L :=
      (lift_mem_provabilityLogicRelativeToOn_iff_provable ⟨⊥, by simp⟩).mpr <|
        by_axm <| Set.mem_union_right _ <| Set.mem_image_of_mem _ rfl
    rw [LetterlessFormula.lift_beta] at h₁
    have h₂ : 𝐒𝐕 ⊢ ⩕ n ∈ hX.toFinset, alpha n (α := α) :=
      FConj'_iff_forall_provable.mpr fun n _ ↦ Logic.SV.provable_alpha
    exact unprovable_bot (𝓢 := (𝐒𝐕 : Logic α)) (neg_mdp (hL.pbl h₁) h₂)
  have h' := provabilityLogicOn_Sigma1_eq_GLVBeta hL
  refine h'.trans (Set.ext fun A ↦ ?_)
  rw [Logic.GLVBeta.mem_iff, Logic.GLVBeta.mem_iff, h]

end

/-! ### The logics which occur -/

/-- `𝐀𝐕` is the provability logic for `𝚺ᴬ₁` realizations relative to the iterated consistency
statements. -/
theorem provabilityLogicOn_Sigma1_turingOmega_eq_AV [Nonempty α]
    (hC : Consistent (T ∪ T.Conω)) :
    T.provabilityLogicRelativeToOn (T ∪ T.Conω) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐀𝐕 := by
  have : 𝗜𝚺₁ ⪯ T ∪ T.Conω :=
    (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left)
  have hA := provabilityLogic_turingOmega_eq_A (α := α) hC
  have hT : (T.provabilityLogicRelativeToOn (T ∪ T.Conω) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace = .univ := Set.eq_univ_of_forall fun n ↦ by
    apply mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mpr
    apply provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn.subset
    rw [hA]
    exact Logic.GLAlpha.mem_iff.mpr ⟨by simp, Set.subset_univ _⟩
  by_contra hAV
  have h₁ := provabilityLogicOn_Sigma1_eq_AV_or_eq_SV hT
    (provabilityLogicOn_Sigma1_weakerThan_SV hC hT) |>.resolve_left hAV
  inhabit α
  have h₂ : T ∪ T.Conω ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
    rintro _ ⟨σ, hσ, rfl⟩
    have : □(.atom default) 🡒 .atom default ∈ T.provabilityLogicRelativeToOn (T ∪ T.Conω)
        (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) := h₁ ▸ Logic.SV.axiomT
    exact this ⟨⟨fun _ ↦ σ⟩, fun _ ↦ hσ⟩
  have h₃ := D_weakerThan_provabilityLogic_of_provable_localReflectionOn_Sigma1 (α := α) h₂
  rw [hA] at h₃
  exact (inferInstance : (𝐀 : Logic α) ⪱ 𝐃).notWT h₃

variable {L : Logic α}

/-- The provability logics for `𝚺ᴬ₁` realizations of `T` relative to its extensions are exactly
`𝐆𝐋𝐕α X`, `𝐆𝐋𝐕β X` and `𝐒𝐕 ∩ 𝐆𝐋𝐕β X`. -/
theorem exists_provabilityLogicOn_Sigma1_eq_iff [Nonempty α] (hC : Consistent (T ∪ 𝗥𝗳𝗻 T)) :
    (∃ U : ArithmeticTheory, T ⪯ U ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) = L) ↔
      (∃ X, L = 𝐆𝐋𝐕α X) ∨ ∃ X, ∃ hX : Xᶜ.Finite, L = 𝐆𝐋𝐕β X hX ∨ L = 𝐒𝐕 ∩ 𝐆𝐋𝐕β X hX := by
  constructor
  · rintro ⟨U, hTU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    rcases provabilityLogicOn_Sigma1_classification (T := T) (U := U) (α := α) with h | ⟨hX, h⟩
    · exact .inl ⟨_, h⟩
    · exact .inr ⟨_, hX, h⟩
  · have hT (X : Set ℕ) : ∀ k ∉ X, T ⊬ letterlessInterpret T (alpha k) := fun k _ ↦
      unprovable_letterlessInterpret_alpha_of_lt_height (by simp [height_eq_top_of_consistent hC])
    have hle {R : ArithmeticTheory} : T ⪯ T ∪ R := WeakerThan.ofSubset Set.subset_union_left
    have h₁ (X : Set ℕ) (hX : Xᶜ.Finite) {U : ArithmeticTheory} (hTU : T ⪯ U) :
        ∃ U' : ArithmeticTheory, T ⪯ U' ∧
          T.provabilityLogicRelativeToOn U' (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) =
            T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) ∩ 𝐆𝐋𝐕β X hX := by
      refine ⟨{σ | U ⊢ σ ∧ T ∪ letterlessInterpret T '' {beta X hX} ⊢ σ}, ?_, ?_⟩
      · exact WeakerThan.ofSubset fun σ hσ ↦ ⟨hTU.pbl (by_axm hσ), hle.pbl (by_axm hσ)⟩
      · rw [provabilityLogicRelativeToOn_inter,
          provabilityLogicOn_Sigma1_union_eq_GLVBeta hX (hT X)]
    rintro (⟨X, rfl⟩ | ⟨X, hX, rfl | rfl⟩)
    · rcases Xᶜ.finite_or_infinite with hX | hX
      · rw [Logic.GLVAlpha.eq_inter_GLVBeta hX,
          ← provabilityLogicOn_Sigma1_turingOmega_eq_AV (consistent_turingOmega hC)]
        exact h₁ X hX hle
      · exact ⟨_, hle, provabilityLogicOn_Sigma1_union_eq_GLVAlpha hX (hT X)⟩
    · exact ⟨_, hle, provabilityLogicOn_Sigma1_union_eq_GLVBeta hX (hT X)⟩
    · rw [← provabilityLogicOn_Sigma1_add_localReflectionOn_Sigma1_eq_SV
        (hC.of_le (union_localReflectionOn_weakerThan_union_localReflection _))]
      exact h₁ X hX hle

/-- If `T` has finite height `h`, then the provability logics for `𝚺ᴬ₁` realizations of `T` relative
to the extensions of `𝗜𝚺₁` are exactly `𝐆𝐋𝐕β X`, where `X` contains every `n > h`. -/
theorem exists_provabilityLogicOn_Sigma1_eq_iff_of_height {h : ℕ} (hT : T.height = h) :
    (∃ U : ArithmeticTheory, 𝗜𝚺₁ ⪯ U ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) = L) ↔
      ∃ X, ∃ hX : Xᶜ.Finite, Set.Ioi h ⊆ X ∧ L = 𝐆𝐋𝐕β X hX := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    have h₁ := boxItr_bot_mem_provabilityLogicRelativeToOn_of_height (α := α) (U := U)
      (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) hT
    have hS : ¬T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕 :=
      fun hS ↦ unprovable_bot (𝓢 := (𝐒𝐕 : Logic α)) <|
        ((inferInstance : (𝐀 : Logic α) ⪯ 𝐀𝐕).trans inferInstance).pbl
          Logic.A.neg_boxItr_bot ⨀ hS.pbl h₁
    refine ⟨_, _, subset_trans ?_ (Logic.persistentTrace_subset_of_mem h₁),
      provabilityLogicOn_Sigma1_eq_GLVBeta hS⟩
    have h₂ := persistentTrace_lift (α := α) (□^[h + 1]⊥)
    rw [LetterlessFormula.lift_boxItr, LetterlessFormula.lift_bot, LetterlessFormula.trace,
      LetterlessFormula.spectrum_boxItr_bot] at h₂
    exact fun k hk ↦ h₂.ge (by simpa using hk)
  · rintro ⟨X, hX, hXh, rfl⟩
    refine ⟨_, WeakerThan.ofSubset Set.subset_union_left,
      provabilityLogicOn_Sigma1_union_eq_GLVBeta hX fun n hn ↦
        ISigma1_unprovable_letterlessInterpret_alpha_of_le_height ?_⟩
    rw [hT]
    exact ENat.natCast_le_natCast.mpr (not_lt.mp fun h ↦ hn (hXh h))

end FFL.ProvabilityLogic

end
