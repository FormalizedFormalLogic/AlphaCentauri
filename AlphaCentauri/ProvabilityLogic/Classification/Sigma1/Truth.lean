module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local
public import AlphaCentauri.ProvabilityLogic.Classification.Sigma1.General
public import Foundation.ProvabilityLogic.Classification.Truth

/-!
# Truth provability logics of `𝚺ᴬ₁` realizations

The provability logic of `T` relative to `𝗧𝗔` under `𝚺ᴬ₁` realizations is `𝐒𝐕`, `𝐀𝐕` or
`𝐆𝐋𝐕β {n}ᶜ`, according to whether `T` is `𝚺ᴬ₁`-sound, not `𝚺ᴬ₁`-sound and of height `⊤`, or of
height `n`. In particular it does not distinguish the sound theories from the `𝚺ᴬ₁`-sound ones.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic Formula

universe u

variable {α : Type u} {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {n : ℕ}

/-! ### Relative to a consistent theory with local reflection -/

theorem provabilityLogicOn_Sigma1_eq_SV_of_reflection [𝗜𝚺₁ ⪯ U] (hU : Consistent U)
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐒𝐕 := by
  have h₁ := SV_weakerThan_provabilityLogicOn_Sigma1 (α := α) h
  have h₂ := Set.eq_univ_of_forall fun _ ↦ mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mpr <|
    h₁.subset Logic.SV.provable_alpha
  exact Logic.weakerThan_antisymm
    ((provabilityLogicOn_Sigma1_weakerThan_SV_iff_consistent h₂).mpr hU) h₁

theorem provabilityLogicOn_Sigma1_eq_SV_iff [𝗜𝚺₁ ⪯ U] [Nonempty α] (hU : Consistent U) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐒𝐕 ↔
      U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  apply Iff.intro _ <| provabilityLogicOn_Sigma1_eq_SV_of_reflection hU
  rintro h _ ⟨σ, hσ, rfl⟩
  inhabit α
  have h₁ : □(.atom default) 🡒 .atom default ∈
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
    h ▸ Logic.SV.axiomT
  exact h₁ ⟨⟨fun _ ↦ σ⟩, fun _ ↦ hσ⟩

/-- For `𝚺ᴬ₁` realizations, local `𝚺ᴬ₁` reflection already yields `𝐒𝐕`, while the unrestricted
provability logic of the same theories is `𝐃`. -/
theorem provabilityLogicOn_Sigma1_add_localReflectionOn_Sigma1_eq_SV
    (h : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)) :
    T.provabilityLogicRelativeToOn (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐒𝐕 :=
  have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T :=
    WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ T) (WeakerThan.ofSubset Set.subset_union_left)
  provabilityLogicOn_Sigma1_eq_SV_of_reflection h fun hσ ↦ by_axm (Set.mem_union_right _ hσ)

/-! ### Relative to `𝗧𝗔` -/

theorem provabilityLogicOn_Sigma1_TA_eq_GLVBeta_iff :
    T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) =
      𝐆𝐋𝐕β {n}ᶜ (by simp) ↔ T.height = n := by
  constructor
  · intro h
    by_contra hn
    have h₁ : alpha n ∈ T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
      (alpha_mem_provabilityLogicRelativeToOn_iff (σ := ⊥) (by simp)).mpr <|
        TA_provable_letterlessInterpret_alpha_iff.mpr hn
    rw [h] at h₁
    simpa using Logic.GLVBeta.mem_iff.mp h₁
  · intro hn
    apply (provabilityLogicOn_Sigma1_eq_GLVBeta <|
      not_provabilityLogicRelativeToOn_weakerThan_SV_of_height_ne_top <| by simp [hn]).trans
    congr 1
    ext m
    simp [persistentTrace_provabilityLogicOn_Sigma1_eq, TA_provable_letterlessInterpret_alpha_iff,
      hn, eq_comm]

variable [Nonempty α]

theorem provabilityLogicOn_Sigma1_TA_eq_SV_iff :
    T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐒𝐕 ↔
      T.SoundOnHierarchy 𝚺 1 :=
  (provabilityLogicOn_Sigma1_eq_SV_iff inferInstance).trans TA_provable_localReflectionOn_iff

theorem provabilityLogicOn_Sigma1_TA_eq_AV_iff :
    T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐀𝐕 ↔
      ¬T.SoundOnHierarchy 𝚺 1 ∧ T.height = ⊤ := by
  rw [provabilityLogicOn_Sigma1_eq_AV_iff, TA_provable_localReflectionOn_iff, and_comm]
  simp only [TA_provable_letterlessInterpret_alpha_iff, ENat.eq_top_iff_forall_ne,
    ne_comm (a := T.height)]

/-- Exactly one of the following holds.

1. `T` is `𝚺ᴬ₁`-sound, and the logic is `𝐒𝐕`.
2. `T` is not `𝚺ᴬ₁`-sound and has height `⊤`, and the logic is `𝐀𝐕`.
3. `T` has height `n` for some `n`, and the logic is `𝐆𝐋𝐕β {n}ᶜ`.
-/
theorem provabilityLogicOn_Sigma1_TA_classification :
    letI L := T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
    [ T.SoundOnHierarchy 𝚺 1 ∧ L = 𝐒𝐕,
      ¬T.SoundOnHierarchy 𝚺 1 ∧ T.height = ⊤ ∧ L = 𝐀𝐕,
      ∃ n : ℕ, T.height = n ∧ L = 𝐆𝐋𝐕β {n}ᶜ (by simp)
    ].OAOO := by
  have h : T.SoundOnHierarchy 𝚺 1 → T.height = ⊤ :=
    fun _ ↦ Arithmetic.height_eq_top_of_sigma1_sound T
  oaoo_split
  · by_cases hs : T.SoundOnHierarchy 𝚺 1
    · disj 1
      exact ⟨hs, provabilityLogicOn_Sigma1_TA_eq_SV_iff.mpr hs⟩
    by_cases ht : T.height = ⊤
    · disj 2
      exact ⟨hs, ht, provabilityLogicOn_Sigma1_TA_eq_AV_iff.mpr ⟨hs, ht⟩⟩
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
      disj 3
      exact ⟨n, hn.symm, provabilityLogicOn_Sigma1_TA_eq_GLVBeta_iff.mpr hn.symm⟩
  all_goals simp +contextual [h]

end FFL.ProvabilityLogic

end
