module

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

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula

universe u

variable {α : Type u} {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {n : ℕ}

/-! ### Relative to a consistent theory with local reflection -/

theorem provabilityLogicOn_Sigma1_eq_SV_of_reflection [𝗜𝚺₁ ⪯ U] (hU : Consistent U)
    (h : U ⊢* T.standardProvability.reflOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐒𝐕 := by
  have h₁ := SV_weakerThan_provabilityLogicOn_Sigma1 (α := α) h
  exact Logic.weakerThan_antisymm (provabilityLogicOn_Sigma1_weakerThan_SV hU <|
    Set.eq_univ_of_forall fun _ ↦ mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mpr <|
      h₁.subset Logic.SV.provable_alpha) h₁

theorem provabilityLogicOn_Sigma1_eq_SV_iff [𝗜𝚺₁ ⪯ U] [Nonempty α] (hU : Consistent U) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐒𝐕 ↔
      U ⊢* T.standardProvability.reflOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) := by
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

lemma mem_persistentTrace_provabilityLogicOn_Sigma1_TA_iff :
    n ∈ (T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace ↔
      T.height ≠ n :=
  mem_persistentTrace_provabilityLogicOn_Sigma1_iff.trans
    ⟨fun h ↦ (models_alpha_iff _).mp <| TA.provable_iff.mp <| h ⟨⟨fun _ ↦ ⊥⟩, by simp⟩,
      fun h f ↦ TA.provable_iff.mpr <| (models_alpha_iff f.toRealization).mpr h⟩

theorem provabilityLogicOn_Sigma1_TA_eq_GLVBeta_iff :
    T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) =
      𝐆𝐋𝐕β {n}ᶜ (by simp) ↔ T.height = n := by
  constructor
  · intro h
    by_contra hn
    have h₁ := mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mp <|
      mem_persistentTrace_provabilityLogicOn_Sigma1_TA_iff (α := α) |>.mpr hn
    rw [h] at h₁
    simpa using Logic.GLVBeta.mem_iff.mp h₁
  · intro hn
    have h : ∼alpha n ∈
        T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) := fun f ↦
      TA.provable_iff.mpr <| by simp [standardInterpret, models_alpha_iff f.toRealization, hn]
    have hS : ¬T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕 :=
      fun hS ↦ unprovable_bot <| hS.wk h ⨀ Logic.SV.provable_alpha
    apply (provabilityLogicOn_Sigma1_eq_GLVBeta hS).trans
    congr 1
    ext m
    rw [mem_persistentTrace_provabilityLogicOn_Sigma1_TA_iff, hn]
    simp [eq_comm]

variable [Nonempty α]

theorem provabilityLogicOn_Sigma1_TA_eq_SV_iff :
    T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐒𝐕 ↔
      T.SoundOnHierarchy 𝚺 1 := by
  rw [Arithmetic.soundOnHierarchy_iff_models_reflection]
  constructor
  · intro h σ hσ
    exact TA.provable_iff.mp <|
      (provabilityLogicOn_Sigma1_eq_SV_iff inferInstance).mp h ⟨σ, hσ, rfl⟩
  · intro h
    apply provabilityLogicOn_Sigma1_eq_SV_of_reflection inferInstance
    rintro _ ⟨σ, hσ, rfl⟩
    exact TA.provable_iff.mpr (h σ hσ)

theorem provabilityLogicOn_Sigma1_TA_eq_AV_iff :
    T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐀𝐕 ↔
      ¬T.SoundOnHierarchy 𝚺 1 ∧ T.height = ⊤ := by
  rw [← provabilityLogicOn_Sigma1_TA_eq_SV_iff (α := α)]
  constructor
  · intro h
    use fun h' ↦ (Logic.strictlyWeakerThan_iff.mp inferInstance).ne (h.symm.trans h')
    apply ENat.eq_top_iff_forall_ne.mpr
    intro n
    symm
    apply mem_persistentTrace_provabilityLogicOn_Sigma1_TA_iff (α := α) |>.mp
    rw [h]
    exact Logic.persistentTrace_subset_of_mem (A := alpha n)
      (Logic.GLVAlpha.mem_iff.mpr (by simp)) (by simp)
  · rintro ⟨h, hT⟩
    have h₁ := Set.eq_univ_of_forall fun n ↦
      mem_persistentTrace_provabilityLogicOn_Sigma1_TA_iff (T := T) (α := α) (n := n) |>.mpr <| by
        simp [hT]
    exact provabilityLogicOn_Sigma1_eq_AV_or_eq_SV h₁
      (provabilityLogicOn_Sigma1_weakerThan_SV inferInstance h₁) |>.resolve_right h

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
    · disj 1; exact ⟨hs, provabilityLogicOn_Sigma1_TA_eq_SV_iff.mpr hs⟩
    by_cases ht : T.height = ⊤
    · disj 2; exact ⟨hs, ht, provabilityLogicOn_Sigma1_TA_eq_AV_iff.mpr ⟨hs, ht⟩⟩
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
      disj 3; exact ⟨n, hn.symm, provabilityLogicOn_Sigma1_TA_eq_GLVBeta_iff.mpr hn.symm⟩
  all_goals simp +contextual [h]

end FFL.ProvabilityLogic

end
