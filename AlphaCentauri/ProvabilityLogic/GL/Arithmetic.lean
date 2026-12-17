module

public import AlphaCentauri.ProvabilityLogic.Arithmetic.SolovaySentences
public import Foundation.ProvabilityLogic.GL.Arithmetic

/-! # Arithmetical completeness of `𝐆𝐋` over `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic

namespace FFL.ProvabilityLogic

open FirstOrder Arithmetic EA.SolovaySentences ProvabilityAbstraction
open Kripke Kripke.Model.World

universe u

variable {α : Type u} {A : Formula α} {T : ArithmeticTheory} [T.ElementaryPresented] [𝗘𝗔 ⪯ T]

/-- - [AB05, Theorem 33] -/
theorem Logic.GL.arithmetical_completeness_of_height_eq_top_of_elementaryArithmetic
    (height : T.elementaryProvability.height = ⊤) :
    (∀ f : Realization α ℒₒᵣ, T ⊢ A.interpret f T.elementaryProvability) → 𝐆𝐋 ⊢ A := by
  contrapose!
  intro hA
  obtain ⟨κ, _, M, _, hA⟩ :
      ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α) (_ : M.IsFiniteGL),
        M.root ⊮ A := by
    simpa using Logic.GL.iff_root_forces.not.mp hA
  have : Fintype M.World := Fintype.ofFinite _
  exact unprovable_realization_exists_of_elementaryArithmetic M hA (by simp [height])

/-- - [AB05, Theorem 33] -/
theorem Logic.GL.arithmetical_completeness_iff_of_elementaryArithmetic [T.SoundOnHierarchy 𝚺 1] :
    𝐆𝐋 ⊢ A ↔ ∀ f : Realization α ℒₒᵣ, T ⊢ A.interpret f T.elementaryProvability := by
  have : 𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  exact ⟨fun h _ ↦ Entailment.WeakerThan.pbl (Logic.GL.arithmetical_soundness (T := 𝗘𝗔) h),
    arithmetical_completeness_of_height_eq_top_of_elementaryArithmetic
      T.elementaryProvability.height_eq_top_of_sound_and_consistent⟩

end FFL.ProvabilityLogic
