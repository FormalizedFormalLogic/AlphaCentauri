module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Completeness
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσStar.Arithmetic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσStar.TNNIL

/-!
# The `𝚺ᴬ₁`-provability logic of `𝗛𝗔⋆`

A modal formula is a theorem of `𝐢𝐇𝛔*` iff its interpretation under every `𝚺ᴬ₁`-realization is
provable in `𝗛𝗔⋆`, and iff its box translation is a theorem of `𝐢𝐇𝛔`.

- [AM19]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.iHσStar

open Entailment FirstOrder FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α : Type*} {A : Formula α}

/-- - [AM19] -/
theorem provable_iff_boxTranslation : 𝐢𝐇𝛔* ⊢ A ↔ 𝐢𝐇𝛔 ⊢ A.boxTranslation := by
  classical
  use iHσ.boxTranslation_of_iHσStar
  intro h
  obtain ⟨B, hB, hB'⟩ := Formula.exists_tnnilBox_provable_iff A
  apply K_right hB ⨀ of_iGLC _
  by_contra h'
  obtain ⟨f, hf⟩ := iGLC.exists_sigma1Realization_unprovable_interpret B.prop h'
  exact hf <| iHσ.arithmetical_soundness <| K_left hB' ⨀ h

/-- A modal formula is a theorem of `𝐢𝐇𝛔*` iff its interpretation under every `𝚺ᴬ₁`-realization is
provable in `𝗛𝗔⋆`.

- [AM19] -/
theorem sigma1_arithmetical_completeness_iff : 𝐢𝐇𝛔* ⊢ A ↔
    ∀ f : Sigma1Realization α, 𝗛𝗔⋆ ⊢ A.interpret f.toRealization 𝗛𝗔⋆.standardProvability :=
  provable_iff_boxTranslation.trans <| iHσ.sigma1_arithmetical_completeness_iff.trans <|
    forall_congr' fun _ ↦ HeytingArithmeticStar.provable_interpret_iff.symm

/-- The `𝚺ᴬ₁`-provability logic of `𝗛𝗔⋆` is `𝐢𝐇𝛔*`.

- [AM19] -/
theorem provabilityLogicOn_sigma1_eq :
    𝗛𝗔⋆.provabilityLogicOn 𝗛𝗔⋆.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) =
      (𝐢𝐇𝛔* : Logic α) :=
  Set.ext fun _ ↦ sigma1_arithmetical_completeness_iff.symm

end FFL.IntuitionisticProvabilityLogic.Logic.iHσStar

end
