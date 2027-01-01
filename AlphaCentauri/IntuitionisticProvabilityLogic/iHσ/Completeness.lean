module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.SolovayFunction.Completeness
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Arithmetic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Conservativity

/-!
# The `𝚺ᴬ₁`-provability logic of `𝗛𝗔`

A modal formula is a theorem of `𝐢𝐇𝛔` iff its interpretation under every `𝚺ᴬ₁`-realization is
provable in `𝗛𝗔`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.iHσ

open Entailment FirstOrder
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α : Type*} {A : Formula α}

/-- - [AM18] -/
theorem sigma1_arithmetical_completeness_tfae [DecidableEq α] : [
    ∀ f : Sigma1Realization α, 𝗛𝗔 ⊢ A.interpret f.toRealization 𝗛𝗔.standardProvability,
    𝐢𝐆𝐋𝐂 ⊢ A.tnnilApprox,
    𝐢𝐇𝛔 ⊢ A].TFAE := by
  tfae_have 1 → 2 := by
    intro h
    by_contra h'
    obtain ⟨f, hf⟩ := iGLC.exists_sigma1Realization_unprovable_interpret
      (Formula.isTNNIL_tnnilApprox A).isTNNILBox h'
    exact hf <| Formula.provable_interpret_tnnilApprox_iff.mpr <| h f
  tfae_have 2 → 3 := provable_iff_iGLC_tnnilApprox.mpr
  tfae_have 3 → 1 := fun h _ ↦ arithmetical_soundness h
  tfae_finish

/-- A modal formula is a theorem of `𝐢𝐇𝛔` iff its interpretation under every `𝚺ᴬ₁`-realization is
provable in `𝗛𝗔`.

- [AM18] -/
theorem sigma1_arithmetical_completeness_iff : 𝐢𝐇𝛔 ⊢ A ↔
    ∀ f : Sigma1Realization α, 𝗛𝗔 ⊢ A.interpret f.toRealization 𝗛𝗔.standardProvability := by
  classical
  exact sigma1_arithmetical_completeness_tfae.out 3 1

/-- The `𝚺ᴬ₁`-provability logic of `𝗛𝗔` is `𝐢𝐇𝛔`.

- [AM18] -/
theorem provabilityLogicOn_sigma1_eq :
    𝗛𝗔.provabilityLogicOn 𝗛𝗔.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) = (𝐢𝐇𝛔 : Logic α) :=
  Set.ext fun _ ↦ sigma1_arithmetical_completeness_iff.symm

end FFL.IntuitionisticProvabilityLogic.Logic.iHσ

end
