module

public import AlphaCentauri.IntuitionisticProvabilityLogic.LLePlus.Conservativity
public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.TNNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.TNNIL

/-!
# Reduction of `𝐢𝐇𝛔` to `𝐢𝐆𝐋𝐂`

A modal formula is a theorem of `𝐢𝐇𝛔` iff its TNNIL approximation is a theorem of `𝐢𝐆𝐋𝐂`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.iHσ

open Entailment Formula normalOf

variable {α : Type*} {A : Formula α}

/-- - [AM18] -/
theorem provable_iff_iGLC_tnnilApprox [DecidableEq α] : 𝐢𝐇𝛔 ⊢ A ↔ 𝐢𝐆𝐋𝐂 ⊢ A.tnnilApprox := by
  constructor
  · apply normalOf.tnnilApprox
    rintro _ (((hB | ⟨a, rfl⟩) | ⟨B, rfl⟩) | ⟨B, C, h, rfl⟩)
    · exact iGLC.provable_tnnilApprox_of_iGLCa <| axm <| .inl hB
    · exact iGLC.provable_tnnilApprox_of_iGLCa iGLCa.axiomCPa
    · exact provable_tnnilApprox_box_imp_box <|
        iGLC.provable_tnnilApprox_imp_tnnilApprox_of_preservativityDerivable <|
          .leivant Set.subset_union_right B
    · exact provable_tnnilApprox_box_imp_box <|
        iGLC.provable_tnnilApprox_imp_tnnilApprox_of_sigmaRel h
  · exact fun h ↦ provable_tnnilApprox_imp ⨀
      of_LLePlus (LLePlus.of_iGLC_of_isTNNIL (isTNNIL_tnnilApprox A) h)

/-- - [AM18] -/
theorem provable_iff_iGLC_of_isTNNIL (hA : A.IsTNNIL) : 𝐢𝐇𝛔 ⊢ A ↔ 𝐢𝐆𝐋𝐂 ⊢ A := by
  classical
  have h : 𝐢𝐆𝐋𝐂 ⊢ A 🡘 A.tnnilApprox := provable_iff_tnnilApprox_of_isTNNIL hA
  exact provable_iff_iGLC_tnnilApprox.trans ⟨(K_right h ⨀ ·), (K_left h ⨀ ·)⟩

end FFL.IntuitionisticProvabilityLogic.Logic.iHσ

end
