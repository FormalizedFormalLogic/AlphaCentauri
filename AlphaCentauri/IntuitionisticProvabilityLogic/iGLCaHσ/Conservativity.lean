module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Axiomatization
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Conservativity

/-!
# Reduction of `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` to `𝐢𝐆𝐋𝐂`

A modal formula is a theorem of `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` iff its TNNIL approximation is a theorem of `𝐢𝐆𝐋𝐂`. Hence
`𝐢𝐆𝐋𝐂𝐚𝐇𝛔` and `𝐢𝐇𝛔` have the same theorems.

- [AM18]
- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.iGLCaHσ

open Entailment Formula normalOf

variable {ν π : Type*} {A B : Formula (ν ⊕ π)}

@[grind ←]
lemma box_imp_box_of_preservativityDerivable
    (h : 𝐢𝐆𝐋𝐂𝐚.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes ∪ leAxioms) A B) :
    𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ □A 🡒 □B :=
  preservativityExtension.box_imp_box_of_preserves <|
    iGLCa.goodCompleteCa.preserves_of_preservativityDerivable h

/-- - [Moj22] -/
@[simp, grind .]
theorem axiomLePlus : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ □A 🡒 □A.leivant :=
  box_imp_box_of_preservativityDerivable <| .leivant Set.subset_union_right A

/-- - [Moj22] -/
@[grind →]
theorem of_LLePlus (h : 𝐋𝐋𝐞⁺ ⊢ A) : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A := by
  apply of_forall_axm _ h
  rintro _ (hB | ⟨B, rfl⟩)
  · exact preservativityExtension.of_provable <| axm hB
  · exact axiomLePlus

section

variable [DecidableEq ν] [DecidableEq π]

lemma provable_box_tnnilBoxApprox_imp : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ □A.tnnilBoxApprox 🡒 □A.tnnilApprox := by
  apply box_imp_box_of_preservativityDerivable
  apply (PreservativityDerivable.nnilApprox A.tnnilBoxApprox).mono (IPC.subset_normalOf _)
    subset_rfl Set.subset_union_left |>.cut
  apply PreservativityDerivable.imp <|
    provable_imp_tnnilApprox (isNNIL_toPropositional.mpr isNNIL_nnilApprox) _
  rw [toPropositional_eq_outer_subst]
  exact Propositional.Logic.Int.provable_subst IPC.nnilApprox_imp

/-- - [Moj22] -/
@[simp, grind .]
theorem provable_iff_tnnilBoxApprox : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A 🡘 A.tnnilBoxApprox := by
  induction A with
  | atom | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB => exact ECC_of_E_of_E ihA ihB
  | box A ih =>
    exact E_intro (C_trans (box_mono <| K_left ih) provable_box_tnnilBoxApprox_imp)
      (box_mono <| C_trans provable_tnnilApprox_imp_tnnilBoxApprox <| K_right ih)

/-- - [Moj22] -/
@[simp, grind .]
theorem provable_tnnilApprox_imp : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A.tnnilApprox 🡒 A :=
  C_trans provable_tnnilApprox_imp_tnnilBoxApprox <| K_right provable_iff_tnnilBoxApprox

/-- - [AM18]
- [Moj22] -/
theorem provable_iff_iGLC_tnnilApprox : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A ↔ 𝐢𝐆𝐋𝐂 ⊢ A.tnnilApprox := by
  constructor
  · apply normalOf.tnnilApprox
    rintro _ (hB | ⟨B, C, h, rfl⟩)
    · exact iGLC.provable_tnnilApprox_of_iGLCa hB
    · exact provable_tnnilApprox_box_imp_box <|
        iGLC.provable_tnnilApprox_imp_tnnilApprox_of_preservativityDerivable <|
          iGLCa.goodCompleteCa.preserves_iff_preservativityDerivable.mp h
  · exact fun h ↦ provable_tnnilApprox_imp ⨀
      of_LLePlus (LLePlus.of_iGLC_of_isTNNIL (isTNNIL_tnnilApprox A) h)

end

/-- `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` and `𝐢𝐇𝛔` have the same theorems.

- [Moj22] -/
theorem provable_iff_iHσ : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A ↔ 𝐢𝐇𝛔 ⊢ A := by
  classical
  exact provable_iff_iGLC_tnnilApprox.trans iHσ.provable_iff_iGLC_tnnilApprox.symm

/-- - [AM18]
- [Moj22] -/
theorem provable_iff_iGLC_of_isTNNIL (hA : A.IsTNNIL) : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A ↔ 𝐢𝐆𝐋𝐂 ⊢ A :=
  provable_iff_iHσ.trans <| iHσ.provable_iff_iGLC_of_isTNNIL hA

end FFL.IntuitionisticProvabilityLogic.Logic.iGLCaHσ

end
