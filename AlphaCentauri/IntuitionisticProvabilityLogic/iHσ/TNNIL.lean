module

public import AlphaCentauri.IntuitionisticProvabilityLogic.TNNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Basic
public import Foundation.Meta.IntProver

/-!
# The TNNIL algorithm in `𝐢𝐇𝛔`

Every modal formula is related by `▶` to its TNNIL approximation in both directions, and `𝐢𝐇𝛔`
proves the corresponding equivalences.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

variable {α : Type*} {A B : Formula α}

namespace Formula.SigmaRel

lemma of_top_imp (h : ⊤ ▶ A 🡒 B) : A ▶ B :=
  trans (andIntro (trans (ofProvable <| C_of_conseq Entailment.verum) h) (.refl A)) <|
    ofProvable <| CK_iff_CC.mpr C_id

lemma top_box_imp_box (h : A ▶ B) : ⊤ ▶ □A 🡒 □B :=
  trans (ofProvable <| C_of_conseq C_id) <| boxImp A <| box h

end Formula.SigmaRel

variable [DecidableEq α]

@[simp, grind .]
lemma Logic.normalOf.provable_tnnilApprox_imp_tnnilBoxApprox {𝔸 : Set (Formula α)} :
    normalOf 𝔸 ⊢ A.tnnilApprox 🡒 A.tnnilBoxApprox := by
  apply of_toPropositional
  simpa using Propositional.Formula.provable_nnilApprox_imp _

namespace Formula

/-! ### The relation `▶` -/

private lemma sigmaRel_of_top_sigmaRel_iff (h : ⊤ ▶ A 🡘 A.tnnilBoxApprox) :
    A ▶ A.tnnilApprox ∧ A.tnnilApprox ▶ A := by
  constructor
  · apply (SigmaRel.of_top_imp <| h.trans <| .ofProvable and₁).trans
    apply SigmaRel.of_toPropositional
    simpa using Propositional.Formula.sigmaRel_nnilApprox _
  · exact .trans (.ofProvable Logic.normalOf.provable_tnnilApprox_imp_tnnilBoxApprox) <|
      .of_top_imp <| h.trans <| .ofProvable and₂

lemma top_sigmaRel_iff_tnnilBoxApprox (A : Formula α) : ⊤ ▶ A 🡘 A.tnnilBoxApprox := by
  induction A with
  | atom | falsum => exact .ofProvable <| C_of_conseq E_id
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    apply (ihA.andIntro ihB).trans <| .ofProvable _
    simp only [tnnilBoxApprox_and, tnnilBoxApprox_or, tnnilBoxApprox_imp]
    int_prover
  | box A ih =>
    obtain ⟨h₁, h₂⟩ := sigmaRel_of_top_sigmaRel_iff ih
    exact h₁.top_box_imp_box.andIntro h₂.top_box_imp_box

/-- - [AM18] -/
@[simp, grind .]
theorem sigmaRel_tnnilApprox (A : Formula α) : A ▶ A.tnnilApprox :=
  (sigmaRel_of_top_sigmaRel_iff <| top_sigmaRel_iff_tnnilBoxApprox A).left

/-- - [AM18] -/
@[simp, grind .]
theorem tnnilApprox_sigmaRel (A : Formula α) : A.tnnilApprox ▶ A :=
  (sigmaRel_of_top_sigmaRel_iff <| top_sigmaRel_iff_tnnilBoxApprox A).right

end Formula

/-! ### Equivalences in `𝐢𝐇𝛔` -/

namespace Logic.iHσ

/-- - [AM18] -/
@[simp, grind .]
theorem provable_box_iff_box_tnnilApprox : 𝐢𝐇𝛔 ⊢ □A 🡘 □A.tnnilApprox :=
  E_intro (box_imp_box_of_sigmaRel <| sigmaRel_tnnilApprox A)
    (box_imp_box_of_sigmaRel <| tnnilApprox_sigmaRel A)

/-- - [AM18] -/
@[simp, grind .]
theorem provable_iff_tnnilBoxApprox : 𝐢𝐇𝛔 ⊢ A 🡘 A.tnnilBoxApprox := by
  induction A with
  | atom | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB => exact ECC_of_E_of_E ihA ihB
  | box A => exact provable_box_iff_box_tnnilApprox

@[simp, grind .]
theorem provable_tnnilApprox_imp : 𝐢𝐇𝛔 ⊢ A.tnnilApprox 🡒 A :=
  C_trans normalOf.provable_tnnilApprox_imp_tnnilBoxApprox <| K_right provable_iff_tnnilBoxApprox

end Logic.iHσ

end FFL.IntuitionisticProvabilityLogic

end
