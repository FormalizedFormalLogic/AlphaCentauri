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
lemma Logic.normalOf.provable_TNNILApprox_imp_TNNILBoxApprox {𝔸 : Set (Formula α)} :
    normalOf 𝔸 ⊢ A.TNNILApprox 🡒 A.TNNILBoxApprox := by
  apply of_toPropositional
  simpa using Propositional.Formula.provable_NNILApprox_imp _

namespace Formula

/-! ### The relation `▶` -/

private lemma sigmaRel_of_top_sigmaRel_iff (h : ⊤ ▶ A 🡘 A.TNNILBoxApprox) :
    A ▶ A.TNNILApprox ∧ A.TNNILApprox ▶ A := by
  constructor
  · apply (SigmaRel.of_top_imp <| h.trans <| .ofProvable and₁).trans
    apply SigmaRel.of_toPropositional
    simpa using Propositional.Formula.sigmaRel_NNILApprox _
  · exact .trans (.ofProvable Logic.normalOf.provable_TNNILApprox_imp_TNNILBoxApprox) <|
      .of_top_imp <| h.trans <| .ofProvable and₂

lemma top_sigmaRel_iff_TNNILBoxApprox (A : Formula α) : ⊤ ▶ A 🡘 A.TNNILBoxApprox := by
  induction A with
  | atom | falsum => exact .ofProvable <| C_of_conseq E_id
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    apply (ihA.andIntro ihB).trans <| .ofProvable _
    simp only [TNNILBoxApprox_and, TNNILBoxApprox_or, TNNILBoxApprox_imp]
    int_prover
  | box A ih =>
    obtain ⟨h₁, h₂⟩ := sigmaRel_of_top_sigmaRel_iff ih
    exact h₁.top_box_imp_box.andIntro h₂.top_box_imp_box

/-- - [AM18] -/
@[simp, grind .]
theorem sigmaRel_TNNILApprox (A : Formula α) : A ▶ A.TNNILApprox :=
  (sigmaRel_of_top_sigmaRel_iff <| top_sigmaRel_iff_TNNILBoxApprox A).left

/-- - [AM18] -/
@[simp, grind .]
theorem TNNILApprox_sigmaRel (A : Formula α) : A.TNNILApprox ▶ A :=
  (sigmaRel_of_top_sigmaRel_iff <| top_sigmaRel_iff_TNNILBoxApprox A).right

end Formula

/-! ### Equivalences in `𝐢𝐇𝛔` -/

namespace Logic.iHσ

/-- - [AM18] -/
@[simp, grind .]
theorem provable_box_iff_box_TNNILApprox : 𝐢𝐇𝛔 ⊢ □A 🡘 □A.TNNILApprox :=
  E_intro (box_imp_box_of_sigmaRel <| sigmaRel_TNNILApprox A)
    (box_imp_box_of_sigmaRel <| TNNILApprox_sigmaRel A)

/-- - [AM18] -/
@[simp, grind .]
theorem provable_iff_TNNILBoxApprox : 𝐢𝐇𝛔 ⊢ A 🡘 A.TNNILBoxApprox := by
  induction A with
  | atom | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB => exact ECC_of_E_of_E ihA ihB
  | box A => exact provable_box_iff_box_TNNILApprox

@[simp, grind .]
theorem provable_TNNILApprox_imp : 𝐢𝐇𝛔 ⊢ A.TNNILApprox 🡒 A :=
  C_trans normalOf.provable_TNNILApprox_imp_TNNILBoxApprox <| K_right provable_iff_TNNILBoxApprox

end Logic.iHσ

end FFL.IntuitionisticProvabilityLogic

end
