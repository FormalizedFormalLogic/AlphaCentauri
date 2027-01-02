module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Unprovable
public import AlphaCentauri.IntuitionisticProvabilityLogic.ToClassical
public import Foundation.ProvabilityLogic.GL.Basic

/-!
# `𝐢𝐆𝐋` is strictly included in `𝐆𝐋`

The classical reading of every theorem of `𝐢𝐆𝐋` is a theorem of `𝐆𝐋`, and the converse fails.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

namespace Logic.iGL

variable {α : Type*} {A : Formula α}

theorem toClassical (h : 𝐢𝐆𝐋 ⊢ A) : 𝐆𝐋 ⊢ Aᶜ := by
  induction (h : Logic.NormalOf _ A) with
  | axm hA =>
    rcases hA with ⟨B, rfl⟩ | ⟨B, rfl⟩
    · exact ProvabilityLogic.Logic.GL.axiom4
    · exact ProvabilityLogic.Logic.GL.axiomL
  | mdp _ _ ih₁ ih₂ => exact ProvabilityLogic.Logic.normalOf.mdp ih₁ ih₂
  | nec _ ih => exact ProvabilityLogic.Logic.normalOf.nec ih
  | verum => exact ProvabilityLogic.Logic.normalOf.verum
  | implyK => exact ProvabilityLogic.Logic.normalOf.implyK
  | implyS => exact ProvabilityLogic.Logic.normalOf.implyS
  | andElimL => exact ProvabilityLogic.Logic.normalOf.andElimL
  | andElimR => exact ProvabilityLogic.Logic.normalOf.andElimR
  | andIntro => exact ProvabilityLogic.Logic.normalOf.andIntro
  | orIntroL => exact ProvabilityLogic.Logic.normalOf.orIntroL
  | orIntroR => exact ProvabilityLogic.Logic.normalOf.orIntroR
  | orElim => exact ProvabilityLogic.Logic.normalOf.orElim
  | efq => exact Entailment.efq
  | axiomK => exact ProvabilityLogic.Logic.normalOf.axiomK

/-! ### Classical readings provable in `𝐆𝐋` -/

lemma provable_toClassical_lem (A : Formula α) : 𝐆𝐋 ⊢ (A ⋎ ∼A)ᶜ := by
  simp only [Formula.toClassical_or, Formula.toClassical_neg]
  cl_prover

lemma provable_toClassical_dne (A : Formula α) : 𝐆𝐋 ⊢ (∼∼A 🡒 A)ᶜ := by
  simp only [Formula.toClassical_imp, Formula.toClassical_neg]
  cl_prover

lemma provable_toClassical_box_lem (A : Formula α) : 𝐆𝐋 ⊢ (□(A ⋎ ∼A))ᶜ :=
  ProvabilityLogic.Logic.normalOf.nec <| provable_toClassical_lem A

lemma provable_toClassical_box_dne (A : Formula α) : 𝐆𝐋 ⊢ (□(∼∼A 🡒 A))ᶜ :=
  ProvabilityLogic.Logic.normalOf.nec <| provable_toClassical_dne A

lemma provable_toClassical_neg_box_imp_neg_box_neg_neg (A : Formula α) :
    𝐆𝐋 ⊢ (∼□A 🡒 ∼□(∼∼A))ᶜ := by
  simp only [Formula.toClassical_imp, Formula.toClassical_neg, Formula.toClassical_box]
  have h : 𝐆𝐋 ⊢ □(∼∼Aᶜ) 🡒 □Aᶜ := ProvabilityLogic.Logic.normalOf.box_mono (by cl_prover)
  cl_prover [h]

/-! ### Strict inclusion -/

theorem ssubset_GL : 𝐢𝐆𝐋 ⊂ {A : Formula α | 𝐆𝐋 ⊢ Aᶜ} :=
  (Set.ssubset_iff_of_subset fun _ ↦ toClassical).mpr
    ⟨_, provable_toClassical_lem (□⊥), unprovable_lem_box_bot⟩

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
