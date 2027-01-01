module

public import AlphaCentauri.FirstOrder.Incompleteness.Intuitionistic.ProvableDisjunction
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Arithmetic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.GL
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLLei.Basic
public import Foundation.ProvabilityLogic.GLPlusBoxBot.Basic

/-!
# Arithmetical soundness of `𝐢𝐆𝐋𝐋𝐞𝐢` for `𝗛𝗔`

The provability logic of `𝗛𝗔` contains `𝐢𝐆𝐋𝐋𝐞𝐢`, and is not contained in `𝐆𝐋` under the classical
reading.

- [Vis02]
- [Vis82]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic FirstOrder.ProvabilityAbstraction

variable {α : Type*} {A : Formula α}

/-- Every theorem of `𝐢𝐆𝐋𝐋𝐞𝐢` is provable in `𝗛𝗔` under every interpretation.

- [Vis02] -/
theorem Logic.iGLLei.arithmetical_soundness {f : Realization α ℒₒᵣ} (h : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ A) :
    𝗛𝗔 ⊢ A.interpret f 𝗛𝗔.standardProvability := by
  induction h with
  | axm hA =>
    rcases hA with (⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨B, C, rfl⟩
    · exact Provabilityᵢ.D3
    · exact Provabilityᵢ.formalized_löb_theorem
    · exact HeytingArithmetic.provable_standardProvability_or
  | nec _ ih => exact Provabilityᵢ.D1 ih
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | axiomK => exact Provabilityᵢ.D2
  | _ => simp only [Formula.interpret]; int_prover

/-- `𝐢𝐆𝐋𝐋𝐞𝐢` is contained in the provability logic of `𝗛𝗔`.

- [Vis02] -/
theorem Logic.iGLLei.subset_provabilityLogic_heytingArithmetic :
    (𝐢𝐆𝐋𝐋𝐞𝐢 : Logic α) ⊆ 𝗛𝗔.provabilityLogic 𝗛𝗔.standardProvability :=
  fun _ h _ ↦ arithmetical_soundness h

@[simp, grind .]
theorem _root_.FFL.FirstOrder.Arithmetic.HeytingArithmetic.provabilityLogic_provable_box_lem_box_imp
    (A : Formula α) : 𝗛𝗔.provabilityLogic 𝗛𝗔.standardProvability ⊢ □(□A ⋎ ∼□A) 🡒 □□A :=
  fun _ ↦ HeytingArithmetic.provable_standardProvability_or_neg_standardProvability

/-- The provability logic of `𝗛𝗔` is not contained in `𝐆𝐋` under the classical reading.

- [Vis82] -/
theorem _root_.FFL.FirstOrder.Arithmetic.HeytingArithmetic.provabilityLogic_not_subset_GL :
    ¬(𝗛𝗔.provabilityLogic 𝗛𝗔.standardProvability : Logic α) ⊆ {A | 𝐆𝐋 ⊢ Aᶜ} := by
  intro h
  exact ProvabilityLogic.Logic.GL.unprovable_boxItr_bot 2 <|
    h (HeytingArithmetic.provabilityLogic_provable_box_lem_box_imp ⊥) ⨀
      Logic.iGL.provable_toClassical_box_lem (□⊥)

end FFL.IntuitionisticProvabilityLogic
