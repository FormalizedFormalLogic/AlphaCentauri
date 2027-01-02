module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLLei.Basic

/-!
# Formulas unprovable in `𝐢𝐆𝐋𝐋𝐞𝐢`

A finite gathering Kripke countermodel to the formalized Markov rule for `□⊥`.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Kripke Kripke.Model Kripke.Model.World

namespace Logic.iGLLei

variable {α : Type*}

/-- Worlds `0 ⊏ 1 ⊏ 2` with `1 ≼ 2`; no atom holds. -/
private abbrev gatheringChainModel : Model (Fin 3) α where
  IRel' x y := x = y ∨ x = 1 ∧ y = 2
  MRel' x y := x < y
  Val' _ _ := False
  iRel_refl _ := .inl rfl
  iRel_trans _ _ := by omega
  val_persistent _ h := h
  mRel_of_iRel_mRel _ _ := by omega

private instance : (gatheringChainModel (α := α)).IsFiniteGL where
  trans _ _ _ := lt_trans
  irrefl := lt_irrefl

private instance : (gatheringChainModel (α := α)).IsGathering where
  gathering {x y z} Rxy Ryz := by
    change Fin 3 at x y z
    change x < y at Rxy
    change y < z at Ryz
    change y = z ∨ y = 1 ∧ z = 2
    omega

private lemma forces_gatheringChainModel_box_bot_two :
    (2 : (gatheringChainModel (α := α)).World) ⊩ □⊥ :=
  fun y (R : (2 : Fin 3) < y) ↦ by omega

/-- The formalized Markov rule for `□⊥`. -/
theorem unprovable_box_dne_box_bot : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊬ (□(∼∼□⊥) 🡒 □□⊥ : Formula α) := by
  by_contra h
  have h₁ : (0 : (gatheringChainModel (α := α)).World) ⊩ □(∼∼□⊥) := by
    intro x R y hxy hy
    apply hy 2 _ forces_gatheringChainModel_box_bot_two
    change Fin 3 at x y
    change 0 < x at R
    change x = y ∨ x = 1 ∧ y = 2 at hxy
    change y = 2 ∨ y = 1 ∧ (2 : Fin 3) = 2
    omega
  exact sound gatheringChainModel h 0 0 (.inl rfl) h₁ 1 (show (0 : Fin 3) < 1 by decide) 2
    (show (1 : Fin 3) < 2 by decide)

end Logic.iGLLei

end FFL.IntuitionisticProvabilityLogic

end
