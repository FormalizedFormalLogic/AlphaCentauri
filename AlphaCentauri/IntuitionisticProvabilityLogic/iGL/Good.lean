module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Unravelling
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic

/-!
# Completeness of `𝐢𝐆𝐋` for good Kripke models
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.iGL

open Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A : Formula α}

/-- - [Moj22] -/
theorem good_TFAE : [
    𝐢𝐆𝐋 ⊢ A,
    ∀ {κ : Type u} (K : Model κ α), [K.IsGood] → K ⊧ A,
    ∀ {κ : Type u} (K : Model κ α), [K.IsGood] → ∀ x : K.World, IsRoot x → x ⊩ A
  ].TFAE := by
  tfae_have 1 → 2 := fun h _ K _ ↦ sound K h
  tfae_have 2 → 3 := fun h _ K _ x _ ↦ h K x
  tfae_have 3 → 1 := fun h ↦ iff_valid_finite.mpr fun K _ x ↦
    unravelling.forces_iff.mp <| h (K.unravelling x) _ unravelling.isRoot_nil
  tfae_finish

theorem iff_valid_good : 𝐢𝐆𝐋 ⊢ A ↔ ∀ {κ : Type u} (K : Model κ α), [K.IsGood] → K ⊧ A :=
  good_TFAE.out 1 2

theorem iff_forces_root_good :
    𝐢𝐆𝐋 ⊢ A ↔
      ∀ {κ : Type u} (K : Model κ α), [K.IsGood] → ∀ x : K.World, IsRoot x → x ⊩ A :=
  good_TFAE.out 1 3

end FFL.IntuitionisticProvabilityLogic.Logic.iGL

end
