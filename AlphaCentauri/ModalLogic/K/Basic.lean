module

public import AlphaCentauri.ModalLogic.Gentzen.Kripke

/-!
# The logic `𝐊`

## References

- [CZ97]
-/

@[expose] public section

namespace FFL.ModalLogic

open ProvabilityLogic ProvabilityLogic.Logic Entailment Kripke Kripke.Model Kripke.Model.World

/-- The smallest normal modal logic. -/
protected abbrev Logic.K {α : Type*} : Logic α := normalOf ∅

@[inherit_doc] notation "𝐊" => Logic.K

/-- The sequent calculus of `𝐊`. -/
protected abbrev Gentzen.K {α : Type*} : Gentzen α := []

@[inherit_doc] notation "𝒢𝐊" => Gentzen.K

/-! ### The sequent calculus -/

namespace Gentzen

universe u

variable {α : Type u}

lemma K.iff_valid_finite [DecidableEq α] {S : Sequent α} : 𝒢𝐊 ⊢ S ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α), M ⊧ S :=
  ⟨fun h _ _ _ M ↦ sound M (by simp) (by simp) h, fun h ↦ complete fun M _ _ ↦ h M⟩

end Gentzen

namespace Logic

/-! ### Kripke soundness -/

theorem K.sound {κ α : Type*} [Nonempty κ] {A : Formula α}
    (M : Model κ α) (h : 𝐊 ⊢ A) : M ⊧ A := normalOf.sound (by simp) h

/-! ### Completeness -/

universe u

variable {α : Type u} {A : Formula α}

/-- - [CZ97] -/
theorem K.provability_TFAE [DecidableEq α] : [
    𝐊 ⊢ A,
    𝒢𝐊 ⊢ ∅ ⟹ {A},
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), M ⊧ A,
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α), M ⊧ A
  ].TFAE := by
  tfae_have 1 → 3 := by
    intro h _ _ M
    exact K.sound M h
  tfae_have 3 → 4 := by
    intro h _ _ _ M
    exact h M
  tfae_have 4 → 2 := by
    intro h
    apply Gentzen.K.iff_valid_finite.mpr
    intro _ _ _ M
    exact validateSequent_singleton_iff.mpr fun x _ ↦ h M x
  tfae_have 2 → 1 := by
    intro h
    simpa using Gentzen.provable_normalOf (𝔸 := ∅) (by simp) (by simp) h ⨀ (by simp)
  tfae_finish

lemma K.iff_provable_gentzen [DecidableEq α] : 𝐊 ⊢ A ↔ 𝒢𝐊 ⊢ ∅ ⟹ {A} :=
  K.provability_TFAE.out 1 2

lemma K.iff_valid : 𝐊 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), M ⊧ A := by
  classical
  exact K.provability_TFAE.out 1 3

/-- The finite model property of `𝐊`. -/
lemma K.iff_valid_finite : 𝐊 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α), M ⊧ A := by
  classical
  exact K.provability_TFAE.out 1 4

end Logic

end FFL.ModalLogic

end
