module

public import AlphaCentauri.ModalLogic.K.Basic

/-!
# The logic `𝐊𝟒`

## References

- [CZ97]
-/

@[expose] public section

namespace FFL.ModalLogic

open ProvabilityLogic ProvabilityLogic.Logic Entailment Kripke Kripke.Model Kripke.Model.World

protected abbrev Logic.K4 {α : Type*} : Logic α := normalOf {□A 🡒 □□A | A}

notation "𝐊𝟒" => Logic.K4

/-- The sequent calculus of `𝐊𝟒`. -/
protected abbrev Gentzen.K4 {α : Type*} : Gentzen α := {.ruleK4}

@[inherit_doc] notation "𝒢𝐊𝟒" => Gentzen.K4

/-! ### The sequent calculus -/

namespace Gentzen

universe u

variable {α : Type u}

instance [DecidableEq α] : (𝒢𝐊 : Gentzen α) ⪯ 𝒢𝐊𝟒 := weakerThan_of_subset (by simp)

lemma K4.iff_valid_finite [DecidableEq α] {S : Sequent α} : 𝒢𝐊𝟒 ⊢ S ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α), [IsTrans _ M.Rel] → M ⊧ S := by
  constructor
  · exact fun h _ _ _ M _ ↦ sound M (fun _ ↦ inferInstance) (by simp) h
  · intro h
    apply complete
    intro _ _ _ M h4 _
    have := h4 (by simp)
    exact h M

end Gentzen

namespace Logic

/-! ### Kripke soundness -/

theorem K4.sound {κ α : Type*} [Nonempty κ] {A : Formula α}
    (M : Model κ α) [IsTrans _ M.Rel] (h : 𝐊𝟒 ⊢ A) : M ⊧ A := by
  apply normalOf.sound _ h
  rintro _ ⟨B, rfl⟩ x
  exact fun h y Rxy z Ryz ↦ h z (IsTrans.trans _ _ _ Rxy Ryz)

/-! ### Completeness -/

universe u

variable {α : Type u} {A : Formula α}

/-- - [CZ97] -/
theorem K4.provability_TFAE [DecidableEq α] : [
    𝐊𝟒 ⊢ A,
    𝒢𝐊𝟒 ⊢ ∅ ⟹ {A},
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), [IsTrans _ M.Rel] → M ⊧ A,
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α), [IsTrans _ M.Rel] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 3 := by
    intro h _ _ M _
    exact K4.sound M h
  tfae_have 3 → 4 := by
    intro h _ _ _ M _
    exact h M
  tfae_have 4 → 2 := by
    intro h
    apply Gentzen.K4.iff_valid_finite.mpr
    intro _ _ _ M _
    exact validateSequent_singleton_iff.mpr fun x _ ↦ h M x
  tfae_have 2 → 1 := by
    intro h
    have h4 (B : Formula α) : 𝐊𝟒 ⊢ □B 🡒 □□B := normalOf.axm (by simp)
    simpa using Gentzen.provable_normalOf (fun _ ↦ h4) (by simp) h ⨀ (by simp)
  tfae_finish

lemma K4.iff_provable_gentzen [DecidableEq α] : 𝐊𝟒 ⊢ A ↔ 𝒢𝐊𝟒 ⊢ ∅ ⟹ {A} :=
  K4.provability_TFAE.out 1 2

lemma K4.iff_valid : 𝐊𝟒 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), [IsTrans _ M.Rel] → M ⊧ A := by
  classical
  exact K4.provability_TFAE.out 1 3

/-- The finite model property of `𝐊𝟒`. -/
lemma K4.iff_valid_finite : 𝐊𝟒 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α), [IsTrans _ M.Rel] → M ⊧ A := by
  classical
  exact K4.provability_TFAE.out 1 4

end Logic

end FFL.ModalLogic

end
