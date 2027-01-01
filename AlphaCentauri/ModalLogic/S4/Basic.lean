module

public import AlphaCentauri.ModalLogic.K4.Basic

/-!
# The logic `𝐒𝟒`

## References

- [CZ97]
-/

@[expose] public section

namespace FFL.ModalLogic

open ProvabilityLogic ProvabilityLogic.Logic Entailment Kripke Kripke.Model Kripke.Model.World

protected abbrev Logic.S4 {α : Type*} : Logic α := normalOf ({□A 🡒 □□A | A} ∪ {□A 🡒 A | A})

notation "𝐒𝟒" => Logic.S4

/-- The sequent calculus of `𝐒𝟒`. -/
protected abbrev Gentzen.S4 {α : Type*} : Gentzen α := [.ruleK4, .ruleT]

@[inherit_doc] notation "𝒢𝐒𝟒" => Gentzen.S4

/-! ### The sequent calculus -/

namespace Gentzen

universe u

variable {α : Type u}

instance [DecidableEq α] : (𝒢𝐊𝟒 : Gentzen α) ⪯ 𝒢𝐒𝟒 := weakerThan_of_subset (by simp)

lemma S4.iff_valid_finite [DecidableEq α] {S : Sequent α} : 𝒢𝐒𝟒 ⊢ S ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α),
      [Std.Refl M.Rel] → [IsTrans _ M.Rel] → M ⊧ S := by
  constructor
  · exact fun h _ _ _ M _ _ ↦ sound M (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) h
  · intro h
    apply complete
    intro _ _ _ M h4 hT
    have := h4 (by simp)
    have := hT (by simp)
    exact h M

end Gentzen

namespace Logic

/-! ### Kripke soundness -/

theorem S4.sound {κ α : Type*} [Nonempty κ] {A : Formula α}
    (M : Model κ α) [Std.Refl M.Rel] [IsTrans _ M.Rel] (h : 𝐒𝟒 ⊢ A) : M ⊧ A := by
  apply normalOf.sound _ h
  rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩) x
  · exact fun h y Rxy z Ryz ↦ h z (IsTrans.trans _ _ _ Rxy Ryz)
  · exact fun h ↦ h x (Std.Refl.refl x)

/-! ### Completeness -/

universe u

variable {α : Type u} {A : Formula α}

/-- - [CZ97] -/
theorem S4.provability_TFAE [DecidableEq α] : [
    𝐒𝟒 ⊢ A,
    𝒢𝐒𝟒 ⊢ ∅ ⟹ {A},
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), [Std.Refl M.Rel] → [IsTrans _ M.Rel] → M ⊧ A,
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α),
      [Std.Refl M.Rel] → [IsTrans _ M.Rel] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 3 := by
    intro h _ _ M _ _
    exact S4.sound M h
  tfae_have 3 → 4 := by
    intro h _ _ _ M _ _
    exact h M
  tfae_have 4 → 2 := by
    intro h
    apply Gentzen.S4.iff_valid_finite.mpr
    intro _ _ _ M _ _
    exact validateSequent_singleton_iff.mpr fun x _ ↦ h M x
  tfae_have 2 → 1 := by
    intro h
    have h4 (B : Formula α) : 𝐒𝟒 ⊢ □B 🡒 □□B := normalOf.axm (by simp)
    have hT (B : Formula α) : 𝐒𝟒 ⊢ □B 🡒 B := normalOf.axm (by simp)
    simpa using Gentzen.provable_normalOf (fun _ ↦ h4) (fun _ ↦ hT) h ⨀ (by simp)
  tfae_finish

lemma S4.iff_provable_gentzen [DecidableEq α] : 𝐒𝟒 ⊢ A ↔ 𝒢𝐒𝟒 ⊢ ∅ ⟹ {A} :=
  S4.provability_TFAE.out 1 2

lemma S4.iff_valid : 𝐒𝟒 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), [Std.Refl M.Rel] → [IsTrans _ M.Rel] → M ⊧ A := by
  classical
  exact S4.provability_TFAE.out 1 3

/-- The finite model property of `𝐒𝟒`. -/
lemma S4.iff_valid_finite : 𝐒𝟒 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α),
      [Std.Refl M.Rel] → [IsTrans _ M.Rel] → M ⊧ A := by
  classical
  exact S4.provability_TFAE.out 1 4

end Logic

end FFL.ModalLogic

end
