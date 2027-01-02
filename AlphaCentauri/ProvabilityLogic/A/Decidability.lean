module

public import AlphaCentauri.ProvabilityLogic.GL.Decidability
public import Foundation.ProvabilityLogic.A.Basic

/-!
# Decidability of `𝐀`
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A : Formula α}

lemma A.iff_provable_GL_boxedSubfmls :
    𝐀 ⊢ A ↔ 𝐆𝐋 ⊢ ∼□^[A.boxedSubfmls.length + 1]⊥ 🡒 A := by
  classical
  constructor
  · intro h
    have h₁ : (∅ ⟹ {A} : Sequent α).subfmls.prebox.card ≤ A.boxedSubfmls.length := by
      apply (Finset.card_le_card _).trans A.boxedSubfmls.toFinset_card_le
      intro B
      simp [Sequent.subfmls, FormulaFinset.subfmls]
    have h₂ := ProvabilityLogic.A.Gentzen.GL_of_forces_graft (Γ := ∅) (Δ := {A})
      fun M _ a _ ↦ ⟨A, by simp, Logic.A.iff_forces_graft.mp h M a⟩
    apply GL.iff_valid_finite.mpr
    intro _ _ M _ x hx
    obtain ⟨B, hB, hxB⟩ := GL.Gentzen.sound M h₂ x (by simp)
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact absurd (forces_boxItr_bot_of_le (by omega) hxB) hx
    · exact Finset.mem_singleton.mp hB ▸ hxB
  · exact fun h ↦ Logic.A.iff_provable_GL.mpr ⟨_, h⟩

/-- `𝐀` is decidable. -/
theorem A.computablePred_provable [Denumerable α] : ComputablePred ((𝐀 : Logic α) ⊢ ·) := by
  apply GL.computablePred_provable_of_iff _ fun _ ↦ A.iff_provable_GL_boxedSubfmls
  exact primrec_imp (primrec_neg <| primrec_boxItr
    (Primrec.succ.comp <| Primrec.list_length.comp primrec_boxedSubfmls) <| .const ⊥) .id

instance [Denumerable α] : Entailment.Decidable (𝐀 : Logic α) := ⟨Logic.A.computablePred_provable⟩

end FFL.ProvabilityLogic.Logic

end
