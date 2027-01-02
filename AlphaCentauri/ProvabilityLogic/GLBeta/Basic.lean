module

public import Foundation.ProvabilityLogic.Trace

/-!
# The logics `𝐆𝐋β`
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Formula Kripke Kripke.Model Kripke.Model.World

variable {κ α : Type*} [Nonempty κ] {M : Model κ α} [Fintype M.World] [M.IsGL] {x : M.World}
  {A : Formula α} {X : Set ℕ} {hX : Xᶜ.Finite}

lemma Kripke.Model.forces_beta_iff : x ⊩ beta X hX ↔ x.rank ∉ X := by
  rw [← LetterlessFormula.lift_beta, LetterlessFormula.forces_lift_iff]
  simp

lemma Logic.GLBeta.iff_provable_GL : 𝐆𝐋β X hX ⊢ A ↔ 𝐆𝐋 ⊢ beta X hX 🡒 A :=
  ⟨fun h ↦ GL_imp_of_height_not_mem_trace fun _ _ _ hM hn ↦
      forces_beta_iff.mp hM <| mem_iff.mp h hn,
    fun h ↦ (sumQuasiNormal.of_left h).mdp (sumQuasiNormal.mem₂ rfl)⟩

end FFL.ProvabilityLogic
