module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.ProvabilityModel
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCa.Basic

/-!
# Soundness of `𝐢𝐆𝐋𝐂𝐚` for provability models

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

/-- Strong soundness of `𝐢𝐆𝐋𝐂𝐚` for based provability models.

- [Moj22]
-/
theorem Logic.iGLCa.stronglySound_of_isBased {κ ν π : Type*} {P : ProvabilityModel κ (ν ⊕ π)}
    {Γ Δ : Set (Formula (ν ⊕ π))} (hP : P.IsBased Δ Γ)
    (hΔ : (𝐢𝐆𝐋𝐂𝐚 : Logic (ν ⊕ π)).IsAxiomatizing Δ) (hb : ∀ A, □A ∈ Δ)
    (ha : ∀ a, atom a ∈ Δ) (hS : P.toModel.AscendingOn Set.univ) :
    P.StronglySound 𝐢𝐆𝐋𝐂𝐚 := by
  have := iGL.stronglySound_union_atoms_of_isBased hP (S := Set.univ)
  simp only [Set.mem_univ, true_and, forall_const] at this
  exact this hΔ hb ha hS

end FFL.IntuitionisticProvabilityLogic

end
