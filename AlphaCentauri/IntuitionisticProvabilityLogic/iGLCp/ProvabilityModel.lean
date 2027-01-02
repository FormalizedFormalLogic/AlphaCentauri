module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.ProvabilityModel
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCp.Basic

/-!
# Soundness of `𝐢𝐆𝐋𝐂𝐩` for provability models

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

/-- Strong soundness of `𝐢𝐆𝐋𝐂𝐩` for based provability models.

- [Moj22]
-/
theorem Logic.iGLCp.stronglySound_of_isBased {κ ν π : Type*} {P : ProvabilityModel κ (ν ⊕ π)}
    {Γ Δ : Set (Formula (ν ⊕ π))} (hP : P.IsBased Δ Γ)
    (hΔ : (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)).IsAxiomatizing Δ) (hb : ∀ A, □A ∈ Δ)
    (ha : ∀ a, atom (.inr a) ∈ Δ) (hS : P.toModel.AscendingOn (Set.range Sum.inr)) :
    P.StronglySound 𝐢𝐆𝐋𝐂𝐩 := by
  have := iGL.stronglySound_union_atoms_of_isBased hP (S := Set.range Sum.inr)
  simp only [Set.exists_range_iff, Set.forall_mem_range] at this
  exact this hΔ hb ha hS

end FFL.IntuitionisticProvabilityLogic

end
