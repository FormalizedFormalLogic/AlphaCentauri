module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLLei.Basic

/-!
# Kripke completeness of `𝐢𝐆𝐋𝐋𝐞𝐢`

`𝐢𝐆𝐋𝐋𝐞𝐢` proves exactly the formulas derivable in its sequent calculus, which are those valid in
all gathering Kripke models whose modal relation is
transitive and conversely well-founded, and in all finite ones whose modal relation is transitive
and irreflexive.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Kripke Kripke.Model

namespace Logic.iGLLei

universe u

variable {α : Type u} [DecidableEq α] {A : Formula α}

/-- - [Iem01] -/
theorem provability_TFAE : [
    𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ A,
    𝓁𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ ∅ ⟹[0] {A},
    ∀ {κ : Type u} (M : Model κ α), [M.IsGL] → [M.IsGathering] → M ⊧ A,
    ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → [M.IsGathering] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 3 := fun h _ M _ _ ↦ sound M h
  tfae_have 3 → 4 := fun h _ M _ _ ↦ h M
  tfae_have 4 → 2 := fun h ↦ LayeredGentzen.iGLLei.complete fun M _ _ x _ ↦ ⟨A, by simp, h M x⟩
  tfae_have 2 → 1 := fun h ↦ by simpa using of_gentzen h ⨀ (by simp [Finset.conj])
  tfae_finish

lemma iff_provable_gentzen : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ A ↔ 𝓁𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ ∅ ⟹[0] {A} := provability_TFAE.out 1 2

omit [DecidableEq α] in
theorem iff_valid :
    𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ A ↔ ∀ {κ : Type u} (M : Model κ α), [M.IsGL] → [M.IsGathering] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 3

omit [DecidableEq α] in
theorem iff_valid_finite :
    𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ A ↔ ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → [M.IsGathering] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 4

end Logic.iGLLei

end FFL.IntuitionisticProvabilityLogic

end
