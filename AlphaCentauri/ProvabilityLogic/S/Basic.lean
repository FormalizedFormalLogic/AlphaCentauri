module

public import Foundation.ProvabilityLogic.S.Basic

/-!
# `𝐒` and finite rooted models
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Formula Kripke Kripke.Model.World

universe u

variable {α : Type u} [DecidableEq α] {A : Formula α}

lemma Kripke.Model.World.forces_conj_rflSubfmls_iff {κ : Type*} [Nonempty κ] {M : Model κ α}
    {x : M.World} : x ⊩ A.rflSubfmls.conj ↔ x.IsReflexiveOf A.subfmls.prebox := by
  simp [World.IsReflexiveOf, rflSubfmls]

/-- `𝐒` consists of the formulas `A` that hold at the root of every finite rooted model whose root
is reflexive for the boxed subformulas of `A`. -/
theorem Logic.S.iff_forces_root : 𝐒 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL],
      M.root.IsReflexiveOf A.subfmls.prebox → M.root ⊩ A := by
  simp only [iff_provable_GL, GL.iff_root_forces, ← forces_conj_rflSubfmls_iff]
  rfl

end FFL.ProvabilityLogic
