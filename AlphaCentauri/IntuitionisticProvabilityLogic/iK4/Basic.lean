module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Gentzen.Kripke

/-!
# The logic `𝐢𝐊𝟒`

The logic `𝐢𝐊𝟒`, its Kripke soundness, its consistency, and its equivalence with the sequent
calculus and with validity in (finite) transitive Kripke models.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`.

- [AM18]
-/
abbrev Logic.iK4 {α : Type*} : Logic α := normalOf {□A 🡒 □□A | A}

notation "𝐢𝐊𝟒" => Logic.iK4

/-- The sequent calculus of `𝐢𝐊𝟒`. -/
protected abbrev Gentzen.iK4 {α : Type*} : Gentzen α := {.ruleK4}

@[inherit_doc] notation "𝒢𝐢𝐊𝟒" => Gentzen.iK4

/-! ### The sequent calculus -/

namespace Gentzen.iK4

universe u

variable {α : Type u} [DecidableEq α] {S : Sequent α}

theorem sound {κ : Type*} (M : Model κ α) [IsTrans _ M.MRel] (h : 𝒢𝐢𝐊𝟒 ⊢ S) : M ⊧ S :=
  Gentzen.sound M (fun _ ↦ inferInstance) (by simp) (by simp) h

theorem complete (h : ∀ {κ : Type u} [Finite κ] (M : Model κ α), [IsTrans _ M.MRel] → M ⊧ S) :
    𝒢𝐢𝐊𝟒 ⊢ S := by
  apply Gentzen.complete
  intro _ _ M h4 _ _
  have := h4 (by simp)
  exact h M

lemma iff_valid :
    𝒢𝐢𝐊𝟒 ⊢ S ↔ ∀ {κ : Type u} [Finite κ] (M : Model κ α), [IsTrans _ M.MRel] → M ⊧ S :=
  ⟨fun h _ _ M _ ↦ sound M h, complete⟩

end Gentzen.iK4

namespace Logic.iK4

open normalOf

variable {α : Type*} {A : Formula α}

@[simp, grind .] lemma axiom4 : 𝐢𝐊𝟒 ⊢ □A 🡒 □□A := axm (by simp)

theorem sound {κ : Type*} (M : Model κ α) [IsTrans _ M.MRel] (h : 𝐢𝐊𝟒 ⊢ A) : M ⊧ A := by
  apply normalOf.sound _ h
  rintro _ ⟨B, rfl⟩ x
  exact fun y _ h z Ryz w Rzw ↦ h w (IsTrans.trans _ _ _ Ryz Rzw)

instance : Consistent (𝐢𝐊𝟒 : Logic α) :=
  .of_unprovable (φ := ⊥) fun h ↦ sound (pointModel fun _ ↦ False) h 0

lemma of_gentzen [DecidableEq α] {S : Sequent α} (h : 𝒢𝐢𝐊𝟒 ⊢ S) :
    𝐢𝐊𝟒 ⊢ S.ant.conj 🡒 S.suc.disj :=
  Gentzen.provable_normalOf (fun _ _ ↦ axiom4) (by simp) (by simp) h

/-! ### Completeness -/

universe u

variable {α : Type u} [DecidableEq α] {A : Formula α}

theorem provability_TFAE : [
    𝐢𝐊𝟒 ⊢ A,
    𝒢𝐢𝐊𝟒 ⊢ ∅ ⟹ {A},
    ∀ {κ : Type u} (M : Model κ α), [IsTrans _ M.MRel] → M ⊧ A,
    ∀ {κ : Type u} [Finite κ] (M : Model κ α), [IsTrans _ M.MRel] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 3 := fun h _ M _ ↦ sound M h
  tfae_have 3 → 4 := fun h _ _ M _ ↦ h M
  tfae_have 4 → 2 := fun h ↦ Gentzen.iK4.complete fun M _ x _ ↦ ⟨A, by simp, h M x⟩
  tfae_have 2 → 1 := fun h ↦ by simpa using of_gentzen h ⨀ (by simp [Finset.conj])
  tfae_finish

lemma iff_provable_gentzen : 𝐢𝐊𝟒 ⊢ A ↔ 𝒢𝐢𝐊𝟒 ⊢ ∅ ⟹ {A} := provability_TFAE.out 1 2

omit [DecidableEq α] in
theorem iff_valid :
    𝐢𝐊𝟒 ⊢ A ↔ ∀ {κ : Type u} (M : Model κ α), [IsTrans _ M.MRel] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 3

omit [DecidableEq α] in
theorem iff_valid_finite :
    𝐢𝐊𝟒 ⊢ A ↔ ∀ {κ : Type u} [Finite κ] (M : Model κ α), [IsTrans _ M.MRel] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 4

end Logic.iK4

end FFL.IntuitionisticProvabilityLogic

end
