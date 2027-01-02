module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLC.Basic
public import Foundation.Meta.IntProver

/-!
# Intuitionistic strong Löb logic

The logic `𝐢𝐒𝐋`, which is `𝐢𝐆𝐋𝐂`, its sequent calculus, and their equivalence with validity in
(finite) perfect Kripke models.

- [SvdGGI23]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

/-- The normal intuitionistic modal logic with the axioms `(□A 🡒 A) 🡒 A`.

- [SvdGGI23]
-/
abbrev Logic.iSL {α : Type*} : Logic α := normalOf {(□A 🡒 A) 🡒 A | A}

notation "𝐢𝐒𝐋" => Logic.iSL

/-- The sequent calculus of `𝐢𝐒𝐋`. -/
protected abbrev Gentzen.iSL {α : Type*} : Gentzen α := {.ruleSL}

@[inherit_doc] notation "𝒢𝐢𝐒𝐋" => Gentzen.iSL

/-! ### The sequent calculus -/

namespace Gentzen.iSL

universe u

variable {α : Type u} [DecidableEq α] {S : Sequent α}

theorem sound {κ : Type*} (M : Model κ α) [M.IsPerfect] (h : 𝒢𝐢𝐒𝐋 ⊢ S) : M ⊧ S :=
  Gentzen.sound M (by simp) (by simp) (fun _ ↦ inferInstance) h

theorem complete (h : ∀ {κ : Type u} [Finite κ] (M : Model κ α), [M.IsPerfect] → M ⊧ S) :
    𝒢𝐢𝐒𝐋 ⊢ S := by
  apply Gentzen.complete
  intro _ _ M _ _ hSL
  have := hSL (by simp)
  exact h M

lemma iff_valid : 𝒢𝐢𝐒𝐋 ⊢ S ↔ ∀ {κ : Type u} [Finite κ] (M : Model κ α), [M.IsPerfect] → M ⊧ S :=
  ⟨fun h _ _ M _ ↦ sound M h, complete⟩

end Gentzen.iSL

namespace Logic.iSL

open normalOf

variable {α : Type*} {A : Formula α}

@[simp, grind .] lemma axiomSL : 𝐢𝐒𝐋 ⊢ (□A 🡒 A) 🡒 A := axm (by simp)

@[simp, grind .]
lemma axiomCP : 𝐢𝐒𝐋 ⊢ A 🡒 □A := by
  have h₁ : 𝐢𝐒𝐋 ⊢ □(A ⋏ □A) 🡒 □A := box_mono and₁
  have h₂ : 𝐢𝐒𝐋 ⊢ (□(A ⋏ □A) 🡒 A ⋏ □A) 🡒 A ⋏ □A := axiomSL
  classical int_prover [h₁, h₂]

@[simp, grind .] lemma axiom4 : 𝐢𝐒𝐋 ⊢ □A 🡒 □□A := axiomCP

@[simp, grind .] lemma axiomL : 𝐢𝐒𝐋 ⊢ □(□A 🡒 A) 🡒 □A := box_mono axiomSL

end Logic.iSL

theorem Logic.iSL_eq_iGLC {α : Type*} : (𝐢𝐒𝐋 : Logic α) = 𝐢𝐆𝐋𝐂 := by
  apply Set.Subset.antisymm
  · intro _ h
    apply normalOf.of_forall_axm _ h
    rintro _ ⟨A, rfl⟩
    have h₁ : 𝐢𝐆𝐋𝐂 ⊢ (□A 🡒 A) 🡒 □A := C_trans iGLC.axiomCP iGLC.axiomL
    classical int_prover [h₁]
  · intro _ h
    apply normalOf.of_forall_axm _ h
    rintro _ ((⟨A, rfl⟩ | ⟨A, rfl⟩) | ⟨A, rfl⟩) <;> simp

namespace Logic.iSL

/-! ### Kripke soundness -/

theorem sound {κ α : Type*} {A : Formula α} (M : Model κ α) [M.IsPerfect] (h : 𝐢𝐒𝐋 ⊢ A) :
    M ⊧ A := by
  apply normalOf.sound _ h
  rintro _ ⟨B, rfl⟩ x y Rxy h
  have h₁ : y ⊩ □(□B 🡒 B) := fun z Ryz ↦ h.mono <| IsPerfect.iRel_of_mRel Ryz
  exact h y (M.iRel_refl y) <| iGL.forces_axiomL y (M.iRel_refl y) h₁

instance {α : Type*} : Consistent (𝐢𝐒𝐋 : Logic α) :=
  .of_unprovable (φ := ⊥) fun h ↦ sound (pointModel fun _ ↦ False) h 0

/-! ### From the sequent calculus -/

lemma of_gentzen {α : Type*} [DecidableEq α] {S : Sequent α} (h : 𝒢𝐢𝐒𝐋 ⊢ S) :
    𝐢𝐒𝐋 ⊢ S.ant.conj 🡒 S.suc.disj :=
  Gentzen.provable_normalOf (by simp) (fun _ _ ↦ axiomL) (fun _ _ ↦ axiomCP) h

/-! ### Completeness -/

universe u

variable {α : Type u} [DecidableEq α] {A : Formula α}

theorem provability_TFAE : [
    𝐢𝐒𝐋 ⊢ A,
    𝒢𝐢𝐒𝐋 ⊢ ∅ ⟹ {A},
    ∀ {κ : Type u} (M : Model κ α), [M.IsPerfect] → M ⊧ A,
    ∀ {κ : Type u} [Finite κ] (M : Model κ α), [M.IsPerfect] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 3 := fun h _ M _ ↦ sound M h
  tfae_have 3 → 4 := fun h _ _ M _ ↦ h M
  tfae_have 4 → 2 := fun h ↦ Gentzen.iSL.complete fun M _ x _ ↦ ⟨A, by simp, h M x⟩
  tfae_have 2 → 1 := fun h ↦ by simpa using of_gentzen h ⨀ (by simp [Finset.conj])
  tfae_finish

lemma iff_provable_gentzen : 𝐢𝐒𝐋 ⊢ A ↔ 𝒢𝐢𝐒𝐋 ⊢ ∅ ⟹ {A} := provability_TFAE.out 1 2

omit [DecidableEq α] in
theorem iff_valid : 𝐢𝐒𝐋 ⊢ A ↔ ∀ {κ : Type u} (M : Model κ α), [M.IsPerfect] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 3

omit [DecidableEq α] in
theorem iff_valid_finite :
    𝐢𝐒𝐋 ⊢ A ↔ ∀ {κ : Type u} [Finite κ] (M : Model κ α), [M.IsPerfect] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 4

end Logic.iSL

end FFL.IntuitionisticProvabilityLogic

end
