module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic

/-!
# Intuitionistic strong Löb logic

The logic `𝐢𝐒𝐋`, which is `𝐢𝐆𝐋` with the completeness principle `A 🡒 □A`, its sequent calculus, and
its Kripke soundness.

- [AM18]
- [SvdGGI23]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

/-- The normal intuitionistic modal logic with the axioms `(□A 🡒 A) 🡒 A`, also called `iGLC`.

- [AM19]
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

@[simp, grind .] lemma axiomCP : 𝐢𝐒𝐋 ⊢ A 🡒 □A := axiomCP_of_axiomSL fun _ ↦ axiomSL

@[simp, grind .] lemma axiom4 : 𝐢𝐒𝐋 ⊢ □A 🡒 □□A := axiomCP

@[simp, grind .] lemma axiomL : 𝐢𝐒𝐋 ⊢ □(□A 🡒 A) 🡒 □A := box_mono axiomSL

lemma of_iGL (h : 𝐢𝐆𝐋 ⊢ A) : 𝐢𝐒𝐋 ⊢ A := by
  apply of_forall_axm _ h
  rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩) <;> simp

/-- `𝐢𝐒𝐋` is `𝐢𝐆𝐋` with the completeness principle `A 🡒 □A`.

- [SvdGGI23]
-/
theorem eq_normalOf_axiomCP :
    (𝐢𝐒𝐋 : Logic α) = normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {A 🡒 □A | A}) := by
  apply Set.Subset.antisymm
  · intro _ h
    apply of_forall_axm _ h
    rintro _ ⟨A, rfl⟩
    exact C_id ⨀₁ C_trans (axm <| .inr ⟨_, rfl⟩) (axm <| .inl <| .inr ⟨A, rfl⟩)
  · intro _ h
    apply of_forall_axm _ h
    rintro _ ((⟨A, rfl⟩ | ⟨A, rfl⟩) | ⟨A, rfl⟩) <;> simp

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
  Gentzen.provable_normalOf (by simp) (by simp) (fun _ _ ↦ axiomSL) h

end Logic.iSL

end FFL.IntuitionisticProvabilityLogic

end
