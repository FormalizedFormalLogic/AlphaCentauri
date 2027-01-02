module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Gentzen.Kripke

/-!
# The logic `𝐢𝐆𝐋`

The logic `𝐢𝐆𝐋`, its Kripke soundness, its consistency, and its equivalence with the sequent
calculus and with validity in (finite) Kripke models.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A` and `□(□A 🡒 A) 🡒 □A`.

- [Urs79]
-/
abbrev Logic.iGL {α : Type*} : Logic α := normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A})

notation "𝐢𝐆𝐋" => Logic.iGL

/-- The sequent calculus of `𝐢𝐆𝐋`. -/
protected abbrev Gentzen.iGL {α : Type*} : Gentzen α := {.ruleGL}

@[inherit_doc] notation "𝒢𝐢𝐆𝐋" => Gentzen.iGL

/-! ### The sequent calculus -/

namespace Gentzen.iGL

universe u

variable {α : Type u} [DecidableEq α] {S : Sequent α}

theorem sound {κ : Type*} (M : Model κ α) [M.IsGL] (h : 𝒢𝐢𝐆𝐋 ⊢ S) : M ⊧ S :=
  Gentzen.sound M (by simp) (fun _ ↦ inferInstance) (by simp) h

theorem complete (h : ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → M ⊧ S) : 𝒢𝐢𝐆𝐋 ⊢ S := by
  apply Gentzen.complete
  intro _ _ M _ hGL _
  have := hGL (by simp)
  have := IsGL.isFiniteGL (M := M)
  exact h M

lemma iff_valid : 𝒢𝐢𝐆𝐋 ⊢ S ↔ ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → M ⊧ S :=
  ⟨fun h _ M _ ↦ sound M h, complete⟩

end Gentzen.iGL

namespace Logic.iGL

open normalOf

variable {α : Type*} {A : Formula α}

@[simp, grind .] lemma axiom4 : 𝐢𝐆𝐋 ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomL : 𝐢𝐆𝐋 ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

/-! ### Kripke soundness -/

section

variable {κ : Type*} {M : Model κ α}

lemma forces_axiomL [M.IsGL] {x : M.World} : x ⊩ □(□A 🡒 A) 🡒 □A := by
  intro x' _ hx
  by_contra hA
  obtain ⟨y, Rxy, hy⟩ := not_forces_box.mp hA
  obtain ⟨t, ⟨Rxt, ht⟩, tmax⟩ := M.terminalOf {y | x' ⊏ y ∧ y ⊮ A} ⟨y, Rxy, hy⟩
  exact ht <| hx t Rxt t (M.iRel_refl t) fun z Rtz ↦
    by_contra fun hz ↦ tmax z ⟨IsTrans.trans _ _ _ Rxt Rtz, hz⟩ Rtz

theorem sound (M : Model κ α) [M.IsGL] (h : 𝐢𝐆𝐋 ⊢ A) : M ⊧ A := by
  apply normalOf.sound _ h
  rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩) x
  · exact fun y _ h z Ryz w Rzw ↦ h w (IsTrans.trans _ _ _ Ryz Rzw)
  · exact forces_axiomL

end

instance : Consistent (𝐢𝐆𝐋 : Logic α) :=
  .of_unprovable (φ := ⊥) fun h ↦ sound (pointModel fun _ ↦ False) h 0

/-! ### From the sequent calculus -/

lemma of_gentzen [DecidableEq α] {S : Sequent α} (h : 𝒢𝐢𝐆𝐋 ⊢ S) :
    𝐢𝐆𝐋 ⊢ S.ant.conj 🡒 S.suc.disj :=
  Gentzen.provable_normalOf (fun _ _ ↦ axiom4) (fun _ _ ↦ axiomL) (by simp) h

/-! ### Completeness -/

universe u

variable {α : Type u} [DecidableEq α] {A : Formula α}

/-- - [Urs79] -/
theorem provability_TFAE : [
    𝐢𝐆𝐋 ⊢ A,
    𝒢𝐢𝐆𝐋 ⊢ ∅ ⟹ {A},
    ∀ {κ : Type u} (M : Model κ α), [M.IsGL] → M ⊧ A,
    ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 3 := fun h _ M _ ↦ sound M h
  tfae_have 3 → 4 := fun h _ M _ ↦ h M
  tfae_have 4 → 2 := fun h ↦ Gentzen.iGL.complete fun M _ x _ ↦ ⟨A, by simp, h M x⟩
  tfae_have 2 → 1 := fun h ↦ by simpa using of_gentzen h ⨀ (by simp [Finset.conj])
  tfae_finish

lemma iff_provable_gentzen : 𝐢𝐆𝐋 ⊢ A ↔ 𝒢𝐢𝐆𝐋 ⊢ ∅ ⟹ {A} := provability_TFAE.out 1 2

omit [DecidableEq α] in
theorem iff_valid : 𝐢𝐆𝐋 ⊢ A ↔ ∀ {κ : Type u} (M : Model κ α), [M.IsGL] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 3

omit [DecidableEq α] in
theorem iff_valid_finite :
    𝐢𝐆𝐋 ⊢ A ↔ ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 4

lemma subst {α : Type*} {β : Type u} {A : Formula α} (h : 𝐢𝐆𝐋 ⊢ A) (s : Substitution α β) :
    𝐢𝐆𝐋 ⊢ A⟦s⟧ :=
  iff_valid.mpr fun M _ _ ↦ forces_subst.mp <| sound (M.subst s) h _

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
