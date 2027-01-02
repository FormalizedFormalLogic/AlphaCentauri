module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.OfPropositional
public import AlphaCentauri.IntuitionisticProvabilityLogic.iSL.Basic
public import AlphaCentauri.Propositional.Kripke.Completeness

/-!
# Kripke completeness of `𝐢𝐆𝐋𝐂`

`𝐢𝐆𝐋𝐂` is sound for perfect Kripke models and complete for the neat ones on finite rooted trees, and
its extension by `□⊥` is conservative over intuitionistic propositional logic.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

namespace Logic.iGLC

/-! ### Soundness -/

theorem sound {κ α : Type*} {A : Formula α} (K : Model κ α) [K.IsPerfect] (h : 𝐢𝐆𝐋𝐂 ⊢ A) :
    K ⊧ A :=
  iSL.sound K <| iSL_eq_iGLC ▸ h

instance {α : Type*} : Consistent (𝐢𝐆𝐋𝐂 : Logic α) :=
  .of_unprovable (φ := ⊥) fun h ↦ sound (pointModel fun _ ↦ False) h 0

/-! ### Completeness -/

variable {α : Type*} {A : Formula α}

/-- A formula that `𝐢𝐆𝐋𝐂` does not prove fails at the root of a neat perfect finite rooted tree with
worlds `Fin n`.

- [AM18]
-/
theorem exists_fin_root_not_forces (h : 𝐢𝐆𝐋𝐂 ⊬ A) :
    ∃ (n : ℕ) (K : Model (Fin n) α) (_ : K.IsPerfect) (_ : K.IsNeat) (_ : K.IsFiniteTree),
      K.root ⊮ A := by
  rw [← iSL_eq_iGLC] at h
  have h₁ := mt iSL.iff_valid_finite.mpr h
  push Not at h₁
  obtain ⟨κ, _, M, _, hM⟩ := h₁
  obtain ⟨x, hx⟩ := not_forall.mp hM
  let K := M.iRelUnravelling x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K.World
  have : (K.comap e.symm).IsFiniteTree := IsFiniteTree.comap
  use n, K.comap e.symm, IsPerfect.comap, IsNeat.comap, this
  rw [forces_root_iff, models_comap e.symm.surjective, ← forces_root_iff,
    iRelUnravelling.forces_iff_tip, iRelUnravelling.tip_root]
  exact hx

universe v w

lemma provable_of_forall_forces_root
    (h : ∀ {κ : Type v} (K : Model κ α) [K.IsPerfect] [K.IsNeat] [K.IsFiniteTree], K.root ⊩ A) :
    𝐢𝐆𝐋𝐂 ⊢ A := by
  by_contra hA
  obtain ⟨n, K, _, _, _, hK⟩ := exists_fin_root_not_forces hA
  let K' : Model (ULift.{v} (Fin n)) α := K.comap Equiv.ulift
  have : K'.IsPerfect := IsPerfect.comap
  have : K'.IsNeat := IsNeat.comap
  have : K'.IsFiniteTree := IsFiniteTree.comap
  exact hK <| forces_root_iff.mpr <| (models_comap Equiv.ulift.surjective).mp <|
    forces_root_iff.mp <| h K'

/-- `𝐢𝐆𝐋𝐂` is sound and complete for perfect Kripke models, and already for the neat ones on finite
rooted trees.

- [AM18]
-/
theorem provability_TFAE : [
    𝐢𝐆𝐋𝐂 ⊢ A,
    ∀ {κ : Type v} (K : Model κ α) [K.IsPerfect], K ⊧ A,
    ∀ {κ : Type w} (K : Model κ α) [K.IsPerfect] [K.IsNeat] [K.IsFiniteTree], K.root ⊩ A
  ].TFAE := by
  tfae_have 1 → 2 := fun h _ K _ ↦ sound K h
  tfae_have 1 → 3 := fun h _ K _ _ _ ↦ sound K h _
  tfae_have 2 → 1 := fun h ↦ provable_of_forall_forces_root fun K _ _ _ ↦ h K _
  tfae_have 3 → 1 := provable_of_forall_forces_root
  tfae_finish

theorem iff_valid : 𝐢𝐆𝐋𝐂 ⊢ A ↔ ∀ {κ : Type v} (K : Model κ α) [K.IsPerfect], K ⊧ A :=
  provability_TFAE.{v, v}.out 1 2

theorem iff_forces_root :
    𝐢𝐆𝐋𝐂 ⊢ A ↔
      ∀ {κ : Type w} (K : Model κ α) [K.IsPerfect] [K.IsNeat] [K.IsFiniteTree], K.root ⊩ A :=
  provability_TFAE.{w, w}.out 1 3

/-! ### Conservativity over intuitionistic propositional logic -/

/-- The extension of `𝐢𝐆𝐋𝐂` by `□⊥` is conservative over `𝐈𝐧𝐭`.

- [AM18]
-/
theorem provable_boxBot_imp_toModal_iff {A : Propositional.Formula α} :
    𝐢𝐆𝐋𝐂 ⊢ □⊥ 🡒 A.toModal ↔ 𝐈𝐧𝐭 ⊢ A := by
  constructor
  · intro h
    apply Propositional.Logic.Int.provable_iff_forall_kripke.mpr
    intro _ M x
    exact forces_toModal.mp <| sound M.toModal h x x (M.rel_refl x) fun _ ↦ False.elim
  · intro h
    simpa using C_of_conseq (normalOf.provable_toModal_subst h atom)

end Logic.iGLC

end FFL.IntuitionisticProvabilityLogic

end
