module

public import AlphaCentauri.Propositional.Formula.NNIL
public import AlphaCentauri.Propositional.Kripke.Basic

/-!
# Submodels of Kripke models

- [Vis02]
-/

@[expose] public section

namespace FFL.Propositional.Kripke.Model

open World
open scoped Formula

variable {κ α : Type*} {M : Model κ α} {s : Set κ} {A : Formula α}

/-- The model on the worlds of `M` in `s`, with the order and the valuation of `M`. -/
def submodel (M : Model κ α) (s : Set κ) : Model s α where
  Rel' x y := M.Rel x y
  Val' x := M x
  rel_refl x := M.rel_refl x
  rel_trans := M.rel_trans
  val_persistent := M.val_persistent

variable {x y : (M.submodel s).World}

@[simp, grind =] lemma submodel_rel : x ≼ y ↔ M.Rel x.val y.val := Iff.rfl

@[simp, grind =]
lemma forces_submodel_atom {a : α} : x ⊩[M.submodel s] #a ↔ x.val ⊩[M] #a := Iff.rfl

lemma forces_submodel_iff_of_impFree (hA : A.ImpFree) :
    x ⊩[M.submodel s] A ↔ x.val ⊩[M] A := by
  induction A with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA hA.left) (ihB hA.right)
  | or A B ihA ihB => exact or_congr (ihA hA.left) (ihB hA.right)
  | imp => simp at hA

/-- A formula in `NNIL` is preserved by submodels.

- [Vis02]
-/
theorem forces_submodel_of_isNNIL (hA : A.IsNNIL) (h : x.val ⊩[M] A) : x ⊩[M.submodel s] A := by
  induction A generalizing x with
  | atom | falsum => exact h
  | and A B ihA ihB => exact ⟨ihA hA.left h.left, ihB hA.right h.right⟩
  | or A B ihA ihB => exact h.imp (ihA hA.left) (ihB hA.right)
  | imp A B _ ihB =>
    intro y Rxy hy
    exact ihB hA.right <| h y Rxy <| (forces_submodel_iff_of_impFree hA.left).mp hy

lemma forces_submodel_iff (h : ∀ y, M.Rel x.val y → y ∈ s) :
    x ⊩[M.submodel s] A ↔ x.val ⊩[M] A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA h) (ihB h)
  | or A B ihA ihB => exact or_congr (ihA h) (ihB h)
  | imp A B ihA ihB =>
    have h₁ {y : (M.submodel s).World} (Rxy : x ≼ y) : ∀ z, M.Rel y.val z → z ∈ s :=
      fun z Ryz ↦ h z (M.rel_trans Rxy Ryz)
    constructor
    · intro hAB y Rxy hA
      let y' : (M.submodel s).World := ⟨y, h y Rxy⟩
      exact (ihB (x := y') (h₁ Rxy)).mp <| hAB y' Rxy <| (ihA (x := y') (h₁ Rxy)).mpr hA
    · intro hAB y Rxy hA
      exact (ihB (h₁ Rxy)).mpr <| hAB y Rxy <| (ihA (h₁ Rxy)).mp hA

end FFL.Propositional.Kripke.Model

end
