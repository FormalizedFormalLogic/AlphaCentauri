module

public import Foundation.Logic.Semantics
public import Foundation.Propositional.Hilbert.Basic
public import Mathlib.Order.Minimal

/-!
# Kripke semantics for intuitionistic propositional logic

Worlds are preordered with later worlds smaller: `y ≤ x` says that `y` is accessible from `x`.
-/

@[expose] public section

namespace FFL.Propositional

namespace Kripke

/-- A Kripke model on a preorder of worlds (later worlds are smaller), with a valuation persisting
to later worlds. -/
structure Model (κ : Type*) [Preorder κ] (α : Type*) where
  Val : κ → α → Prop
  val_persistent : ∀ {x y : κ} {a : α}, y ≤ x → Val x a → Val y a

attribute [grind →] Model.val_persistent

namespace Model

variable {κ α : Type*} [Preorder κ] {M : Model κ α} {x y : κ} {a : α} {A B : Formula α}

def Forces (M : Model κ α) (x : κ) : Formula α → Prop
  | .atom a => M.Val x a
  | .falsum => False
  | .and A B => Forces M x A ∧ Forces M x B
  | .or A B => Forces M x A ∨ Forces M x B
  | .imp A B => ∀ y ≤ x, Forces M y A → Forces M y B

scoped notation:45 x:46 " ⊩[" M "] " A:46 => FFL.Propositional.Kripke.Model.Forces M x A

scoped notation:45 x:46 " ⊮[" M "] " A:46 => ¬FFL.Propositional.Kripke.Model.Forces M x A

@[simp, grind =] lemma forces_atom : x ⊩[M] #a ↔ M.Val x a := Iff.rfl

@[simp, grind .] lemma not_forces_bot : x ⊮[M] ⊥ := id

@[simp, grind .] lemma forces_top : x ⊩[M] ⊤ := fun _ _ ↦ id

@[simp, grind =] lemma forces_and : x ⊩[M] A ⋏ B ↔ x ⊩[M] A ∧ x ⊩[M] B := Iff.rfl

@[simp, grind =] lemma forces_or : x ⊩[M] A ⋎ B ↔ x ⊩[M] A ∨ x ⊩[M] B := Iff.rfl

@[simp, grind =]
lemma forces_imp : x ⊩[M] A 🡒 B ↔ ∀ y ≤ x, y ⊩[M] A → y ⊩[M] B := Iff.rfl

@[simp, grind =] lemma forces_neg : x ⊩[M] ∼A ↔ ∀ y ≤ x, y ⊮[M] A := Iff.rfl

@[grind →]
lemma Forces.mono (hyx : y ≤ x) (h : x ⊩[M] A) : y ⊩[M] A := by
  induction A generalizing x y with
  | hatom a => exact M.val_persistent hyx h
  | hfalsum => exact h
  | hand A B ihA ihB => exact ⟨ihA hyx h.left, ihB hyx h.right⟩
  | hor A B ihA ihB => exact h.imp (ihA hyx) (ihB hyx)
  | himp A B => exact fun z hzy ↦ h z (hzy.trans hyx)

/-- At a world with no properly later world, implication is read at that world alone. -/
@[grind =]
lemma forces_imp_of_isMin (hx : IsMin x) :
    x ⊩[M] A 🡒 B ↔ (x ⊩[M] A → x ⊩[M] B) := by
  constructor
  · intro h
    exact h x le_rfl
  · intro h y hyx hA
    exact (h (hA.mono (hx hyx))).mono hyx

instance : Semantics (Model κ α) (Formula α) := ⟨fun M A ↦ ∀ x, x ⊩[M] A⟩

@[grind =] lemma models_iff : M ⊧ A ↔ ∀ x, x ⊩[M] A := Iff.rfl

end Model

end Kripke

open Kripke Kripke.Model

variable {κ α : Type*} [Preorder κ] {A : Formula α}

theorem Hilbert.Int.kripke_sound (M : Kripke.Model κ α) (h : (Hilbert.Int : Hilbert α) ⊢ A) :
    M ⊧ A := by
  intro x
  obtain ⟨p⟩ := h
  induction p generalizing x with
  | axm hA =>
    obtain ⟨B, rfl⟩ := hA
    exact fun _ _ h ↦ h.elim
  | mdp _ _ ih₁ ih₂ => exact ih₁ x x le_rfl (ih₂ x)
  | verum => exact forces_top
  | implyS =>
    exact fun y _ h₁ z hzy h₂ w hwz hA ↦ h₁ w (hwz.trans hzy) hA w le_rfl (h₂ w hwz hA)
  | implyK => exact fun y _ hA z hzy _ ↦ hA.mono hzy
  | andElimL => exact fun y _ h ↦ h.left
  | andElimR => exact fun y _ h ↦ h.right
  | andIntro => exact fun y _ hA z hzy hB ↦ ⟨hA.mono hzy, hB⟩
  | orIntroL => exact fun y _ h ↦ .inl h
  | orIntroR => exact fun y _ h ↦ .inr h
  | orElim =>
    exact fun y _ h₁ z hzy h₂ w hwz h ↦ h.elim (h₁ w (hwz.trans hzy)) (h₂ w hwz)

end FFL.Propositional

end
