module

public import Foundation.ProvabilityLogic.Kripke.Basic

/-!
# Truth of formulas for a valuation of the atoms and of the boxed formulas
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Kripke.Model.World

variable {α : Type*} {A B : Formula α}

namespace Formula

/-- `A` is true if the atoms have the values `v` and the formulas `□B` have the values `b B`. -/
def IsTrue (v : α → Prop) (b : Formula α → Prop) : Formula α → Prop
  | #a    => v a
  | ⊥     => False
  | A 🡒 B => A.IsTrue v b → B.IsTrue v b
  | □A    => b A

namespace IsTrue

variable {v v' : α → Prop} {b b' : Formula α → Prop}

@[simp]
lemma atom_iff {a : α} : (#a).IsTrue v b ↔ v a := Iff.rfl

@[simp]
lemma falsum_iff : (⊥ : Formula α).IsTrue v b ↔ False := Iff.rfl

@[simp]
lemma imp_iff : (A 🡒 B).IsTrue v b ↔ (A.IsTrue v b → B.IsTrue v b) := Iff.rfl

@[simp]
lemma box_iff : (□A).IsTrue v b ↔ b A := Iff.rfl

@[simp]
lemma neg_iff : (∼A).IsTrue v b ↔ ¬A.IsTrue v b := Iff.rfl

@[simp]
lemma verum_iff : (⊤ : Formula α).IsTrue v b ↔ True := iff_true_intro id

@[simp]
lemma or_iff : (A ⋎ B).IsTrue v b ↔ A.IsTrue v b ∨ B.IsTrue v b := or_iff_not_imp_left.symm

@[simp]
lemma and_iff : (A ⋏ B).IsTrue v b ↔ A.IsTrue v b ∧ B.IsTrue v b := by
  change ¬(A.IsTrue v b → ¬B.IsTrue v b) ↔ _
  tauto

lemma disj₂_iff : ∀ {l : List (Formula α)}, (⋁l).IsTrue v b ↔ ∃ A ∈ l, A.IsTrue v b
  | [] => by simp
  | [A] => by simp
  | A :: B :: l => by simp [disj₂_iff (l := B :: l)]

lemma conj₂_iff : ∀ {l : List (Formula α)}, (⋀l).IsTrue v b ↔ ∀ A ∈ l, A.IsTrue v b
  | [] => by simp
  | [A] => by simp
  | A :: B :: l => by simp [conj₂_iff (l := B :: l)]

@[simp]
lemma disj_iff {Δ : FormulaFinset α} : Δ.disj.IsTrue v b ↔ ∃ A ∈ Δ, A.IsTrue v b := by
  simp [Finset.disj, disj₂_iff]

@[simp]
lemma conj_iff {Δ : FormulaFinset α} : Δ.conj.IsTrue v b ↔ ∀ A ∈ Δ, A.IsTrue v b := by
  simp [Finset.conj, conj₂_iff]

lemma congr [DecidableEq α] (hv : ∀ a, A.ModalizedIn a ∨ (v a ↔ v' a))
    (hb : ∀ B, □B ∈ A.subfmls → (b B ↔ b' B)) : A.IsTrue v b ↔ A.IsTrue v' b' := by
  induction A with
  | atom a => simpa [ModalizedIn] using hv a
  | falsum => rfl
  | imp A B ihA ihB =>
    simp only [subfmls, Finset.mem_insert, Finset.mem_union] at hb
    exact imp_congr (ihA (fun a ↦ (hv a).imp_left (·.1)) (by grind))
      (ihB (fun a ↦ (hv a).imp_left (·.2)) (by grind))
  | box A => exact hb A mem_subfmls_self

lemma subst_iff {β : Type*} {s : Substitution α β} {v : β → Prop} {b : Formula β → Prop} :
    (A⟦s⟧).IsTrue v b ↔ A.IsTrue (fun a ↦ (s a).IsTrue v b) (fun B ↦ b (B⟦s⟧)) := by
  induction A with
  | atom | falsum | box => rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB

end IsTrue

end Formula

namespace Kripke.Model.World

variable {κ : Type*} [Nonempty κ] {M : Model κ α} {x : M.World}

lemma forces_iff_isTrue : x ⊩ A ↔ A.IsTrue (M x) (x ⊩ □·) := by
  induction A with
  | atom | falsum | box => rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB

lemma forces_congr_of_modalizedIn [DecidableEq α] {κ' : Type*} [Nonempty κ'] {N : Model κ' α}
    {y : N.World} (ha : ∀ a, A.ModalizedIn a ∨ (M x a ↔ N y a))
    (hb : ∀ B, □B ∈ A.subfmls → (x ⊩ □B ↔ y ⊩ □B)) : x ⊩ A ↔ y ⊩ A := by
  rw [forces_iff_isTrue, forces_iff_isTrue]
  exact Formula.IsTrue.congr ha hb

end Kripke.Model.World

end FFL.ProvabilityLogic
