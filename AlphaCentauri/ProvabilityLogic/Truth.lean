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
def Truth (v : α → Prop) (b : Formula α → Prop) : Formula α → Prop
  | #a    => v a
  | ⊥     => False
  | A 🡒 B => A.Truth v b → B.Truth v b
  | □A    => b A

namespace Truth

variable {v v' : α → Prop} {b b' : Formula α → Prop}

@[simp]
lemma atom_iff {a : α} : (#a).Truth v b ↔ v a := Iff.rfl

@[simp]
lemma falsum_iff : (⊥ : Formula α).Truth v b ↔ False := Iff.rfl

@[simp]
lemma imp_iff : (A 🡒 B).Truth v b ↔ (A.Truth v b → B.Truth v b) := Iff.rfl

@[simp]
lemma box_iff : (□A).Truth v b ↔ b A := Iff.rfl

@[simp]
lemma neg_iff : (∼A).Truth v b ↔ ¬A.Truth v b := Iff.rfl

@[simp]
lemma verum_iff : (⊤ : Formula α).Truth v b ↔ True := iff_true_intro id

@[simp]
lemma or_iff : (A ⋎ B).Truth v b ↔ A.Truth v b ∨ B.Truth v b := or_iff_not_imp_left.symm

@[simp]
lemma and_iff : (A ⋏ B).Truth v b ↔ A.Truth v b ∧ B.Truth v b := by
  change ¬(A.Truth v b → ¬B.Truth v b) ↔ _
  tauto

lemma disj₂_iff : ∀ {l : List (Formula α)}, (⋁l).Truth v b ↔ ∃ A ∈ l, A.Truth v b
  | [] => by simp
  | [A] => by simp
  | A :: B :: l => by simp [disj₂_iff (l := B :: l)]

lemma conj₂_iff : ∀ {l : List (Formula α)}, (⋀l).Truth v b ↔ ∀ A ∈ l, A.Truth v b
  | [] => by simp
  | [A] => by simp
  | A :: B :: l => by simp [conj₂_iff (l := B :: l)]

@[simp]
lemma disj_iff {Δ : FormulaFinset α} : Δ.disj.Truth v b ↔ ∃ A ∈ Δ, A.Truth v b := by
  simp [Finset.disj, disj₂_iff]

@[simp]
lemma conj_iff {Δ : FormulaFinset α} : Δ.conj.Truth v b ↔ ∀ A ∈ Δ, A.Truth v b := by
  simp [Finset.conj, conj₂_iff]

lemma congr_box [DecidableEq α] (hb : ∀ B, □B ∈ A.subfmls → (b B ↔ b' B)) :
    A.Truth v b ↔ A.Truth v b' := by
  induction A with
  | atom | falsum => rfl
  | imp A B ihA ihB =>
    simp only [subfmls, Finset.mem_insert, Finset.mem_union] at hb
    exact imp_congr (ihA fun C hC ↦ hb C <| by tauto) (ihB fun C hC ↦ hb C <| by tauto)
  | box A => exact hb A mem_subfmls_self

lemma congr_atom (hv : ∀ a, A.ModalizedIn a ∨ (v a ↔ v' a)) : A.Truth v b ↔ A.Truth v' b := by
  induction A with
  | atom a => simpa [ModalizedIn] using hv a
  | falsum | box => rfl
  | imp A B ihA ihB =>
    exact imp_congr (ihA fun a ↦ (hv a).imp_left (·.1)) (ihB fun a ↦ (hv a).imp_left (·.2))

end Truth

end Formula

lemma Kripke.Model.World.forces_iff_truth {κ : Type*} [Nonempty κ]
    {M : Model κ α} {x : M.World} : x ⊩ A ↔ A.Truth (M x) (x ⊩ □·) := by
  induction A with
  | atom | falsum | box => rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB

end FFL.ProvabilityLogic
