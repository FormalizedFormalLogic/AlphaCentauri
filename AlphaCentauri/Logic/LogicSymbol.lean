module

public import Foundation.Logic.LogicSymbol

/-!
# Induction on finite conjunctions and disjunctions
-/

@[expose] public section

open FFL

variable {α ι : Type*} {P : α → Prop}

lemma List.conj₂_induction [Top α] [Wedge α] (h₁ : P ⊤) (h₂ : ∀ a b, P a → P b → P (a ⋏ b))
    {l : List α} (h : ∀ a ∈ l, P a) : P (⋀l) := by
  induction l using List.induction_with_singleton <;> simp_all

lemma List.disj₂_induction [Bot α] [Vee α] (h₁ : P ⊥) (h₂ : ∀ a b, P a → P b → P (a ⋎ b))
    {l : List α} (h : ∀ a ∈ l, P a) : P (⋁l) := by
  induction l using List.induction_with_singleton <;> simp_all

lemma Finset.conj'_induction [Top α] [Wedge α] (h₁ : P ⊤) (h₂ : ∀ a b, P a → P b → P (a ⋏ b))
    {s : Finset ι} {f : ι → α} (h : ∀ i ∈ s, P (f i)) : P (⩕ i ∈ s, f i) :=
  List.conj₂_induction h₁ h₂ (by simpa using h)

lemma Finset.disj'_induction [Bot α] [Vee α] (h₁ : P ⊥) (h₂ : ∀ a b, P a → P b → P (a ⋎ b))
    {s : Finset ι} {f : ι → α} (h : ∀ i ∈ s, P (f i)) : P (⩖ i ∈ s, f i) :=
  List.disj₂_induction h₁ h₂ (by simpa using h)
