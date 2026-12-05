module

public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-!
# The pairing $(x + y)^2 + x$

The pairing function $(x + y)^2 + x$ in models of $\mathsf{PA}^-$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V]

/-- The pairing $(x + y)^2 + x$. -/
def squarePair (x y : V) : V := (x + y) * (x + y) + x

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {x y x' y' : V}

lemma squarePair_lt_squarePair_of_add_lt (h : x + y < x' + y') :
    squarePair x y < squarePair x' y' := calc
  squarePair x y < (x + y) * (x + y) + (x + y + (x + y) + 1) :=
    add_lt_add_right (le_iff_lt_succ.mp (le_self_add.trans le_self_add)) _
  _ = (x + y + 1) * (x + y + 1) := by grind
  _ ≤ (x' + y') * (x' + y') := mul_self_le_mul_self (Arithmetic.zero_le _) (lt_iff_succ_le.mp h)
  _ ≤ squarePair x' y' := le_self_add

@[simp]
lemma squarePair_inj : squarePair x y = squarePair x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    rcases lt_trichotomy (x + y) (x' + y') with h₁ | h₁ | h₁
    · exact absurd h (squarePair_lt_squarePair_of_add_lt h₁).ne
    · have hx : x = x' := by simpa [squarePair, h₁] using h
      subst hx
      exact ⟨rfl, by simpa using h₁⟩
    · exact absurd h (squarePair_lt_squarePair_of_add_lt h₁).ne'
  · rintro ⟨rfl, rfl⟩
    rfl

lemma squarePair_le_squarePair (hx : x ≤ x') (hy : y ≤ y') : squarePair x y ≤ squarePair x' y' :=
  add_le_add (mul_self_le_mul_self (Arithmetic.zero_le _) (add_le_add hx hy)) hx

@[simp]
lemma le_squarePair_left (x y : V) : x ≤ squarePair x y := le_add_self

@[simp]
lemma le_squarePair_right (x y : V) : y ≤ squarePair x y := calc
  y ≤ x + y := le_add_self
  _ ≤ (x + y) * (x + y) := le_mul_self _
  _ ≤ squarePair x y := le_self_add

end FFL.FirstOrder.Arithmetic
