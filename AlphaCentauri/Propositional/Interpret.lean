module

public import AlphaCentauri.FirstOrder.LJ.Entailment
public import Foundation.Meta.IntProver
public import Foundation.Propositional.Hilbert.Basic

/-!
# Interpretations of propositional formulas in first-order sentences

A realization assigns a sentence to each propositional variable. Intuitionistic propositional logic
is sound for the interpretations under realizations in every intuitionistic theory.
-/

@[expose] public section

namespace FFL.Propositional

open FirstOrder FFL.Entailment

variable {α : Type*} {L : Language}

/-- An assignment of a sentence to each propositional variable. -/
structure Realization (α : Type*) (L : Language) where
  val : α → Sentenceᵢ L

/-- The interpretation of a formula under a realization. -/
@[simp, grind]
def Formula.interpret (f : Realization α L) : Formula α → Sentenceᵢ L
  | #a    => f.val a
  | ⊥     => ⊥
  | A ⋏ B => A.interpret f ⋏ B.interpret f
  | A ⋎ B => A.interpret f ⋎ B.interpret f
  | A 🡒 B => A.interpret f 🡒 B.interpret f

lemma Hilbert.Int.provable_interpret {T : Theoryᵢ L} {f : Realization α L} {A : Formula α}
    (h : (Hilbert.Int : Hilbert α) ⊢ A) : T ⊢ A.interpret f := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | axm hA =>
    obtain ⟨B, rfl⟩ := hA
    exact efq
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | _ =>
    simp only [Formula.interpret]
    int_prover

end FFL.Propositional

end
