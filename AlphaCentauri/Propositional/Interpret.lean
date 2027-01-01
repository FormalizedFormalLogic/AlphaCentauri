module

public import AlphaCentauri.FirstOrder.LJ.Entailment
public import Foundation.Meta.IntProver
public import Foundation.Propositional.Logic.Basic

/-!
# Interpretations of propositional formulas in first-order sentences

A realization assigns a sentence to each propositional variable. Intuitionistic propositional logic
is sound for the interpretations under realizations in every intuitionistic theory.
-/

@[expose] public section

namespace FFL.Propositional

open FirstOrder FFL.Entailment
open scoped Formula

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

variable {β : Type*}

/-- The realization which assigns to each variable the interpretation of its value under `s`. -/
def Realization.comp (f : Realization β L) (s : Formula.Substitution α β) : Realization α L :=
  ⟨fun a ↦ (s a).interpret f⟩

@[simp, grind =]
lemma Realization.comp_val (f : Realization β L) (s : Formula.Substitution α β) (a : α) :
    (f.comp s).val a = (s a).interpret f := rfl

@[simp, grind =]
lemma Formula.interpret_subst (f : Realization β L) (s : Formula.Substitution α β)
    (A : Formula α) : (A⟦s⟧).interpret f = A.interpret (f.comp s) := by
  induction A <;> simp_all

lemma Logic.Int.provable_interpret {T : Theoryᵢ L} {f : Realization α L} {A : Formula α}
    (h : 𝐈𝐧𝐭 ⊢ A) : T ⊢ A.interpret f := by
  classical
  induction (h : Logic.MinimalOf _ A) with
  | axm hA =>
    obtain ⟨B, rfl⟩ := hA
    exact efq
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | _ =>
    simp only [Formula.interpret]
    int_prover

end FFL.Propositional

end
