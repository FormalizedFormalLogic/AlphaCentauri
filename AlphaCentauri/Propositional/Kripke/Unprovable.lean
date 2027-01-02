module

public import AlphaCentauri.Propositional.Kripke.Basic

/-!
# Formulas unprovable in intuitionistic propositional logic

A finite Kripke countermodel to the distribution of an implication with a negated antecedent over
disjunction.
-/

@[expose] public section

namespace FFL.Propositional.Logic.Int

open Kripke Kripke.Model

variable {α : Type*} {a b c : α}

/-- A root below three worlds, at which only `a`, only `b` and only `c` hold. -/
private abbrev negImpOrModel (a b c : α) : Model (Fin 4) α where
  Rel' x y := x = 0 ∨ x = y
  Val' x v := x = 1 ∧ v = a ∨ x = 2 ∧ v = b ∨ x = 3 ∧ v = c
  rel_refl _ := .inr rfl
  rel_trans _ _ := by omega
  val_persistent h _ := by grind

lemma unprovable_neg_imp_or_distrib (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    𝐈𝐧𝐭 ⊬ (∼#a 🡒 #b ⋎ #c) 🡒 (∼#a 🡒 #b) ⋎ (∼#a 🡒 #c) := by
  intro h
  have h₁ := kripke_sound (negImpOrModel a b c) h (0 : Fin 4)
  simp [Fin.forall_fin_succ, Rel, Val, hab, hac, hbc, hbc.symm] at h₁

end FFL.Propositional.Logic.Int

end
