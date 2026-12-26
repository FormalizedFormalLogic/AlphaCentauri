module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.Propositional.Interpret
public import AlphaCentauri.Propositional.Kripke.Basic

/-!
# Interpretations of propositional formulas in first-order Kripke models

If a propositional Kripke model on the worlds of a first-order one values each variable by the
forcing of its realization, then the two agree on every formula.
-/

@[expose] public section

namespace FFL.Propositional.Kripke.Model

open FirstOrder
open scoped FFL.FirstOrder.KripkeStructure

variable {α : Type*} {L : Language} {K : FirstOrder.Kripke.Structure L} {N : Model K α}
  {f : Realization α L}

lemma forces_interpret_iff (h : ∀ a (w : K), w ⊩[![]|Empty.elim] f.val a ↔ N.Val w a)
    {A : Formula α} {w : K} :
    w ⊩[![]|Empty.elim] A.interpret f ↔ w ⊩[N] A := by
  induction A generalizing w with
  | hatom a => exact h a w
  | hfalsum => exact iff_of_false FirstOrder.Kripke.Structure.Forces.falsum not_forces_bot
  | hand A B ihA ihB => exact and_congr ihA ihB
  | hor A B ihA ihB => exact or_congr ihA ihB
  | himp A B ihA ihB => exact forall₂_congr fun _ _ ↦ imp_congr ihA ihB

end FFL.Propositional.Kripke.Model

end
