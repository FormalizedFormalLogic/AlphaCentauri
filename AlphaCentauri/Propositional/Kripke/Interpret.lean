module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.Propositional.Interpret
public import AlphaCentauri.Propositional.Kripke.Basic

/-!
# Interpretations of propositional formulas in first-order Kripke models

If a propositional Kripke model on the frame of a first-order one values each variable by the
forcing of its realization, then the two agree on every formula.
-/

@[expose] public section

namespace FFL.Propositional.Kripke.Model

open FirstOrder World
open scoped FFL.FirstOrder.KripkeStructure

variable {α : Type*} {L : Language} {K : FirstOrder.Kripke.Structure L} {N : Model K.World α}
  {f : Realization α L}

lemma forces_interpret_iff (hR : ∀ x y, K.Rel x y ↔ N.Rel x y)
    (h : ∀ a (x : K.World), x ⊩ f.val a ↔ N x a) {A : Formula α} {x : K.World} :
    x ⊩ A.interpret f ↔ x ⊩[N] A := by
  induction A generalizing x with
  | hatom a => exact h a x
  | hfalsum => exact iff_of_false FirstOrder.Kripke.Structure.Forces.falsum not_forces_bot
  | hand A B ihA ihB => exact and_congr ihA ihB
  | hor A B ihA ihB => exact or_congr ihA ihB
  | himp A B ihA ihB => exact forall_congr' fun y ↦ imp_congr (hR x y) <| imp_congr ihA ihB

end FFL.Propositional.Kripke.Model

end
