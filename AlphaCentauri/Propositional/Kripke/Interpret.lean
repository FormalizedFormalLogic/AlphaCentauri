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

lemma forces_interpret_iff [DecidableEq α] (hR : ∀ x y, K.Rel x y ↔ N.Rel x y) {A : Formula α}
    (h : ∀ a, Formula.atom a ∈ A.subformulas → ∀ x : K.World, x ⊩ f.val a ↔ N x a) {x : K.World} :
    x ⊩ A.interpret f ↔ x ⊩[N] A := by
  induction A generalizing x with
  | atom a => exact h a Formula.subformulas.mem_self x
  | falsum => exact iff_of_false FirstOrder.Kripke.Structure.Forces.falsum not_forces_bot
  | and A B ihA ihB =>
    replace ihA := @ihA fun a ha ↦ h a <| by simp [Formula.subformulas, ha]
    replace ihB := @ihB fun a ha ↦ h a <| by simp [Formula.subformulas, ha]
    exact and_congr ihA ihB
  | or A B ihA ihB =>
    replace ihA := @ihA fun a ha ↦ h a <| by simp [Formula.subformulas, ha]
    replace ihB := @ihB fun a ha ↦ h a <| by simp [Formula.subformulas, ha]
    exact or_congr ihA ihB
  | imp A B ihA ihB =>
    replace ihA := @ihA fun a ha ↦ h a <| by simp [Formula.subformulas, ha]
    replace ihB := @ihB fun a ha ↦ h a <| by simp [Formula.subformulas, ha]
    exact forall_congr' fun y ↦ imp_congr (hR x y) <| imp_congr ihA ihB

/-- The model on the worlds of `K` in which a variable holds where its value under `f` is
forced. -/
def ofRealization (K : FirstOrder.Kripke.Structure L) (f : Realization α L) : Model K.World α where
  Rel' := K.Rel
  Val' x a := x ⊩ f.val a
  rel_refl := K.rel_refl
  rel_trans := K.rel_trans
  val_persistent Rxy h := h.monotone (fun i ↦ i.elim0) (fun i ↦ i.elim) Rxy

@[simp, grind =]
lemma forces_ofRealization_iff {A : Formula α} {x : K.World} :
    x ⊩[ofRealization K f] A ↔ x ⊩ A.interpret f := by
  classical
  exact (forces_interpret_iff (fun _ _ ↦ Iff.rfl) fun _ _ _ ↦ Iff.rfl).symm

end FFL.Propositional.Kripke.Model

end
