module

public import AlphaCentauri.Logic.ProvabilityModel.Basic
public import AlphaCentauri.ProvabilityLogic.Formula

/-!
# Provability models for provability logic

- [MBS25]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Kripke.Model

/-- The provability models whose worlds carry sets of modal formulas.

- [MBS25]
-/
abbrev ProvabilityModel (κ : Type*) [Nonempty κ] (α : Type*) :=
  FFL.ProvabilityModel κ α (Formula α)

namespace ProvabilityModel

open FFL.ProvabilityModel

variable {κ α : Type*} [Nonempty κ] {P : ProvabilityModel κ α} {x : P.World} {a : α}

/-- Forcing in a provability model: as in the Kripke model, except that `□A` is forced at `x` if
`A` belongs to `P.theory y` for every `y` with `x ≺ y`.

- [MBS25]
-/
def Forces (P : ProvabilityModel κ α) (x : P.World) : Formula α → Prop
  | #a    => P.Val' x a
  | ⊥     => False
  | A 🡒 B => Forces P x A → Forces P x B
  | □A    => ∀ y : P.World, x ≺ y → P.theory y ⊢ A

instance : ProvabilityForcing α (Formula α) where
  Forces := Forces
  provable_iff_mem := Iff.rfl
  isClassicalValuation := ⟨id, Iff.rfl⟩
  forces_box_iff := Iff.rfl
  congr {κ _ M T T' x} h := by
    ext A
    induction A with
    | imp A B ihA ihB => exact imp_congr ihA ihB
    | box A => exact forall₂_congr fun y hy ↦ iff_of_eq <| congrArg (A ∈ ·) (h y hy)
    | _ => rfl

@[simp, grind =]
lemma forces_atom : x ⊩[P] #a ↔ P.Val' x a := Iff.rfl

instance : IsModalizedSet {A : Formula α | A.Modalized} where
  box_mem _ := Formula.Modalized.box
  imp_mem := Formula.Modalized.imp

end ProvabilityModel

end FFL.ProvabilityLogic

end
