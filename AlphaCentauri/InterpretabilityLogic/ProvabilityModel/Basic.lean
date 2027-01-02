module

public import AlphaCentauri.InterpretabilityLogic.Logic.Basic
public import AlphaCentauri.Logic.ProvabilityModel.Basic

/-!
# Provability models for interpretability logic

Kripke models in which every world carries a set of formulas with `▷`. `□A` is forced at a world if
`A` belongs to the sets of all worlds that it sees, and `A ▷ B` if, in each of these sets, `A`
implies every `◇E` that `B` implies.

- [MBS25]
-/

@[expose] public section

namespace FFL.InterpretabilityLogic

open Entailment ProvabilityLogic.Kripke.Model

/-- A Kripke model with a set `theory x` of formulas with `▷` for every world `x`. Only the sets of
accessible worlds matter.

- [MBS25]
-/
abbrev ProvabilityModel (κ : Type*) [Nonempty κ] (α : Type*) :=
  FFL.ProvabilityModel κ α (Formula α)

namespace ProvabilityModel

open FFL.ProvabilityModel

variable {κ α : Type*} [Nonempty κ] {P : ProvabilityModel κ α} {x : P.World} {a : α}
  {A B : Formula α}

/-- Forcing in a provability model: as in the Kripke model, except that `□A` is forced at `x` if
`A` belongs to `P.theory y` for every `y` with `x ≺ y`, and `A ▷ B` if for all these `y` every `◇E`
that `B` implies in `P.theory y` is also implied by `A`.

- [MBS25]
-/
def Forces (P : ProvabilityModel κ α) (x : P.World) : Formula α → Prop
  | #a    => P.Val' x a
  | ⊥     => False
  | A 🡒 B => Forces P x A → Forces P x B
  | □A    => ∀ y : P.World, x ≺ y → P.theory y ⊢ A
  | A ▷ B => ∀ y : P.World, x ≺ y → ∀ E, P.theory y ⊢ B 🡒 ◇E → P.theory y ⊢ A 🡒 ◇E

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
    | rhd A B =>
      exact forall₂_congr fun y hy ↦ forall_congr' fun E ↦ iff_of_eq <|
        congrArg (fun X ↦ B 🡒 ◇E ∈ X → A 🡒 ◇E ∈ X) (h y hy)
    | _ => rfl

@[simp, grind =]
lemma forces_atom : x ⊩[P] #a ↔ P.Val' x a := Iff.rfl

@[grind =]
lemma forces_rhd : x ⊩[P] A ▷ B ↔
    ∀ y : P.World, x ≺ y → ∀ E, P.theory y ⊢ B 🡒 ◇E → P.theory y ⊢ A 🡒 ◇E := Iff.rfl

end ProvabilityModel

end FFL.InterpretabilityLogic

end
