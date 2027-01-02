module

public import AlphaCentauri.ProvabilityLogic.Kripke.Basic

/-!
# Provability models

Kripke models in which every world carries a set of formulas, and `□A` is forced at a world if `A`
belongs to the sets of all worlds that it sees.

- [MBS25]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Kripke.Model

/-- A Kripke model with a set `theory x` of formulas for every world `x`. Only the sets of
accessible worlds matter.

- [MBS25]
-/
structure ProvabilityModel (κ : Type*) [Nonempty κ] (α : Type*) extends Kripke.Model κ α where
  theory : toModel.World → Logic α

namespace ProvabilityModel

variable {κ α : Type*} [Nonempty κ] {P : ProvabilityModel κ α} {x y : P.World} {a : α}
  {A B : Formula α} {X Y : Set (Formula α)}

/-- Some world sees `x`. -/
def IsAccessible (x : P.World) : Prop := ∃ y : P.World, y ≺ x

@[grind →]
lemma isAccessible_of_rel (h : x ≺ y) : IsAccessible y := ⟨x, h⟩

/-! ### Forcing -/

/-- Forcing in a provability model: as in the Kripke model, except that `□A` is forced at `x` if
`A` belongs to `P.theory y` for every `y` with `x ≺ y`.

- [MBS25]
-/
@[grind]
def Forces (P : ProvabilityModel κ α) (x : P.World) : Formula α → Prop
  | #a    => P.Val' x a
  | ⊥     => False
  | A 🡒 B => Forces P x A → Forces P x B
  | □A    => ∀ y : P.World, x ≺ y → P.theory y ⊢ A

scoped notation:55 x:56 " ⊩[" P "] " A:56 => Forces P x A

scoped notation:55 x:56 " ⊮[" P "] " A:56 => ¬Forces P x A

@[simp, grind =]
lemma forces_atom : x ⊩[P] #a ↔ P.Val' x a := Iff.rfl

@[simp, grind .]
lemma not_forces_bot : x ⊮[P] ⊥ := id

@[simp, grind .]
lemma forces_top : x ⊩[P] ⊤ := id

@[grind =]
lemma forces_imp : x ⊩[P] A 🡒 B ↔ x ⊮[P] A ∨ x ⊩[P] B := imp_iff_not_or

@[grind =]
lemma forces_neg : x ⊩[P] ∼A ↔ x ⊮[P] A := Iff.rfl

@[grind =]
lemma forces_and : x ⊩[P] A ⋏ B ↔ x ⊩[P] A ∧ x ⊩[P] B := by
  change ((_ → _ → False) → False) ↔ _
  tauto

@[grind =]
lemma forces_or : x ⊩[P] A ⋎ B ↔ x ⊩[P] A ∨ x ⊩[P] B := by
  change ((_ → False) → _) ↔ _
  tauto

@[grind =]
lemma forces_box : x ⊩[P] □A ↔ ∀ y : P.World, x ≺ y → P.theory y ⊢ A := Iff.rfl

@[grind =]
lemma not_forces_box : x ⊮[P] □A ↔ ∃ y : P.World, x ≺ y ∧ P.theory y ⊬ A := by
  simp [forces_box, Unprovable]

lemma forces_conj₂ : {l : List (Formula α)} → (x ⊩[P] ⋀l ↔ ∀ B ∈ l, x ⊩[P] B)
  | [] => by simp
  | [B] => by simp
  | B :: C :: l => by simp [forces_and, forces_conj₂ (l := C :: l)]

lemma forces_of_context {L : Logic α} (hL : ∀ B, L ⊢ B → x ⊩[P] B) (hX : ∀ B ∈ X, x ⊩[P] B)
    (h : X *⊢[L] A) : x ⊩[P] A := by
  obtain ⟨Γ, hΓ, h⟩ := Context.provable_iff.mp h
  exact hL _ h <| forces_conj₂.mpr fun B hB ↦ hX B <| hΓ B hB

instance : Semantics (ProvabilityModel κ α) (Formula α) := ⟨fun P A ↦ ∀ x : P.World, x ⊩[P] A⟩

@[grind =]
lemma models_iff : P ⊧ A ↔ ∀ x : P.World, x ⊩[P] A := Iff.rfl

/-! ### Strong forcing -/

/-- `A` is forced at every `y` with `x ≺^* y`. -/
def StronglyForces (P : ProvabilityModel κ α) (x : P.World) (A : Formula α) : Prop :=
  ∀ y : P.World, x ≺^* y → y ⊩[P] A

/-- For some `y ≺ x`, `A` is forced at every `z` with `y ≺^+ z`.

- [MBS25]
-/
def PlusForces (P : ProvabilityModel κ α) (x : P.World) (A : Formula α) : Prop :=
  ∃ y : P.World, y ≺ x ∧ ∀ z : P.World, y ≺^+ z → z ⊩[P] A

scoped notation:55 x:56 " ⊩*[" P "] " A:56 => StronglyForces P x A

scoped notation:55 x:56 " ⊩⁺[" P "] " A:56 => PlusForces P x A

@[grind →]
lemma StronglyForces.forces (h : x ⊩*[P] A) : x ⊩[P] A := h x .refl

lemma StronglyForces.of_rel (h : x ⊩*[P] A) (Rxy : x ≺ y) : y ⊩*[P] A :=
  fun z Ryz ↦ h z <| .head Rxy Ryz

@[grind →]
lemma PlusForces.isAccessible (h : x ⊩⁺[P] A) : IsAccessible x :=
  let ⟨y, Ryx, _⟩ := h
  ⟨y, Ryx⟩

@[grind →]
lemma PlusForces.stronglyForces (h : x ⊩⁺[P] A) : x ⊩*[P] A := by
  obtain ⟨y, Ryx, h⟩ := h
  intro z Rxz
  exact h z <| .head' Ryx Rxz

lemma plusForces_of_models (hx : IsAccessible x) (h : P ⊧ A) : x ⊩⁺[P] A :=
  let ⟨y, Ryx⟩ := hx
  ⟨y, Ryx, fun z _ ↦ h z⟩

/-! ### Properties of the sets of formulas -/

/-- Every `A` in `X` with `x ⊩⁺[P] A` belongs to `P.theory x`. For the set of the formulas without
atoms outside the boxes, the source calls this modal completeness.

- [MBS25]
-/
class IsFull (P : ProvabilityModel κ α) (X : Set (Formula α)) : Prop where
  provable_of_plusForces {x : P.World} {A : Formula α} : A ∈ X → x ⊩⁺[P] A → P.theory x ⊢ A

lemma IsFull.of_subset [P.IsFull Y] (h : X ⊆ Y) : P.IsFull X :=
  ⟨fun hA ↦ provable_of_plusForces (h hA)⟩

instance [P.IsFull Set.univ] : P.IsFull X := .of_subset <| Set.subset_univ X

/-- The set of an accessible world contains only formulas forced there. -/
class IsLocallySound (P : ProvabilityModel κ α) : Prop where
  forces_of_provable {x : P.World} {A : Formula α} : IsAccessible x → P.theory x ⊢ A → x ⊩[P] A

/-- The set of every accessible world contains the classical tautologies and is closed under modus
ponens. -/
class IsClassical (P : ProvabilityModel κ α) : Prop where
  cl {x : P.World} : IsAccessible x → Entailment.Cl (P.theory x)

/-- The set of every accessible world is closed under necessitation. -/
class ClosedUnderNec (P : ProvabilityModel κ α) : Prop where
  nec {x : P.World} {A : Formula α} : IsAccessible x → P.theory x ⊢ A → P.theory x ⊢ □A

/-- The set of every accessible world is closed under Löb's rule. -/
class ClosedUnderLöb (P : ProvabilityModel κ α) : Prop where
  löb {x : P.World} {A : Formula α} : IsAccessible x → P.theory x ⊢ □A 🡒 A → P.theory x ⊢ A

lemma forces_of_forces_box [P.IsLocallySound] (h : x ⊩[P] □A) (Rxy : x ≺ y) : y ⊩[P] A :=
  IsLocallySound.forces_of_provable (isAccessible_of_rel Rxy) (h y Rxy)

lemma forces_axiomK [P.IsClassical] : x ⊩[P] □(A 🡒 B) 🡒 □A 🡒 □B := by
  intro h₁ h₂ y Rxy
  have := IsClassical.cl (isAccessible_of_rel Rxy)
  exact h₁ y Rxy ⨀ h₂ y Rxy

lemma forces_axiomFour [P.ClosedUnderNec] : x ⊩[P] □A 🡒 □□A :=
  fun h y Rxy ↦ ClosedUnderNec.nec (isAccessible_of_rel Rxy) (h y Rxy)

lemma forces_axiomL [P.ClosedUnderLöb] : x ⊩[P] □(□A 🡒 A) 🡒 □A :=
  fun h y Rxy ↦ ClosedUnderLöb.löb (isAccessible_of_rel Rxy) (h y Rxy)

/-! ### Soundness -/

/-- Every theorem of `L` is forced at every world and belongs to the set of every accessible
world. -/
def StronglySound (P : ProvabilityModel κ α) (L : Logic α) : Prop :=
  ∀ A, L ⊢ A → P ⊧ A ∧ ∀ x : P.World, IsAccessible x → P.theory x ⊢ A

lemma StronglySound.sound {L : Logic α} (h : P.StronglySound L) : Sound L P :=
  ⟨fun hA ↦ (h _ hA).1⟩

end ProvabilityModel

end FFL.ProvabilityLogic

end
