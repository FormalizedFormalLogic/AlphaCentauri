module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Formula

/-!
# Formulas of preservativity logic

Formulas with the connectives `⊥`, `⋏`, `⋎`, `🡒` and the binary modal operator `▷`, in which `□A` is
`⊤ ▷ A`, and the reading of the modal formulas in them.

- [Iem01A]
- [Moj22]
-/

@[expose] public section

namespace FFL.PreservativityLogic

inductive Formula (α : Type*) where
  | atom   : α → Formula α
  | falsum : Formula α
  | and    : Formula α → Formula α → Formula α
  | or     : Formula α → Formula α → Formula α
  | imp    : Formula α → Formula α → Formula α
  | rhd    : Formula α → Formula α → Formula α
  deriving DecidableEq

namespace Formula

variable {α : Type*} {A B A₁ A₂ B₁ B₂ : Formula α}

abbrev neg (A : Formula α) : Formula α := imp A falsum

abbrev verum : Formula α := imp falsum falsum

abbrev box (A : Formula α) : Formula α := rhd verum A

instance : LogicalConnective (Formula α) where
  tilde := neg
  arrow := imp
  wedge := and
  vee := or

instance : LogicalNeutral (Formula α) where
  top := verum
  bot := falsum

instance : NegAbbrev (Formula α) := ⟨rfl⟩

instance : Rhd (Formula α) := ⟨rhd⟩

instance : Box (Formula α) := ⟨box⟩

@[simp, grind =]
lemma and_inj : A₁ ⋏ A₂ = B₁ ⋏ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| and.injEq _ _ _ _

@[simp, grind =]
lemma or_inj : A₁ ⋎ A₂ = B₁ ⋎ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| or.injEq _ _ _ _

@[simp, grind =]
lemma imp_inj : A₁ 🡒 A₂ = B₁ 🡒 B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| imp.injEq _ _ _ _

@[simp, grind =]
lemma rhd_inj : A₁ ▷ A₂ = B₁ ▷ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| rhd.injEq _ _ _ _

lemma box_eq_top_rhd : □A = ⊤ ▷ A := rfl

@[simp, grind =]
lemma box_inj : □A = □B ↔ A = B := by simp [box_eq_top_rhd]

@[elab_as_elim, induction_eliminator]
def rec' {C : Formula α → Sort*}
    (atom : ∀ a, C (atom a))
    (falsum : C ⊥)
    (and : ∀ A B, C A → C B → C (A ⋏ B))
    (or : ∀ A B, C A → C B → C (A ⋎ B))
    (imp : ∀ A B, C A → C B → C (A 🡒 B))
    (rhd : ∀ A B, C A → C B → C (A ▷ B)) :
    (A : Formula α) → C A
  | .atom a => atom a
  | .falsum => falsum
  | .and A B =>
    and A B (rec' atom falsum and or imp rhd A) (rec' atom falsum and or imp rhd B)
  | .or A B =>
    or A B (rec' atom falsum and or imp rhd A) (rec' atom falsum and or imp rhd B)
  | .imp A B =>
    imp A B (rec' atom falsum and or imp rhd A) (rec' atom falsum and or imp rhd B)
  | .rhd A B =>
    rhd A B (rec' atom falsum and or imp rhd A) (rec' atom falsum and or imp rhd B)

@[elab_as_elim, cases_eliminator]
def cases' {C : Formula α → Sort*}
    (atom : ∀ a, C (atom a))
    (falsum : C ⊥)
    (and : ∀ A B, C (A ⋏ B))
    (or : ∀ A B, C (A ⋎ B))
    (imp : ∀ A B, C (A 🡒 B))
    (rhd : ∀ A B, C (A ▷ B)) :
    (A : Formula α) → C A
  | .atom a  => atom a
  | .falsum  => falsum
  | .and A B => and A B
  | .or A B  => or A B
  | .imp A B => imp A B
  | .rhd A B => rhd A B

end Formula

end FFL.PreservativityLogic

/-! ### Modal formulas -/

namespace FFL.IntuitionisticProvabilityLogic.Formula

open PreservativityLogic

variable {α : Type*} {A B : Formula α}

/-- The modal formula `A` as a formula of preservativity logic, with `□` read as `⊤ ▷ ·`.

- [Moj22] -/
@[grind]
def toPreservativity : Formula α → PreservativityLogic.Formula α
  | .atom a  => .atom a
  | .falsum  => ⊥
  | .and A B => A.toPreservativity ⋏ B.toPreservativity
  | .or A B  => A.toPreservativity ⋎ B.toPreservativity
  | .imp A B => A.toPreservativity 🡒 B.toPreservativity
  | .box A   => □A.toPreservativity

@[simp, grind =]
lemma toPreservativity_atom {a : α} : (atom a).toPreservativity = .atom a := rfl
@[simp, grind =] lemma toPreservativity_bot : (⊥ : Formula α).toPreservativity = ⊥ := rfl
@[simp, grind =] lemma toPreservativity_top : (⊤ : Formula α).toPreservativity = ⊤ := rfl
@[simp, grind =]
lemma toPreservativity_and :
    (A ⋏ B).toPreservativity = A.toPreservativity ⋏ B.toPreservativity := rfl
@[simp, grind =]
lemma toPreservativity_or :
    (A ⋎ B).toPreservativity = A.toPreservativity ⋎ B.toPreservativity := rfl
@[simp, grind =]
lemma toPreservativity_imp :
    (A 🡒 B).toPreservativity = A.toPreservativity 🡒 B.toPreservativity := rfl
@[simp, grind =]
lemma toPreservativity_neg : (∼A).toPreservativity = ∼A.toPreservativity := rfl
@[simp, grind =]
lemma toPreservativity_box : (□A).toPreservativity = □A.toPreservativity := rfl

lemma toPreservativity_injective : Function.Injective (toPreservativity (α := α)) := by
  intro A B h
  induction A generalizing B <;> cases B <;> first | grind | cases h

@[simp, grind =]
lemma toPreservativity_inj : A.toPreservativity = B.toPreservativity ↔ A = B :=
  toPreservativity_injective.eq_iff

end FFL.IntuitionisticProvabilityLogic.Formula

end
