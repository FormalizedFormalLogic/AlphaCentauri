module

public import AlphaCentauri.IntuitionisticProvabilityLogic.OfPropositional

/-!
# Intuitionistic modal formulas as propositional formulas

The propositional formula obtained from a modal formula by reading the boxed formulas outside of
boxes as atoms.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

variable {α : Type*}

namespace Formula

variable {A B : Formula α} {C D : Propositional.Formula (α ⊕ Formula α)}

/-- The outer reading of `A`: the propositional formula obtained by reading every `□B` that is not
inside a box as the atom `.inr B`. -/
def toPropositional : Formula α → Propositional.Formula (α ⊕ Formula α)
  | #a       => .atom (.inl a)
  | ⊥        => ⊥
  | .and A B => A.toPropositional ⋏ B.toPropositional
  | .or A B  => A.toPropositional ⋎ B.toPropositional
  | .imp A B => A.toPropositional 🡒 B.toPropositional
  | .box A   => .atom (.inr A)

/-- The inverse of `Formula.toPropositional`. -/
def ofPropositional (C : Propositional.Formula (α ⊕ Formula α)) : Formula α :=
  C.toModal⟦Sum.elim atom box⟧

@[simp, grind =]
lemma toPropositional_atom {a : α} : (#a : Formula α).toPropositional = .atom (.inl a) := rfl
@[simp, grind =] lemma toPropositional_bot : (⊥ : Formula α).toPropositional = ⊥ := rfl
@[simp, grind =] lemma toPropositional_top : (⊤ : Formula α).toPropositional = ⊤ := rfl
@[simp, grind =]
lemma toPropositional_and : (A ⋏ B).toPropositional = A.toPropositional ⋏ B.toPropositional := rfl
@[simp, grind =]
lemma toPropositional_or : (A ⋎ B).toPropositional = A.toPropositional ⋎ B.toPropositional := rfl
@[simp, grind =]
lemma toPropositional_imp : (A 🡒 B).toPropositional = A.toPropositional 🡒 B.toPropositional := rfl
@[simp, grind =] lemma toPropositional_neg : (∼A).toPropositional = ∼A.toPropositional := rfl
@[simp, grind =] lemma toPropositional_box : (□A).toPropositional = .atom (.inr A) := rfl

@[simp, grind =]
lemma toPropositional_conj₂ : ∀ Γ : List (Formula α),
    (⋀Γ).toPropositional = ⋀(Γ.map toPropositional)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.toPropositional ⋏ ·) <| toPropositional_conj₂ (B :: Γ)

@[simp, grind =]
lemma toPropositional_disj₂ : ∀ Γ : List (Formula α),
    (⋁Γ).toPropositional = ⋁(Γ.map toPropositional)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.toPropositional ⋎ ·) <| toPropositional_disj₂ (B :: Γ)

@[simp, grind =]
lemma ofPropositional_atom_inl {a : α} : ofPropositional (.atom (.inl a)) = atom a := rfl
@[simp, grind =] lemma ofPropositional_atom_inr : ofPropositional (.atom (.inr A)) = □A := rfl
@[simp, grind =]
lemma ofPropositional_bot : ofPropositional (⊥ : Propositional.Formula (α ⊕ Formula α)) = ⊥ := rfl
@[simp, grind =]
lemma ofPropositional_top : ofPropositional (⊤ : Propositional.Formula (α ⊕ Formula α)) = ⊤ := rfl
@[simp, grind =]
lemma ofPropositional_and : ofPropositional (C ⋏ D) = ofPropositional C ⋏ ofPropositional D := rfl
@[simp, grind =]
lemma ofPropositional_or : ofPropositional (C ⋎ D) = ofPropositional C ⋎ ofPropositional D := rfl
@[simp, grind =]
lemma ofPropositional_imp : ofPropositional (C 🡒 D) = ofPropositional C 🡒 ofPropositional D := rfl
@[simp, grind =] lemma ofPropositional_neg : ofPropositional (∼C) = ∼ofPropositional C := rfl

@[simp, grind =]
lemma ofPropositional_conj₂ : ∀ Γ : List (Propositional.Formula (α ⊕ Formula α)),
    ofPropositional (⋀Γ) = ⋀(Γ.map ofPropositional)
  | [] => rfl
  | [_] => rfl
  | C :: D :: Γ => congrArg (ofPropositional C ⋏ ·) <| ofPropositional_conj₂ (D :: Γ)

@[simp, grind =]
lemma ofPropositional_disj₂ : ∀ Γ : List (Propositional.Formula (α ⊕ Formula α)),
    ofPropositional (⋁Γ) = ⋁(Γ.map ofPropositional)
  | [] => rfl
  | [_] => rfl
  | C :: D :: Γ => congrArg (ofPropositional C ⋎ ·) <| ofPropositional_disj₂ (D :: Γ)

@[simp, grind =]
lemma ofPropositional_toPropositional : ofPropositional A.toPropositional = A := by
  induction A <;> simp_all

@[simp, grind =]
lemma toPropositional_ofPropositional : (ofPropositional C).toPropositional = C := by
  induction C with
  | atom a => cases a <;> rfl
  | falsum => rfl
  | and C D ihC ihD | or C D ihC ihD | imp C D ihC ihD => simp [ihC, ihD]

end Formula

open Formula

/-- A formula whose outer reading is in `𝐈𝐧𝐭` is a theorem of every normal logic. -/
lemma Logic.normalOf.of_toPropositional {𝔸 : Set (Formula α)} {A : Formula α}
    (h : (𝐈𝐧𝐭 : Propositional.Logic _) ⊢ A.toPropositional) : normalOf 𝔸 ⊢ A := by
  rw [← ofPropositional_toPropositional (A := A)]
  exact provable_toModal_subst h _

end FFL.IntuitionisticProvabilityLogic

end
