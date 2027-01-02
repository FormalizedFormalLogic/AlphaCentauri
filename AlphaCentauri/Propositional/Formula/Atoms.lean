module

public import Foundation.Propositional.Formula.Basic
public import Foundation.Vorspiel.Multiset

/-!
# Propositional variables occurring in a formula
-/

@[expose] public section

namespace FFL.Propositional.Formula

variable {α : Type*} {A B : Formula α} {a : α} {l : List (Formula α)} {s : Bool}

/-- The occurrences of propositional variables in a formula. -/
def atoms : Formula α → Multiset α
  | #a    => ⦃a⦄
  | ⊥     => 0
  | A 🡒 B => A.atoms + B.atoms
  | A ⋏ B => A.atoms + B.atoms
  | A ⋎ B => A.atoms + B.atoms

@[simp, grind =] lemma atoms_atom : (#a : Formula α).atoms = ⦃a⦄ := rfl
@[simp, grind =] lemma atoms_bot : (⊥ : Formula α).atoms = 0 := rfl
@[simp, grind =] lemma atoms_imp : (A 🡒 B).atoms = A.atoms + B.atoms := rfl
@[simp, grind =] lemma atoms_and : (A ⋏ B).atoms = A.atoms + B.atoms := rfl
@[simp, grind =] lemma atoms_or : (A ⋎ B).atoms = A.atoms + B.atoms := rfl
@[simp, grind =] lemma atoms_neg : (∼A).atoms = A.atoms := add_zero _
@[simp, grind =] lemma atoms_top : (⊤ : Formula α).atoms = 0 := add_zero _

@[simp, grind =]
lemma mem_atoms_conj₂ : a ∈ (⋀l).atoms ↔ ∃ A ∈ l, a ∈ A.atoms := by
  induction l using List.induction_with_singleton with
  | hnil =>
    change a ∈ (⊤ : Formula α).atoms ↔ _
    simp
  | hsingle => simp
  | hcons A l h ih => simp [List.conj₂_cons_nonempty h, ih]

@[simp, grind =]
lemma mem_atoms_disj₂ : a ∈ (⋁l).atoms ↔ ∃ A ∈ l, a ∈ A.atoms := by
  induction l using List.induction_with_singleton with
  | hnil =>
    change a ∈ (⊥ : Formula α).atoms ↔ _
    simp
  | hsingle => simp
  | hcons A l h ih => simp [List.disj₂_cons_nonempty h, ih]

lemma atom_mem_subformulas [DecidableEq α] : #a ∈ A.subformulas ↔ a ∈ A.atoms := by
  induction A <;> simp_all [subformulas]

section

variable {β : Type*} {s t : Substitution α β}

lemma subst_congr (h : ∀ a ∈ A.atoms, s a = t a) : A⟦s⟧ = A⟦t⟧ := by
  induction A <;> simp_all

@[simp, grind =]
lemma atoms_subst : (A⟦s⟧).atoms = A.atoms.bind fun a ↦ (s a).atoms := by
  induction A <;> simp_all [Multiset.atom_eq_singleton]

end

/-- The occurrences of propositional variables of polarity `s` in a formula, where `true` is
positive. -/
def polarAtoms : Bool → Formula α → Multiset α
  | s, #a    => if s then ⦃a⦄ else 0
  | _, ⊥     => 0
  | s, A 🡒 B => A.polarAtoms (!s) + B.polarAtoms s
  | s, A ⋏ B => A.polarAtoms s + B.polarAtoms s
  | s, A ⋎ B => A.polarAtoms s + B.polarAtoms s

@[simp, grind =]
lemma polarAtoms_atom : (#a : Formula α).polarAtoms s = if s then ⦃a⦄ else 0 := rfl
@[simp, grind =] lemma polarAtoms_bot : (⊥ : Formula α).polarAtoms s = 0 := rfl
@[simp, grind =]
lemma polarAtoms_imp : (A 🡒 B).polarAtoms s = A.polarAtoms (!s) + B.polarAtoms s := rfl
@[simp, grind =]
lemma polarAtoms_and : (A ⋏ B).polarAtoms s = A.polarAtoms s + B.polarAtoms s := rfl
@[simp, grind =]
lemma polarAtoms_or : (A ⋎ B).polarAtoms s = A.polarAtoms s + B.polarAtoms s := rfl
@[simp, grind =] lemma polarAtoms_neg : (∼A).polarAtoms s = A.polarAtoms (!s) := add_zero _
@[simp, grind =] lemma polarAtoms_top : (⊤ : Formula α).polarAtoms s = 0 := add_zero _

@[simp, grind =]
lemma polarAtoms_true_add_false (A : Formula α) :
    A.polarAtoms true + A.polarAtoms false = A.atoms := by
  induction A <;> grind

end FFL.Propositional.Formula

end
