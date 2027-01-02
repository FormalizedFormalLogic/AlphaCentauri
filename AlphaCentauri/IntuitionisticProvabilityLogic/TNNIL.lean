module

public import AlphaCentauri.IntuitionisticProvabilityLogic.ToPropositional
public import AlphaCentauri.Propositional.NNILApprox

/-!
# TNNIL formulas

Modal formulas with no nesting of implications to the left that is not separated by a box, and the
algorithm that approximates every modal formula by such a formula.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

namespace Formula

open Propositional.Formula (NNILApprox)

variable {α : Type*} {A B : Formula α} {a : α}

/-! ### The classes -/

/-- The class `TNNIL`: in the antecedent of every implication, inside boxes as well, all
implications are inside boxes.

- [AM18]
-/
def IsTNNIL : Formula α → Prop
  | #_       => True
  | ⊥        => True
  | .and A B => A.IsTNNIL ∧ B.IsTNNIL
  | .or A B  => A.IsTNNIL ∧ B.IsTNNIL
  | .imp A B => A.ImpModalized ∧ A.IsTNNIL ∧ B.IsTNNIL
  | .box A   => A.IsTNNIL

/-- The class `TNNIL□`: `B` is in `TNNIL` for every `□B` in the formula that is not inside a box.

- [AM18]
-/
def IsTNNILBox : Formula α → Prop
  | #_       => True
  | ⊥        => True
  | .and A B => A.IsTNNILBox ∧ B.IsTNNILBox
  | .or A B  => A.IsTNNILBox ∧ B.IsTNNILBox
  | .imp A B => A.IsTNNILBox ∧ B.IsTNNILBox
  | .box A   => A.IsTNNIL

@[simp, grind .] lemma isTNNIL_atom : (atom a).IsTNNIL := trivial
@[simp, grind .] lemma isTNNIL_bot : (⊥ : Formula α).IsTNNIL := trivial
@[simp, grind =] lemma isTNNIL_and : (A ⋏ B).IsTNNIL ↔ A.IsTNNIL ∧ B.IsTNNIL := Iff.rfl
@[simp, grind =] lemma isTNNIL_or : (A ⋎ B).IsTNNIL ↔ A.IsTNNIL ∧ B.IsTNNIL := Iff.rfl
@[simp, grind =] lemma isTNNIL_imp : (A 🡒 B).IsTNNIL ↔ A.ImpModalized ∧ A.IsTNNIL ∧ B.IsTNNIL :=
  Iff.rfl
@[simp, grind =]
lemma isTNNIL_neg : (∼A).IsTNNIL ↔ A.ImpModalized ∧ A.IsTNNIL := by simp [FFL.NegAbbrev.neg]
@[simp, grind .] lemma isTNNIL_top : (⊤ : Formula α).IsTNNIL := ⟨trivial, trivial, trivial⟩
@[simp, grind =] lemma isTNNIL_box : (□A).IsTNNIL ↔ A.IsTNNIL := Iff.rfl

@[simp, grind .] lemma isTNNILBox_atom : (atom a).IsTNNILBox := trivial
@[simp, grind .] lemma isTNNILBox_bot : (⊥ : Formula α).IsTNNILBox := trivial
@[simp, grind =] lemma isTNNILBox_and : (A ⋏ B).IsTNNILBox ↔ A.IsTNNILBox ∧ B.IsTNNILBox := Iff.rfl
@[simp, grind =] lemma isTNNILBox_or : (A ⋎ B).IsTNNILBox ↔ A.IsTNNILBox ∧ B.IsTNNILBox := Iff.rfl
@[simp, grind =] lemma isTNNILBox_imp : (A 🡒 B).IsTNNILBox ↔ A.IsTNNILBox ∧ B.IsTNNILBox := Iff.rfl
@[simp, grind =] lemma isTNNILBox_neg : (∼A).IsTNNILBox ↔ A.IsTNNILBox := and_iff_left trivial
@[simp, grind .] lemma isTNNILBox_top : (⊤ : Formula α).IsTNNILBox := ⟨trivial, trivial⟩
@[simp, grind =] lemma isTNNILBox_box : (□A).IsTNNILBox ↔ A.IsTNNIL := Iff.rfl

lemma isTNNILBox_iff_forall_mem_atoms :
    A.IsTNNILBox ↔ ∀ B, .inr B ∈ A.toPropositional.atoms → B.IsTNNIL := by
  induction A with
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp [ihA, ihB, or_imp, forall_and]
  | _ => simp

@[simp, grind =]
lemma impFree_toPropositional : A.toPropositional.ImpFree ↔ A.ImpModalized := by
  induction A <;> simp_all

lemma isTNNIL_iff_isNNIL_toPropositional : A.IsTNNIL ↔ A.toPropositional.IsNNIL ∧ A.IsTNNILBox := by
  induction A with
  | and A B ihA ihB | or A B ihA ihB =>
    simp [ihA, ihB, and_and_and_comm]
  | imp A B ihA ihB =>
    have := impFree_toPropositional (A := A)
    have := Propositional.Formula.ImpFree.isNNIL (A := A.toPropositional)
    simp only [isTNNIL_imp, toPropositional_imp, Propositional.Formula.isNNIL_imp, isTNNILBox_imp]
    tauto
  | _ => simp

@[grind →]
lemma IsTNNIL.isTNNILBox (h : A.IsTNNIL) : A.IsTNNILBox :=
  (isTNNIL_iff_isNNIL_toPropositional.mp h).right

lemma IsTNNIL.of_mem_subfmls [DecidableEq α] (h : A.IsTNNIL) (hB : B ∈ A.subfmls) : B.IsTNNIL := by
  induction A with
  | atom | falsum => simp_all [subfmls]
  | and | or | imp | box =>
    simp only [subfmls, Finset.mem_insert, Finset.mem_union] at hB
    grind

lemma exists_impModalized_and_not_isTNNIL : ∃ A : Formula α, A.ImpModalized ∧ ¬A.IsTNNIL :=
  ⟨□(∼⊤), by simp⟩

/-! ### The approximations -/

variable [DecidableEq α]

/-- The formula obtained from `A` by replacing every `□B` that is not inside a box by
`□B.TNNILApprox`, written `A⁻` in the literature.

- [AM18]
-/
def TNNILBoxApprox : Formula α → Formula α
  | #a       => #a
  | ⊥        => ⊥
  | .and A B => A.TNNILBoxApprox ⋏ B.TNNILBoxApprox
  | .or A B  => A.TNNILBoxApprox ⋎ B.TNNILBoxApprox
  | .imp A B => A.TNNILBoxApprox 🡒 B.TNNILBoxApprox
  | .box A   => □(ofPropositional (NNILApprox A.TNNILBoxApprox.toPropositional))

/-- The TNNIL algorithm, written `A⁺` in the literature: the NNIL algorithm applied to
`A.TNNILBoxApprox` with the boxed formulas outside of boxes read as atoms.

- [AM18]
-/
def TNNILApprox (A : Formula α) : Formula α :=
  ofPropositional (NNILApprox A.TNNILBoxApprox.toPropositional)

@[simp, grind =] lemma TNNILBoxApprox_atom : (atom a).TNNILBoxApprox = atom a := rfl
@[simp, grind =] lemma TNNILBoxApprox_bot : (⊥ : Formula α).TNNILBoxApprox = ⊥ := rfl
@[simp, grind =] lemma TNNILBoxApprox_top : (⊤ : Formula α).TNNILBoxApprox = ⊤ := rfl
@[simp, grind =]
lemma TNNILBoxApprox_and : (A ⋏ B).TNNILBoxApprox = A.TNNILBoxApprox ⋏ B.TNNILBoxApprox := rfl
@[simp, grind =]
lemma TNNILBoxApprox_or : (A ⋎ B).TNNILBoxApprox = A.TNNILBoxApprox ⋎ B.TNNILBoxApprox := rfl
@[simp, grind =]
lemma TNNILBoxApprox_imp : (A 🡒 B).TNNILBoxApprox = A.TNNILBoxApprox 🡒 B.TNNILBoxApprox := rfl
@[simp, grind =] lemma TNNILBoxApprox_neg : (∼A).TNNILBoxApprox = ∼A.TNNILBoxApprox := rfl
@[simp, grind =] lemma TNNILBoxApprox_box : (□A).TNNILBoxApprox = □A.TNNILApprox := rfl

@[simp, grind =] lemma TNNILApprox_atom : (atom a).TNNILApprox = atom a := by simp [TNNILApprox]
@[simp, grind =] lemma TNNILApprox_bot : (⊥ : Formula α).TNNILApprox = ⊥ := by simp [TNNILApprox]
@[simp, grind =]
lemma TNNILApprox_and : (A ⋏ B).TNNILApprox = A.TNNILApprox ⋏ B.TNNILApprox := by
  simp [TNNILApprox]
@[simp, grind =]
lemma TNNILApprox_or : (A ⋎ B).TNNILApprox = A.TNNILApprox ⋎ B.TNNILApprox := by
  simp [TNNILApprox]
@[simp, grind =]
lemma TNNILApprox_box : (□A).TNNILApprox = □A.TNNILApprox := by
  simp [TNNILApprox]

@[simp, grind =]
lemma toPropositional_TNNILApprox :
    A.TNNILApprox.toPropositional = NNILApprox A.TNNILBoxApprox.toPropositional :=
  toPropositional_ofPropositional

private lemma isTNNIL_TNNILApprox_of_TNNILBox (h : A.TNNILBoxApprox.IsTNNILBox) :
    A.TNNILApprox.IsTNNIL := by
  apply isTNNIL_iff_isNNIL_toPropositional.mpr
  rw [isTNNILBox_iff_forall_mem_atoms, toPropositional_TNNILApprox]
  and_intros
  · exact Propositional.Formula.isNNIL_NNILApprox _
  · intro B hB
    exact isTNNILBox_iff_forall_mem_atoms.mp h B <|
      Multiset.mem_of_subset (Propositional.Formula.atoms_NNILApprox_subset _) hB

/-- - [AM18] -/
@[simp, grind .]
theorem isTNNILBox_TNNILBoxApprox (A : Formula α) : A.TNNILBoxApprox.IsTNNILBox := by
  induction A with
  | atom | falsum => simp
  | and | or | imp => simp_all
  | box A ih => exact isTNNIL_TNNILApprox_of_TNNILBox ih

/-- - [AM18] -/
@[simp, grind .]
theorem isTNNIL_TNNILApprox (A : Formula α) : A.TNNILApprox.IsTNNIL :=
  isTNNIL_TNNILApprox_of_TNNILBox (isTNNILBox_TNNILBoxApprox A)

end Formula

/-- The class `TNNIL` of formulas.

- [AM18]
-/
abbrev TNNILFormula (α : Type*) := {A : Formula α // A.IsTNNIL}

/-- The class `TNNIL□` of formulas.

- [AM18]
-/
abbrev TNNILBoxFormula (α : Type*) := {A : Formula α // A.IsTNNILBox}

end FFL.IntuitionisticProvabilityLogic

end
