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

open Propositional.Formula (nnilApprox)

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

lemma IsTNNILBox.of_mem_subfmls [DecidableEq α] (h : A.IsTNNILBox) (hB : B ∈ A.subfmls) :
    B.IsTNNILBox := by
  induction A with
  | atom | falsum => simp_all [subfmls]
  | and | or | imp | box =>
    simp only [subfmls, Finset.mem_insert, Finset.mem_union] at hB
    grind [IsTNNIL.of_mem_subfmls]

lemma exists_impModalized_and_not_isTNNIL : ∃ A : Formula α, A.ImpModalized ∧ ¬A.IsTNNIL :=
  ⟨□(∼⊤), by simp⟩

/-! ### The approximations -/

variable [DecidableEq α]

/-- The formula obtained from `A` by replacing every `□B` that is not inside a box by
`□B.tnnilApprox`, written `A⁻` in the literature.

- [AM18]
-/
def tnnilBoxApprox : Formula α → Formula α
  | #a       => #a
  | ⊥        => ⊥
  | .and A B => A.tnnilBoxApprox ⋏ B.tnnilBoxApprox
  | .or A B  => A.tnnilBoxApprox ⋎ B.tnnilBoxApprox
  | .imp A B => A.tnnilBoxApprox 🡒 B.tnnilBoxApprox
  | .box A   => □(ofPropositional (nnilApprox A.tnnilBoxApprox.toPropositional))

/-- The TNNIL algorithm, written `A⁺` in the literature: the NNIL algorithm applied to
`A.tnnilBoxApprox` with the boxed formulas outside of boxes read as atoms.

- [AM18]
-/
def tnnilApprox (A : Formula α) : Formula α :=
  ofPropositional (nnilApprox A.tnnilBoxApprox.toPropositional)

@[simp, grind =] lemma tnnilBoxApprox_atom : (atom a).tnnilBoxApprox = atom a := rfl
@[simp, grind =] lemma tnnilBoxApprox_bot : (⊥ : Formula α).tnnilBoxApprox = ⊥ := rfl
@[simp, grind =] lemma tnnilBoxApprox_top : (⊤ : Formula α).tnnilBoxApprox = ⊤ := rfl
@[simp, grind =]
lemma tnnilBoxApprox_and : (A ⋏ B).tnnilBoxApprox = A.tnnilBoxApprox ⋏ B.tnnilBoxApprox := rfl
@[simp, grind =]
lemma tnnilBoxApprox_or : (A ⋎ B).tnnilBoxApprox = A.tnnilBoxApprox ⋎ B.tnnilBoxApprox := rfl
@[simp, grind =]
lemma tnnilBoxApprox_imp : (A 🡒 B).tnnilBoxApprox = A.tnnilBoxApprox 🡒 B.tnnilBoxApprox := rfl
@[simp, grind =] lemma tnnilBoxApprox_neg : (∼A).tnnilBoxApprox = ∼A.tnnilBoxApprox := rfl
@[simp, grind =] lemma tnnilBoxApprox_box : (□A).tnnilBoxApprox = □A.tnnilApprox := rfl

@[simp, grind =]
lemma impModalized_tnnilBoxApprox : A.tnnilBoxApprox.ImpModalized ↔ A.ImpModalized := by
  induction A <;> simp_all

@[simp, grind =]
lemma tnnilBoxApprox_conj₂ : ∀ Γ : List (Formula α),
    (⋀Γ).tnnilBoxApprox = ⋀(Γ.map tnnilBoxApprox)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.tnnilBoxApprox ⋏ ·) <| tnnilBoxApprox_conj₂ (B :: Γ)

@[simp, grind =]
lemma tnnilBoxApprox_disj₂ : ∀ Γ : List (Formula α),
    (⋁Γ).tnnilBoxApprox = ⋁(Γ.map tnnilBoxApprox)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.tnnilBoxApprox ⋎ ·) <| tnnilBoxApprox_disj₂ (B :: Γ)

@[simp, grind =] lemma tnnilApprox_atom : (atom a).tnnilApprox = atom a := by simp [tnnilApprox]
@[simp, grind =] lemma tnnilApprox_bot : (⊥ : Formula α).tnnilApprox = ⊥ := by simp [tnnilApprox]
@[simp, grind =]
lemma tnnilApprox_and : (A ⋏ B).tnnilApprox = A.tnnilApprox ⋏ B.tnnilApprox := by
  simp [tnnilApprox]
@[simp, grind =]
lemma tnnilApprox_or : (A ⋎ B).tnnilApprox = A.tnnilApprox ⋎ B.tnnilApprox := by
  simp [tnnilApprox]
@[simp, grind =]
lemma tnnilApprox_box : (□A).tnnilApprox = □A.tnnilApprox := by
  simp [tnnilApprox]

@[simp, grind =]
lemma toPropositional_tnnilApprox :
    A.tnnilApprox.toPropositional = nnilApprox A.tnnilBoxApprox.toPropositional :=
  toPropositional_ofPropositional

private lemma isTNNIL_tnnilApprox_of_tnnilBox (h : A.tnnilBoxApprox.IsTNNILBox) :
    A.tnnilApprox.IsTNNIL := by
  apply isTNNIL_iff_isNNIL_toPropositional.mpr
  rw [isTNNILBox_iff_forall_mem_atoms, toPropositional_tnnilApprox]
  and_intros
  · exact Propositional.Formula.isNNIL_nnilApprox _
  · intro B hB
    exact isTNNILBox_iff_forall_mem_atoms.mp h B <|
      Multiset.mem_of_subset (Propositional.Formula.atoms_nnilApprox_subset _) hB

/-- - [AM18] -/
@[simp, grind .]
theorem isTNNILBox_tnnilBoxApprox (A : Formula α) : A.tnnilBoxApprox.IsTNNILBox := by
  induction A with
  | atom | falsum => simp
  | and | or | imp => simp_all
  | box A ih => exact isTNNIL_tnnilApprox_of_tnnilBox ih

/-- - [AM18] -/
@[simp, grind .]
theorem isTNNIL_tnnilApprox (A : Formula α) : A.tnnilApprox.IsTNNIL :=
  isTNNIL_tnnilApprox_of_tnnilBox (isTNNILBox_tnnilBoxApprox A)

end Formula

open Entailment

@[simp, grind .]
lemma Logic.normalOf.provable_tnnilApprox_imp_tnnilBoxApprox {α : Type*} [DecidableEq α]
    {𝔸 : Set (Formula α)} {A : Formula α} :
    normalOf 𝔸 ⊢ A.tnnilApprox 🡒 A.tnnilBoxApprox := by
  apply of_toPropositional
  simpa using Propositional.Formula.provable_nnilApprox_imp _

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
