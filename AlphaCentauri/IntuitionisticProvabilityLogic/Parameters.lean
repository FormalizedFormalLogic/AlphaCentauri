module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Logic
public import AlphaCentauri.Propositional.Formula.Atoms
public import Foundation.Propositional.Logic.Basic

/-!
# Modal formulas with variables and parameters

The formulas with variables `ν` and parameters `π` are the modal formulas over `ν ⊕ π`. A
substitution for variables fixes the parameters, and it splits into an outer substitution, which
acts outside of boxes, and an inner one, which acts inside. Reading the boxed formulas outside of
boxes as atoms identifies the modal formulas with propositional formulas, through which `𝐈𝐧𝐭` gives
intuitionistic propositional logic over the modal language. A logic that is axiomatized over it by
formulas whose variables are inside boxes is closed under outer substitutions.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment
open scoped FFL.Propositional.Formula

variable {ν π : Type*}

namespace Formula

/-! ### Substitutions for variables -/

/-- A substitution of formulas for the variables; the parameters are fixed.

- [Moj22] -/
abbrev VarSubstitution (ν π : Type*) := ν → Formula (ν ⊕ π)

/-- The substitution for all atoms which is `θ` on variables and the identity on parameters. -/
def VarSubstitution.toSubstitution (θ : VarSubstitution ν π) : Substitution (ν ⊕ π) (ν ⊕ π) :=
  Sum.elim θ fun p ↦ atom (.inr p)

variable {θ : VarSubstitution ν π} {x : ν} {p : π} {A B : Formula (ν ⊕ π)}

@[simp, grind =] lemma VarSubstitution.toSubstitution_inl : θ.toSubstitution (.inl x) = θ x := rfl
@[simp, grind =]
lemma VarSubstitution.toSubstitution_inr : θ.toSubstitution (.inr p) = atom (.inr p) := rfl

/-- The substitution `θ(A)` for the variables of `A`. -/
abbrev substVar (θ : VarSubstitution ν π) (A : Formula (ν ⊕ π)) : Formula (ν ⊕ π) :=
  A⟦θ.toSubstitution⟧

@[simp]
lemma substVar_atom : A.substVar (fun x ↦ atom (.inl x)) = A := by
  have h : VarSubstitution.toSubstitution (fun x : ν ↦ atom (.inl x)) = (atom : ν ⊕ π → _) :=
    funext <| Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl
  rw [substVar, h, subst_id]

lemma substVar_substVar {γ : VarSubstitution ν π} :
    (A.substVar γ).substVar θ = A.substVar fun x ↦ (γ x).substVar θ := by
  rw [substVar, substVar, substVar, subst_subst]
  congr 1
  funext a
  cases a <;> rfl

/-- The outer substitution, which replaces the variables outside of boxes.

- [Moj22] -/
def substOuter (θ : VarSubstitution ν π) : Formula (ν ⊕ π) → Formula (ν ⊕ π)
  | .atom (.inl x) => θ x
  | .atom (.inr p) => atom (.inr p)
  | .falsum        => ⊥
  | .and A B       => A.substOuter θ ⋏ B.substOuter θ
  | .or A B        => A.substOuter θ ⋎ B.substOuter θ
  | .imp A B       => A.substOuter θ 🡒 B.substOuter θ
  | .box A         => □A

/-- The inner substitution, which replaces the variables inside of boxes.

- [Moj22] -/
def substInner (θ : VarSubstitution ν π) : Formula (ν ⊕ π) → Formula (ν ⊕ π)
  | .atom a  => atom a
  | .falsum  => ⊥
  | .and A B => A.substInner θ ⋏ B.substInner θ
  | .or A B  => A.substInner θ ⋎ B.substInner θ
  | .imp A B => A.substInner θ 🡒 B.substInner θ
  | .box A   => □(A.substVar θ)

@[simp, grind =] lemma substOuter_atom_inl : (atom (.inl x)).substOuter θ = θ x := rfl
@[simp, grind =] lemma substOuter_atom_inr : (atom (.inr p)).substOuter θ = atom (.inr p) := rfl
@[simp, grind =] lemma substOuter_bot : (⊥ : Formula (ν ⊕ π)).substOuter θ = ⊥ := rfl
@[simp, grind =] lemma substOuter_top : (⊤ : Formula (ν ⊕ π)).substOuter θ = ⊤ := rfl
@[simp, grind =]
lemma substOuter_and : (A ⋏ B).substOuter θ = A.substOuter θ ⋏ B.substOuter θ := rfl
@[simp, grind =]
lemma substOuter_or : (A ⋎ B).substOuter θ = A.substOuter θ ⋎ B.substOuter θ := rfl
@[simp, grind =]
lemma substOuter_imp : (A 🡒 B).substOuter θ = A.substOuter θ 🡒 B.substOuter θ := rfl
@[simp, grind =] lemma substOuter_neg : (∼A).substOuter θ = ∼A.substOuter θ := rfl
@[simp, grind =] lemma substOuter_box : (□A).substOuter θ = □A := rfl

@[simp, grind =]
lemma substInner_atom {a : ν ⊕ π} : (atom a : Formula (ν ⊕ π)).substInner θ = atom a := rfl
@[simp, grind =] lemma substInner_bot : (⊥ : Formula (ν ⊕ π)).substInner θ = ⊥ := rfl
@[simp, grind =] lemma substInner_top : (⊤ : Formula (ν ⊕ π)).substInner θ = ⊤ := rfl
@[simp, grind =]
lemma substInner_and : (A ⋏ B).substInner θ = A.substInner θ ⋏ B.substInner θ := rfl
@[simp, grind =]
lemma substInner_or : (A ⋎ B).substInner θ = A.substInner θ ⋎ B.substInner θ := rfl
@[simp, grind =]
lemma substInner_imp : (A 🡒 B).substInner θ = A.substInner θ 🡒 B.substInner θ := rfl
@[simp, grind =] lemma substInner_neg : (∼A).substInner θ = ∼A.substInner θ := rfl
@[simp, grind =] lemma substInner_box : (□A).substInner θ = □(A.substVar θ) := rfl

/-- The outer substitution as a homomorphism of the propositional connectives. -/
def substOuterHom (θ : VarSubstitution ν π) : Formula (ν ⊕ π) →ˡᶜ Formula (ν ⊕ π) where
  toTr A := A.substOuter θ
  map_top' := rfl
  map_bot' := rfl
  map_neg' _ := rfl
  map_imply' _ _ := rfl
  map_and' _ _ := rfl
  map_or' _ _ := rfl

@[simp, grind =] lemma substOuterHom_apply : substOuterHom θ A = A.substOuter θ := rfl

/-- The outer substitution after the inner one is the substitution.

- [Moj22] -/
@[simp, grind =]
theorem substOuter_substInner : (A.substInner θ).substOuter θ = A.substVar θ := by
  induction A with
  | atom a => cases a <;> rfl
  | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB => simp [substVar, ihA, ihB]
  | box A => rfl

/-! ### Formulas without parameters -/

/-- A formula without parameters as a formula with variables and parameters. -/
abbrev ofVar (A : Formula ν) : Formula (ν ⊕ π) := A⟦fun x ↦ atom (.inl x)⟧

@[simp, grind =]
lemma substVar_ofVar {A : Formula ν} : (ofVar A).substVar θ = A⟦θ⟧ := by
  induction A with
  | atom x => rfl
  | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB => simp_all [substVar, ofVar]
  | box A ih => exact congrArg (□·) ih

/-! ### Formulas whose variables are inside boxes -/

/-- No variable occurs in `A` outside of boxes.

- [Moj22] -/
@[grind]
def OuterClosed : Formula (ν ⊕ π) → Prop
  | .atom (.inl _) => False
  | .atom (.inr _) => True
  | .falsum        => True
  | .and A B       => A.OuterClosed ∧ B.OuterClosed
  | .or A B        => A.OuterClosed ∧ B.OuterClosed
  | .imp A B       => A.OuterClosed ∧ B.OuterClosed
  | .box _         => True

@[simp, grind .]
lemma not_outerClosed_atom_inl : ¬(atom (.inl x) : Formula (ν ⊕ π)).OuterClosed := id
@[simp, grind .]
lemma outerClosed_atom_inr : (atom (.inr p) : Formula (ν ⊕ π)).OuterClosed := trivial
@[simp, grind .] lemma outerClosed_bot : (⊥ : Formula (ν ⊕ π)).OuterClosed := trivial
@[simp, grind .] lemma outerClosed_top : (⊤ : Formula (ν ⊕ π)).OuterClosed := ⟨trivial, trivial⟩
@[simp, grind =]
lemma outerClosed_and : (A ⋏ B).OuterClosed ↔ A.OuterClosed ∧ B.OuterClosed := Iff.rfl
@[simp, grind =]
lemma outerClosed_or : (A ⋎ B).OuterClosed ↔ A.OuterClosed ∧ B.OuterClosed := Iff.rfl
@[simp, grind =]
lemma outerClosed_imp : (A 🡒 B).OuterClosed ↔ A.OuterClosed ∧ B.OuterClosed := Iff.rfl
@[simp, grind =] lemma outerClosed_neg : (∼A).OuterClosed ↔ A.OuterClosed := and_iff_left trivial
@[simp, grind .] lemma outerClosed_box : (□A).OuterClosed := trivial

@[simp, grind =]
lemma outerClosed_conj₂ {l : List (Formula (ν ⊕ π))} :
    (⋀l).OuterClosed ↔ ∀ A ∈ l, A.OuterClosed := by
  induction l using List.induction_with_singleton <;> simp_all

lemma outerClosed_iff_forall_modalizedIn : A.OuterClosed ↔ ∀ x, A.ModalizedIn (.inl x) := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all [forall_and]

lemma outerClosed_iff_forall_substOuter_eq :
    A.OuterClosed ↔ ∀ θ : VarSubstitution ν π, A.substOuter θ = A := by
  induction A with
  | atom a =>
    cases a with
    | inl x =>
      apply iff_of_false not_outerClosed_atom_inl
      intro h
      cases h fun _ ↦ ⊥
    | inr p => simp
  | falsum => simp
  | and A B ihA ihB => simp [ihA, ihB, forall_and]
  | or A B ihA ihB => simp [ihA, ihB, forall_and]
  | imp A B ihA ihB => simp [ihA, ihB, forall_and]
  | box A => simp

lemma OuterClosed.substOuter_eq (h : A.OuterClosed) : A.substOuter θ = A :=
  outerClosed_iff_forall_substOuter_eq.mp h θ

lemma OuterClosed.substInner_eq (h : A.OuterClosed) : A.substInner θ = A.substVar θ := by
  induction A <;> grind

/-! ### Formulas without variables -/

/-- No variable occurs in `A`. -/
@[grind]
def Closed : Formula (ν ⊕ π) → Prop
  | .atom (.inl _) => False
  | .atom (.inr _) => True
  | .falsum        => True
  | .and A B       => A.Closed ∧ B.Closed
  | .or A B        => A.Closed ∧ B.Closed
  | .imp A B       => A.Closed ∧ B.Closed
  | .box A         => A.Closed

@[simp, grind .]
lemma not_closed_atom_inl : ¬(atom (.inl x) : Formula (ν ⊕ π)).Closed := id
@[simp, grind .] lemma closed_atom_inr : (atom (.inr p) : Formula (ν ⊕ π)).Closed := trivial
@[simp, grind .] lemma closed_bot : (⊥ : Formula (ν ⊕ π)).Closed := trivial
@[simp, grind .] lemma closed_top : (⊤ : Formula (ν ⊕ π)).Closed := ⟨trivial, trivial⟩
@[simp, grind =] lemma closed_and : (A ⋏ B).Closed ↔ A.Closed ∧ B.Closed := Iff.rfl
@[simp, grind =] lemma closed_or : (A ⋎ B).Closed ↔ A.Closed ∧ B.Closed := Iff.rfl
@[simp, grind =] lemma closed_imp : (A 🡒 B).Closed ↔ A.Closed ∧ B.Closed := Iff.rfl
@[simp, grind =] lemma closed_neg : (∼A).Closed ↔ A.Closed := and_iff_left trivial
@[simp, grind =] lemma closed_box : (□A).Closed ↔ A.Closed := Iff.rfl

@[simp, grind =]
lemma closed_conj₂ {l : List (Formula (ν ⊕ π))} : (⋀l).Closed ↔ ∀ A ∈ l, A.Closed := by
  induction l using List.induction_with_singleton <;> simp_all

@[simp, grind =]
lemma closed_disj₂ {l : List (Formula (ν ⊕ π))} : (⋁l).Closed ↔ ∀ A ∈ l, A.Closed := by
  induction l using List.induction_with_singleton <;> simp_all

lemma closed_iff_forall_notMem_atoms [DecidableEq ν] [DecidableEq π] :
    A.Closed ↔ ∀ x, .inl x ∉ A.atoms := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all [forall_and]

@[grind →]
lemma Closed.outerClosed (h : A.Closed) : A.OuterClosed := by
  induction A <;> grind

lemma Closed.substVar_eq (h : A.Closed) : A.substVar θ = A := by
  induction A with
  | atom a => cases a <;> simp_all
  | _ => simp_all

@[simp, grind =]
lemma closed_substVar_iff [DecidableEq ν] [DecidableEq π] :
    (A.substVar θ).Closed ↔ ∀ x, .inl x ∈ A.atoms → (θ x).Closed := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all [or_imp, forall_and]

/-! ### Outer reading -/

/-- The propositional formula obtained from `A` by reading every `□B` that is not inside a box as
the atom `B` of the third sort.

- [Moj22] -/
def outer : Formula (ν ⊕ π) → Propositional.Formula (ν ⊕ (π ⊕ Formula (ν ⊕ π)))
  | .atom (.inl x) => .atom (.inl x)
  | .atom (.inr p) => .atom (.inr (.inl p))
  | .falsum        => ⊥
  | .and A B       => A.outer ⋏ B.outer
  | .or A B        => A.outer ⋎ B.outer
  | .imp A B       => A.outer 🡒 B.outer
  | .box A         => .atom (.inr (.inr A))

/-- The inverse of `Formula.outer`. -/
def ofOuter : Propositional.Formula (ν ⊕ (π ⊕ Formula (ν ⊕ π))) → Formula (ν ⊕ π)
  | .atom (.inl x)        => atom (.inl x)
  | .atom (.inr (.inl p)) => atom (.inr p)
  | .atom (.inr (.inr A)) => □A
  | .falsum               => ⊥
  | .and B C              => ofOuter B ⋏ ofOuter C
  | .or B C               => ofOuter B ⋎ ofOuter C
  | .imp B C              => ofOuter B 🡒 ofOuter C

@[simp, grind =]
lemma outer_atom_inl : (atom (.inl x) : Formula (ν ⊕ π)).outer = .atom (.inl x) := rfl
@[simp, grind =]
lemma outer_atom_inr : (atom (.inr p) : Formula (ν ⊕ π)).outer = .atom (.inr (.inl p)) := rfl
@[simp, grind =] lemma outer_bot : (⊥ : Formula (ν ⊕ π)).outer = ⊥ := rfl
@[simp, grind =] lemma outer_top : (⊤ : Formula (ν ⊕ π)).outer = ⊤ := rfl
@[simp, grind =] lemma outer_and : (A ⋏ B).outer = A.outer ⋏ B.outer := rfl
@[simp, grind =] lemma outer_or : (A ⋎ B).outer = A.outer ⋎ B.outer := rfl
@[simp, grind =] lemma outer_imp : (A 🡒 B).outer = A.outer 🡒 B.outer := rfl
@[simp, grind =] lemma outer_iff : (A 🡘 B).outer = A.outer 🡘 B.outer := rfl
@[simp, grind =] lemma outer_neg : (∼A).outer = ∼A.outer := rfl
@[simp, grind =] lemma outer_box : (□A).outer = .atom (.inr (.inr A)) := rfl

@[simp, grind =]
lemma ofOuter_outer : ofOuter A.outer = A := by
  induction A with
  | atom a => cases a <;> rfl
  | falsum => rfl
  | and A B ihA ihB => exact congrArg₂ (· ⋏ ·) ihA ihB
  | or A B ihA ihB => exact congrArg₂ (· ⋎ ·) ihA ihB
  | imp A B ihA ihB => exact congrArg₂ (· 🡒 ·) ihA ihB
  | box A => rfl

@[simp, grind =]
lemma outer_ofOuter (B : Propositional.Formula (ν ⊕ (π ⊕ Formula (ν ⊕ π)))) :
    (ofOuter B).outer = B := by
  induction B with
  | atom a => rcases a with x | p | A <;> rfl
  | falsum => rfl
  | and B C ihB ihC => exact congrArg₂ (· ⋏ ·) ihB ihC
  | or B C ihB ihC => exact congrArg₂ (· ⋎ ·) ihB ihC
  | imp B C ihB ihC => exact congrArg₂ (· 🡒 ·) ihB ihC

theorem outer_bijective : Function.Bijective (outer : Formula (ν ⊕ π) → _) :=
  Function.bijective_iff_has_inverse.mpr ⟨ofOuter, fun _ ↦ ofOuter_outer, outer_ofOuter⟩

lemma outerClosed_iff_forall_notMem_atoms_outer : A.OuterClosed ↔ ∀ x, .inl x ∉ A.outer.atoms := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all [forall_and]

lemma mem_atoms_iff_exists_mem_atoms_outer [DecidableEq ν] [DecidableEq π] {a : ν ⊕ π} :
    a ∈ A.atoms ↔ ∃ b ∈ A.outer.atoms, a ∈ (ofOuter (.atom b)).atoms := by
  induction A with
  | atom a => rcases a with x | p <;> simp [ofOuter]
  | falsum => simp
  | box A => simp [ofOuter]
  | _ => simp_all [or_and_right, exists_or]

lemma outer_substOuter :
    (A.substOuter θ).outer = A.outer⟦Sum.elim (fun x ↦ (θ x).outer) fun a ↦ .atom (.inr a)⟧ := by
  induction A with
  | atom a => cases a <;> rfl
  | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB => simp [ihA, ihB]
  | box A => rfl

lemma outer_substInner :
    (A.substInner θ).outer = A.outer⟦Sum.elim (fun x ↦ .atom (.inl x))
      (Sum.elim (fun p ↦ .atom (.inr (.inl p))) fun B ↦ .atom (.inr (.inr (B.substVar θ))))⟧ := by
  induction A with
  | atom a => cases a <;> rfl
  | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB => simp [ihA, ihB]
  | box A => rfl

end Formula

/-! ### Intuitionistic propositional logic over the modal language -/

open Formula

/-- Intuitionistic propositional logic over the modal language: the formulas whose outer reading is
in `𝐈𝐧𝐭`.

- [Moj22] -/
def Logic.IPC : Logic (ν ⊕ π) := {A | (𝐈𝐧𝐭 : Propositional.Logic _) ⊢ A.outer}

namespace Logic.IPC

variable {θ : VarSubstitution ν π} {A B : Formula (ν ⊕ π)}

@[simp, grind =]
lemma provable_iff :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A ↔ (𝐈𝐧𝐭 : Propositional.Logic _) ⊢ A.outer := Iff.rfl

@[grind →]
lemma mdp (h₁ : (Logic.IPC : Logic (ν ⊕ π)) ⊢ A 🡒 B) (h₂ : (Logic.IPC : Logic (ν ⊕ π)) ⊢ A) :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ B :=
  Propositional.Logic.minimalOf.mdp h₁ h₂

instance : ModusPonens (Logic.IPC : Logic (ν ⊕ π)) := ⟨mdp⟩

instance : HasAxiomImplyK (Logic.IPC : Logic (ν ⊕ π)) :=
  ⟨Entailment.implyK (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))⟩

instance : HasAxiomImplyS (Logic.IPC : Logic (ν ⊕ π)) :=
  ⟨Entailment.implyS (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))⟩

instance : HasAxiomAndInst (Logic.IPC : Logic (ν ⊕ π)) :=
  ⟨Entailment.and₃ (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))⟩

instance : Entailment.Minimal (Logic.IPC : Logic (ν ⊕ π)) where
  verum := Entailment.verum (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))
  and₁ := Entailment.and₁ (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))
  and₂ := Entailment.and₂ (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))
  and₃ := Entailment.and₃ (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))
  or₁ := Entailment.or₁ (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))
  or₂ := Entailment.or₂ (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))
  or₃ := Entailment.or₃ (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))

instance : Entailment.Int (Logic.IPC : Logic (ν ⊕ π)) where
  efq := Entailment.efq (𝓢 := (𝐈𝐧𝐭 : Propositional.Logic _))

lemma subset_normalOf (𝔸 : Set (Formula (ν ⊕ π))) : Logic.IPC ⊆ Logic.normalOf 𝔸 := by
  intro A hA
  suffices ∀ C : Propositional.Formula (ν ⊕ (π ⊕ Formula (ν ⊕ π))),
      (𝐈𝐧𝐭 : Propositional.Logic _) ⊢ C → Logic.normalOf 𝔸 ⊢ ofOuter C by
    have h := this _ hA
    rwa [ofOuter_outer] at h
  intro C h
  induction (h : Propositional.Logic.MinimalOf _ C) with
  | axm h =>
    obtain ⟨D, rfl⟩ := h
    exact normalOf.efq
  | mdp _ _ ih₁ ih₂ => exact normalOf.mdp ih₁ ih₂
  | verum => exact normalOf.verum
  | implyK => exact normalOf.implyK
  | implyS => exact normalOf.implyS
  | andElimL => exact normalOf.andElimL
  | andElimR => exact normalOf.andElimR
  | andIntro => exact normalOf.andIntro
  | orIntroL => exact normalOf.orIntroL
  | orIntroR => exact normalOf.orIntroR
  | orElim => exact normalOf.orElim

lemma substOuter (h : (Logic.IPC : Logic (ν ⊕ π)) ⊢ A) (θ : VarSubstitution ν π) :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.substOuter θ := by
  rw [provable_iff, outer_substOuter]
  exact Propositional.Logic.minimalOf.subst h _

lemma substInner (h : (Logic.IPC : Logic (ν ⊕ π)) ⊢ A) (θ : VarSubstitution ν π) :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.substInner θ := by
  rw [provable_iff, outer_substInner]
  exact Propositional.Logic.minimalOf.subst h _

lemma substVar (h : (Logic.IPC : Logic (ν ⊕ π)) ⊢ A) (θ : VarSubstitution ν π) :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.substVar θ := by
  rw [← substOuter_substInner]
  exact substOuter (substInner h θ) θ

end Logic.IPC

/-! ### Logics axiomatized by formulas whose variables are inside boxes -/

namespace Logic

variable {θ : VarSubstitution ν π} {A B : Formula (ν ⊕ π)} {L : Logic (ν ⊕ π)}

/-- The theorems of `L` are the consequences in `Logic.IPC` of the theorems of `L` in which no
variable occurs outside of boxes.

- [Moj22] -/
def OuterClosedAxiomatizable (L : Logic (ν ⊕ π)) : Prop :=
  ∀ A, L ⊢ A ↔ {B | B.OuterClosed ∧ L ⊢ B} *⊢[(Logic.IPC : Logic (ν ⊕ π))] A

namespace OuterClosedAxiomatizable

variable (hL : L.OuterClosedAxiomatizable)

include hL

lemma of_provable_IPC (h : (Logic.IPC : Logic (ν ⊕ π)) ⊢ A) : L ⊢ A := (hL A).mpr <| Context.of h

lemma mdp (h₁ : L ⊢ A 🡒 B) (h₂ : L ⊢ A) : L ⊢ B := (hL B).mpr <| (hL _).mp h₁ ⨀ (hL A).mp h₂

/-- - [Moj22] -/
theorem substOuter (h : L ⊢ A) (θ : VarSubstitution ν π) : L ⊢ A.substOuter θ := by
  apply Context.provable_map (fun _ _ ↦ hL.mdp)
    (fun _ h ↦ hL.of_provable_IPC <| IPC.substOuter h θ) _ ((hL A).mp h)
  intro B hB
  rw [hB.1.substOuter_eq]
  exact hB.2

/-- - [Moj22] -/
theorem substInner (hs : ∀ B, L ⊢ B → L ⊢ B.substVar θ) (h : L ⊢ A) : L ⊢ A.substInner θ := by
  apply Context.provable_map (fun _ _ ↦ hL.mdp)
    (fun _ h ↦ hL.of_provable_IPC <| IPC.substInner h θ) _ ((hL A).mp h)
  intro B hB
  rw [hB.1.substInner_eq]
  exact hs B hB.2

end OuterClosedAxiomatizable

/-- - [Moj22] -/
theorem normalOf.outerClosedAxiomatizable {𝔸 : Set (Formula (ν ⊕ π))}
    (h𝔸 : ∀ B ∈ 𝔸, B.OuterClosed) : (normalOf 𝔸).OuterClosedAxiomatizable := by
  intro A
  constructor
  · intro h
    induction h with
    | axm hA => exact Context.by_axm ⟨h𝔸 _ hA, axm hA⟩
    | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
    | nec h => exact Context.by_axm ⟨trivial, nec h⟩
    | axiomK => exact Context.by_axm ⟨by simp, axiomK⟩
    | efq => exact Context.of Entailment.efq
    | _ => simp
  · exact Context.provable_map (f := id) (fun _ _ ↦ normalOf.mdp)
      (fun _ h ↦ IPC.subset_normalOf 𝔸 h) fun _ hB ↦ hB.2

end Logic

end FFL.IntuitionisticProvabilityLogic

end
