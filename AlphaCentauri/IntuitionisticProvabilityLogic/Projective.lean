module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Basic
public import AlphaCentauri.Propositional.Projective

/-!
# Projectivity of modal formulas

The three kinds of projectivity of a modal formula relative to a set of formulas, with the
substitution acting everywhere, inside or outside of boxes, their relation to admissibility and
preservativity, and the logic `𝐢𝐆𝐋𝐇`.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FiniteContext Formula
open scoped FFL.Propositional.Formula

variable {ν π : Type*}

namespace Formula

lemma outerClosed_iff_exists_ofOuter_ofParam {B : Formula (ν ⊕ π)} :
    B.OuterClosed ↔
      ∃ E : Propositional.Formula (π ⊕ Formula (ν ⊕ π)), ofOuter E.ofParam = B := by
  constructor
  · intro h
    have h₁ : (B.outer⟦Sum.elim (fun _ ↦ ⊥) .atom⟧).ofParam = B.outer := by
      induction B with
      | atom a => cases a <;> simp_all
      | _ => simp_all
    exact ⟨_, (congrArg ofOuter h₁).trans ofOuter_outer⟩
  · rintro ⟨E, rfl⟩
    induction E with
    | atom a => cases a <;> trivial
    | falsum => trivial
    | and E F ihE ihF | or E F ihE ihF | imp E F ihE ihF => exact ⟨ihE, ihF⟩

end Formula

namespace Logic

/-! ### The three kinds of projectivity -/

/-- The substitution `θ` projects `A` to `B` relatively in `T`: `A` and `B` imply `□A`, `θ` is the
identity under `A` and makes `A` and `B` equivalent, and no variable occurs in `B` outside of boxes.

- [Moj22] -/
structure RelativelyProjectsTo (T : Logic (ν ⊕ π)) (θ : VarSubstitution ν π)
    (A B : Formula (ν ⊕ π)) : Prop where
  outerClosed : B.OuterClosed
  imp_box : T ⊢ A 🡒 □A
  target_imp_box : T ⊢ B 🡒 □A
  var (x : ν) : T ⊢ A 🡒 (θ x 🡘 atom (.inl x))
  subst : T ⊢ A.substVar θ 🡘 B.substVar θ

/-- The variant of `Logic.RelativelyProjectsTo` in which `θ` is the identity under the formula
obtained from `A` by applying `θ` inside of boxes.

- [Moj22] -/
structure InnerProjectsTo (T : Logic (ν ⊕ π)) (θ : VarSubstitution ν π)
    (A B : Formula (ν ⊕ π)) : Prop where
  outerClosed : B.OuterClosed
  imp_box : T ⊢ A 🡒 □A
  target_imp_box : T ⊢ B 🡒 □A
  var (x : ν) : T ⊢ A.substInner θ 🡒 (θ x 🡘 atom (.inl x))
  subst : T ⊢ A.substVar θ 🡘 B.substVar θ

/-- The variant of `Logic.RelativelyProjectsTo` for substitutions outside of boxes, which does not
require `A` or `B` to imply `□A`.

- [Moj22] -/
structure OuterProjectsTo (T : Logic (ν ⊕ π)) (θ : VarSubstitution ν π)
    (A B : Formula (ν ⊕ π)) : Prop where
  outerClosed : B.OuterClosed
  var (x : ν) : T ⊢ A 🡒 (θ x 🡘 atom (.inl x))
  subst : T ⊢ A.substOuter θ 🡘 B

/-- The formulas that some substitution projects relatively in `T` to a formula in `Γ`, written
`↓Γ` in the literature.

- [Moj22] -/
def relativelyProjective (T : Logic (ν ⊕ π)) (Γ : Set (Formula (ν ⊕ π))) :
    Set (Formula (ν ⊕ π)) := {A | ∃ θ, ∃ B ∈ Γ, T.RelativelyProjectsTo θ A B}

/-- The variant of `Logic.relativelyProjective` for `Logic.InnerProjectsTo`.

- [Moj22] -/
def innerProjective (T : Logic (ν ⊕ π)) (Γ : Set (Formula (ν ⊕ π))) :
    Set (Formula (ν ⊕ π)) := {A | ∃ θ, ∃ B ∈ Γ, T.InnerProjectsTo θ A B}

/-- The variant of `Logic.relativelyProjective` for `Logic.OuterProjectsTo`.

- [Moj22] -/
def outerProjective (T : Logic (ν ⊕ π)) (Γ : Set (Formula (ν ⊕ π))) :
    Set (Formula (ν ⊕ π)) := {A | ∃ θ, ∃ B ∈ Γ, T.OuterProjectsTo θ A B}

variable {T : Logic (ν ⊕ π)} {Γ Δ : Set (Formula (ν ⊕ π))} {θ : VarSubstitution ν π}
  {A B C E : Formula (ν ⊕ π)}

@[simp, grind =]
lemma mem_relativelyProjective :
    A ∈ T.relativelyProjective Γ ↔ ∃ θ, ∃ B ∈ Γ, T.RelativelyProjectsTo θ A B := Iff.rfl

@[simp, grind =]
lemma mem_innerProjective :
    A ∈ T.innerProjective Γ ↔ ∃ θ, ∃ B ∈ Γ, T.InnerProjectsTo θ A B := Iff.rfl

@[simp, grind =]
lemma mem_outerProjective :
    A ∈ T.outerProjective Γ ↔ ∃ θ, ∃ B ∈ Γ, T.OuterProjectsTo θ A B := Iff.rfl

lemma relativelyProjective_mono (h : Γ ⊆ Δ) : T.relativelyProjective Γ ⊆ T.relativelyProjective Δ :=
  fun _ ⟨θ, B, hB, hA⟩ ↦ ⟨θ, B, h hB, hA⟩

lemma innerProjective_mono (h : Γ ⊆ Δ) : T.innerProjective Γ ⊆ T.innerProjective Δ :=
  fun _ ⟨θ, B, hB, hA⟩ ↦ ⟨θ, B, h hB, hA⟩

lemma outerProjective_mono (h : Γ ⊆ Δ) : T.outerProjective Γ ⊆ T.outerProjective Δ :=
  fun _ ⟨θ, B, hB, hA⟩ ↦ ⟨θ, B, h hB, hA⟩

section

variable [Entailment.Minimal T]

/-! ### Substitutions that are the identity under a formula -/

lemma imp_substOuter_iff_substOuter {γ : VarSubstitution ν π} (h : ∀ x, T ⊢ C 🡒 (θ x 🡘 γ x))
    (E : Formula (ν ⊕ π)) : T ⊢ C 🡒 (E.substOuter θ 🡘 E.substOuter γ) := by
  apply deduct'
  induction E with
  | atom a =>
    rcases a with x | p
    · exact deductInv' <| h x
    · exact E_id
  | falsum | box => exact E_id
  | and E F ihE ihF => exact EKK_of_E_of_E ihE ihF
  | or E F ihE ihF => exact EAA_of_E_of_E ihE ihF
  | imp E F ihE ihF => exact ECC_of_E_of_E ihE ihF

lemma imp_iff_substOuter (hθ : ∀ x, T ⊢ C 🡒 (θ x 🡘 atom (.inl x))) (E : Formula (ν ⊕ π)) :
    T ⊢ C 🡒 (E 🡘 E.substOuter θ) := by
  simpa using imp_substOuter_iff_substOuter (fun x ↦ C_trans (hθ x) CEE) E

section

variable (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) (hnec : ∀ A, T ⊢ A → T ⊢ □A)

include hT hnec

private lemma box_mono (h : T ⊢ A 🡒 B) : T ⊢ □A 🡒 □B := hT normalOf.axiomK ⨀ hnec _ h

private lemma box_imp_box_iff_box (h : T ⊢ ⊡C 🡒 (A 🡘 B)) : T ⊢ □C 🡒 (□A 🡘 □B) := by
  have h₁ {A B} (h : T ⊢ ⊡C 🡒 A 🡒 B) : T ⊢ □C 🡒 □A 🡒 □B :=
    C_trans (CK_of_C_of_C C_id <| hT iK4Cp.axiom4) <| C_trans (hT normalOf.box_and) <|
      C_trans (box_mono hT hnec h) <| hT normalOf.axiomK
  exact CK_of_C_of_C (h₁ <| C_trans h and₁) (h₁ <| C_trans h and₂)

variable (hθ : ∀ x, T ⊢ C 🡒 (θ x 🡘 atom (.inl x)))

include hθ

lemma boxdot_imp_iff_substVar (E : Formula (ν ⊕ π)) : T ⊢ ⊡C 🡒 (E 🡘 E.substVar θ) := by
  apply deduct'
  induction E with
  | atom a =>
    rcases a with x | p
    · exact E_symm <| deductInv' <| C_trans and₁ <| hθ x
    · exact E_id
  | falsum => exact E_id
  | and E F ihE ihF => exact EKK_of_E_of_E ihE ihF
  | or E F ihE ihF => exact EAA_of_E_of_E ihE ihF
  | imp E F ihE ihF => exact ECC_of_E_of_E ihE ihF
  | box E ih => exact deductInv' <| C_trans and₂ <| box_imp_box_iff_box hT hnec <| deduct' ih

lemma box_imp_substInner_iff (E : Formula (ν ⊕ π)) : T ⊢ □C 🡒 (E.substInner θ 🡘 E) := by
  apply deduct'
  induction E with
  | atom | falsum => exact E_id
  | and E F ihE ihF => exact EKK_of_E_of_E ihE ihF
  | or E F ihE ihF => exact EAA_of_E_of_E ihE ihF
  | imp E F ihE ihF => exact ECC_of_E_of_E ihE ihF
  | box E =>
    exact E_symm <| deductInv' <| box_imp_box_iff_box hT hnec <|
      boxdot_imp_iff_substVar hT hnec hθ E

lemma box_imp_substVar_iff_substOuter (E : Formula (ν ⊕ π)) :
    T ⊢ □C 🡒 (E.substVar θ 🡘 E.substOuter θ) := by
  apply deduct'
  induction E with
  | atom a => cases a <;> exact E_id
  | falsum => exact E_id
  | and E F ihE ihF => exact EKK_of_E_of_E ihE ihF
  | or E F ihE ihF => exact EAA_of_E_of_E ihE ihF
  | imp E F ihE ihF => exact ECC_of_E_of_E ihE ihF
  | box E =>
    exact E_symm <| deductInv' <| box_imp_box_iff_box hT hnec <|
      boxdot_imp_iff_substVar hT hnec hθ E

end

/-! ### Outer projectivity -/

namespace OuterProjectsTo

variable (h : T.OuterProjectsTo θ A B)

include h

lemma imp_iff_substOuter (E : Formula (ν ⊕ π)) : T ⊢ A 🡒 (E 🡘 E.substOuter θ) :=
  Logic.imp_iff_substOuter h.var E

lemma provable_imp_of_substOuter (hC : T ⊢ B 🡒 C.substOuter θ) : T ⊢ A 🡒 C := by
  have h₁ (E) : [A] ⊢[T] E 🡘 E.substOuter θ := deductInv' <| h.imp_iff_substOuter E
  exact deduct' <| K_right (h₁ C) ⨀
    (of' (C_trans (K_left h.subst) hC) ⨀ (K_left (h₁ A) ⨀ by_axm₀))

/-- - [Moj22] -/
theorem provable_imp : T ⊢ A 🡒 B :=
  h.provable_imp_of_substOuter <| by simp [h.outerClosed.substOuter_eq]

/-- The target of an outer projection of `A` is a least upper bound of `A` among the formulas in
which no variable occurs outside of boxes.

- [Moj22] -/
theorem isLeastUpperBound (hT : ∀ C, T ⊢ C → T ⊢ C.substOuter θ) :
    IsLeastUpperBound T {C | C.OuterClosed} A B where
  mem := h.outerClosed
  provable_imp := h.provable_imp
  least C hC hAC := by
    have h₁ := hT _ hAC
    rw [substOuter_imp, OuterClosed.substOuter_eq hC] at h₁
    exact C_trans (K_right h.subst) h₁

lemma and_outerClosed (hE : E.OuterClosed) : T.OuterProjectsTo θ (A ⋏ E) (B ⋏ E) where
  outerClosed := ⟨h.outerClosed, hE⟩
  var x := C_trans and₁ <| h.var x
  subst := by
    rw [substOuter_and, hE.substOuter_eq]
    exact EKK_of_E_of_E h.subst E_id

lemma of_iff (hT : ∀ C, T ⊢ C → T ⊢ C.substOuter θ) {A' B' : Formula (ν ⊕ π)} (hA : T ⊢ A' 🡘 A)
    (hB : T ⊢ B 🡘 B') (hB' : B'.OuterClosed) : T.OuterProjectsTo θ A' B' where
  outerClosed := hB'
  var x := C_trans (K_left hA) <| h.var x
  subst := E_trans (hT _ hA) <| E_trans h.subst hB

end OuterProjectsTo

/-! ### Relative projectivity -/

/-- A formula in which no variable occurs outside of boxes is projected to itself by the identity if
it implies its own box. -/
lemma RelativelyProjectsTo.refl (hA : A.OuterClosed) (h : T ⊢ A 🡒 □A) :
    T.RelativelyProjectsTo (fun x ↦ atom (.inl x)) A A where
  outerClosed := hA
  imp_box := h
  target_imp_box := h
  var _ := C_of_conseq E_id
  subst := E_id

lemma mem_relativelyProjective_of_mem (hA : A ∈ Γ) (hA' : A.OuterClosed) (h : T ⊢ A 🡒 □A) :
    A ∈ T.relativelyProjective Γ := ⟨_, A, hA, .refl hA' h⟩

namespace RelativelyProjectsTo

variable (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) (hnec : ∀ A, T ⊢ A → T ⊢ □A) (h : T.RelativelyProjectsTo θ A B)

include hT hnec h

/-- - [Moj22] -/
theorem imp_iff_substVar (E : Formula (ν ⊕ π)) : T ⊢ A 🡒 (E 🡘 E.substVar θ) :=
  C_trans (CK_of_C_of_C C_id h.imp_box) <| boxdot_imp_iff_substVar hT hnec h.var E

lemma provable_imp_of_substVar (hC : T ⊢ B.substVar θ 🡒 C.substVar θ) : T ⊢ A 🡒 C := by
  have h₁ (E) : [A] ⊢[T] E 🡘 E.substVar θ := deductInv' <| h.imp_iff_substVar hT hnec E
  exact deduct' <| K_right (h₁ C) ⨀
    (of' (C_trans (K_left h.subst) hC) ⨀ (K_left (h₁ A) ⨀ by_axm₀))

lemma box_imp_substInner_iff (E : Formula (ν ⊕ π)) : T ⊢ □A 🡒 (E.substInner θ 🡘 E) :=
  Logic.box_imp_substInner_iff hT hnec h.var E

lemma box_imp_substVar_iff_substOuter (E : Formula (ν ⊕ π)) :
    T ⊢ □A 🡒 (E.substVar θ 🡘 E.substOuter θ) :=
  Logic.box_imp_substVar_iff_substOuter hT hnec h.var E

/-- - [Moj22] -/
theorem provable_imp : T ⊢ A 🡒 B := h.provable_imp_of_substVar hT hnec C_id

/-- If `T` is closed under outer substitution, a relative projection is an outer projection.

- [Moj22] -/
theorem outerProjectsTo (hT' : ∀ C, T ⊢ C → T ⊢ C.substOuter θ) : T.OuterProjectsTo θ A B where
  outerClosed := h.outerClosed
  var := h.var
  subst := by
    have h₁ : T ⊢ □A 🡒 (A.substOuter θ 🡘 B) := by
      have h₂ (E : Formula (ν ⊕ π)) : [□A] ⊢[T] E.substVar θ 🡘 E.substOuter θ :=
        deductInv' <| h.box_imp_substVar_iff_substOuter hT hnec E
      have h₃ := h₂ B
      rw [h.outerClosed.substOuter_eq] at h₃
      exact deduct' <| E_trans (E_symm <| h₂ A) <| E_trans (of' h.subst) h₃
    exact E_intro (C_trans (hT' _ h.imp_box) (C_trans h₁ and₁) ⨀₁ C_id)
      (C_trans h.target_imp_box (C_trans h₁ and₂) ⨀₁ C_id)

/-- The target of a relative projection of `A` is a least upper bound of `A` among the formulas in
which no variable occurs outside of boxes.

- [Moj22] -/
theorem isLeastUpperBound (hT' : ∀ C, T ⊢ C → T ⊢ C.substOuter θ) :
    IsLeastUpperBound T {C | C.OuterClosed} A B :=
  (h.outerProjectsTo hT hnec hT').isLeastUpperBound hT'

end RelativelyProjectsTo

/-! ### Inner projectivity -/

namespace InnerProjectsTo

variable (hT : 𝐢𝐆𝐋𝐂𝐩 ⊆ T) (hnec : ∀ A, T ⊢ A → T ⊢ □A) (h : T.InnerProjectsTo θ A B)

include hT hnec h

/-- - [Moj22] -/
theorem relativelyProjectsTo : T.RelativelyProjectsTo θ A B where
  outerClosed := h.outerClosed
  imp_box := h.imp_box
  target_imp_box := h.target_imp_box
  subst := h.subst
  var x := by
    have hT' : 𝐢𝐊𝟒𝐂𝐩 ⊆ T := fun _ hA ↦ hT <| iGLCp.of_iK4Cp hA
    have h₁ := Logic.box_imp_substInner_iff hT' hnec h.var A
    have h₂ : T ⊢ A 🡒 □(A.substInner θ) 🡒 A.substInner θ := C_swap <| C_trans h₁ and₂
    have h₃ : T ⊢ A 🡒 □(A.substInner θ) :=
      C_trans h.imp_box <| C_trans (box_mono hT' hnec h₂) <| hT iGLCp.axiomL
    exact C_trans (h₂ ⨀₁ h₃) <| h.var x

lemma provable_imp : T ⊢ A 🡒 B :=
  (h.relativelyProjectsTo hT hnec).provable_imp (fun _ hA ↦ hT <| iGLCp.of_iK4Cp hA) hnec

/-- The target of an inner projection of `A` is a least upper bound of `A` among the formulas in
which no variable occurs outside of boxes.

- [Moj22] -/
theorem isLeastUpperBound (hT' : ∀ C, T ⊢ C → T ⊢ C.substOuter θ) :
    IsLeastUpperBound T {C | C.OuterClosed} A B :=
  (h.relativelyProjectsTo hT hnec).isLeastUpperBound (fun _ hA ↦ hT <| iGLCp.of_iK4Cp hA) hnec hT'

end InnerProjectsTo

lemma relativelyProjective_subset_outerProjective (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) (hnec : ∀ A, T ⊢ A → T ⊢ □A)
    (hT' : ∀ C, T ⊢ C → ∀ θ : VarSubstitution ν π, T ⊢ C.substOuter θ) :
    T.relativelyProjective Γ ⊆ T.outerProjective Γ :=
  fun _ ⟨θ, B, hB, h⟩ ↦ ⟨θ, B, hB, h.outerProjectsTo hT hnec fun C hC ↦ hT' C hC θ⟩

lemma innerProjective_subset_relativelyProjective (hT : 𝐢𝐆𝐋𝐂𝐩 ⊆ T)
    (hnec : ∀ A, T ⊢ A → T ⊢ □A) : T.innerProjective Γ ⊆ T.relativelyProjective Γ :=
  fun _ ⟨θ, B, hB, h⟩ ↦ ⟨θ, B, hB, h.relativelyProjectsTo hT hnec⟩

/-! ### Admissibility and preservativity by projective formulas -/

/-- - [Moj22] -/
theorem Admissible.preserves_relativelyProjective (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) (hnec : ∀ A, T ⊢ A → T ⊢ □A)
    (hsubst : ∀ C, T ⊢ C → ∀ θ : VarSubstitution ν π, T ⊢ C.substVar θ) (h : T.Admissible Γ A B) :
    Preserves T (T.relativelyProjective Γ) A B := by
  rintro D ⟨θ, C, hC, hD⟩ hA
  exact hD.provable_imp_of_substVar hT hnec <|
    h θ C hC hD.outerClosed <| C_trans (K_right hD.subst) <| hsubst _ hA θ

end

/-- The finite set `X` of triples `(B, θ, C)` is a projective resolution of `A` in `T` relative to
`Γ`: `θ` projects `B` relatively to `C` in `Γ`, `B` implies `A`, and the disjunction of the `B` is
admissible from `A`.

- [Moj22] -/
structure IsProjectiveResolution (T : Logic (ν ⊕ π)) (Γ : Set (Formula (ν ⊕ π)))
    (A : Formula (ν ⊕ π))
    (X : Finset (Formula (ν ⊕ π) × VarSubstitution ν π × Formula (ν ⊕ π))) : Prop where
  target_mem : ∀ {B θ C}, (B, θ, C) ∈ X → C ∈ Γ
  projectsTo : ∀ {B θ C}, (B, θ, C) ∈ X → T.RelativelyProjectsTo θ B C
  provable_imp : ∀ {B θ C}, (B, θ, C) ∈ X → T ⊢ B 🡒 A
  admissible : T.Admissible Γ A (⩖ D ∈ X, D.1)

namespace IsProjectiveResolution

variable {X : Finset (Formula (ν ⊕ π) × VarSubstitution ν π × Formula (ν ⊕ π))}
  (h : T.IsProjectiveResolution Γ A X)

include h

lemma mem_relativelyProjective {D} (hD : D ∈ X) : D.1 ∈ T.relativelyProjective Γ :=
  ⟨_, _, h.target_mem hD, h.projectsTo hD⟩

variable [Entailment.Int T] (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) (hnec : ∀ A, T ⊢ A → T ⊢ □A)
  (hsubst : ∀ C, T ⊢ C → ∀ θ : VarSubstitution ν π, T ⊢ C.substVar θ)

include hT hnec hsubst

/-- - [Moj22] -/
theorem admissible_iff_preserves :
    T.Admissible Γ A B ↔ Preserves T (T.relativelyProjective Γ) A B := by
  constructor
  · exact fun h ↦ h.preserves_relativelyProjective hT hnec hsubst
  · intro hAB
    exact h.admissible.trans <| .of_provable hsubst <| left_Fdisj'_intro _ _ fun D hD ↦
      hAB D.1 (h.mem_relativelyProjective hD) (h.provable_imp hD)

/-- - [Moj22] -/
theorem isGreatestLowerBound (hΓ : ⊥ ∈ Γ) :
    IsGreatestLowerBound T (disjClosure (T.relativelyProjective Γ)) A (⩖ D ∈ X, D.1) where
  mem := by
    rcases X.eq_empty_or_nonempty with rfl | hX
    · have h₁ : (⊥ : Formula (ν ⊕ π)) ∈ T.relativelyProjective Γ :=
        mem_relativelyProjective_of_mem hΓ outerClosed_bot efq
      simpa [Finset.disj'] using mem_disjClosure_of_mem h₁
    · apply disj₂_mem_disjClosure (by simpa using hX.ne_empty)
      intro B hB
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hB
      exact h.mem_relativelyProjective <| Finset.mem_toList.mp hD
  provable_imp := left_Fdisj'_intro _ _ fun _ hD ↦ h.provable_imp hD
  greatest := preserves_disjClosure_iff.mpr <|
    h.admissible.preserves_relativelyProjective hT hnec hsubst

end IsProjectiveResolution

/-! ### Outer projectivity in intuitionistic propositional logic -/

namespace IPC

/-- Outer projections in `Logic.IPC` are the projections of the outer readings in `𝐈𝐧𝐭`, where the
boxed formulas are further parameters.

- [Moj22] -/
theorem outerProjectsTo_iff {E : Propositional.Formula (π ⊕ Formula (ν ⊕ π))} :
    Logic.IPC.OuterProjectsTo θ A (ofOuter E.ofParam) ↔
      A.outer.ProjectsTo (Sum.elim (fun x ↦ (θ x).outer) fun a ↦ .atom (.inr a)) E := by
  constructor
  · rintro ⟨-, h₁, h₂⟩
    constructor
    · exact fun _ ↦ rfl
    · intro x
      exact C_trans (h₁ x) CKK
    · simpa [outer_substOuter] using h₂
  · rintro ⟨-, h₁, h₂⟩
    constructor
    · exact outerClosed_iff_exists_ofOuter_ofParam.mpr ⟨E, rfl⟩
    · intro x
      exact C_trans (h₁ x) CKK
    · simpa [outer_substOuter] using h₂

theorem mem_outerProjective_iff :
    A ∈ Logic.IPC.outerProjective Γ ↔ A.outer.ProjectiveIn {E | ofOuter E.ofParam ∈ Γ} := by
  constructor
  · rintro ⟨θ, B, hB, h⟩
    obtain ⟨E, rfl⟩ := outerClosed_iff_exists_ofOuter_ofParam.mp h.outerClosed
    exact ⟨_, E, hB, outerProjectsTo_iff.mp h⟩
  · rintro ⟨s, E, hE, h⟩
    have h₁ : Sum.elim (fun x ↦ (ofOuter (s (.inl x))).outer) (fun a ↦ .atom (.inr a)) = s := by
      funext a
      cases a <;> simp [h.param]
    exact ⟨_, _, hE, outerProjectsTo_iff.mpr <| h₁ ▸ h⟩

end IPC

end Logic

/-! ### The logic `𝐢𝐆𝐋𝐇` -/

/-- The extension of `𝐢𝐆𝐋𝐂𝐩` by the axioms `□A 🡒 □B` where `A` preserves `B` relative to the
formulas that are projected relatively in `𝐢𝐆𝐋𝐂𝐩` to self-complete `NNIL` formulas.

- [Moj22] -/
abbrev Logic.iGLH {ν π : Type*} : Logic (ν ⊕ π) :=
  𝐢𝐆𝐋𝐂𝐩.preservativityExtension (𝐢𝐆𝐋𝐂𝐩.relativelyProjective selfCompleteNNIL)

notation "𝐢𝐆𝐋𝐇" => Logic.iGLH

namespace Logic

lemma outerClosedSelfCompleteNNIL_subset_relativelyProjective {T : Logic (ν ⊕ π)}
    [Entailment.Minimal T] (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) :
    outerClosedSelfCompleteNNIL ⊆ T.relativelyProjective selfCompleteNNIL :=
  fun _ hA ↦ mem_relativelyProjective_of_mem hA.1 hA.2 <| selfComplete_subset_selfProvable hT hA.1.1

lemma iGLHBox.of_iGLH {A : Formula (ν ⊕ π)} (h : 𝐢𝐆𝐋𝐇 ⊢ A) : 𝐢𝐆𝐋𝐇□ ⊢ A := by
  apply normalOf.of_subset (Set.union_subset_union_right _ _) h
  rintro _ ⟨B, C, hBC, rfl⟩
  exact ⟨B, C, hBC.mono <| outerClosedSelfCompleteNNIL_subset_relativelyProjective
    fun _ ↦ iGLCp.of_iK4Cp, rfl⟩

end Logic

end FFL.IntuitionisticProvabilityLogic

end
