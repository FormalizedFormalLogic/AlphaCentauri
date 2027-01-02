module

public import AlphaCentauri.IntuitionisticProvabilityLogic.NNIL
public import AlphaCentauri.Propositional.Entailment.Preservativity

/-!
# Preservativity and admissibility of modal formulas

Admissibility relative to a set of modal formulas and its relation to preservativity, the extension
of a logic with the axioms `□A 🡒 □B` for a preservativity relation, and the normal form in which
every boxed subformula is a greatest lower bound.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

namespace Formula

/-! ### Normal forms -/

variable {α : Type*} {Γ Δ : Set (Formula α)} {A B : Formula α} {a : α}

/-- For every subformula `□B` of `A`, one of `B` and `⊡B` is in `Γ`. The literature writes
`Γ-NF` for the set of these formulas.

- [Moj22] -/
@[grind]
def IsNormalForm (Γ : Set (Formula α)) : Formula α → Prop
  | .atom _  => True
  | .falsum  => True
  | .and A B => A.IsNormalForm Γ ∧ B.IsNormalForm Γ
  | .or A B  => A.IsNormalForm Γ ∧ B.IsNormalForm Γ
  | .imp A B => A.IsNormalForm Γ ∧ B.IsNormalForm Γ
  | .box A   => A.IsNormalForm Γ ∧ (A ∈ Γ ∨ ⊡A ∈ Γ)

@[simp, grind .] lemma isNormalForm_atom : (atom a).IsNormalForm Γ := trivial
@[simp, grind .] lemma isNormalForm_bot : (⊥ : Formula α).IsNormalForm Γ := trivial
@[simp, grind .] lemma isNormalForm_top : (⊤ : Formula α).IsNormalForm Γ := ⟨trivial, trivial⟩
@[simp, grind =]
lemma isNormalForm_and : (A ⋏ B).IsNormalForm Γ ↔ A.IsNormalForm Γ ∧ B.IsNormalForm Γ := Iff.rfl
@[simp, grind =]
lemma isNormalForm_or : (A ⋎ B).IsNormalForm Γ ↔ A.IsNormalForm Γ ∧ B.IsNormalForm Γ := Iff.rfl
@[simp, grind =]
lemma isNormalForm_imp : (A 🡒 B).IsNormalForm Γ ↔ A.IsNormalForm Γ ∧ B.IsNormalForm Γ := Iff.rfl
@[simp, grind =]
lemma isNormalForm_neg : (∼A).IsNormalForm Γ ↔ A.IsNormalForm Γ := and_iff_left trivial
@[simp, grind =]
lemma isNormalForm_box :
    (□A).IsNormalForm Γ ↔ A.IsNormalForm Γ ∧ (A ∈ Γ ∨ ⊡A ∈ Γ) := Iff.rfl

lemma isNormalForm_iff_forall_box_mem_subfmls [DecidableEq α] :
    A.IsNormalForm Γ ↔ ∀ B, □B ∈ A.subfmls → B ∈ Γ ∨ ⊡B ∈ Γ := by
  induction A <;> simp_all [IsNormalForm, subfmls, or_imp, forall_and, and_comm]

lemma IsNormalForm.mono (hΓ : Γ ⊆ Δ) (h : A.IsNormalForm Γ) : A.IsNormalForm Δ := by
  induction A <;> grind

/-- The formula obtained from `A` by applying `g` to the formula under every box, from the inside
out. For a choice `g` of greatest lower bounds it is written `⌊⌊A⌋⌋` in the literature.

- [Moj22] -/
def mapBox (g : Formula α → Formula α) : Formula α → Formula α
  | .atom a  => atom a
  | .falsum  => ⊥
  | .and A B => A.mapBox g ⋏ B.mapBox g
  | .or A B  => A.mapBox g ⋎ B.mapBox g
  | .imp A B => A.mapBox g 🡒 B.mapBox g
  | .box A   => □(g (A.mapBox g))

variable {g : Formula α → Formula α}

@[simp, grind =] lemma mapBox_atom : (atom a).mapBox g = atom a := rfl
@[simp, grind =] lemma mapBox_bot : (⊥ : Formula α).mapBox g = ⊥ := rfl
@[simp, grind =] lemma mapBox_top : (⊤ : Formula α).mapBox g = ⊤ := rfl
@[simp, grind =] lemma mapBox_and : (A ⋏ B).mapBox g = A.mapBox g ⋏ B.mapBox g := rfl
@[simp, grind =] lemma mapBox_or : (A ⋎ B).mapBox g = A.mapBox g ⋎ B.mapBox g := rfl
@[simp, grind =] lemma mapBox_imp : (A 🡒 B).mapBox g = A.mapBox g 🡒 B.mapBox g := rfl
@[simp, grind =] lemma mapBox_neg : (∼A).mapBox g = ∼A.mapBox g := rfl
@[simp, grind =] lemma mapBox_box : (□A).mapBox g = □(g (A.mapBox g)) := rfl

/-- If `g` takes values in `Γ` and creates no boxed subformulas `□C` except those with `C` or
`⊡C` in `Γ`, then `A.mapBox g` is in normal form.

- [Moj22] -/
theorem isNormalForm_mapBox [DecidableEq α] (hg : ∀ B, g B ∈ Γ)
    (hg' : ∀ B C, □C ∈ (g B).subfmls → □C ∈ B.subfmls ∨ C ∈ Γ ∨ ⊡C ∈ Γ) (A : Formula α) :
    (A.mapBox g).IsNormalForm Γ := by
  induction A with
  | box A ih =>
    rw [isNormalForm_iff_forall_box_mem_subfmls] at ih
    apply isNormalForm_box.mpr ⟨isNormalForm_iff_forall_box_mem_subfmls.mpr _, .inl <| hg _⟩
    grind
  | _ => simp_all

end Formula

open Formula

namespace Logic

/-! ### Admissibility -/

section

variable {ν π : Type*}

/-- For every substitution `θ` for the variables and every `C` in `Γ` in which no variable occurs
outside of boxes, `θ(C 🡒 B)` is in `T` if `θ(C 🡒 A)` is.

- [Moj22] -/
def Admissible (T : Logic (ν ⊕ π)) (Γ : Set (Formula (ν ⊕ π))) (A B : Formula (ν ⊕ π)) : Prop :=
  ∀ θ : VarSubstitution ν π, ∀ C ∈ Γ, C.OuterClosed →
    T ⊢ (C 🡒 A).substVar θ → T ⊢ (C 🡒 B).substVar θ

/-- The variant of `Logic.Admissible` for substitutions outside of boxes.

- [Moj22] -/
def OuterAdmissible (T : Logic (ν ⊕ π)) (Γ : Set (Formula (ν ⊕ π))) (A B : Formula (ν ⊕ π)) :
    Prop :=
  ∀ θ : VarSubstitution ν π, ∀ C ∈ Γ, C.OuterClosed →
    T ⊢ (C 🡒 A).substOuter θ → T ⊢ (C 🡒 B).substOuter θ

variable {T : Logic (ν ⊕ π)} {Γ Δ : Set (Formula (ν ⊕ π))} {A B C : Formula (ν ⊕ π)}

lemma admissible_iff_forall_preserves : T.Admissible Γ A B ↔ ∀ θ : VarSubstitution ν π,
    Preserves T (substVar θ '' {C ∈ Γ | C.OuterClosed}) (A.substVar θ) (B.substVar θ) := by
  simp [Admissible, Preserves, and_imp]

lemma outerAdmissible_iff_forall_preserves : T.OuterAdmissible Γ A B ↔
    ∀ θ : VarSubstitution ν π,
      Preserves T {C ∈ Γ | C.OuterClosed} (A.substOuter θ) (B.substOuter θ) := by
  simp +contextual [OuterAdmissible, Preserves, and_imp, OuterClosed.substOuter_eq]

namespace Admissible

@[refl, simp, grind .]
protected lemma refl (A : Formula (ν ⊕ π)) : T.Admissible Γ A A := fun _ _ _ _ ↦ id

@[trans]
protected lemma trans (h₁ : T.Admissible Γ A B) (h₂ : T.Admissible Γ B C) : T.Admissible Γ A C :=
  fun θ _ hD hD' ↦ h₂ θ _ hD hD' ∘ h₁ θ _ hD hD'

lemma mono (hΓ : Γ ⊆ Δ) (h : T.Admissible Δ A B) : T.Admissible Γ A B :=
  fun θ C hC ↦ h θ C (hΓ hC)

lemma and_intro [Entailment.Minimal T] (h₁ : T.Admissible Γ C A) (h₂ : T.Admissible Γ C B) :
    T.Admissible Γ C (A ⋏ B) :=
  fun θ _ hD hD' h ↦ CK_of_C_of_C (h₁ θ _ hD hD' h) (h₂ θ _ hD hD' h)

lemma of_provable [Entailment.Minimal T]
    (hT : ∀ C, T ⊢ C → ∀ θ : VarSubstitution ν π, T ⊢ C.substVar θ) (h : T ⊢ A 🡒 B) :
    T.Admissible Γ A B := fun θ _ _ _ hA ↦ C_trans hA <| hT _ h θ

/-- - [Moj22] -/
theorem preserves (h : T.Admissible Γ A B) (hΓ : ∀ C ∈ Γ, C.OuterClosed) : Preserves T Γ A B := by
  intro C hC hA
  simpa using h (fun x ↦ atom (.inl x)) C hC (hΓ C hC) (by simpa using hA)

end Admissible

variable [Entailment.Minimal T]

lemma admissible_singleton_top_iff : T.Admissible {⊤} A B ↔
    ∀ θ : VarSubstitution ν π, T ⊢ A.substVar θ → T ⊢ B.substVar θ := by
  have h (A : Formula (ν ⊕ π)) : T ⊢ ⊤ 🡒 A ↔ T ⊢ A := ⟨(· ⨀ verum), C_of_conseq⟩
  simp [Admissible, h]

/-- - [Moj22] -/
@[simp, grind =]
theorem admissible_disjClosure_iff : T.Admissible (disjClosure Γ) A B ↔ T.Admissible Γ A B := by
  constructor
  · exact .mono subset_disjClosure
  · intro h θ C hC hC' hA
    induction hC with
    | of_mem hC => exact h θ _ hC hC' hA
    | or _ _ ih₁ ih₂ =>
      exact left_A_intro (ih₁ hC'.1 <| C_trans or₁ hA) (ih₂ hC'.2 <| C_trans or₂ hA)

@[simp, grind =]
lemma outerAdmissible_disjClosure_iff :
    T.OuterAdmissible (disjClosure Γ) A B ↔ T.OuterAdmissible Γ A B := by
  constructor
  · exact fun h θ C hC ↦ h θ C <| .of_mem hC
  · intro h θ C hC hC' hA
    induction hC with
    | of_mem hC => exact h θ _ hC hC' hA
    | or _ _ ih₁ ih₂ =>
      exact left_A_intro (ih₁ hC'.1 <| C_trans or₁ hA) (ih₂ hC'.2 <| C_trans or₂ hA)

end

/-! ### Preservativity as axioms -/

section

variable {α : Type*}

/-- The formulas `□A 🡒 □B` where `A` preserves `B`, written `H(Γ, T)` in the literature.

- [Moj22] -/
def preservativityAxioms (T : Logic α) (Γ : Set (Formula α)) : Set (Formula α) :=
  {C | ∃ A B, Preserves T Γ A B ∧ □A 🡒 □B = C}

/-- The smallest normal logic that contains `T` and the axioms `T.preservativityAxioms Γ`, written
`TH(Γ, T)` in the literature.

- [Moj22] -/
abbrev preservativityExtension (T : Logic α) (Γ : Set (Formula α)) : Logic α :=
  normalOf (T ∪ T.preservativityAxioms Γ)

namespace preservativityExtension

open normalOf

variable {T : Logic α} {Γ : Set (Formula α)} {A B : Formula α} {g : Formula α → Formula α}

lemma of_provable (h : T ⊢ A) : T.preservativityExtension Γ ⊢ A := axm <| .inl h

lemma box_imp_box_of_preserves (h : Preserves T Γ A B) :
    T.preservativityExtension Γ ⊢ □A 🡒 □B := axm <| .inr ⟨A, B, h, rfl⟩

lemma box_iff_box_of_isGreatestLowerBound (h : IsGreatestLowerBound T Γ A B) :
    T.preservativityExtension Γ ⊢ □A 🡘 □B :=
  E_intro (box_imp_box_of_preserves h.preserves) (box_mono <| of_provable h.provable_imp)

/-- If `g B` is a greatest lower bound of `B` in `Γ` for every `B`, then `A` and `A.mapBox g` are
equivalent in the extension of `T` by the preservativity axioms.

- [Moj22] -/
theorem provable_iff_mapBox (hg : ∀ B, IsGreatestLowerBound T Γ B (g B)) (A : Formula α) :
    T.preservativityExtension Γ ⊢ A 🡘 A.mapBox g := by
  induction A with
  | atom | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB => exact ECC_of_E_of_E ihA ihB
  | box A ih =>
    exact E_trans (E_intro (box_mono <| K_left ih) (box_mono <| K_right ih)) <|
      box_iff_box_of_isGreatestLowerBound <| hg _

end preservativityExtension

end

end Logic

/-- The extension of `𝐢𝐆𝐋𝐂𝐩` by the axioms `□A 🡒 □B` where `A` preserves `B` relative to the
self-complete `NNIL` formulas in which no variable occurs outside of boxes.

- [Moj22] -/
abbrev Logic.iGLHBox {ν π : Type*} : Logic (ν ⊕ π) :=
  𝐢𝐆𝐋𝐂𝐩.preservativityExtension outerClosedSelfCompleteNNIL

notation "𝐢𝐆𝐋𝐇□" => Logic.iGLHBox

/-- The extension of `𝐢𝐆𝐋𝐂𝐚` by the axioms `□A 🡒 □B` where `A` preserves `B` relative to the
self-complete `NNIL` formulas.

- [Moj22] -/
abbrev Logic.iGLCaHσ {ν π : Type*} : Logic (ν ⊕ π) :=
  𝐢𝐆𝐋𝐂𝐚.preservativityExtension selfCompleteNNIL

notation "𝐢𝐆𝐋𝐂𝐚𝐇𝛔" => Logic.iGLCaHσ

end FFL.IntuitionisticProvabilityLogic

end
