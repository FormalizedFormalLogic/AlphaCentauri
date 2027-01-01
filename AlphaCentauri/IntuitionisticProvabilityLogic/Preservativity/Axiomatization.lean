module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.SelfCompleteNNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Soundness
public import AlphaCentauri.Propositional.NNILPreservativity

/-!
# Axiomatization of preservativity for self-complete `NNIL` formulas

The calculus with Visser's scheme for atoms, boxed formulas and `⊥` and the axioms from `A` to `□A`
derives the preservativity statements for self-complete `NNIL` formulas, and the NNIL algorithm
yields greatest lower bounds.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke

universe w

variable {ν π : Type*}

/-! ### Greatest lower bounds from the NNIL algorithm -/

namespace Formula

variable [DecidableEq ν] [DecidableEq π] {A B : Formula (ν ⊕ π)}

lemma box_mem_subfmls_or_exists_gödelTranslation_eq_boxdot (hA : A.IsNNIL)
    (h : □B ∈ A.gödelTranslation.subfmls) :
    □B ∈ A.subfmls ∨ ∃ C : Formula (ν ⊕ π),
      C.IsNNIL ∧ (∀ a ∈ C.outer.atoms, a ∈ A.outer.atoms) ∧ C.gödelTranslation = ⊡B := by
  induction A with
  | atom a =>
    rcases a with x | p
    · right
      use atom (.inl x)
      simp_all [subfmls]
    · simp_all [subfmls]
  | falsum => simp_all [subfmls]
  | and A₁ A₂ ih₁ ih₂ | or A₁ A₂ ih₁ ih₂ => grind
  | imp A₁ A₂ ih₁ ih₂ =>
    have h₁ := isNNIL_imp.mp hA
    have h₂ := ih₁ h₁.1.isNNIL
    have h₃ := ih₂ h₁.2
    simp only [gödelTranslation_imp, box_mem_subfmls_and, box_mem_subfmls_imp,
      box_mem_subfmls_box] at h
    rcases h with h | rfl | h
    · grind
    · exact .inr ⟨A₁ 🡒 A₂, hA, fun _ ↦ id, rfl⟩
    · grind
  | box A _ => exact .inl h

lemma box_mem_subfmls_or_of_mem_subfmls_gödelTranslation (hA : A.IsNNIL)
    (h : □B ∈ A.gödelTranslation.subfmls) :
    □B ∈ A.subfmls ∨ ⊡B ∈ selfCompleteNNIL ∧ (A.OuterClosed → B.OuterClosed) := by
  apply (box_mem_subfmls_or_exists_gödelTranslation_eq_boxdot hA h).imp id
  rintro ⟨C, hC, h₁, h₂⟩
  rw [← h₂]
  use gödelTranslation_mem_selfCompleteNNIL.mpr hC
  intro hA
  have h₃ : C.gödelTranslation.OuterClosed := by
    rw [outerClosed_gödelTranslation]
    rw [outerClosed_iff_forall_notMem_atoms_outer] at hA ⊢
    exact fun x hx ↦ hA x <| h₁ _ hx
  rw [h₂] at h₃
  exact h₃.1

lemma box_mem_subfmls_iff_exists_mem_atoms_outer :
    □B ∈ A.subfmls ↔ ∃ C, .inr (.inr C) ∈ A.outer.atoms ∧ □B ∈ (□C).subfmls := by
  induction A with
  | atom a => rcases a with x | p <;> simp [subfmls]
  | falsum => simp [subfmls]
  | box A => simp
  | _ => simp_all [or_and_right, exists_or]

/-- The result of the NNIL algorithm for the outer reading of `A`, written `A*` in the literature.

- [Moj22] -/
def nnilApprox (A : Formula (ν ⊕ π)) : Formula (ν ⊕ π) := ofOuter A.outer.nnilApprox

@[simp, grind =]
lemma outer_nnilApprox : A.nnilApprox.outer = A.outer.nnilApprox := outer_ofOuter _

@[simp, grind .]
lemma isNNIL_nnilApprox : A.nnilApprox.IsNNIL := by
  rw [IsNNIL, outer_nnilApprox]
  exact Propositional.Formula.isNNIL_nnilApprox _

lemma OuterClosed.nnilApprox (hA : A.OuterClosed) : A.nnilApprox.OuterClosed := by
  rw [outerClosed_iff_forall_notMem_atoms_outer] at hA ⊢
  intro x hx
  rw [outer_nnilApprox] at hx
  exact hA x <| Propositional.Formula.atoms_nnilApprox_subset _ hx

lemma box_mem_subfmls_of_mem_subfmls_nnilApprox (h : □B ∈ A.nnilApprox.subfmls) :
    □B ∈ A.subfmls := by
  rw [box_mem_subfmls_iff_exists_mem_atoms_outer, outer_nnilApprox] at h
  obtain ⟨C, hC, hB⟩ := h
  exact box_mem_subfmls_iff_exists_mem_atoms_outer.mpr
    ⟨C, Propositional.Formula.atoms_nnilApprox_subset _ hC, hB⟩

/-- The translation of `A.nnilApprox`, which is a greatest lower bound of `A` in the self-complete
`NNIL` formulas.

- [Moj22] -/
def selfCompleteNNILApprox (A : Formula (ν ⊕ π)) : Formula (ν ⊕ π) :=
  A.nnilApprox.gödelTranslation

@[simp, grind .]
lemma selfCompleteNNILApprox_mem_selfCompleteNNIL :
    A.selfCompleteNNILApprox ∈ selfCompleteNNIL :=
  gödelTranslation_mem_selfCompleteNNIL.mpr isNNIL_nnilApprox

/-- - [Moj22] -/
theorem box_mem_subfmls_or_of_mem_subfmls_selfCompleteNNILApprox
    (h : □B ∈ A.selfCompleteNNILApprox.subfmls) : □B ∈ A.subfmls ∨ ⊡B ∈ selfCompleteNNIL :=
  (box_mem_subfmls_or_of_mem_subfmls_gödelTranslation isNNIL_nnilApprox h).imp
    box_mem_subfmls_of_mem_subfmls_nnilApprox And.left

end Formula

namespace Logic

/-- - [Moj22] -/
theorem IPC.nnilApprox_imp [DecidableEq ν] [DecidableEq π] {A : Formula (ν ⊕ π)} :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.nnilApprox 🡒 A := by
  rw [IPC.provable_iff, outer_imp, outer_nnilApprox]
  exact Propositional.Formula.provable_nnilApprox_imp _

lemma iK4Ca.selfCompleteNNILApprox_imp [DecidableEq ν] [DecidableEq π] {A : Formula (ν ⊕ π)} :
    𝐢𝐊𝟒𝐂𝐚 ⊢ A.selfCompleteNNILApprox 🡒 A :=
  C_trans (gödelTranslation_imp_self_of_isNNIL isNNIL_nnilApprox) <|
    IPC.subset_normalOf _ IPC.nnilApprox_imp

/-! ### Derivation of the least σ-relation -/

section

variable {α : Type*} {T : Logic α} [Entailment.Int T] {Γ X : List (Formula α × Formula α)}
  {A B C₁ C₂ D E F G : Formula α}

/-- The operation `Propositional.Formula.bracket` for outer readings. -/
private def bracket (B : Formula α) : Formula α → Formula α
  | .atom a  => atom a
  | .falsum  => ⊥
  | .and E F => bracket B E ⋏ bracket B F
  | .or E F  => bracket B E ⋎ bracket B F
  | .imp E F => B 🡒 E 🡒 F
  | .box E   => □E

@[simp] private lemma bracket_imp : bracket B (E 🡒 F) = B 🡒 E 🡒 F := rfl

@[simp]
private lemma bracket_of_mem_atomsOrBoxes (h : E ∈ atomsOrBoxes) : bracket B E = E := by
  cases E <;> first | rfl | simp at h

private lemma outer_bracket {B E : Formula (ν ⊕ π)} :
    (bracket B E).outer = B.outer.bracket E.outer := by
  induction E with
  | atom a => cases a <;> rfl
  | and E F ihE ihF => exact congrArg₂ (· ⋏ ·) ihE ihF
  | or E F ihE ihF => exact congrArg₂ (· ⋎ ·) ihE ihF
  | _ => rfl

open PreservativityDerivable

local notation:45 A " ▷[" T "] " B =>
  PreservativityDerivable T atomsOrBoxes (visserAxioms atomsOrBoxes) A B

private lemma derivable_of_and_imp (h₁ : A ▷[T] D ⋎ C₁) (h₂ : A ▷[T] D ⋎ C₂)
    (h : T ⊢ C₁ ⋏ C₂ 🡒 D) : A ▷[T] D := by
  have h₃ : T ⊢ C₁ 🡒 D ⋎ C₂ 🡒 D :=
    C_swap <| left_A_intro implyK <| C_swap <| CK_iff_CC.mp h
  exact cut (conj h₁ h₂) <| imp <| CK_iff_CC.mpr <| left_A_intro implyK h₃

private lemma derivable_of_forall_impUnlessMem
    (hB : ∀ C, T ⊢ C 🡒 B ↔ ∀ p ∈ X, T ⊢ C 🡒 p.1 🡒 p.2)
    (hX : ∀ p ∈ X, T ⊢ impUnlessMem atomsOrBoxes B p.1 🡒 D) (hG : T ⊢ bracket B G 🡒 D) :
    B 🡒 G ▷[T] D := by
  have h₁ : T ⊢ ⋀(X.map fun p ↦ p.1 🡒 p.2) 🡒 B :=
    (hB _).mpr fun p hp ↦ left_Conj₂_intro <| List.mem_map_of_mem hp
  have h₂ : T ⊢ B 🡒 ⋀(X.map fun p ↦ p.1 🡒 p.2) :=
    right_Conj₂_intro _ _ <| List.forall_mem_map.mpr <| (hB B).mp C_id
  have h₃ {Y D} (hX : ∀ p ∈ X, T ⊢ impUnlessMem atomsOrBoxes B p.1 🡒 D)
      (hY : ∀ E ∈ Y, impUnlessMem atomsOrBoxes B E ▷[T] D) : B 🡒 ⋁Y ▷[T] D := by
    apply cut (imp <| CCC_of_C_left h₁) <| cut (axm <| mem_visserAxioms X Y) <| disj₂ _
    intro C hC
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hC
    have h₄ : T ⊢ impUnlessMem atomsOrBoxes (⋀(X.map fun p ↦ p.1 🡒 p.2)) E 🡒
        impUnlessMem atomsOrBoxes B E := by
      by_cases hE : E ∈ atomsOrBoxes
      · simp [hE]
      · simpa [hE] using CCC_of_C_left h₂
    apply cut (imp h₄)
    rcases List.mem_append.mp hE with hE | hE
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hE
      exact imp <| hX p hp
    · exact hY E hE
  induction G generalizing D with
  | atom | falsum | box => exact h₃ (Y := [_]) hX <| by simpa using imp hG
  | and G₁ G₂ ih₁ ih₂ =>
    have h₄ {C} : ∀ p ∈ X, T ⊢ impUnlessMem atomsOrBoxes B p.1 🡒 D ⋎ C :=
      fun p hp ↦ C_trans (hX p hp) or₁
    exact derivable_of_and_imp (cut (imp <| CCC_of_C_right and₁) <| ih₁ h₄ or₂)
      (cut (imp <| CCC_of_C_right and₂) <| ih₂ h₄ or₂) hG
  | or G₁ G₂ ih₁ ih₂ =>
    have h₄ {E} (h : B 🡒 E ▷[T] D) (hE : T ⊢ bracket B E 🡒 D) :
        impUnlessMem atomsOrBoxes B E ▷[T] D := by
      by_cases hE' : E ∈ atomsOrBoxes
      · simpa [hE'] using imp hE
      · simpa [hE'] using h
    have h₅ := C_trans or₁ hG
    have h₆ := C_trans or₂ hG
    exact h₃ (Y := [G₁, G₂]) hX <| by simpa using ⟨h₄ (ih₁ hX h₅) h₅, h₄ (ih₂ hX h₆) h₆⟩
  | imp => exact imp hG

/-- Take the antecedents of the implications in `X` apart one at a time: `Γ` collects the
implications whose antecedents are implications, atoms, boxed formulas or `⊥`. -/
private lemma derivable_of_forall_bracket
    (hB : ∀ C, T ⊢ C 🡒 B ↔
      (∀ p ∈ Γ, T ⊢ C 🡒 p.1 🡒 p.2) ∧ ∀ p ∈ X, T ⊢ C 🡒 p.1 🡒 p.2)
    (hΓ : ∀ p ∈ Γ, T ⊢ impUnlessMem atomsOrBoxes B p.1 🡒 D)
    (hX : ∀ p ∈ X, T ⊢ bracket B p.1 🡒 D) (hG : T ⊢ bracket B G 🡒 D) : B 🡒 G ▷[T] D := by
  have h₀ {P : Formula α × Formula α → Prop} {p : Formula α × Formula α} {Γ X} :
      ((∀ q ∈ Γ, P q) ∧ ∀ q ∈ p :: X, P q) ↔ (∀ q ∈ p :: Γ, P q) ∧ ∀ q ∈ X, P q := by
    simp only [List.forall_mem_cons]
    tauto
  induction X generalizing Γ D with
  | nil => exact derivable_of_forall_impUnlessMem (by simpa using hB) hΓ hG
  | cons p X ih =>
    obtain ⟨E, F⟩ := p
    induction E generalizing F Γ X D with
    | atom | falsum | box | imp =>
      obtain ⟨hE, hX⟩ := List.forall_mem_cons.mp hX
      exact ih (fun C ↦ (hB C).trans h₀)
        (List.forall_mem_cons.mpr ⟨C_trans (by simp) hE, hΓ⟩) hX hG
    | and E₁ E₂ ih₁ ih₂ =>
      obtain ⟨hE, hX⟩ := List.forall_mem_cons.mp hX
      have h₁ {C} : T ⊢ C 🡒 E₁ ⋏ E₂ 🡒 F ↔ T ⊢ C 🡒 E₁ 🡒 E₂ 🡒 F :=
        ⟨(C_trans · <| K_left ECKCC), (C_trans · <| K_right ECKCC)⟩
      have h₂ {C} : T ⊢ C 🡒 E₁ ⋏ E₂ 🡒 F ↔ T ⊢ C 🡒 E₂ 🡒 E₁ 🡒 F :=
        h₁.trans ⟨(C_trans · CCCCC), (C_trans · CCCCC)⟩
      have h₃ {A C} (h : T ⊢ A 🡒 D) : T ⊢ A 🡒 D ⋎ C := C_trans h or₁
      apply derivable_of_and_imp (C₁ := bracket B E₁) (C₂ := bracket B E₂) _ _ hE
      · apply ih₁ X ih (fun p hp ↦ h₃ <| hΓ p hp) (h₃ hG) (E₂ 🡒 F)
        · simpa only [List.forall_mem_cons, h₁] using hB
        · exact List.forall_mem_cons.mpr ⟨or₂, fun p hp ↦ h₃ <| hX p hp⟩
      · apply ih₂ X ih (fun p hp ↦ h₃ <| hΓ p hp) (h₃ hG) (E₁ 🡒 F)
        · simpa only [List.forall_mem_cons, h₂] using hB
        · exact List.forall_mem_cons.mpr ⟨or₂, fun p hp ↦ h₃ <| hX p hp⟩
    | or E₁ E₂ ih₁ ih₂ =>
      obtain ⟨hE, hX⟩ := List.forall_mem_cons.mp hX
      have h₁ {C} : T ⊢ C 🡒 E₁ ⋎ E₂ 🡒 F ↔ T ⊢ C 🡒 E₁ 🡒 F ∧ T ⊢ C 🡒 E₂ 🡒 F :=
        ⟨fun h ↦ ⟨C_trans h <| CCC_of_C_left or₁, C_trans h <| CCC_of_C_left or₂⟩,
          fun h ↦ C_trans (CK_of_C_of_C h.1 h.2) <| CK_iff_CC.mpr or₃⟩
      apply ih₁ ((E₂, F) :: X) (fun hB hΓ hX hG ↦ ih₂ X ih hΓ hG F hB hX) hΓ hG F
      · simpa only [List.forall_mem_cons, h₁, and_assoc] using hB
      · exact List.forall_mem_cons.mpr
          ⟨C_trans or₁ hE, List.forall_mem_cons.mpr ⟨C_trans or₂ hE, hX⟩⟩

namespace PreservativityDerivable

variable {A B : Formula (ν ⊕ π)}

/-- Every pair in the least σ-relation, read off from the outer readings, is derivable in the
calculus over intuitionistic propositional logic.

- [Moj22] -/
theorem of_sigmaRel (h : Propositional.Formula.SigmaRel A.outer B.outer) :
    Logic.IPC.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes) A B := by
  suffices ∀ {C D}, Propositional.Formula.SigmaRel C D →
      ofOuter C ▷[(Logic.IPC : Logic (ν ⊕ π))] ofOuter D by
    have := this h
    rwa [ofOuter_outer, ofOuter_outer] at this
  intro C D h
  induction h with
  | ofProvable h => exact imp <| by simpa using h
  | trans _ _ ih₁ ih₂ => exact cut ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => exact conj ih₁ ih₂
  | orElim _ _ ih₁ ih₂ => exact disj ih₁ ih₂
  | disjBracket X G =>
    set B := ⋀(X.map fun p ↦ p.1 🡒 p.2)
    have h₁ {E} (hE : E ∈ X.map Prod.fst ++ [G]) : (Logic.IPC : Logic (ν ⊕ π)) ⊢
        bracket (ofOuter B) (ofOuter E) 🡒 ofOuter (⋁((X.map Prod.fst ++ [G]).map B.bracket)) := by
      simp only [IPC.provable_iff, outer_imp, outer_bracket, outer_ofOuter]
      exact right_Disj₂_intro _ <| List.mem_map_of_mem hE
    apply derivable_of_forall_bracket (Γ := []) (X := X.map fun p ↦ (ofOuter p.1, ofOuter p.2))
    · intro C
      simp only [IPC.provable_iff, outer_imp, outer_ofOuter, List.forall_mem_map]
      exact ⟨fun h ↦ ⟨by simp, fun _ hp ↦ C_trans h <| left_Conj₂_intro <| List.mem_map_of_mem hp⟩,
        fun h ↦ right_Conj₂_intro _ _ <| List.forall_mem_map.mpr h.2⟩
    · simp
    · exact List.forall_mem_map.mpr fun p hp ↦ h₁ <|
        List.mem_append_left _ <| List.mem_map_of_mem hp
    · exact h₁ <| by simp
  | atomImp a _ ih =>
    rcases a with x | p | E
    · exact mont atom_mem_atomsOrBoxes ih
    · exact mont atom_mem_atomsOrBoxes ih
    · exact mont box_mem_atomsOrBoxes ih

/-- - [Moj22] -/
theorem nnilApprox [DecidableEq ν] [DecidableEq π] (A : Formula (ν ⊕ π)) :
    Logic.IPC.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes) A A.nnilApprox := by
  apply of_sigmaRel
  rw [outer_nnilApprox]
  exact Propositional.Formula.sigmaRel_nnilApprox _

lemma gödelTranslation_of_forall_modalizedIn {T : Logic (ν ⊕ π)} [Entailment.Minimal T]
    {Δ : Set (Formula (ν ⊕ π))} {𝔸 : Set (Formula (ν ⊕ π) × Formula (ν ⊕ π))}
    (hΔ : parametersOrBoxes ⊆ Δ) (h𝔸 : leAxioms ⊆ 𝔸)
    (h : ∀ x, ¬A.ModalizedIn (.inl x) →
      atom (.inl x) ∈ Δ ∧ T ⊢ atom (.inl x) 🡒 □(atom (.inl x)))
    (hA : A.IsNNIL) : T.PreservativityDerivable Δ 𝔸 A A.gödelTranslation := by
  have h₁ {C : Formula (ν ⊕ π)} : T.PreservativityDerivable Δ 𝔸 C (⊡C) :=
    conj (.refl C) <| axm <| h𝔸 rfl
  induction A with
  | atom a =>
    rcases a with x | p
    · exact h₁
    · exact .refl _
  | falsum | box => exact .refl _
  | and A B ihA ihB =>
    exact conj (cut (imp and₁) <| ihA (by grind) hA.1) (cut (imp and₂) <| ihB (by grind) hA.2)
  | or A B ihA ihB =>
    exact disj (cut (ihA (by grind) hA.1) <| imp or₁) (cut (ihB (by grind) hA.2) <| imp or₂)
  | imp A B _ ihB =>
    obtain ⟨hA, hB⟩ := isNNIL_imp.mp hA
    have h₂ : T ⊢ (A 🡒 B.gödelTranslation) 🡒 A.gödelTranslation 🡒 B.gödelTranslation :=
      CCC_of_C_left <| K_right <|
        iff_gödelTranslation_of_impModalized (fun x hx ↦ (h x <| by grind).2) hA
    have h₃ : ∀ a, ¬A.ModalizedIn a → atom a ∈ Δ := by
      rintro (x | p) ha
      · exact (h x <| by grind).1
      · exact hΔ <| by grind
    exact cut (mont_of_impModalized (hΔ <| by grind) (fun _ ↦ hΔ <| by grind) h₃ hA <|
      ihB (by grind) hB) <| cut (imp h₂) h₁

/-- - [Moj22] -/
theorem gödelTranslation_of_isNNIL (hA : A.IsNNIL) :
    𝐢𝐊𝟒𝐂𝐚.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes ∪ leAxioms)
      A A.gödelTranslation :=
  gödelTranslation_of_forall_modalizedIn (fun _ h ↦ (mem_parametersOrBoxes_iff.mp h).1)
    Set.subset_union_right (fun _ _ ↦ ⟨atom_mem_atomsOrBoxes, iK4Ca.axiomCPa⟩) hA

/-- - [Moj22] -/
theorem selfCompleteNNILApprox [DecidableEq ν] [DecidableEq π] (A : Formula (ν ⊕ π)) :
    𝐢𝐊𝟒𝐂𝐚.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes ∪ leAxioms)
      A A.selfCompleteNNILApprox :=
  cut (mono (IPC.subset_normalOf _) subset_rfl Set.subset_union_left <| nnilApprox A) <|
    gödelTranslation_of_isNNIL isNNIL_nnilApprox

end PreservativityDerivable

end

/-! ### Completeness -/

namespace GoodCompleteCa

variable {T : Logic (ν ⊕ π)} {𝓜 : ModelClass.{w} (ν ⊕ π)} (hT : T.GoodCompleteCa 𝓜)
  {A B : Formula (ν ⊕ π)}

include hT

lemma iK4Ca_subset : 𝐢𝐊𝟒𝐂𝐚 ⊆ T := fun _ hA ↦ hT.iGLCa_subset <| iGLCa.of_iK4Ca hA

/-- - [Moj22] -/
theorem preserves_of_preservativityDerivable
    (h : T.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes ∪ leAxioms) A B) :
    Preserves T selfCompleteNNIL A B := by
  have := hT.isCharacterizedBy.int
  apply h.preserves (hT.extensiblyComplete.hasPrimeFactorization_selfCompleteNNIL hT.iK4Ca_subset)
  · intro E hE C hC
    have hC' := impModalized_of_mem_atomsOrBoxes hC
    use E ⋏ C.gödelTranslation,
      and_mem_selfCompleteNNIL hE <| gödelTranslation_mem_selfCompleteNNIL.mpr hC'.isNNIL
    exact EKK_of_E_of_E E_id <| E_symm <| hT.iK4Ca_subset <|
      iK4Ca.iff_gödelTranslation_of_impModalized hC'
  · rintro A B (h | h)
    · exact hT.isCharacterizedBy.preserves_of_mem_visserAxioms hT.isGood
        hT.hasIntuitionisticSubmodelProperty (fun _ hE ↦ hE.2) subset_rfl h
    · obtain rfl : B = □A := h
      exact preserves_box hT.isCharacterizedBy.box_mono fun E hE ↦
        selfComplete_subset_selfProvable (fun _ hA ↦ hT.iK4Ca_subset <| iK4Ca.of_iK4Cp hA) hE.1

variable [DecidableEq ν] [DecidableEq π]

/-- - [Moj22] -/
theorem preservativityDerivable_selfCompleteNNILApprox (A : Formula (ν ⊕ π)) :
    T.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes ∪ leAxioms)
      A A.selfCompleteNNILApprox :=
  have := hT.isCharacterizedBy.int
  PreservativityDerivable.mono hT.iK4Ca_subset subset_rfl subset_rfl <| .selfCompleteNNILApprox A

/-- - [Moj22] -/
theorem isGreatestLowerBound_selfCompleteNNILApprox (A : Formula (ν ⊕ π)) :
    IsGreatestLowerBound T selfCompleteNNIL A A.selfCompleteNNILApprox where
  mem := selfCompleteNNILApprox_mem_selfCompleteNNIL
  provable_imp := hT.iK4Ca_subset iK4Ca.selfCompleteNNILApprox_imp
  greatest := hT.preserves_of_preservativityDerivable <|
    hT.preservativityDerivable_selfCompleteNNILApprox A

/-- - [Moj22] -/
theorem preserves_iff_provable_imp :
    Preserves T selfCompleteNNIL A B ↔ T ⊢ A.selfCompleteNNILApprox 🡒 B :=
  have := hT.isCharacterizedBy.int
  (hT.isGreatestLowerBound_selfCompleteNNILApprox A).provable_imp_iff_preserves.symm

omit [DecidableEq ν] [DecidableEq π] in
/-- The calculus with Visser's scheme for atoms, boxed formulas and `⊥` and the axioms from `A` to
`□A` is sound and complete for preservativity relative to the self-complete `NNIL` formulas.

- [Moj22] -/
theorem preserves_iff_preservativityDerivable : Preserves T selfCompleteNNIL A B ↔
    T.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes ∪ leAxioms) A B := by
  classical
  exact ⟨fun h ↦ (hT.preservativityDerivable_selfCompleteNNILApprox A).cut <| .imp <|
    hT.preserves_iff_provable_imp.mp h, hT.preserves_of_preservativityDerivable⟩

/-- - [Moj22] -/
theorem provable_selfCompleteNNILApprox_iff : T ⊢ A.selfCompleteNNILApprox ↔ T ⊢ A := by
  have := hT.isCharacterizedBy.int
  have h := hT.isGreatestLowerBound_selfCompleteNNILApprox A
  constructor
  · exact (h.provable_imp ⨀ ·)
  · intro hA
    have h₁ : T ⊢ ⊡⊤ := K_intro verum <| hT.isCharacterizedBy.nec verum
    exact h.greatest (⊡⊤) boxdot_top_mem_outerClosedSelfCompleteNNIL.1 (C_of_conseq hA) ⨀ h₁

end GoodCompleteCa

end Logic

end FFL.IntuitionisticProvabilityLogic

end
