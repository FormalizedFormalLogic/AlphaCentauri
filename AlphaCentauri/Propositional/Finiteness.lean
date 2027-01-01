module

public import AlphaCentauri.Propositional.Formula.Atoms
public import AlphaCentauri.Propositional.Formula.NNIL
public import Foundation.Logic.LindenbaumAlgebra
public import Foundation.Propositional.Logic.Basic
public import Mathlib.Order.SupClosed

/-!
# Finiteness of formulas of bounded implication depth and of `NNIL` formulas

- [Moj22]
- [Moj25v3]
-/

@[expose] public section

namespace FFL.Propositional

open FFL.Entailment

variable {α : Type*} {A : Formula α} {X : Finset α}

namespace Logic.Int

/-- A set of formulas with finitely many classes in the Lindenbaum algebra has finitely many
representatives in itself. -/
private lemma exists_finset_of_finite_image {S : Set (Formula α)}
    (h : ((⟦·⟧ : Formula α → LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) '' S).Finite) :
    ∃ Δ : FormulaFinset α, ↑Δ ⊆ S ∧ ∀ A ∈ S, ∃ B ∈ Δ, 𝐈𝐧𝐭 ⊢ A 🡘 B := by
  classical
  obtain ⟨Δ, hΔ, e⟩ := Finset.subset_set_image_iff.mp h.coe_toFinset.subset
  use Δ, hΔ
  intro A hA
  have h₁ := h.mem_toFinset.mpr <| Set.mem_image_of_mem _ hA
  rw [← e] at h₁
  obtain ⟨B, hB, h₂⟩ := Finset.mem_image.mp h₁
  exact ⟨B, hB, (LindenbaumAlgebra.of_eq_of _).mp h₂.symm⟩

private lemma finite_image_impDepth_le (X : Finset α) (n : ℕ) :
    ((⟦·⟧ : Formula α → LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) ''
      {A | (∀ a ∈ A.atoms, a ∈ X) ∧ A.impDepth ≤ n}).Finite := by
  classical
  have key {n : ℕ} {T : Set (LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α))} (hT : T.Finite)
      (h : ∀ A B : Formula α, (∀ a ∈ (A 🡒 B).atoms, a ∈ X) → (A 🡒 B).impDepth ≤ n →
        ⟦A 🡒 B⟧ ∈ T) :
      ((⟦·⟧ : Formula α → LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) ''
        {A | (∀ a ∈ A.atoms, a ∈ X) ∧ A.impDepth ≤ n}).Finite := by
    apply ((X.finite_toSet.image (⟦#·⟧)).union hT |>.insert ⊥).latticeClosure.subset
    rintro _ ⟨A, ⟨hX, hA⟩, rfl⟩
    induction A with
    | atom a =>
      apply subset_latticeClosure
      right
      left
      exact ⟨a, hX a (by simp), rfl⟩
    | falsum => exact subset_latticeClosure <| Set.mem_insert _ _
    | and A B ihA ihB =>
      exact isSublattice_latticeClosure.infClosed (ihA (by simp_all) (by simp_all))
        (ihB (by simp_all) (by simp_all))
    | or A B ihA ihB =>
      exact isSublattice_latticeClosure.supClosed (ihA (by simp_all) (by simp_all))
        (ihB (by simp_all) (by simp_all))
    | imp A B =>
      apply subset_latticeClosure
      right
      right
      exact h A B hX hA
  induction n with
  | zero => exact key Set.finite_empty (by simp)
  | succ n ih =>
    apply key (ih.image2 (· ⇨ ·) ih)
    intro A B hX h
    exact ⟨⟦A⟧, ⟨A, by simp_all, rfl⟩, ⟦B⟧, ⟨B, by simp_all, rfl⟩, rfl⟩

/-- Over finitely many atoms there are, up to equivalence, only finitely many formulas of bounded
implication depth.

- [Moj22]
-/
theorem exists_finset_impDepth_le (X : Finset α) (n : ℕ) :
    ∃ Δ : FormulaFinset α, (∀ B ∈ Δ, (∀ a ∈ B.atoms, a ∈ X) ∧ B.impDepth ≤ n) ∧
      ∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ n → ∃ B ∈ Δ, 𝐈𝐧𝐭 ⊢ A 🡘 B := by
  obtain ⟨Δ, h₁, h₂⟩ := exists_finset_of_finite_image <| finite_image_impDepth_le X n
  exact ⟨Δ, h₁, fun A hX hA ↦ h₂ A ⟨hX, hA⟩⟩

/-- Up to equivalence, `NNIL` formulas are built from `⊥`, `⊤` and atoms by `⋏`, `⋎` and
implications whose antecedent is an atom. -/
private lemma nnil_induction [DecidableEq α] {P : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α) → Prop}
    (hbot : P ⊥) (htop : P ⊤) (hatom : ∀ a ∈ X, P ⟦#a⟧)
    (hinf : ∀ x y, P x → P y → P (x ⊓ y)) (hsup : ∀ x y, P x → P y → P (x ⊔ y))
    (himp : ∀ a ∈ X, ∀ B : Formula α, B.IsNNIL → (∀ c ∈ B.atoms, c ∈ X) → P ⟦B⟧ → P (⟦#a⟧ ⇨ ⟦B⟧))
    (hA : A.IsNNIL) (hX : ∀ c ∈ A.atoms, c ∈ X) : P ⟦A⟧ := by
  have key {B C : Formula α} (hB : B.ImpFree) (hBX : ∀ c ∈ B.atoms, c ∈ X) (hC : C.IsNNIL)
      (hCX : ∀ c ∈ C.atoms, c ∈ X) (h : P ⟦C⟧) : P (⟦B⟧ ⇨ ⟦C⟧) := by
    induction B generalizing C with
    | atom a => exact himp a (hBX a <| by simp) C hC hCX h
    | falsum =>
      rw [← LindenbaumAlgebra.bot_def, bot_himp]
      exact htop
    | and B₁ B₂ ih₁ ih₂ =>
      simp only [Formula.atoms_and, Multiset.mem_add, or_imp, forall_and] at hBX
      rw [← LindenbaumAlgebra.inf_def, ← himp_himp]
      apply ih₁ (C := B₂ 🡒 C) hB.left hBX.left ⟨hB.right, hC⟩ _ (ih₂ hB.right hBX.right hC hCX h)
      simpa only [Formula.atoms_imp, Multiset.mem_add, or_imp, forall_and] using ⟨hBX.right, hCX⟩
    | or B₁ B₂ ih₁ ih₂ =>
      simp only [Formula.atoms_or, Multiset.mem_add, or_imp, forall_and] at hBX
      rw [← LindenbaumAlgebra.sup_def, sup_himp_distrib]
      exact hinf _ _ (ih₁ hB.left hBX.left hC hCX h) (ih₂ hB.right hBX.right hC hCX h)
    | imp => simp at hB
  induction A with
  | atom a => exact hatom a (hX a <| by simp)
  | falsum => exact hbot
  | and A B ihA ihB =>
    simp only [Formula.atoms_and, Multiset.mem_add, or_imp, forall_and] at hX
    exact hinf _ _ (ihA hA.left hX.left) (ihB hA.right hX.right)
  | or A B ihA ihB =>
    simp only [Formula.atoms_or, Multiset.mem_add, or_imp, forall_and] at hX
    exact hsup _ _ (ihA hA.left hX.left) (ihB hA.right hX.right)
  | imp A B _ ihB =>
    simp only [Formula.atoms_imp, Multiset.mem_add, or_imp, forall_and] at hX
    exact key hA.left hX.left hA.right hX.right (ihB hA.right hX.right)

/-- Under the assumption `#a`, the atom `a` can be removed from an `NNIL` formula. -/
private lemma exists_nnil_erase [DecidableEq α] (a : α) (hA : A.IsNNIL)
    (hX : ∀ c ∈ A.atoms, c ∈ X) :
    ∃ B : Formula α, B.IsNNIL ∧ (∀ c ∈ B.atoms, c ∈ X.erase a) ∧
      (⟦#a⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) ⊓ ⟦A⟧ = ⟦#a⟧ ⊓ ⟦B⟧ := by
  apply nnil_induction (X := X) (P := fun x ↦ ∃ B : Formula α, B.IsNNIL ∧
    (∀ c ∈ B.atoms, c ∈ X.erase a) ∧ ⟦#a⟧ ⊓ x = ⟦#a⟧ ⊓ ⟦B⟧) (hA := hA) (hX := hX)
  · exact ⟨⊥, by simp, by simp, rfl⟩
  · exact ⟨⊤, by simp, by simp, rfl⟩
  · intro b hb
    by_cases h : b = a
    · exact ⟨⊤, by simp, by simp, by
        rw [h, ← LindenbaumAlgebra.top_def, inf_idem, inf_top_eq]⟩
    · exact ⟨#b, by simp, by simp_all, rfl⟩
  · rintro x y ⟨B, hB, hBX, hx⟩ ⟨C, hC, hCX, hy⟩
    exact ⟨B ⋏ C, ⟨hB, hC⟩, by grind, by
      rw [← LindenbaumAlgebra.inf_def, inf_inf_distrib_left, hx, hy, ← inf_inf_distrib_left]⟩
  · rintro x y ⟨B, hB, hBX, hx⟩ ⟨C, hC, hCX, hy⟩
    exact ⟨B ⋎ C, ⟨hB, hC⟩, by grind, by
      rw [← LindenbaumAlgebra.sup_def, inf_sup_left, hx, hy, ← inf_sup_left]⟩
  · rintro b hb C - - ⟨B, hB, hBX, hx⟩
    by_cases h : b = a
    · exact ⟨B, hB, hBX, by rw [h, inf_himp_self, hx]⟩
    · use #b 🡒 B
      and_intros
      · trivial
      · exact hB
      · simpa [or_imp, forall_and, h, hb] using hBX
      · have h₁ {x y z : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)} (w) (h : x ⊓ y = x ⊓ z) :
            x ⊓ (w ⇨ y) ≤ x ⊓ (w ⇨ z) := by
          apply le_inf inf_le_left
          rw [le_himp_iff, inf_assoc, himp_inf_self, ← inf_assoc, h]
          exact inf_le_left.trans inf_le_right
        rw [← LindenbaumAlgebra.himp_def]
        exact (h₁ _ hx).antisymm (h₁ _ hx.symm)

lemma provable_or_exists_nnil_impDepth_le_card (A : Formula.NNIL α)
    (hX : ∀ a ∈ A.val.atoms, a ∈ X) :
    𝐈𝐧𝐭 ⊢ A.val ∨ ∃ B : Formula.NNIL α, (∀ a ∈ B.val.atoms, a ∈ X) ∧ B.val.impDepth ≤ X.card ∧
      𝐈𝐧𝐭 ⊢ A.val 🡘 B.val := by
  classical
  obtain ⟨A, hA⟩ := A
  suffices h : (⟦A⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) = ⊤ ∨ ∃ B : Formula α, B.IsNNIL ∧
      (∀ a ∈ B.atoms, a ∈ X) ∧ B.impDepth ≤ X.card ∧
        (⟦A⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) = ⟦B⟧ by
    rcases h with h | ⟨B, hB, hBX, hBd, h⟩
    · exact .inl <| LindenbaumAlgebra.provable_iff_eq_top.mpr h
    · exact .inr ⟨⟨B, hB⟩, hBX, hBd, (LindenbaumAlgebra.of_eq_of _).mp h⟩
  induction X using Finset.strongInduction generalizing A with
  | H X ih =>
    apply nnil_induction (X := X) (P := fun x ↦ x = ⊤ ∨ ∃ B : Formula α, B.IsNNIL ∧
      (∀ a ∈ B.atoms, a ∈ X) ∧ B.impDepth ≤ X.card ∧ x = ⟦B⟧) (hA := hA) (hX := hX)
    · right
      exact ⟨⊥, by simp, by simp, by simp, rfl⟩
    · left
      rfl
    · intro a ha
      right
      exact ⟨#a, by simp, by simpa using ha, by simp, rfl⟩
    · rintro x y (rfl | ⟨B, hB, hBX, hBd, rfl⟩) (rfl | ⟨C, hC, hCX, hCd, rfl⟩)
      · simp
      · right
        exact ⟨C, hC, hCX, hCd, by simp⟩
      · right
        exact ⟨B, hB, hBX, hBd, by simp⟩
      · right
        exact ⟨B ⋏ C, ⟨hB, hC⟩, by grind, by grind, rfl⟩
    · rintro x y (rfl | ⟨B, hB, hBX, hBd, rfl⟩) (rfl | ⟨C, hC, hCX, hCd, rfl⟩)
      · simp
      · simp
      · simp
      · right
        exact ⟨B ⋎ C, ⟨hB, hC⟩, by grind, by simp_all, rfl⟩
    · intro a ha C hC hCX _
      obtain ⟨B, hB, hBX, h₁⟩ := exists_nnil_erase a hC hCX
      have h₂ : (⟦#a⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) ⇨ ⟦C⟧ = ⟦#a⟧ ⇨ ⟦B⟧ := by
        have h (x y : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) : x ⇨ y = x ⇨ x ⊓ y := by
          rw [himp_inf_distrib, himp_self, top_inf_eq]
        rw [h, h₁, ← h]
      rw [h₂]
      rcases ih _ (Finset.erase_ssubset ha) B hB hBX with h | ⟨D, hD, hDX, hDd, h⟩
      · left
        simp [h]
      · right
        have h₃ := Finset.card_erase_add_one ha
        rw [h]
        use #a 🡒 D
        and_intros
        · trivial
        · exact hD
        · have h₄ := fun c hc ↦ Finset.mem_of_mem_erase (hDX c hc)
          simpa [or_imp, forall_and, ha] using h₄
        · grind
        · rfl

/-- An `NNIL` formula with atoms in `X` is equivalent to an `NNIL` formula with atoms in `X` and
implication depth at most `X.card`, or at most `1` if `X` is empty.

- [Moj25v3]
-/
theorem exists_nnil_impDepth_le_card (A : Formula.NNIL α) (hX : ∀ a ∈ A.val.atoms, a ∈ X) :
    ∃ B : Formula.NNIL α, (∀ a ∈ B.val.atoms, a ∈ X) ∧ B.val.impDepth ≤ max 1 X.card ∧
      𝐈𝐧𝐭 ⊢ A.val 🡘 B.val := by
  rcases provable_or_exists_nnil_impDepth_le_card A hX with h | ⟨B, hBX, hB, h⟩
  · exact ⟨⟨⊤, by simp⟩, by simp, by simp, E_intro (by simp) (C_of_conseq h)⟩
  · exact ⟨B, hBX, hB.trans (le_max_right _ _), h⟩

/-- Over finitely many atoms there are, up to equivalence, only finitely many `NNIL` formulas.

- [Moj22]
-/
theorem exists_finset_nnil (X : Finset α) :
    ∃ Δ : Finset (Formula.NNIL α), (∀ B ∈ Δ, ∀ a ∈ B.val.atoms, a ∈ X) ∧
      ∀ A : Formula.NNIL α, (∀ a ∈ A.val.atoms, a ∈ X) → ∃ B ∈ Δ, 𝐈𝐧𝐭 ⊢ A.val 🡘 B.val := by
  have h : ((⟦·⟧ : Formula α → LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) ''
      {A | A.IsNNIL ∧ ∀ a ∈ A.atoms, a ∈ X}).Finite := by
    apply (finite_image_impDepth_le X (max 1 X.card)).subset
    rintro _ ⟨A, ⟨hA, hX⟩, rfl⟩
    obtain ⟨B, hBX, hB, h⟩ := exists_nnil_impDepth_le_card ⟨A, hA⟩ hX
    exact ⟨B, ⟨hBX, hB⟩, ((LindenbaumAlgebra.of_eq_of _).mpr h).symm⟩
  obtain ⟨Δ, h₁, h₂⟩ := exists_finset_of_finite_image h
  use Δ.subtype Formula.IsNNIL
  constructor
  · simpa using fun B hB hBΔ ↦ (h₁ hBΔ).right
  · intro A hX
    obtain ⟨B, hB, h⟩ := h₂ A ⟨A.prop, hX⟩
    exact ⟨⟨B, (h₁ hB).left⟩, by simpa using hB, h⟩

end Logic.Int

end FFL.Propositional

end
