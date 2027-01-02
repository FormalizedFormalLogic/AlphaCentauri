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
implications whose antecedent is an atom. The formulas built in this way have no new atoms. -/
@[elab_as_elim]
theorem NNIL_induction {motive : (A : Formula α) → A.IsNNIL → Prop}
    (congr : ∀ A B (hA : A.IsNNIL) (hB : B.IsNNIL), A.atoms ⊆ B.atoms → 𝐈𝐧𝐭 ⊢ A 🡘 B →
      motive A hA → motive B hB)
    (falsum : motive ⊥ Formula.isNNIL_bot)
    (verum : motive ⊤ Formula.isNNIL_top)
    (atom : ∀ a, motive (#a) Formula.isNNIL_atom)
    (and : ∀ A B (hA : A.IsNNIL) (hB : B.IsNNIL), motive A hA → motive B hB →
      motive (A ⋏ B) ⟨hA, hB⟩)
    (or : ∀ A B (hA : A.IsNNIL) (hB : B.IsNNIL), motive A hA → motive B hB →
      motive (A ⋎ B) ⟨hA, hB⟩)
    (imp : ∀ a (B : Formula α) (hB : B.IsNNIL), motive B hB →
      motive (#a 🡒 B) (Formula.isNNIL_imp.mpr ⟨Formula.impFree_atom, hB⟩))
    (hA : A.IsNNIL) : motive A hA := by
  classical
  have key {B C : Formula α} (hB : B.ImpFree) (hC : C.IsNNIL) (h : motive C hC) :
      motive (B 🡒 C) ⟨hB, hC⟩ := by
    induction B generalizing C with
    | atom a => exact imp a C hC h
    | falsum =>
      apply congr ⊤ _ Formula.isNNIL_top _ (by simp) _ verum
      apply (LindenbaumAlgebra.of_eq_of _).mp
      rw [← LindenbaumAlgebra.himp_def, ← LindenbaumAlgebra.top_def]
      exact (bot_himp _).symm
    | and B₁ B₂ ih₁ ih₂ =>
      apply congr (B₁ 🡒 B₂ 🡒 C) _ ⟨hB.left, hB.right, hC⟩ _ (by simp [add_assoc]) _ <|
        ih₁ hB.left _ <| ih₂ hB.right hC h
      apply (LindenbaumAlgebra.of_eq_of _).mp
      simp only [← LindenbaumAlgebra.himp_def, ← LindenbaumAlgebra.inf_def, himp_himp]
    | or B₁ B₂ ih₁ ih₂ =>
      apply congr ((B₁ 🡒 C) ⋏ (B₂ 🡒 C)) _ ⟨⟨hB.left, hC⟩, hB.right, hC⟩ _
        (by simp +contextual [Multiset.subset_iff, or_imp]) _ <|
        and _ _ _ _ (ih₁ hB.left hC h) (ih₂ hB.right hC h)
      apply (LindenbaumAlgebra.of_eq_of _).mp
      simp only [← LindenbaumAlgebra.himp_def, ← LindenbaumAlgebra.inf_def,
        ← LindenbaumAlgebra.sup_def, sup_himp_distrib]
    | imp => simp at hB
  induction A with
  | atom a => exact atom a
  | falsum => exact falsum
  | and A B ihA ihB => exact and A B _ _ (ihA hA.left) (ihB hA.right)
  | or A B ihA ihB => exact or A B _ _ (ihA hA.left) (ihB hA.right)
  | imp A B _ ihB => exact key hA.left hA.right (ihB hA.right)

/-- Under the assumption `#a`, the atom `a` can be removed from an `NNIL` formula. -/
private lemma exists_NNIL_erase [DecidableEq α] (a : α) (hA : A.IsNNIL)
    (hX : ∀ c ∈ A.atoms, c ∈ X) :
    ∃ B : Formula α, B.IsNNIL ∧ (∀ c ∈ B.atoms, c ∈ X.erase a) ∧
      (⟦#a⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) ⊓ ⟦A⟧ = ⟦#a⟧ ⊓ ⟦B⟧ := by
  induction hA using NNIL_induction with
  | congr A B _ _ hAB h ih =>
    rw [← (LindenbaumAlgebra.of_eq_of _).mpr h]
    exact ih fun c hc ↦ hX c (hAB hc)
  | falsum => exact ⟨⊥, by simp, by simp, rfl⟩
  | verum => exact ⟨⊤, by simp, by simp, rfl⟩
  | atom b =>
    by_cases h : b = a
    · exact ⟨⊤, by simp, by simp, by
        rw [h, ← LindenbaumAlgebra.top_def, inf_idem, inf_top_eq]⟩
    · exact ⟨#b, by simp, by simp_all, rfl⟩
  | and A A' _ _ ih ih' =>
    obtain ⟨B, hB, hBX, hx⟩ := ih fun c hc ↦ hX c (by simp [hc])
    obtain ⟨C, hC, hCX, hy⟩ := ih' fun c hc ↦ hX c (by simp [hc])
    exact ⟨B ⋏ C, ⟨hB, hC⟩, by grind, by
      rw [← LindenbaumAlgebra.inf_def, ← LindenbaumAlgebra.inf_def, inf_inf_distrib_left, hx, hy,
        ← inf_inf_distrib_left]⟩
  | or A A' _ _ ih ih' =>
    obtain ⟨B, hB, hBX, hx⟩ := ih fun c hc ↦ hX c (by simp [hc])
    obtain ⟨C, hC, hCX, hy⟩ := ih' fun c hc ↦ hX c (by simp [hc])
    exact ⟨B ⋎ C, ⟨hB, hC⟩, by grind, by
      rw [← LindenbaumAlgebra.sup_def, ← LindenbaumAlgebra.sup_def, inf_sup_left, hx, hy,
        ← inf_sup_left]⟩
  | imp b C _ ih =>
    obtain ⟨B, hB, hBX, hx⟩ := ih fun c hc ↦ hX c (by simp [hc])
    have hb : b ∈ X := hX b (by simp)
    by_cases h : b = a
    · exact ⟨B, hB, hBX, by rw [h, ← LindenbaumAlgebra.himp_def, inf_himp_self, hx]⟩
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
        rw [← LindenbaumAlgebra.himp_def, ← LindenbaumAlgebra.himp_def]
        exact (h₁ _ hx).antisymm (h₁ _ hx.symm)

/-- An `NNIL` formula with atoms in `X` is equivalent to an `NNIL` formula with atoms in `X` and
implication depth at most `X.card`, or at most `1` if `X` is empty.

- [Moj25v3]
-/
theorem exists_NNIL_impDepth_le_card (A : NNILFormula α) (hX : ∀ a ∈ A.val.atoms, a ∈ X) :
    ∃ B : NNILFormula α, (∀ a ∈ B.val.atoms, a ∈ X) ∧ B.val.impDepth ≤ max 1 X.card ∧
      𝐈𝐧𝐭 ⊢ A.val 🡘 B.val := by
  classical
  obtain ⟨A, hA⟩ := A
  suffices h : (⟦A⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) = ⊤ ∨ ∃ B : Formula α, B.IsNNIL ∧
      (∀ a ∈ B.atoms, a ∈ X) ∧ B.impDepth ≤ X.card ∧
        (⟦A⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) = ⟦B⟧ by
    rcases h with h | ⟨B, hB, hBX, hBd, h⟩
    · exact ⟨⟨⊤, by simp⟩, by simp, by simp, (LindenbaumAlgebra.of_eq_of _).mp h⟩
    · exact ⟨⟨B, hB⟩, hBX, hBd.trans (le_max_right _ _), (LindenbaumAlgebra.of_eq_of _).mp h⟩
  induction X using Finset.strongInduction generalizing A with
  | H X ih =>
    induction hA using NNIL_induction with
    | congr A B _ _ hAB h ih =>
      rw [← (LindenbaumAlgebra.of_eq_of _).mpr h]
      exact ih fun c hc ↦ hX c (hAB hc)
    | falsum =>
      right
      exact ⟨⊥, by simp, by simp, by simp, rfl⟩
    | verum =>
      left
      rfl
    | atom a =>
      right
      exact ⟨#a, by simp, by simpa using hX, by simp, rfl⟩
    | and A A' _ _ ih₁ ih₂ =>
      rw [← LindenbaumAlgebra.inf_def]
      rcases ih₁ fun c hc ↦ hX c (by simp [hc]) with h₁ | ⟨B, hB, hBX, hBd, h₁⟩ <;>
        rcases ih₂ fun c hc ↦ hX c (by simp [hc]) with h₂ | ⟨C, hC, hCX, hCd, h₂⟩ <;>
        rw [h₁, h₂]
      · simp
      · right
        exact ⟨C, hC, hCX, hCd, by simp⟩
      · right
        exact ⟨B, hB, hBX, hBd, by simp⟩
      · right
        exact ⟨B ⋏ C, ⟨hB, hC⟩, by grind, by grind, rfl⟩
    | or A A' _ _ ih₁ ih₂ =>
      rw [← LindenbaumAlgebra.sup_def]
      rcases ih₁ fun c hc ↦ hX c (by simp [hc]) with h₁ | ⟨B, hB, hBX, hBd, h₁⟩ <;>
        rcases ih₂ fun c hc ↦ hX c (by simp [hc]) with h₂ | ⟨C, hC, hCX, hCd, h₂⟩ <;>
        rw [h₁, h₂]
      · simp
      · simp
      · simp
      · right
        exact ⟨B ⋎ C, ⟨hB, hC⟩, by grind, by simp_all, rfl⟩
    | imp a C hC =>
      have ha : a ∈ X := hX a (by simp)
      obtain ⟨B, hB, hBX, h₁⟩ := exists_NNIL_erase a hC fun c hc ↦ hX c (by simp [hc])
      have h₂ : (⟦#a⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) ⇨ ⟦C⟧ = ⟦#a⟧ ⇨ ⟦B⟧ := by
        have h (x y : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) : x ⇨ y = x ⇨ x ⊓ y := by
          rw [himp_inf_distrib, himp_self, top_inf_eq]
        rw [h, h₁, ← h]
      rw [← LindenbaumAlgebra.himp_def, h₂]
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

/-- Over finitely many atoms there are, up to equivalence, only finitely many `NNIL` formulas.

- [Moj22]
-/
theorem exists_finset_NNIL (X : Finset α) :
    ∃ Δ : Finset (NNILFormula α), (∀ B ∈ Δ, ∀ a ∈ B.val.atoms, a ∈ X) ∧
      ∀ A : NNILFormula α, (∀ a ∈ A.val.atoms, a ∈ X) → ∃ B ∈ Δ, 𝐈𝐧𝐭 ⊢ A.val 🡘 B.val := by
  have h : ((⟦·⟧ : Formula α → LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) ''
      {A | A.IsNNIL ∧ ∀ a ∈ A.atoms, a ∈ X}).Finite := by
    apply (finite_image_impDepth_le X (max 1 X.card)).subset
    rintro _ ⟨A, ⟨hA, hX⟩, rfl⟩
    obtain ⟨B, hBX, hB, h⟩ := exists_NNIL_impDepth_le_card ⟨A, hA⟩ hX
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
