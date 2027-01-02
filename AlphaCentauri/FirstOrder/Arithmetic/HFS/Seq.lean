module

public import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-!
# Coded sequences in models of `𝗜𝚺₁`

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {i s t x : V}

lemma Seq.znth_seqCons_of_lt (hs : Seq s) (hi : i < lh s) : znth (s ⁀' x) i = znth s i :=
  (hs.seqCons x).znth_eq_of_mem <| subset_seqCons s x <| hs.znth hi

lemma Seq.znth_seqCons_lh (hs : Seq s) : znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem <| mem_seqCons s x

lemma Seq.seqCons_eq_add (hs : Seq s) (x : V) : s ⁀' x = s + Exp.exp ⟪lh s, x⟫ := by
  simp [seqCons, insert_eq, bitInsert, hs]

/-- - [HP98] -/
@[simp]
theorem lh_le_self (s : V) : lh s ≤ s := by
  by_cases hs : Seq s
  · refine seq_induction 𝚺 (P := fun s ↦ lh s ≤ s) (by definability) (by simp) ?_ hs
    intro s x hs ih
    calc lh (s ⁀' x) = lh s + 1 := hs.lh_seqCons x
      _ ≤ s + 1 := by gcongr
      _ ≤ s ⁀' x := succ_le_iff_lt.mpr <| hs.lt_seqCons x
  · simp [lh_prop_of_not_seq hs]

/-- The code of a sequence is monotone in its length and in its entries.
- [HP98] -/
theorem Seq.le_of_znth_le (hs : Seq s) (hlh : lh s ≤ lh t) (h : ∀ i < lh s, znth s i ≤ znth t i) :
    s ≤ t := by
  by_cases ht : Seq t
  · suffices ∀ s, Seq s → lh s ≤ lh t → (∀ i < lh s, znth s i ≤ znth t i) → s ≤ t from
      this s hs hlh h
    refine seq_induction 𝚷 (P := fun t ↦ ∀ s, Seq s → lh s ≤ lh t →
      (∀ i < lh s, znth s i ≤ znth t i) → s ≤ t) (by definability) ?_ ?_ ht
    · intro s hs hlh _
      simp [hs.isempty_of_lh_eq_zero (by simpa using hlh)]
    · intro t y ht ih s hs hlh h
      rw [ht.lh_seqCons] at hlh
      rcases hlh.lt_or_eq with hlt | heq
      · have h₁ : lh s ≤ lh t := lt_succ_iff_le.mp hlt
        have h₂ : ∀ i < lh s, znth s i ≤ znth t i := by
          intro i hi
          simpa [ht.znth_seqCons_of_lt (hi.trans_le h₁)] using h i hi
        exact (ih s hs h₁ h₂).trans (ht.lt_seqCons y).le
      · obtain rfl | ⟨x, s, hs', rfl⟩ := hs.cases
        · simp [emptyset_def]
        replace heq : lh s = lh t := by simpa [hs'] using heq
        have h₁ : ∀ i < lh s, znth s i ≤ znth t i := by
          intro i hi
          simpa [hs'.znth_seqCons_of_lt hi, ht.znth_seqCons_of_lt (heq ▸ hi)] using
            h i (by simpa [hs'] using hi.le)
        have h₂ : x ≤ y := by
          simpa [hs'.znth_seqCons_lh, heq ▸ ht.znth_seqCons_lh] using h (lh s) (by simp [hs'])
        rw [hs'.seqCons_eq_add, ht.seqCons_eq_add, heq]
        exact add_le_add (ih s hs' heq.le h₁) <|
          exp_monotone_le.mpr <| pair_le_pair_right (lh t) h₂
  · simp [hs.isempty_of_lh_eq_zero (by simpa [lh_prop_of_not_seq ht] using hlh), emptyset_def]

/-- Arbitrarily large numbers are not coded sequences.
- [HP98] -/
theorem exists_not_seq (a : V) : ∃ s, a < s ∧ ¬Seq s := by
  use {⟪a + 1, 0⟫}
  and_intros
  · exact lt_of_lt_of_le (by simp) <| (le_pair_left (a + 1) 0).trans (lt_of_mem (by simp)).le
  · intro h
    have h₁ : a + 1 < lh {⟪a + 1, 0⟫} := h.lt_lh_of_mem (x := 0) (by simp)
    obtain ⟨y, hy⟩ := h.exists <| pos_of_gt h₁
    simp at hy

end FFL.FirstOrder.Arithmetic
