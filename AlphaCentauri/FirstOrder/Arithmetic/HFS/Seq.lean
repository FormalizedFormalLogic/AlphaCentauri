module

public import Foundation.FirstOrder.Arithmetic.HFS.PRF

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

/-! ## The product of a sequence -/

namespace SeqProdBelow

def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y = 1”
  succ := .mkSigma “y ih n s. ∃ x, !znthDef x s n ∧ y = ih * x”

noncomputable def construction : PR.Construction V blueprint where
  zero _ := 1
  succ v n ih := ih * znth (v 0) n
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

end SeqProdBelow

open SeqProdBelow

/-- The product of the first `n` entries of the coded sequence `s`. -/
noncomputable def seqProdBelow (s n : V) : V := construction.result ![s] n

@[simp]
lemma seqProdBelow_zero (s : V) : seqProdBelow s 0 = 1 := by
  simp [seqProdBelow, construction]

lemma seqProdBelow_succ (s n : V) : seqProdBelow s (n + 1) = seqProdBelow s n * znth s n := by
  simp [seqProdBelow, construction]

/-- The product of the entries of the coded sequence `s`.
- [HP98] -/
noncomputable def seqProd (s : V) : V := seqProdBelow s (lh s)

def seqProdBelowDef : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance seqProdBelow_defined : 𝚺ᴬ₁-Function₂ (seqProdBelow : V → V → V) via seqProdBelowDef :=
  .mk fun v ↦ by simp [construction.result_defined_iff, seqProdBelowDef]; rfl

instance seqProdBelow_definable : 𝚺ᴬ₁-Function₂ (seqProdBelow : V → V → V) :=
  seqProdBelow_defined.to_definable

instance seqProdBelow_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (seqProdBelow : V → V → V) :=
  seqProdBelow_definable.of_sigmaOne

def seqProdDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y s. ∃ l, !lhDef l s ∧ !seqProdBelowDef y s l”

instance seqProd_defined : 𝚺ᴬ₁-Function₁ (seqProd : V → V) via seqProdDef := .mk fun v ↦ by
  simp [seqProdDef, seqProd]

instance seqProd_definable : 𝚺ᴬ₁-Function₁ (seqProd : V → V) := seqProd_defined.to_definable

instance seqProd_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (seqProd : V → V) :=
  seqProd_definable.of_sigmaOne

lemma seqProd_of_not_seq (hs : ¬Seq s) : seqProd s = 1 := by
  simp [seqProd, lh_prop_of_not_seq hs]

@[simp]
lemma seqProd_empty : seqProd (∅ : V) = 1 := by
  simp [seqProd]

lemma Seq.seqProd_seqCons (hs : Seq s) (x : V) : seqProd (s ⁀' x) = seqProd s * x := by
  have h : ∀ n ≤ lh s, seqProdBelow (s ⁀' x) n = seqProdBelow s n := by
    intro n
    induction n using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ n ih =>
      intro hn
      replace hn : n < lh s := succ_le_iff_lt.mp hn
      rw [seqProdBelow_succ, seqProdBelow_succ, ih hn.le, hs.znth_seqCons_of_lt hn]
  rw [seqProd, hs.lh_seqCons, seqProdBelow_succ, h _ le_rfl, hs.znth_seqCons_lh, seqProd]

lemma znth_dvd_seqProd (hi : i < lh s) : znth s i ∣ seqProd s := by
  suffices ∀ n, i < n → znth s i ∣ seqProdBelow s n from this _ hi
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    intro hi
    rw [seqProdBelow_succ]
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
    · exact (ih hi).mul_right _
    · exact dvd_mul_left _ _

end FFL.FirstOrder.Arithmetic
