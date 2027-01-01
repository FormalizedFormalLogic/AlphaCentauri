module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.CutElimination
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Bounded

/-!
# The complexity of the formulas in cut-free derivations

In a cut-free derivation on codes no formula has a higher complexity than all formulas of the
derived sequent. By cut elimination, the complexity of the formulas in a derivation from a theory
can therefore be bounded by that of the derived sequent and of the axioms.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable] {T U : Theory L} [T.Presentation 𝚺 1]
  [U.Presentation 𝚺 1]

variable {n p s s' : V}

namespace BoundedDerivable

lemma weakening (hs : IsFormulaSet L s) (hsn : ∀ p ∈ s, formulaComplexity L p ≤ n) (hss : s' ⊆ s)
    (h : BoundedDerivable T n s') : BoundedDerivable T n s :=
  of_step hs hsn (.weakening s' hss h)

lemma cut (h₁ : BoundedDerivable T n (insert p s))
    (h₂ : BoundedDerivable T n (insert (neg L p) s)) : BoundedDerivable T n s :=
  of_step (fun x hx ↦ h₁.isFormulaSet x (by simp [hx]))
    (fun x hx ↦ h₁.formulaComplexity_le x (by simp [hx])) (.cut p h₁ h₂)

/-- Negations of formulas with a derivation of complexity at most `n` can be deleted from a sequent
with such a derivation. -/
lemma of_union {a : V} (h : BoundedDerivable T n (s ∪ a))
    (ha : ∀ p ∈ a, ∃ q, p = neg L q ∧ BoundedProvable T n q) : BoundedDerivable T n s := by
  have h₁ : ∀ k, ∃ b, BoundedDerivable T n (s ∪ b) ∧ ∀ p ∈ b, p ∈ a ∧ k ≤ p := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · definability
    case zero => exact ⟨a, h, by simp⟩
    case succ k ih =>
      obtain ⟨b, hb, h⟩ := ih
      have h₂ {p : V} (hp : p ∈ b) (hpk : p ≠ k) : p ∈ a ∧ k + 1 ≤ p :=
        ⟨(h p hp).1, succ_le_iff_lt.mpr <| lt_of_le_of_ne (h p hp).2 hpk.symm⟩
      by_cases hk : k ∈ b
      · use bitRemove k b
        constructor
        · obtain ⟨q, rfl, hq⟩ := ha k (h k hk).1
          have h₃ : s ∪ bitRemove (neg L q) b ⊆ s ∪ b := by
            intro x hx
            simp only [mem_cup_iff, mem_bitRemove_iff] at hx ⊢
            tauto
          have h₄ : insert (neg L q) (s ∪ bitRemove (neg L q) b) = s ∪ b := mem_ext fun x ↦ by
            simp only [mem_bitInsert_iff, mem_cup_iff, mem_bitRemove_iff]
            grind
          apply BoundedDerivable.cut (p := q) _ (by rwa [h₄])
          apply BoundedDerivable.weakening _ _ (by simp [subset_iff]) hq
          · intro x hx
            rcases mem_bitInsert_iff.mp hx with rfl | hx
            · exact hq.isFormulaSet x (by simp)
            · exact hb.isFormulaSet x (h₃ hx)
          · intro x hx
            rcases mem_bitInsert_iff.mp hx with rfl | hx
            · exact hq.formulaComplexity_le x (by simp)
            · exact hb.formulaComplexity_le x (h₃ hx)
        · intro p hp
          obtain ⟨hpk, hp⟩ := mem_bitRemove_iff.mp hp
          exact h₂ hp hpk
      · exact ⟨b, hb, fun p hp ↦ h₂ hp <| by grind⟩
  obtain ⟨b, hb, h⟩ := h₁ a
  apply hb.weakening (fun p hp ↦ hb.isFormulaSet p (by simp [hp]))
    (fun p hp ↦ hb.formulaComplexity_le p (by simp [hp]))
  intro p hp
  rcases mem_cup_iff.mp hp with hp | hp
  · exact hp
  · exact absurd (lt_of_mem (h p hp).1) (h p hp).2.not_gt

end BoundedDerivable

@[grind →]
lemma BoundedProvable.of_mem_axiomClass (hp : L.IsSentence p) (h : p ∈ T.axiomClass)
    (hn : formulaComplexity L p ≤ n) : BoundedProvable T n p :=
  .of_step (by simpa using hp.isSemiformula) (by simpa) (.axm p (by simp) hp h)

/-- A sequent of formulas of complexity at most `n` that has a cut-free derivation has a derivation
in which every formula has complexity at most `n`. -/
theorem CutFreeDerivable.boundedDerivable (h : CutFreeDerivable T s)
    (hs : ∀ p ∈ s, formulaComplexity L p ≤ n) : BoundedDerivable T n s := by
  obtain ⟨d, rfl, hd⟩ := h
  revert hs
  induction hd using CutFreeDerivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hnp =>
    rw [fstIdx_axL]
    exact fun hn ↦ .of_step hs hn (.axL p hp hnp)
  | hVerumIntro s hs h =>
    rw [fstIdx_verumIntro]
    exact fun hn ↦ .of_step hs hn (.verum h)
  | hAnd s hs p q dp dq h hdp hdq ihp ihq =>
    rw [fstIdx_andIntro]
    intro hn
    rw [hdp.1] at ihp
    rw [hdq.1] at ihq
    have hpq := IsSemiformula.and.mp (hs _ h)
    have h₁ := hn _ h
    rw [formulaComplexity_and hpq.1.isUFormula hpq.2.isUFormula] at h₁
    have h₂ : max (formulaComplexity L p) (formulaComplexity L q) ≤ n := le_self_add.trans h₁
    apply BoundedDerivable.of_step hs hn (.and p q h (ihp _) (ihq _))
    · simpa using ⟨(le_max_left _ _).trans h₂, hn⟩
    · simpa using ⟨(le_max_right _ _).trans h₂, hn⟩
  | hOr s hs p q d h hd ih =>
    rw [fstIdx_orIntro]
    intro hn
    rw [hd.1] at ih
    have hpq := IsSemiformula.or.mp (hs _ h)
    have h₁ := hn _ h
    rw [formulaComplexity_or hpq.1.isUFormula hpq.2.isUFormula] at h₁
    have h₂ : max (formulaComplexity L p) (formulaComplexity L q) ≤ n := le_self_add.trans h₁
    apply BoundedDerivable.of_step hs hn (.or p q h (ih _))
    simpa using ⟨(le_max_left _ _).trans h₂, (le_max_right _ _).trans h₂, hn⟩
  | hAll s hs p d h hd ih =>
    rw [fstIdx_allIntro]
    intro hn
    rw [hd.1] at ih
    have hp : IsSemiformula L 1 p := by simpa using hs _ h
    have h₁ := hn _ h
    rw [formulaComplexity_all hp.isUFormula] at h₁
    apply BoundedDerivable.of_step hs hn (.all p h (ih _))
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · rw [fomulaComplexity_free hp]
      exact le_self_add.trans h₁
    · obtain ⟨y, hy, rfl⟩ := mem_setShift_iff.mp hx
      rw [formulaComplexity_shift (hs y hy).isUFormula]
      exact hn y hy
  | hExs s hs p t d h ht hd ih =>
    rw [fstIdx_exsIntro]
    intro hn
    rw [hd.1] at ih
    have hp : IsSemiformula L 1 p := by simpa using hs _ h
    have h₁ := hn _ h
    rw [formulaComplexity_ex hp.isUFormula] at h₁
    apply BoundedDerivable.of_step hs hn (.exs p t h ht (ih _))
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · rw [fomulaComplexity_substs1 hp ht]
      exact le_self_add.trans h₁
    · exact hn x hx
  | hWk s hs d h _ ih =>
    rw [fstIdx_wkRule]
    exact fun hn ↦ (ih fun p hp ↦ hn p (h hp)).weakening hs hn h
  | hShift s hs d h hd ih =>
    rw [fstIdx_shiftRule]
    intro hn
    apply BoundedDerivable.of_step hs hn (.shift _ h (ih _))
    intro p hp
    rw [← formulaComplexity_shift (hd.isFormulaSet p hp).isUFormula]
    exact hn _ <| h ▸ shift_mem_setShift hp
  | hRoot s hs p w hp hσ hw =>
    rw [fstIdx_axm]
    exact fun hn ↦ .of_step hs hn (.axm p hp hσ <| Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩)

/-- If every axiom of `T` has a derivation from `U` in which every formula has complexity at most
`n`, then so has every sequent derivable from `T` whose formulas have complexity at most `n`. -/
theorem Derivable.boundedDerivable (h : Derivable T s) (hs : ∀ p ∈ s, formulaComplexity L p ≤ n)
    (hT : ∀ p ∈ T.axiomClass, L.IsSentence p → BoundedProvable U n p) :
    BoundedDerivable U n s := by
  obtain ⟨d, rfl, hd⟩ := h
  obtain ⟨c, hcd, hc⟩ := finset_comprehension₁ (Γ := 𝚺)
    (P := fun p ↦ L.IsSentence p ∧ p ∈ T.axiomClass) (by definability) (d + 1)
  have ha {p : V} (hp : p ∈ hfsImage (neg L) c) :
      ∃ q, p = neg L q ∧ L.IsSentence q ∧ q ∈ T.axiomClass := by
    obtain ⟨q, hq, rfl⟩ := mem_hfsImage_iff.mp hp
    exact ⟨q, rfl, (hc q <| lt_exp_iff.mp hcd q hq).mp hq⟩
  set a := hfsImage (neg L) c
  have h₁ : IsFormulaSet L a := by
    intro p hp
    obtain ⟨q, rfl, hq, -⟩ := ha hp
    exact hq.isSemiformula.neg
  have h₂ : Derivable (∅ : Theory L) (fstIdx d ∪ a) := by
    apply Derivation.derivable_union_of_replacement h₁ _ _ hd
    · apply setShift_eq_self
      intro p hp
      obtain ⟨q, rfl, hq, -⟩ := ha hp
      exact (show L.IsSentence (neg L q) by simpa using hq).shift_eq
    · intro p hp hσ hpT
      use p, mem_hfsImage_iff.mpr ⟨p, (hc p <| le_iff_lt_succ.mp hp).mpr ⟨hσ, hpT⟩, rfl⟩
      exact Derivable.em (by simp [hσ.isSemiformula]) p (by simp) (by simp)
  have h₃ : BoundedDerivable U n (fstIdx d ∪ a) := by
    obtain ⟨e, he, h⟩ := h₂.cutFree
    apply CutFreeDerivable.boundedDerivable ⟨e, he, h.of_ss (by simp)⟩
    intro p hp
    rcases mem_cup_iff.mp hp with hp | hp
    · exact hs p hp
    · obtain ⟨q, rfl, hq, hqT⟩ := ha hp
      rw [formulaComplexity_neg hq.isSemiformula.isUFormula]
      exact (hT q hqT hq).formulaComplexity_le q (by simp)
  apply h₃.of_union
  intro p hp
  obtain ⟨q, rfl, hq, hqT⟩ := ha hp
  exact ⟨q, rfl, hT q hqT hq⟩

lemma Provable.boundedProvable (h : Provable T p) (hp : formulaComplexity L p ≤ n)
    (hT : ∀ q ∈ T.axiomClass, L.IsSentence q → BoundedProvable U n q) : BoundedProvable U n p := by
  rw [BoundedProvable, singleton_eq_insert]
  exact h.toDerivable.boundedDerivable (by simpa) hT

end FFL.FirstOrder.Arithmetic.Bootstrapping
