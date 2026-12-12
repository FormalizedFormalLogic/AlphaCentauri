module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.EmbeddingProperness

/-!
# Local correctness of proper pre-proofs
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

variable {j k m n p q A : V}

/-! ## Inversions -/

private lemma isLocallyCorrectAt_of_inversion {o : V} (hq : IsLocallyCorrectAt q n)
    (hrule : lastRule p = if lastRule q = o then RuleTag.accumulation j else lastRule q)
    (ho₀ : o ≠ RuleTag.axiomLeaf) (ho₅ : fstIdx o ≠ 5)
    (hown : lastRule q = o → endSequent (premise p j) ⊆ endSequent p)
    (hE : endSequent q ⊆ insert A (endSequent p))
    (hP : ∀ i, ∀ x ∈ endSequent (premise p i),
      x ∈ endSequent p ∨ x ∈ endSequent (premise q i) ∧ x ≠ A)
    (hA : lastRule q ≠ o → lastRule q ≠ RuleTag.disjunction A ∧
      lastRule q ≠ RuleTag.conjunction A ∧ (∀ m, lastRule q ≠ RuleTag.existential m A) ∧
      lastRule q ≠ RuleTag.universal A)
    (hax : IsAxiom (endSequent q) → IsAxiom (endSequent p))
    (hs : lastStep p = lastStep q) (hα : ordinalTag p = ordinalTag q)
    (hπ : ordinalTag (premise p n) = ordinalTag (premise q n))
    (hc : cutRank p = cutRank q) (hcπ : cutRank (premise p n) = cutRank (premise q n))
    (ha : accumulationRank p = accumulationRank q)
    (haπ : accumulationRank (premise p n) = accumulationRank (premise q n))
    (hb : natBound (endSequent q) ≤ natBound (endSequent p)) : IsLocallyCorrectAt p n := by
  obtain ⟨⟨hc₁, hc₂⟩, hacc, hstep, hend⟩ := hq
  have h₀ : lastRule p = RuleTag.axiomLeaf ↔ lastRule q = RuleTag.axiomLeaf := by
    rw [hrule]
    split_ifs with h
    · exact iff_of_false (by simp [RuleTag.accumulation, RuleTag.axiomLeaf]) (by rwa [h])
    · rfl
  have h₅ : fstIdx (lastRule p) = 5 ↔ fstIdx (lastRule q) = 5 := by
    rw [hrule]
    split_ifs with h
    · simp [h, ho₅]
    · rfl
  have hcr : RuleTag.cutRank (lastRule p) ≤ cutRank p := by
    rw [hrule, hc]
    split_ifs
    · simp [RuleTag.cutRank_of_ne]
    · exact hc₁
  have hE' : IsEndCorrectAt p n := by
    by_cases hown' : lastRule q = o
    · rw [ite_eq_left hown'] at hrule
      exact isEndCorrectAt_of_lastRule_eq_accumulation hrule (hown hown') n
    · rw [ite_eq_right hown'] at hrule
      exact hend.of_subset_insert hrule hE hP (hA hown') hax hb
  exact ⟨⟨hcr, by rwa [hcπ, hc]⟩, by rwa [IsAccumulationCorrectAt, haπ, ha],
    hstep.of_eq h₀ h₅ hs hα hπ (stepBase_mono ha.ge hb), hE'⟩

private lemma not_natNotMem_of_isUFormula (hA : IsUFormula ℒₒᵣ A) (x : V) : A ≠ natNotMem x := by
  rintro rfl
  exact natNotMem_not_isUFormula x hA

private lemma subset_insert_bitRemove (Γ : V) : Γ ⊆ insert A (bitRemove A Γ) := by
  intro x hx
  rcases eq_or_ne x A with (rfl | hne)
  · simp
  · simp [hx, hne, mem_bitRemove_iff]

lemma IsEndCorrectAt.shape_of_disjunction (h : IsEndCorrectAt q n)
    (e : lastRule q = RuleTag.disjunction A) : ∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋎ A₁ :=
  (h.2.2.1 A (by rw [e, RuleTag.disjunction]; exact lt_adjoin' _ _) e).1

lemma IsEndCorrectAt.shape_of_conjunction (h : IsEndCorrectAt q n)
    (e : lastRule q = RuleTag.conjunction A) : ∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋏ A₁ :=
  (h.2.2.2.1 A (by rw [e, RuleTag.conjunction]; exact lt_adjoin' _ _) e).1

lemma IsEndCorrectAt.of_existential (h : IsEndCorrectAt q n)
    (e : lastRule q = RuleTag.existential m A) :
    (∃ B < A, A = ^∃ B) ∧ A ∈ endSequent q ∧
      endSequent (premise q 0) ⊆ insert (natMem m) (endSequent q) ∧
      endSequent (premise q 1) ⊆ insert (allInstance A m) (endSequent q) := by
  have hm : m < lastRule q := by
    rw [e, RuleTag.existential]
    exact lt_of_le_of_lt (le_pair_left _ _) (lt_adjoin' _ _)
  have hA : A < lastRule q := by
    rw [e, RuleTag.existential]
    exact lt_of_le_of_lt (le_pair_right _ _) (lt_adjoin' _ _)
  exact h.2.2.2.2.2.1 m hm A hA e

lemma IsEndCorrectAt.shape_of_existential (h : IsEndCorrectAt q n)
    (e : lastRule q = RuleTag.existential m A) : ∃ B < A, A = ^∃ B :=
  (h.of_existential e).1

lemma IsEndCorrectAt.shape_of_universal (h : IsEndCorrectAt q n)
    (e : lastRule q = RuleTag.universal A) : ∃ B < A, A = ^∀ B :=
  (h.2.2.2.2.2.2.1 A (by rw [e, RuleTag.universal]; exact lt_adjoin' _ _) e).1

lemma IsEndCorrectAt.of_induction {Q v : V} (h : IsEndCorrectAt q n)
    (e : lastRule q = RuleTag.induction Q v) :
    (ℒₒᵣ).IsSemisentence 1 Q ∧ (∃ i ≤ 1, IsSigmaPrenex i Q) ∧ v ≤ natBound (endSequent q) ∧
      (n = 0 → endSequent (premise q n) ⊆ insert (inductionInstance Q 0) (endSequent q)) ∧
      (0 < n → n ≤ v → endSequent (premise q n) ⊆
        insert (complement (inductionInstance Q (n - 1)))
          (insert (inductionInstance Q n) (endSequent q))) ∧
      (v < n → endSequent (premise q n) ⊆
        insert (complement (inductionInstance Q v)) (endSequent q)) := by
  have hQ : Q < lastRule q := by
    rw [e, RuleTag.induction]
    exact lt_of_le_of_lt (le_pair_left _ _) (lt_adjoin' _ _)
  have hv : v < lastRule q := by
    rw [e, RuleTag.induction]
    exact lt_of_le_of_lt (le_pair_right _ _) (lt_adjoin' _ _)
  exact h.2.2.2.2.2.2.2 Q hQ v hv e

lemma isProper_premise_and_isLocallyCorrectAt_inversionAll (h : IsProper (inversionAll A m q))
    (ih : ∀ n, IsProper (premise q n) ∧ IsLocallyCorrectAt q n) (n : V) :
    IsProper (premise (inversionAll A m q) n) ∧ IsLocallyCorrectAt (inversionAll A m q) n := by
  obtain ⟨hs, ⟨B, hBA, rfl⟩, -⟩ := isProper_inversionAll.mp h
  have hu : IsUFormula ℒₒᵣ (^∀ B) := hs.isSemiformula.isUFormula
  have hE : endSequent q ⊆ insert (^∀ B) (endSequent (inversionAll (^∀ B) m q)) := by
    intro x hx
    rcases eq_or_ne x (^∀ B) with (rfl | hne)
    · simp
    · simp [hx, hne, mem_bitRemove_iff]
  rw [premise_inversionAll, isProper_inversionAll]
  use ⟨hs, ⟨B, hBA, rfl⟩, (ih n).1⟩
  apply isLocallyCorrectAt_of_inversion (ih n).2 (lastRule_inversionAll _ _ _)
    (o := RuleTag.universal (^∀ B)) (by simp [RuleTag.universal, RuleTag.axiomLeaf]) (by simp)
    (hE := hE)
  · intro hr x hx
    obtain ⟨-, -, -, -, -, -, h₇, -⟩ := (ih m).2.2.2.2
    obtain ⟨-, -, -, hsub⟩ := h₇ _ (by rw [hr, RuleTag.universal]; exact lt_adjoin' _ _) hr
    simp only [premise_inversionAll, endSequent_inversionAll, mem_bitInsert_iff,
      mem_bitRemove_iff] at hx ⊢
    rcases hx with (rfl | rfl | ⟨hxA, hx⟩)
    · simp
    · simp
    · rcases mem_bitInsert_iff.mp (hsub hx) with (rfl | hx)
      · simp
      rcases mem_bitInsert_iff.mp hx with (rfl | hx)
      · simp
      · simp [hx, hxA]
  · intro i x hx
    simp only [premise_inversionAll, endSequent_inversionAll, mem_bitInsert_iff,
      mem_bitRemove_iff] at hx
    rcases hx with (rfl | rfl | ⟨hxA, hx⟩)
    · left
      simp
    · left
      simp
    · exact Or.inr ⟨hx, hxA⟩
  · intro hr
    have hq := (ih 0).2.2.2.2
    and_intros
    · intro e
      obtain ⟨A₀, -, A₁, -, e⟩ := hq.shape_of_disjunction e
      simp [qqAll, qqOr] at e
    · intro e
      obtain ⟨A₀, -, A₁, -, e⟩ := hq.shape_of_conjunction e
      simp [qqAll, qqAnd] at e
    · intro m' e
      obtain ⟨B', -, e⟩ := hq.shape_of_existential e
      simp [qqAll, qqExs] at e
    · exact hr
  · intro hax
    apply IsAxiom.of_insert (hax.mono hE) hu
    intro hb ht
    obtain ⟨hb', ht'⟩ := boundedTrue_allInstance hs hb ht m
    exact Or.inl ⟨_, by simp, hb', ht'⟩
  · simp
  · simp
  · simp
  · simp [cutRank_inversionAll]
  · simp [cutRank_inversionAll]
  · simp
  · simp
  · exact (natBound_mono hE).trans (natBound_insert_of_ne (not_natNotMem_of_isUFormula hu) _).le

lemma isProper_premise_and_isLocallyCorrectAt_inversionAnd (h : IsProper (inversionAnd A j q))
    (ih : ∀ n, IsProper (premise q n) ∧ IsLocallyCorrectAt q n) (n : V) :
    IsProper (premise (inversionAnd A j q) n) ∧ IsLocallyCorrectAt (inversionAnd A j q) n := by
  obtain ⟨hj, hs, ⟨A₀, hA₀, A₁, hA₁, rfl⟩, -⟩ := isProper_inversionAnd.mp h
  have hu : IsUFormula ℒₒᵣ (A₀ ^⋏ A₁) := hs.isSemiformula.isUFormula
  have hE : endSequent q ⊆ insert (A₀ ^⋏ A₁) (endSequent (inversionAnd (A₀ ^⋏ A₁) j q)) := by
    intro x hx
    rcases eq_or_ne x (A₀ ^⋏ A₁) with (rfl | hne)
    · simp
    · simp [hx, hne, mem_bitRemove_iff]
  rw [premise_inversionAnd, isProper_inversionAnd]
  use ⟨hj, hs, ⟨A₀, hA₀, A₁, hA₁, rfl⟩, (ih n).1⟩
  apply isLocallyCorrectAt_of_inversion (ih n).2 (lastRule_inversionAnd _ _ _)
    (o := RuleTag.conjunction (A₀ ^⋏ A₁)) (by simp [RuleTag.conjunction, RuleTag.axiomLeaf])
    (by simp) (hE := hE)
  · intro hr x hx
    obtain ⟨-, -, -, h₄, -⟩ := (ih j).2.2.2.2
    obtain ⟨-, -, hsub₀, hsub₁⟩ := h₄ _ (by rw [hr, RuleTag.conjunction]; exact lt_adjoin' _ _) hr
    have hsub : endSequent (premise q j) ⊆
        insert (if j = 0 then A₀ else A₁) (endSequent q) := by
      by_cases hj₀ : j = 0
      · subst hj₀
        simpa using hsub₀
      · obtain rfl : j = 1 := le_antisymm hj (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hj₀))
        simpa using hsub₁
    simp only [premise_inversionAnd, endSequent_inversionAnd_qqAnd, mem_bitInsert_iff,
      mem_bitRemove_iff] at hx ⊢
    rcases hx with (rfl | ⟨hxA, hx⟩)
    · simp
    · rcases mem_bitInsert_iff.mp (hsub hx) with (rfl | hx)
      · simp
      · simp [hx, hxA]
  · intro i x hx
    simp only [premise_inversionAnd, endSequent_inversionAnd_qqAnd, mem_bitInsert_iff,
      mem_bitRemove_iff] at hx
    rcases hx with (rfl | ⟨hxA, hx⟩)
    · left
      simp
    · exact Or.inr ⟨hx, hxA⟩
  · intro hr
    have hq := (ih 0).2.2.2.2
    and_intros
    · intro e
      obtain ⟨B₀, -, B₁, -, e⟩ := hq.shape_of_disjunction e
      simp [qqAnd, qqOr] at e
    · exact hr
    · intro m' e
      obtain ⟨B', -, e⟩ := hq.shape_of_existential e
      simp [qqAnd, qqExs] at e
    · intro e
      obtain ⟨B', -, e⟩ := hq.shape_of_universal e
      simp [qqAnd, qqAll] at e
  · intro hax
    apply IsAxiom.of_insert (hax.mono hE) hu
    intro hb ht
    have hb' := IsBounded.and_iff.mp hb
    have ht' := BoundedSatisfied.and_iff.mp ht
    by_cases hj₀ : j = 0
    · exact Or.inl ⟨A₀, by simp [hj₀], hb'.1, ht'.1⟩
    · exact Or.inl ⟨A₁, by simp [hj₀], hb'.2, ht'.2⟩
  · simp
  · simp
  · simp
  · simp [cutRank_inversionAnd]
  · simp [cutRank_inversionAnd]
  · simp
  · simp
  · exact (natBound_mono hE).trans (natBound_insert_of_ne (not_natNotMem_of_isUFormula hu) _).le

lemma isProper_premise_and_isLocallyCorrectAt_inversionOr (h : IsProper (inversionOr A q))
    (ih : ∀ n, IsProper (premise q n) ∧ IsLocallyCorrectAt q n) (n : V) :
    IsProper (premise (inversionOr A q) n) ∧ IsLocallyCorrectAt (inversionOr A q) n := by
  obtain ⟨hs, ⟨A₀, hA₀, A₁, hA₁, rfl⟩, -⟩ := isProper_inversionOr.mp h
  have hu : IsUFormula ℒₒᵣ (A₀ ^⋎ A₁) := hs.isSemiformula.isUFormula
  have hE : endSequent q ⊆ insert (A₀ ^⋎ A₁) (endSequent (inversionOr (A₀ ^⋎ A₁) q)) := by
    intro x hx
    rcases eq_or_ne x (A₀ ^⋎ A₁) with (rfl | hne)
    · simp
    · simp [hx, hne, mem_bitRemove_iff]
  rw [premise_inversionOr, isProper_inversionOr]
  use ⟨hs, ⟨A₀, hA₀, A₁, hA₁, rfl⟩, (ih n).1⟩
  apply isLocallyCorrectAt_of_inversion (ih n).2 (lastRule_inversionOr _ _)
    (o := RuleTag.disjunction (A₀ ^⋎ A₁)) (by simp [RuleTag.disjunction, RuleTag.axiomLeaf])
    (by simp) (hE := hE)
  · intro hr x hx
    obtain ⟨-, -, h₃, -⟩ := (ih 0).2.2.2.2
    obtain ⟨-, -, hsub⟩ := h₃ _ (by rw [hr, RuleTag.disjunction]; exact lt_adjoin' _ _) hr
    simp only [sndIdx_qqOr, pi₁_pair, pi₂_pair] at hsub
    simp only [premise_inversionOr, endSequent_inversionOr_qqOr, mem_bitInsert_iff,
      mem_bitRemove_iff] at hx ⊢
    rcases hx with (rfl | rfl | ⟨hxA, hx⟩)
    · simp
    · simp
    · rcases mem_bitInsert_iff.mp (hsub hx) with (rfl | hx)
      · simp
      rcases mem_bitInsert_iff.mp hx with (rfl | hx)
      · simp
      · simp [hx, hxA]
  · intro i x hx
    simp only [premise_inversionOr, endSequent_inversionOr_qqOr, mem_bitInsert_iff,
      mem_bitRemove_iff] at hx
    rcases hx with (rfl | rfl | ⟨hxA, hx⟩)
    · left
      simp
    · left
      simp
    · exact Or.inr ⟨hx, hxA⟩
  · intro hr
    have hq := (ih 0).2.2.2.2
    and_intros
    · exact hr
    · intro e
      obtain ⟨B₀, -, B₁, -, e⟩ := hq.shape_of_conjunction e
      simp [qqAnd, qqOr] at e
    · intro m' e
      obtain ⟨B', -, e⟩ := hq.shape_of_existential e
      simp [qqOr, qqExs] at e
    · intro e
      obtain ⟨B', -, e⟩ := hq.shape_of_universal e
      simp [qqOr, qqAll] at e
  · intro hax
    apply IsAxiom.of_insert (hax.mono hE) hu
    intro hb ht
    obtain ⟨hb₀, hb₁⟩ := IsBounded.or_iff.mp hb
    obtain ⟨hu₀, hu₁⟩ := IsUFormula.or.mp hu
    rcases (BoundedSatisfied.or_iff hb₀ hu₀ hb₁ hu₁).mp ht with (ht | ht)
    · exact Or.inl ⟨A₀, by simp, hb₀, ht⟩
    · exact Or.inl ⟨A₁, by simp, hb₁, ht⟩
  · simp
  · simp
  · simp
  · simp [cutRank_inversionOr]
  · simp [cutRank_inversionOr]
  · simp
  · simp
  · exact (natBound_mono hE).trans (natBound_insert_of_ne (not_natNotMem_of_isUFormula hu) _).le

lemma isProper_premise_and_isLocallyCorrectAt_inductionRule {Q v : V}
    (h : IsProper (inductionRule Q v q)) (n : V) :
    IsProper (premise (inductionRule Q v q) n) ∧ IsLocallyCorrectAt (inductionRule Q v q) n := by
  obtain ⟨⟨hQ, hQk, hα⟩, hq⟩ := isProper_inductionRule.mp h
  have hB (i : V) : allInstance (inductionAxiomInstance Q v) i = inductionInstance Q 0 ^⋏
      ((neg ℒₒᵣ (inductionInstance Q i) ^⋎ inductionInstance Q (i + 1)) ^⋏
        neg ℒₒᵣ (inductionInstance Q v)) :=
    allInstance_allInstance_nf_neg_prenexInductionAxiom hQ.isSemiformula v i
  have hBa : ∃ B' < inductionAxiomInstance Q v, inductionAxiomInstance Q v = ^∀ B' := by
    rw [inductionAxiomInstance, allInstance_nf_neg_prenexInductionAxiom hQ.isSemiformula]
    exact ⟨_, lt_forall _, rfl⟩
  have hBs := isSentence_inductionAxiomInstance hQ v
  have hK (i : V) : IsUFormula ℒₒᵣ (inductionInstance Q i) :=
    (hQ.substs1_numeral i).nf.isSemiformula.isUFormula
  have hP : IsProper (premise (inductionRule Q v q) n) ∧
      ordinalTag (premise (inductionRule Q v q) n) = addTerm (ordinalTag q) 0 1 ∧
      cutRank (premise (inductionRule Q v q) n) ≤ cutRank q ∧
      accumulationRank (premise (inductionRule Q v q) n) ≤ accumulationRank q := by
    rw [premise_inductionRule, inductionRulePremise, pi₁_pair, pi₂_pair]
    split_ifs with h₀ h₁
    · obtain ⟨hP, hPα⟩ := isProper_inductionBase hB hBa hq hα hBs
      exact ⟨hP, hPα, by simp [inductionBase, cutRank_cut], by simp [inductionBase]⟩
    · obtain ⟨hP, hPα⟩ := isProper_inductionStep hB hBa hq hα hBs (tsub_le_self.trans h₁)
      exact ⟨hP, hPα, by simp [inductionStep, cutRank_cut], by simp [inductionStep]⟩
    · obtain ⟨hP, hPα⟩ := isProper_inductionNegation hB hBa hq hα hBs
      exact ⟨hP, hPα, by simp [inductionNegation, cutRank_cut], by simp [inductionNegation]⟩
  have hlast := lastRule_inductionRule Q v q
  have hcut : IsCutCorrectAt (inductionRule Q v q) n := by
    rw [IsCutCorrectAt, hlast, RuleTag.cutRank_of_ne (by simp), cutRank_inductionRule]
    exact ⟨zero_le, hP.2.2.1⟩
  have hacc : IsAccumulationCorrectAt (inductionRule Q v q) n := by
    rw [IsAccumulationCorrectAt, accumulationRank_inductionRule]
    exact hP.2.2.2
  have hstep : IsStepCorrectAt (inductionRule Q v q) n := by
    apply isStepCorrectAt_of_shows (by simp [hlast, RuleTag.induction, RuleTag.axiomLeaf])
      (by simp [hlast])
    have hnf : NF (addTerm (ordinalTag q) 0 2) := by
      simpa [ordinalTag_inductionRule] using h.nf_ordinalTag
    rw [lastStep_inductionRule, hP.2.1, ordinalTag_inductionRule, addTerm_addTerm,
      one_add_one_eq_two]
    exact (shows_identity hnf).mono zero_le
  have hend : IsEndCorrectAt (inductionRule Q v q) n := by
    apply isEndCorrectAt_of_lastRule_eq_induction hlast hQ hQk
      (le_natBound (by simp [endSequent_inductionRule]))
    · intro h₀ x hx
      simp only [premise_inductionRule, inductionRulePremise, pi₁_pair, pi₂_pair, h₀,
        ↓reduceIte] at hx
      have := endSequent_inductionBase_subset hB q hx
      simp only [endSequent_inductionRule, mem_bitInsert_iff] at this ⊢
      tauto
    · intro h₀ h₁ x hx
      simp only [premise_inductionRule, inductionRulePremise, pi₁_pair, pi₂_pair,
        h₀.ne', h₁, ↓reduceIte] at hx
      have := endSequent_inductionStep_subset hB q v (n - 1) hx
      rw [tsub_add_cancel_of_le (pos_iff_one_le.mp h₀)] at this
      rw [complement_of_isUFormula (hK _)]
      simp only [endSequent_inductionRule, mem_bitInsert_iff] at this ⊢
      tauto
    · intro h₂ x hx
      simp only [premise_inductionRule, inductionRulePremise, pi₁_pair, pi₂_pair,
        (pos_of_gt h₂).ne', not_le.mpr h₂, ↓reduceIte] at hx
      have := endSequent_inductionNegation_subset hB q hx
      rw [complement_of_isUFormula (hK _)]
      simp only [endSequent_inductionRule, mem_bitInsert_iff] at this ⊢
      tauto
  exact ⟨hP.1, hcut, hacc, hstep, hend⟩

/-! ## Reductions -/

lemma IsProper.accumulationRank_le_one (h : IsProper p) : accumulationRank p ≤ 1 := by
  induction p using ISigma1.sigma1_order_induction
  · definability
  case ind p ih =>
    rcases h.cases with (⟨d, M, e, X, c, rfl⟩ | ⟨α, Γ, rfl⟩ | ⟨m, s, q, rfl⟩ | ⟨k, A, q, r, rfl⟩ |
      ⟨A, m, q, rfl⟩ | ⟨A, j, q, rfl⟩ | ⟨A, q, rfl⟩ | ⟨k, A, q, r, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ |
      ⟨Q, v, q, rfl⟩)
    · simp
    · simp
    · simpa using ih q (lt_accumulation m s q) (isProper_accumulation.mp h).2
    · obtain ⟨-, -, hq, hr⟩ := isProper_cut.mp h
      simpa using ⟨ih q (lt_cut_left k A q r) hq, ih r (lt_cut_right k A q r) hr⟩
    · simpa using ih q (lt_inversionAll A m q) (isProper_inversionAll.mp h).2.2
    · simpa using ih q (lt_inversionAnd A j q) (isProper_inversionAnd.mp h).2.2.2
    · simpa using ih q (lt_inversionOr A q) (isProper_inversionOr.mp h).2.2
    · simp
    · simp
    · simp
    · simpa using ih q (lt_inductionRule Q v q) (isProper_inductionRule.mp h).2

private lemma shows_reductionStep {s α k β γ : V} (h : Shows s α k β) (hγ : NF γ)
    (hm : Meshes γ β) : Shows (reductionStep γ s) (meshingSum γ α) k (meshingSum γ β) := by
  have h' := h.add hγ hm
  rw [reductionStep, ite_eq_left h'.1]
  exact h'

private lemma subset_insert_endSequent_reduction {B : V} :
    endSequent q ⊆ insert (^∃ B) (endSequent (reduction k (^∃ B) p q)) := by
  intro x hx
  rcases eq_or_ne x (^∃ B) with (rfl | hne)
  · simp
  · simp [hx, hne, mem_bitRemove_iff]

private lemma stepBase_le_stepBase_reduction {B : V} (hq : IsProper q)
    (hu : IsUFormula ℒₒᵣ (^∃ B)) : stepBase q ≤ stepBase (reduction k (^∃ B) p q) :=
  stepBase_mono (by simpa using hq.accumulationRank_le_one)
    ((natBound_mono subset_insert_endSequent_reduction).trans
      (natBound_insert_of_ne (not_natNotMem_of_isUFormula hu) _).le)

private lemma isProper_premise_and_isLocallyCorrectAt_reduction_of_not
    (h : IsProper (reduction k A p q)) (hc : ¬IsExistentialRuleOf A (lastRule q))
    (ih : ∀ n, IsProper (premise q n) ∧ IsLocallyCorrectAt q n) (n : V) :
    IsProper (premise (reduction k A p q) n) ∧ IsLocallyCorrectAt (reduction k A p q) n := by
  obtain ⟨hk, hKA, ⟨B, hBA, rfl⟩, hub, hm, hp, hq⟩ := isProper_reduction.mp h
  have hu : IsUFormula ℒₒᵣ (^∃ B) := (isSentence_of_isCutFormula_exs hKA).isSemiformula.isUFormula
  obtain ⟨hqn, hcut, -, hstep, hend⟩ := ih n
  have hmn : Meshes (ordinalTag p) (ordinalTag (premise q n)) :=
    hm.of_eq_or_lt (hstep.ordinalTag_premise_le hqn.nf_ordinalTag)
  have hr : lastRule (reduction k (^∃ B) p q) = lastRule q := by
    rw [lastRule_reduction, ite_eq_right hc]
  have hE := subset_insert_endSequent_reduction (k := k) (p := p) (q := q) (B := B)
  have hbase := stepBase_le_stepBase_reduction (k := k) (p := p) hq hu
  have hshow (d : V)
      (hs : Shows (lastStep q) (addTerm (ordinalTag (premise q n)) 0 d) (stepBase q)
        (ordinalTag q)) :
      Shows (lastStep (reduction k (^∃ B) p q))
        (addTerm (ordinalTag (reduction k (^∃ B) p (premise q n))) 0 d)
        (stepBase (reduction k (^∃ B) p q)) (ordinalTag (reduction k (^∃ B) p q)) := by
    have := (shows_reductionStep hs hp.nf_ordinalTag hm).mono hbase
    rw [meshingSum_addTerm_zero] at this
    rwa [lastStep_reduction, ordinalTag_reduction, ordinalTag_reduction]
  rw [premise_reduction_of_not hc]
  use isProper_reduction.mpr ⟨hk, hKA, ⟨B, hBA, rfl⟩, hub, hmn, hp, hqn⟩
  have hcut' : IsCutCorrectAt (reduction k (^∃ B) p q) n := by
    rw [IsCutCorrectAt, hr, premise_reduction_of_not hc, cutRank_reduction, cutRank_reduction]
    exact ⟨hcut.1.trans (le_max_of_le_right (le_max_right _ _)),
      max_le_max le_rfl (max_le_max le_rfl hcut.2)⟩
  have hstep' : IsStepCorrectAt (reduction k (^∃ B) p q) n := by
    obtain ⟨h₁, h₂, h₃⟩ := hstep
    rw [IsStepCorrectAt, hr, premise_reduction_of_not hc]
    and_intros
    · intro h₀
      rw [ordinalTag_reduction]
      exact one_lt_meshingSum (h₁ h₀) _
    · intro h₅
      exact hshow 2 (h₂ h₅)
    · intro h₀ h₅
      exact hshow 1 (h₃ h₀ h₅)
  have hend' : IsEndCorrectAt (reduction k (^∃ B) p q) n := by
    apply hend.of_subset_insert hr hE
    · intro i x hx
      rw [premise_reduction_of_not hc] at hx
      simp only [endSequent_reduction, mem_cup_iff, mem_bitRemove_iff] at hx
      rcases hx with (hx | ⟨hxA, hx⟩)
      · left
        simp [endSequent_reduction, mem_bitRemove_iff, hx]
      · exact Or.inr ⟨hx, hxA⟩
    · and_intros
      · intro e
        obtain ⟨A₀, -, A₁, -, e⟩ := hend.shape_of_disjunction e
        simp [qqExs, qqOr] at e
      · intro e
        obtain ⟨A₀, -, A₁, -, e⟩ := hend.shape_of_conjunction e
        simp [qqExs, qqAnd] at e
      · intro m e
        exact hc (by simp [e])
      · intro e
        obtain ⟨B', -, e⟩ := hend.shape_of_universal e
        simp [qqExs, qqAll] at e
    · intro hax
      apply IsAxiom.of_insert (hax.mono hE) hu
      intro hb'
      exact absurd hb' hub
    · exact (natBound_mono hE).trans (natBound_insert_of_ne (not_natNotMem_of_isUFormula hu) _).le
  exact ⟨hcut', by simp [IsAccumulationCorrectAt, premise_reduction_of_not hc], hstep', hend'⟩

private lemma isProper_premise_and_isLocallyCorrectAt_reduction_of_existential
    (h : IsProper (reduction k A p q)) (hc : IsExistentialRuleOf A (lastRule q))
    (ih : ∀ n, IsProper (premise q n) ∧ IsLocallyCorrectAt q n) (n : V) :
    IsProper (premise (reduction k A p q) n) ∧ IsLocallyCorrectAt (reduction k A p q) n := by
  obtain ⟨hk, hKA, ⟨B, hBA, rfl⟩, hub, hm, hp, hq⟩ := isProper_reduction.mp h
  have hAs := isSentence_of_isCutFormula_exs hKA
  have hBs : (ℒₒᵣ).IsSemisentence 1 B := by simpa using hAs
  have hu : IsUFormula ℒₒᵣ (^∃ B) := hAs.isSemiformula.isUFormula
  have hBu : IsUFormula ℒₒᵣ B := hBs.isSemiformula.isUFormula
  set c := reduction k (^∃ B) p q with hc_def
  set m := π₁ (sndIdx (lastRule q)) with hm_def
  set C := complement (allInstance (^∃ B) m) with hC_def
  set α := ordinalTag p with hα_def
  set β := ordinalTag (premise q 1) with hβ_def
  have hr : lastRule q = RuleTag.existential m (^∃ B) := hc.eq
  obtain ⟨hq0, hcut0, -, hs0, he0⟩ := ih 0
  obtain ⟨hq1, hcut1, -, hs1, -⟩ := ih 1
  obtain ⟨-, -, hE0, hE1⟩ := he0.of_existential hr
  have h₅q : fstIdx (lastRule q) = 5 := by simp [hr, RuleTag.existential]
  have hβ0 : ordinalTag (premise q 0) = β :=
    hs0.ordinalTag_premise_eq hs1 hq0.nf_ordinalTag hq1.nf_ordinalTag
  have hNα : NF α := hp.nf_ordinalTag
  have hNβ : NF β := hq1.nf_ordinalTag
  have hmβ : Meshes α β := hm.of_eq_or_lt (hs1.ordinalTag_premise_le hNβ)
  have hNαβ : NF (meshingSum α β) := nf_meshingSum hNα hNβ hmβ
  have hγ : NF (addTerm (meshingSum α β) 0 1) := nf_addTerm_zero hNαβ 1
  have hred (i : V) (hi : ordinalTag (premise q i) = β) (hqi : IsProper (premise q i)) :
      IsProper (reduction k (^∃ B) p (premise q i)) :=
    isProper_reduction.mpr ⟨hk, hKA, ⟨B, hBA, rfl⟩, hub, hi ▸ hmβ, hp, hqi⟩
  -- the shapes of the last rule and of the immediate subproofs
  obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut (k - 1) C
  have hrc : lastRule c = RuleTag.cut k' C := by
    rw [hc_def, lastRule_reduction, ite_eq_left hc, ← hm_def, ← hC_def, hk']
  have hl : left c = p := left_node _ _ _ _
  have hd : data c = ⟪k, ^∃ B⟫ := data_node _ _ _ _
  have hrt : right c = q := right_node _ _ _ _
  have hP (i : V) (hi : i ≠ 1) : premise c i =
      accumulation 0 (identity (addTerm (meshingSum α β) 0 1)) (reduction k (^∃ B) p
        (premise q 1)) := by
    rw [hc_def, premise_reduction_of_ne_one hc hi, crucialInstancePremise, ← hc_def, hl, hd,
      pi₁_pair, pi₂_pair]
  have hcA : complement (^∃ B) = ^∀ neg ℒₒᵣ B := complement_exs hBu
  have hinv : IsProper (inversionAll (complement (^∃ B)) m p) := by
    rw [hcA]
    apply isProper_inversionAll.mpr
    exact ⟨by simpa using hBs, ⟨neg ℒₒᵣ B, lt_forall _, rfl⟩, hp⟩
  obtain ⟨L, hP1, hLP, hLα, hLa, hLc, hLE⟩ : ∃ L,
      premise c 1 = cut 0 (natMem m) L (reduction k (^∃ B) p (premise q 0)) ∧ IsProper L ∧
        ordinalTag L = meshingSum α β ∧ accumulationRank L ≤ 1 ∧ cutRank L = cutRank p ∧
        endSequent L = endSequent (inversionAll (complement (^∃ B)) m p) := by
    rw [hc_def, premise_reduction_one hc, crucialInversionPremise, crucialInversion, ← hc_def,
      hl, hd, hrt, pi₂_pair, pi₁_pair, ← hm_def, hβ0]
    split_ifs with hif
    · have hs := ((shows_toOne hNβ hif.1).add hNα hmβ).mono
        (zero_le (a := natBound (endSequent
          (accumulation 0 (StepDownArgument.add α (toOne β))
            (inversionAll (complement (^∃ B)) m p)))))
      rw [← addTerm_zero_left one_ne_zero, ← addTerm_eq_meshingSum] at hs
      use accumulation 0 (StepDownArgument.add α (toOne β))
        (inversionAll (complement (^∃ B)) m p), rfl
      and_intros
      · apply isProper_accumulation.mpr
        use ?_, hinv
        rw [IsAccumulationCondition, ordinalTag_inversionAll, hs.2.2.2]
        exact hs
      · rw [ordinalTag_accumulation, hs.2.2.2]
      · simpa using hp.accumulationRank_le_one
      · simp
      · simp
    · have hβ : β = 0 := by
        by_contra hβ
        exact hif ⟨hβ, ((shows_toOne hNβ hβ).add hNα hmβ).1⟩
      use inversionAll (complement (^∃ B)) m p, rfl, hinv
      and_intros
      · rw [ordinalTag_inversionAll, hβ, meshingSum_zero_right]
      · simpa using hp.accumulationRank_le_one
      · simp
      · rfl
  -- the ordinal tags
  have hPα (i : V) : ordinalTag (premise c i) = addTerm (meshingSum α β) 0 1 := by
    rcases eq_or_ne i 1 with (rfl | hi)
    · rw [hP1, ordinalTag_cut, hLα]
    · rw [hP i hi, ordinalTag_accumulation, (shows_identity hγ).2.2.2]
  have hstep (i : V) : IsStepCorrectAt c i := by
    apply isStepCorrectAt_of_shows (by simp [hrc, RuleTag.axiomLeaf, RuleTag.cut])
      (by simp [hrc])
    have hs := (shows_reductionStep (hs1.2.1 h₅q) hNα hm).mono
      (stepBase_le_stepBase_reduction (k := k) (p := p) hq hu)
    rw [meshingSum_addTerm_zero, ← one_add_one_eq_two, ← addTerm_add_one] at hs
    rw [hPα, hc_def, lastStep_reduction, ordinalTag_reduction]
    exact hs
  -- the end-sequents
  have hCC : complement C = allInstance (^∃ B) m := by
    rw [hC_def]
    apply IsSequentFormula.complement_complement
    rw [allInstance, sndIdx_qqExs]
    exact isSequentFormula_nf (hBs.substs1_numeral m)
  have hCi : allInstance (complement (^∃ B)) m = C := by
    rw [hC_def, hcA, complement_allInstance_exs hBs.isSemiformula]
  have hmemc {x : V} (hx : x ∈ endSequent q) (hxA : x ≠ ^∃ B) : x ∈ endSequent c := by
    simp [hc_def, mem_bitRemove_iff, hx, hxA]
  have hmemp {x : V} (hx : x ∈ endSequent p) (hxA : x ≠ complement (^∃ B)) :
      x ∈ endSequent c := by
    simp [hc_def, mem_bitRemove_iff, hx, hxA]
  have hend (i : V) : IsEndCorrectAt c i := by
    apply isEndCorrectAt_of_lastRule_eq_cut hrc
    · exact (isCutFormula_complement_allInstance hKA hub m).of_cutRule_eq hk'
    · intro hk₁
      exact (cutRule_eq_cut hk' hk₁).2.2
    · rw [hP 0 zero_ne_one, endSequent_accumulation_zero, endSequent_reduction, hCC]
      intro x hx
      simp only [mem_cup_iff, mem_bitRemove_iff] at hx
      rcases hx with (⟨hxA, hx⟩ | ⟨hxA, hx⟩)
      · exact mem_bitInsert_iff.mpr (Or.inr (hmemp hx hxA))
      · rcases mem_bitInsert_iff.mp (hE1 hx) with (rfl | hx)
        · simp
        · exact mem_bitInsert_iff.mpr (Or.inr (hmemc hx hxA))
    · rw [hP1, endSequent_cut, endSequent_reduction, hLE, complement_natMem,
        endSequent_inversionAll, hCi]
      intro x hx
      simp only [mem_cup_iff, mem_bitRemove_iff, mem_bitInsert_iff] at hx
      rcases hx with (⟨hxm, (rfl | rfl | ⟨hxA, hx⟩)⟩ | ⟨hxm, (⟨hxA, hx⟩ | ⟨hxA, hx⟩)⟩)
      · exact absurd rfl hxm
      · simp
      · exact mem_bitInsert_iff.mpr (Or.inr (hmemp hx hxA))
      · exact mem_bitInsert_iff.mpr (Or.inr (hmemp hx hxA))
      · rcases mem_bitInsert_iff.mp (hE0 hx) with (rfl | hx)
        · exact absurd rfl hxm
        · exact mem_bitInsert_iff.mpr (Or.inr (hmemc hx hxA))
  have hrule : RuleTag.cutRank (lastRule c) ≤ cutRank c := by
    rw [hc_def, lastRule_reduction, ite_eq_left hc, cutRank_reduction]
    exact (cutRank_cutRule_le _ _).trans (le_max_left _ _)
  rcases eq_or_ne n 1 with (rfl | hn)
  · rw [hP1]
    use isProper_cut.mpr
      ⟨isCutFormula_natMem 0 m, by rw [hLα, ordinalTag_reduction, hβ0], hLP, hred 0 hβ0 hq0⟩
    have hcut : IsCutCorrectAt c 1 := by
      use hrule
      rw [hP1, hc_def, cutRank_cut, cutRank_reduction, cutRank_reduction, hLc]
      exact max_le zero_le (max_le (le_max_of_le_right (le_max_left _ _))
        (max_le_max le_rfl (max_le_max le_rfl hcut0.2)))
    have hacc : IsAccumulationCorrectAt c 1 := by
      rw [IsAccumulationCorrectAt, hP1, hc_def, accumulationRank_cut, accumulationRank_reduction,
        accumulationRank_reduction]
      exact max_le hLa le_rfl
    exact ⟨hcut, hacc, hstep 1, hend 1⟩
  · rw [hP n hn]
    use isProper_accumulation.mpr ⟨?_, hred 1 rfl hq1⟩
    · have hcut : IsCutCorrectAt c n := by
        use hrule
        rw [hP n hn, hc_def, cutRank_accumulation, cutRank_reduction, cutRank_reduction]
        exact max_le_max le_rfl (max_le_max le_rfl hcut1.2)
      have hacc : IsAccumulationCorrectAt c n := by
        rw [IsAccumulationCorrectAt, hP n hn, hc_def, accumulationRank_accumulation,
          accumulationRank_reduction, accumulationRank_reduction]
      exact ⟨hcut, hacc, hstep n, hend n⟩
    · have hid := (shows_identity hγ).mono (zero_le (a := natBound (endSequent
        (accumulation 0 (identity (addTerm (meshingSum α β) 0 1))
          (reduction k (^∃ B) p (premise q 1))))))
      rw [IsAccumulationCondition, ordinalTag_reduction, hid.2.2.2]
      exact hid

/-- A reduction of a proper pre-proof `q` whose immediate subproofs are proper and at which `q` is
locally correct is locally correct, with proper immediate subproofs.
- [Fre15, Proposition 2.15] -/
lemma isProper_premise_and_isLocallyCorrectAt_reduction (h : IsProper (reduction k A p q))
    (ih : ∀ n, IsProper (premise q n) ∧ IsLocallyCorrectAt q n) (n : V) :
    IsProper (premise (reduction k A p q) n) ∧ IsLocallyCorrectAt (reduction k A p q) n := by
  by_cases hc : IsExistentialRuleOf A (lastRule q)
  · exact isProper_premise_and_isLocallyCorrectAt_reduction_of_existential h hc ih n
  · exact isProper_premise_and_isLocallyCorrectAt_reduction_of_not h hc ih n

/-! ## Cut eliminations -/

private lemma eq_cut_of_one_le_cutRank {r : V} (h : 1 ≤ RuleTag.cutRank r) :
    r = RuleTag.cut (RuleTag.cutRank r) (π₂ (sndIdx r)) := by
  have h₄ : fstIdx r = 4 := by
    by_contra h₄
    simp [RuleTag.cutRank_of_ne h₄] at h
  have hr : r ≠ 0 := by
    rintro rfl
    simp [fstIdx_zero] at h₄
  obtain ⟨x, v, rfl⟩ := (nil_or_adjoin r).resolve_left hr
  obtain rfl : x = 4 := by simpa using h₄
  simp [RuleTag.cut, RuleTag.cutRank]

lemma IsEndCorrectAt.of_cut (h : IsEndCorrectAt q n) (e : lastRule q = RuleTag.cut k A) :
    IsCutFormula k A ∧ (1 ≤ k → (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A) ∧
      endSequent (premise q 0) ⊆ insert (complement A) (endSequent q) ∧
      endSequent (premise q 1) ⊆ insert A (endSequent q) := by
  have hk : k < lastRule q := by
    rw [e, RuleTag.cut]
    exact lt_of_le_of_lt (le_pair_left _ _) (lt_adjoin' _ _)
  have hA : A < lastRule q := by
    rw [e, RuleTag.cut]
    exact lt_of_le_of_lt (le_pair_right _ _) (lt_adjoin' _ _)
  exact h.2.2.2.2.1 k hk A hA e

private lemma endSequent_reduction_subset {Γ Γ₀ Γ₁ : V} (h₀ : Γ₀ ⊆ insert (complement A) Γ)
    (h₁ : Γ₁ ⊆ insert A Γ) : bitRemove (complement A) Γ₀ ∪ bitRemove A Γ₁ ⊆ Γ := by
  intro x hx
  simp only [mem_cup_iff, mem_bitRemove_iff] at hx
  rcases hx with (⟨hxA, hx⟩ | ⟨hxA, hx⟩)
  · rcases mem_bitInsert_iff.mp (h₀ hx) with (rfl | hx)
    · exact absurd rfl hxA
    · exact hx
  · rcases mem_bitInsert_iff.mp (h₁ hx) with (rfl | hx)
    · exact absurd rfl hxA
    · exact hx

private lemma addTerm_omegaMulAdd {d : V} (hd : d = 1 ∨ d = 2) (p q : V) :
    addTerm (omegaMulAdd p q) 0 d = omegaMulAdd p (q + d) := by
  rcases hd with (rfl | rfl)
  · exact omegaMulAdd_add_one p q
  · rw [← one_add_one_eq_two, ← addTerm_add_one, omegaMulAdd_add_one, omegaMulAdd_add_one,
      add_assoc]

private lemma cutRank_eq_zero_of_not (h : ¬1 ≤ RuleTag.cutRank (lastRule q)) :
    RuleTag.cutRank (lastRule q) = 0 := by
  by_contra h'
  exact h (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h'))

/-- A cut elimination `E₀` of a proper pre-proof `q` whose immediate subproofs are proper and at
which `q` is locally correct is locally correct, with proper immediate subproofs.
- [Fre15, Proposition 2.15] -/
lemma isProper_premise_and_isLocallyCorrectAt_cutEliminationZero
    (h : IsProper (cutEliminationZero q))
    (ih : ∀ n, IsProper (premise q n) ∧ IsLocallyCorrectAt q n) (n : V) :
    IsProper (premise (cutEliminationZero q) n) ∧
      IsLocallyCorrectAt (cutEliminationZero q) n := by
  obtain ⟨⟨ha, hlt⟩, hq⟩ := isProper_cutEliminationZero.mp h
  have hω (i : V) : IsProper (cutEliminationZero (premise q i)) ∧
      ∃ a b, ordinalTag (premise q i) = omegaMulAdd a b := by
    obtain ⟨hqi, -, hacc, hstep, -⟩ := ih i
    have hlti : Lt (ordinalTag (premise q i)) (oadd (oadd 0 2 0) 1 0) := by
      rcases hstep.ordinalTag_premise_le hqi.nf_ordinalTag with (e | e)
      · rwa [e]
      · exact e.trans hlt
    use isProper_cutEliminationZero.mpr ⟨⟨le_antisymm (ha ▸ hacc) zero_le, hlti⟩, hqi⟩
    exact ⟨_, _, hqi.nf_ordinalTag.eq_omegaMulAdd hlti⟩
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q, ordinalTag q = omegaMulAdd P Q :=
    ⟨_, _, hq.nf_ordinalTag.eq_omegaMulAdd hlt⟩
  have hlift {a b c d : V} (hd : d = 1 ∨ d = 2) (hcd : c + d ≤ 3) (i : V)
      (hab : ordinalTag (premise q i) = omegaMulAdd a b)
      (hs : Shows (lastStep q) (addTerm (ordinalTag (premise q i)) 0 d) (stepBase q)
        (ordinalTag q)) :
      Shows (threePowLift c d (lastStep q))
        (addTerm (addTerm 0 (addTerm 0 0 a) (threePow b * c)) 0 d)
        (stepBase (cutEliminationZero q)) (ordinalThreePow (ordinalTag q)) := by
    rw [hab, addTerm_omegaMulAdd hd, hPQ] at hs
    have hb : stepBase (cutEliminationZero q) = threePow (stepBase q + 1) := by
      simp [stepBase, ha]
    rw [hb, hPQ]
    exact hs.threePowLift hd hcd
  by_cases hk : 1 ≤ RuleTag.cutRank (lastRule q)
  · set k := RuleTag.cutRank (lastRule q) with hk_def
    set A := π₂ (sndIdx (lastRule q))
    have hrq : lastRule q = RuleTag.cut k A := eq_cut_of_one_le_cutRank hk
    have hP (i : V) : premise (cutEliminationZero q) i =
        reduction k A (cutEliminationZero (premise q 0)) (cutEliminationZero (premise q 1)) :=
      premise_cutEliminationZero_of_cut hrq hk i
    have hr : lastRule (cutEliminationZero q) = RuleTag.accumulation 0 := by
      rw [lastRule_cutEliminationZero, ite_eq_left hk]
    obtain ⟨hq0, hcut0, -, hs0, he0⟩ := ih 0
    obtain ⟨hq1, hcut1, -, hs1, -⟩ := ih 1
    obtain ⟨hKA, hKB, hE0, hE1⟩ := he0.of_cut hrq
    have hβ : ordinalTag (premise q 1) = ordinalTag (premise q 0) :=
      hs1.ordinalTag_premise_eq hs0 hq1.nf_ordinalTag hq0.nf_ordinalTag
    obtain ⟨a, b, hab⟩ := (hω 0).2
    rw [hP n]
    use isProper_reduction.mpr ⟨hk, hKA, (hKB hk).1, (hKB hk).2,
      by simp [hβ, hab, ordinalThreePow_omegaMulAdd, meshes_addTerm_zero_left], (hω 0).1, (hω 1).1⟩
    have h₅ : fstIdx (lastRule q) ≠ 5 := by simp [hrq, RuleTag.cut]
    have h₀ : lastRule q ≠ RuleTag.axiomLeaf := by simp [hrq, RuleTag.cut, RuleTag.axiomLeaf]
    have hcut : IsCutCorrectAt (cutEliminationZero q) n := by
      rw [IsCutCorrectAt, hr, hP n, RuleTag.cutRank_of_ne (by simp [RuleTag.accumulation]),
        cutRank_reduction, cutRank_cutEliminationZero, cutRank_cutEliminationZero,
        cutRank_cutEliminationZero]
      exact ⟨zero_le, max_le (tsub_le_tsub_right hcut0.1 1)
        (max_le (tsub_le_tsub_right hcut0.2 1) (tsub_le_tsub_right hcut1.2 1))⟩
    have hacc : IsAccumulationCorrectAt (cutEliminationZero q) n := by
      simp [IsAccumulationCorrectAt, hP n]
    have hstep : IsStepCorrectAt (cutEliminationZero q) n := by
      apply isStepCorrectAt_of_shows (by simp [hr, RuleTag.accumulation, RuleTag.axiomLeaf])
        (by simp [hr, RuleTag.accumulation])
      simp only [hP n, ordinalTag_reduction, ordinalTag_cutEliminationZero]
      rw [hβ, hab, meshingSum_ordinalThreePow_self, lastStep_cutEliminationZero,
        eliminationCoefficient, ite_eq_left hk, eliminationSummand, ite_eq_right h₅]
      exact hlift (c := 2) (Or.inl rfl) (by norm_num) 0 hab (hs0.2.2 h₀ h₅)
    have hend : IsEndCorrectAt (cutEliminationZero q) n := by
      apply isEndCorrectAt_of_lastRule_eq_accumulation hr
      rw [hP 0, endSequent_reduction, endSequent_cutEliminationZero, endSequent_cutEliminationZero,
        endSequent_cutEliminationZero]
      exact endSequent_reduction_subset hE0 hE1
    exact ⟨hcut, hacc, hstep, hend⟩
  · have hk0 := cutRank_eq_zero_of_not hk
    have hP (i : V) : premise (cutEliminationZero q) i = cutEliminationZero (premise q i) :=
      premise_cutEliminationZero hk0 i
    have hr : lastRule (cutEliminationZero q) = lastRule q := by
      rw [lastRule_cutEliminationZero, ite_eq_right hk]
    obtain ⟨-, hcut, -, hstep, hend⟩ := ih n
    obtain ⟨a, b, hab⟩ := (hω n).2
    rw [hP n]
    use (hω n).1
    have hcut' : IsCutCorrectAt (cutEliminationZero q) n := by
      rw [IsCutCorrectAt, hr, hP n, cutRank_cutEliminationZero, cutRank_cutEliminationZero, hk0]
      exact ⟨zero_le, tsub_le_tsub_right hcut.2 1⟩
    have hacc : IsAccumulationCorrectAt (cutEliminationZero q) n := by
      simp [IsAccumulationCorrectAt, hP n]
    have hstep' : IsStepCorrectAt (cutEliminationZero q) n := by
      obtain ⟨h₁, h₂, h₃⟩ := hstep
      simp only [IsStepCorrectAt, hr, hP n, lastStep_cutEliminationZero,
        ordinalTag_cutEliminationZero]
      rw [hab, ordinalThreePow_omegaMulAdd, eliminationCoefficient, ite_eq_right hk]
      and_intros
      · intro h₀
        have hPQ' : P ≠ 0 ∨ Q ≠ 0 := by
          by_contra hPQ'
          rw [not_or, not_not, not_not] at hPQ'
          have := h₁ h₀
          rw [hPQ, hPQ'.1, hPQ'.2, omegaMulAdd_zero_left, addTerm_zero_right] at this
          exact not_lt_zero _ this
        rw [hPQ]
        exact one_lt_ordinalThreePow_omegaMulAdd hPQ'
      · intro h₅
        rw [eliminationSummand, ite_eq_left h₅]
        simpa using hlift (c := 1) (Or.inr rfl) (by norm_num) n hab (h₂ h₅)
      · intro h₀ h₅
        rw [eliminationSummand, ite_eq_right h₅]
        simpa using hlift (c := 1) (Or.inl rfl) (by norm_num) n hab (h₃ h₀ h₅)
    have hend' : IsEndCorrectAt (cutEliminationZero q) n := by
      apply hend.of_eq hr (endSequent_cutEliminationZero q)
      intro i
      rw [hP i, endSequent_cutEliminationZero]
    exact ⟨hcut', hacc, hstep', hend'⟩

/-- A cut elimination `E` of a proper pre-proof `q` whose immediate subproofs are proper and at
which `q` is locally correct is locally correct, with proper immediate subproofs.
- [Fre15, Proposition 2.15] -/
lemma isProper_premise_and_isLocallyCorrectAt_cutElimination (h : IsProper (cutElimination q))
    (ih : ∀ n, IsProper (premise q n) ∧ IsLocallyCorrectAt q n) (n : V) :
    IsProper (premise (cutElimination q) n) ∧ IsLocallyCorrectAt (cutElimination q) n := by
  have hq := isProper_cutElimination.mp h
  have hbase : stepBase q ≤ stepBase (cutElimination q) :=
    stepBase_mono (by simpa using hq.accumulationRank_le_one) (by simp)
  have htwo : 2 ≤ stepBase (cutElimination q) := by
    simp only [stepBase, accumulationRank_cutElimination, one_ne_zero, ite_false, threePow_succ]
    exact (show (2 : V) ≤ 3 by norm_num).trans
      (le_mul_of_one_le_right zero_le (one_le_threePow _))
  have hlift {δ c d : V} (hd : d = 1 ∨ d = 2) (hcd : c + d ≤ 3) (hδ : NF δ)
      (hs : Shows (lastStep q) (addTerm δ 0 d) (stepBase q) (ordinalTag q)) :
      Shows (omegaPowLift c d (lastStep q)) (addTerm (addTerm 0 δ c) 0 d)
        (stepBase (cutElimination q)) (oadd (ordinalTag q) 1 0) :=
    (hs.mono hbase).omegaPowLift hδ htwo hd hcd
  by_cases hk : 1 ≤ RuleTag.cutRank (lastRule q)
  · set k := RuleTag.cutRank (lastRule q) with hk_def
    set A := π₂ (sndIdx (lastRule q))
    have hrq : lastRule q = RuleTag.cut k A := eq_cut_of_one_le_cutRank hk
    have hP (i : V) : premise (cutElimination q) i =
        reduction k A (cutElimination (premise q 0)) (cutElimination (premise q 1)) :=
      premise_cutElimination_of_cut hrq hk i
    have hr : lastRule (cutElimination q) = RuleTag.accumulation 0 := by
      rw [lastRule_cutElimination, ite_eq_left hk]
    obtain ⟨hq0, hcut0, -, hs0, he0⟩ := ih 0
    obtain ⟨hq1, hcut1, -, hs1, -⟩ := ih 1
    obtain ⟨hKA, hKB, hE0, hE1⟩ := he0.of_cut hrq
    have hβ : ordinalTag (premise q 1) = ordinalTag (premise q 0) :=
      hs1.ordinalTag_premise_eq hs0 hq1.nf_ordinalTag hq0.nf_ordinalTag
    rw [hP n]
    use isProper_reduction.mpr ⟨hk, hKA, (hKB hk).1, (hKB hk).2,
      by rw [ordinalTag_cutElimination, ordinalTag_cutElimination, hβ,
        ← addTerm_zero_left one_ne_zero]; exact meshes_addTerm_zero_left _ _ _,
      isProper_cutElimination.mpr hq0, isProper_cutElimination.mpr hq1⟩
    have h₅ : fstIdx (lastRule q) ≠ 5 := by simp [hrq, RuleTag.cut]
    have h₀ : lastRule q ≠ RuleTag.axiomLeaf := by simp [hrq, RuleTag.cut, RuleTag.axiomLeaf]
    have hcut : IsCutCorrectAt (cutElimination q) n := by
      rw [IsCutCorrectAt, hr, hP n, RuleTag.cutRank_of_ne (by simp [RuleTag.accumulation]),
        cutRank_reduction, cutRank_cutElimination, cutRank_cutElimination, cutRank_cutElimination]
      exact ⟨zero_le, max_le (tsub_le_tsub_right hcut0.1 1)
        (max_le (tsub_le_tsub_right hcut0.2 1) (tsub_le_tsub_right hcut1.2 1))⟩
    have hacc : IsAccumulationCorrectAt (cutElimination q) n := by
      simp [IsAccumulationCorrectAt, hP n]
    have hstep : IsStepCorrectAt (cutElimination q) n := by
      apply isStepCorrectAt_of_shows (by simp [hr, RuleTag.accumulation, RuleTag.axiomLeaf])
        (by simp [hr, RuleTag.accumulation])
      simp only [hP n, ordinalTag_reduction, ordinalTag_cutElimination]
      rw [hβ, ← addTerm_zero_left one_ne_zero, meshingSum_addTerm_zero_left, one_add_one_eq_two,
        lastStep_cutElimination, eliminationCoefficient, ite_eq_left hk, eliminationSummand,
        ite_eq_right h₅]
      exact hlift (c := 2) (Or.inl rfl) (by norm_num) hq0.nf_ordinalTag (hs0.2.2 h₀ h₅)
    have hend : IsEndCorrectAt (cutElimination q) n := by
      apply isEndCorrectAt_of_lastRule_eq_accumulation hr
      rw [hP 0, endSequent_reduction, endSequent_cutElimination, endSequent_cutElimination,
        endSequent_cutElimination]
      exact endSequent_reduction_subset hE0 hE1
    exact ⟨hcut, hacc, hstep, hend⟩
  · have hk0 := cutRank_eq_zero_of_not hk
    have hP (i : V) : premise (cutElimination q) i = cutElimination (premise q i) :=
      premise_cutElimination hk0 i
    have hr : lastRule (cutElimination q) = lastRule q := by
      rw [lastRule_cutElimination, ite_eq_right hk]
    obtain ⟨hqn, hcut, -, hstep, hend⟩ := ih n
    rw [hP n]
    use isProper_cutElimination.mpr hqn
    have hcut' : IsCutCorrectAt (cutElimination q) n := by
      rw [IsCutCorrectAt, hr, hP n, cutRank_cutElimination, cutRank_cutElimination, hk0]
      exact ⟨zero_le, tsub_le_tsub_right hcut.2 1⟩
    have hacc : IsAccumulationCorrectAt (cutElimination q) n := by
      simp [IsAccumulationCorrectAt, hP n]
    have hstep' : IsStepCorrectAt (cutElimination q) n := by
      obtain ⟨h₁, h₂, h₃⟩ := hstep
      simp only [IsStepCorrectAt, hr, hP n, lastStep_cutElimination, ordinalTag_cutElimination]
      rw [eliminationCoefficient, ite_eq_right hk]
      and_intros
      · intro h₀
        rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _),
          exponent_oadd, exponent_oadd]
        exact Or.inl (zero_lt (h₁ h₀).ne_zero)
      · intro h₅
        rw [eliminationSummand, ite_eq_left h₅]
        have := hlift (c := 1) (Or.inr rfl) (by norm_num) hqn.nf_ordinalTag (h₂ h₅)
        rwa [addTerm_zero_left one_ne_zero] at this
      · intro h₀ h₅
        rw [eliminationSummand, ite_eq_right h₅]
        have := hlift (c := 1) (Or.inl rfl) (by norm_num) hqn.nf_ordinalTag (h₃ h₀ h₅)
        rwa [addTerm_zero_left one_ne_zero] at this
    have hend' : IsEndCorrectAt (cutElimination q) n := by
      apply hend.of_eq hr (endSequent_cutElimination q)
      intro i
      rw [hP i, endSequent_cutElimination]
    exact ⟨hcut', hacc, hstep', hend'⟩

/-! ## Local correctness of proper pre-proofs -/

/-- The immediate subproofs of a proper pre-proof are proper, and it is locally correct.
- [Fre15, Proposition 2.15] -/
theorem IsProper.isProper_premise_and_isLocallyCorrectAt (h : IsProper p) (n : V) :
    IsProper (premise p n) ∧ IsLocallyCorrectAt p n := by
  revert n
  induction p using ISigma1.pi1_order_induction
  · definability
  case ind p ih =>
    rcases h.cases with (⟨d, M, e, X, c, rfl⟩ | ⟨α, Γ, rfl⟩ | ⟨m, s, q, rfl⟩ | ⟨k, A, q, r, rfl⟩ |
      ⟨A, m, q, rfl⟩ | ⟨A, j, q, rfl⟩ | ⟨A, q, rfl⟩ | ⟨k, A, q, r, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ |
      ⟨Q, v, q, rfl⟩)
    · exact (isProper_embedding.mp h).isProper_premise_and_isLocallyCorrectAt
    · intro n
      rw [premise_axiomLeaf]
      exact ⟨h, isLocallyCorrectAt_axiomLeaf h n⟩
    · intro n
      rw [premise_accumulation]
      exact ⟨(isProper_accumulation.mp h).2, isLocallyCorrectAt_accumulation h n⟩
    · intro n
      obtain ⟨-, -, hq, hr⟩ := isProper_cut.mp h
      use by rw [premise_cut]; split_ifs <;> assumption
      exact isLocallyCorrectAt_cut h n
    · exact isProper_premise_and_isLocallyCorrectAt_inversionAll h
        (ih q (lt_inversionAll A m q) (isProper_inversionAll.mp h).2.2)
    · exact isProper_premise_and_isLocallyCorrectAt_inversionAnd h
        (ih q (lt_inversionAnd A j q) (isProper_inversionAnd.mp h).2.2.2)
    · exact isProper_premise_and_isLocallyCorrectAt_inversionOr h
        (ih q (lt_inversionOr A q) (isProper_inversionOr.mp h).2.2)
    · exact isProper_premise_and_isLocallyCorrectAt_reduction h
        (ih r (lt_reduction_right k A q r) (isProper_reduction.mp h).2.2.2.2.2.2)
    · exact isProper_premise_and_isLocallyCorrectAt_cutEliminationZero h
        (ih q (lt_cutEliminationZero q) (isProper_cutEliminationZero.mp h).2)
    · exact isProper_premise_and_isLocallyCorrectAt_cutElimination h
        (ih q (lt_cutElimination q) (isProper_cutElimination.mp h))
    · exact isProper_premise_and_isLocallyCorrectAt_inductionRule h


/-- The last rule of a proper pre-proof is a rule of `Z∞`. -/
lemma IsProper.lastRule_cases (h : IsProper p) :
    lastRule p = RuleTag.axiomLeaf ∨ (∃ n, lastRule p = RuleTag.accumulation n) ∨
      (∃ A, lastRule p = RuleTag.disjunction A) ∨ (∃ A, lastRule p = RuleTag.conjunction A) ∨
      (∃ k A, lastRule p = RuleTag.cut k A) ∨ (∃ m A, lastRule p = RuleTag.existential m A) ∨
      (∃ A, lastRule p = RuleTag.universal A) ∨ ∃ Q v, lastRule p = RuleTag.induction Q v := by
  induction p using ISigma1.sigma1_order_induction
  · definability
  case ind p ih =>
    rcases h.cases with (⟨d, M, e, X, c, rfl⟩ | ⟨α, Γ, rfl⟩ | ⟨m, s, q, rfl⟩ | ⟨k, A, q, r, rfl⟩ |
      ⟨A, m, q, rfl⟩ | ⟨A, j, q, rfl⟩ | ⟨A, q, rfl⟩ | ⟨k, A, q, r, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ |
      ⟨Q, v, q, rfl⟩)
    · rw [lastRule_embedding, embeddingRule]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inl (lastRule_axiomLeaf α Γ)
    · exact Or.inr (Or.inl ⟨0, lastRule_accumulation m s q⟩)
    · obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut k A
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k', A, by rw [lastRule_cut, hk']⟩))))
    · rw [lastRule_inversionAll]
      split_ifs
      · exact Or.inr (Or.inl ⟨m, rfl⟩)
      · exact ih q (lt_inversionAll A m q) (isProper_inversionAll.mp h).2.2
    · rw [lastRule_inversionAnd]
      split_ifs
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact ih q (lt_inversionAnd A j q) (isProper_inversionAnd.mp h).2.2.2
    · rw [lastRule_inversionOr]
      split_ifs
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
      · exact ih q (lt_inversionOr A q) (isProper_inversionOr.mp h).2.2
    · rw [lastRule_reduction]
      split_ifs
      · obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut (k - 1)
          (complement (allInstance A (π₁ (sndIdx (lastRule r)))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k', _, hk'⟩))))
      · exact ih r (lt_reduction_right k A q r) (isProper_reduction.mp h).2.2.2.2.2.2
    · rw [lastRule_cutEliminationZero]
      split_ifs
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
      · exact ih q (lt_cutEliminationZero q) (isProper_cutEliminationZero.mp h).2
    · rw [lastRule_cutElimination]
      split_ifs
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
      · exact ih q (lt_cutElimination q) (isProper_cutElimination.mp h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Q, v,
        lastRule_inductionRule Q v q⟩))))))

end PreProof

end InfinitaryProof

end Bootstrapping

end FFL.FirstOrder.Arithmetic
