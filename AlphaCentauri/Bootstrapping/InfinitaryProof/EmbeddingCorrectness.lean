module

public import AlphaCentauri.Bootstrapping.InfinitaryProof.LocalCorrectness

/-!
# Local correctness of embeddings
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument InternalMeasures
open Arithmetic (numeral numeral_semiterm)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

open EmbeddingData

variable {c d d' e k m n p q r s A D M M' X X' Δ ψ dp dq : V}

/-! ## Hidden formulas -/

/-- The formula of an entry `⟪φ, m, Z, j, v⟫` of `X` is `qqExss (^∃ C) (m - j)`. -/
lemma exists_eq_qqExss_of_isInductionEntry (hX : ∀ x ∈ X, IsInductionEntry c X x) {x : V}
    (hx : x ∈ X) :
    ∃ C, IsSemiformula ℒₒᵣ (π₁ (π₂ x) - π₁ (π₂ (π₂ (π₂ x))) + 1) C ∧
      π₁ x = qqExss (^∃ C) (π₁ (π₂ x) - π₁ (π₂ (π₂ (π₂ x)))) := by
  suffices ∀ j, ∀ x ∈ X, π₁ (π₂ (π₂ (π₂ x))) = j →
      ∃ C, IsSemiformula ℒₒᵣ (π₁ (π₂ x) - j + 1) C ∧ π₁ x = qqExss (^∃ C) (π₁ (π₂ x) - j) by
    exact this _ x hx rfl
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro x hx hj
    obtain ⟨φ, -, m, -, Z, -, j, -, v, -, rfl, hZ, -, -, h₀, -⟩ := hX x hx
    simp only [pi₂_pair, pi₁_pair] at hj ⊢
    subst hj
    rw [tsub_zero]
    have hM := isSemiformula_prenexInductionMatrix hZ.isSemiformula
    use nf (^∀ neg ℒₒᵣ (prenexInductionMatrix m Z))
    constructor
    · exact (IsSemiformula.all.mpr (by rw [add_assoc, one_add_one_eq_two]; exact hM.neg)).nf
    · simp [h₀ rfl, prenexInductionAxiom, neg_qqAlls, hM.isUFormula, nf_qqExss]
  case succ j ih =>
    intro x hx hj
    obtain ⟨φ, -, m, -, Z, -, j', -, v, -, rfl, -, -, hjm, -, h₁⟩ := hX x hx
    simp only [pi₂_pair, pi₁_pair] at hj ⊢
    subst hj
    obtain ⟨y, hy, rfl, -, hyj, rfl⟩ := h₁ (by simp)
    obtain ⟨C, hC, hyC⟩ := ih y hy (by simpa using hyj)
    obtain ⟨r, hr⟩ := exists_add_of_le hjm
    rw [hr] at hC hyC ⊢
    have e₁ : j + 1 + r - j = r + 1 := by rw [add_assoc, add_tsub_cancel_left, add_comm]
    rw [e₁] at hC hyC
    rw [add_tsub_cancel_left]
    have ht : IsSemiterm ℒₒᵣ 0 (numeral v : V) := numeral_semiterm _ _
    obtain ⟨w, hwl, hwb, hwr⟩ := exists_vec_bvar_term r (numeral v : V)
    have hws : IsSemitermVec ℒₒᵣ (r + 1) r w := by
      apply IsSemitermVec.iff.mpr ⟨hwl, ?_⟩
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hir | rfl
      · simp [hwb i hir, hir]
      · rw [hwr]
        exact IsSemiterm.def.mpr ⟨ht.isUTerm, le_trans (IsSemiterm.def.mp ht).2 (by simp)⟩
    have hC' : IsSemiformula ℒₒᵣ (r + 1 + 1) C := by simpa [add_assoc] using hC
    have hCw := hC'.subst hws.qVec
    use nf (subst ℒₒᵣ (qVec ℒₒᵣ w) C)
    constructor
    · exact hCw.nf
    · rw [allInstance, hyC, qqExss_succ, sndIdx_qqExs,
        substs1_qqExss ht (IsSemiformula.exs.mpr hC') hwl hwb hwr, substs_ex hC'.isUFormula,
        nf_qqExss (by simpa using hCw.isUFormula), nf_exs hCw.isUFormula]

lemma hide_of_ne_exs (hX : ∀ x ∈ X, IsInductionEntry c X x) (hψ : ∀ C, ψ ≠ ^∃ C) :
    hide X M ψ = ψ := by
  unfold hide
  split_ifs with h
  · obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨C, -, hC⟩ := exists_eq_qqExss_of_isInductionEntry hX hx
    exact absurd (by rw [hC, qqExss_exs]) (hψ _)
  · rfl

/-! ## End-sequents of embeddings -/

lemma natNotMem_mem_embeddingEndSequent (d M e X : V) :
    natNotMem M ∈ embeddingEndSequent d M e X :=
  mem_embeddingEndSequent_iff.mpr (Or.inl rfl)

lemma embeddedFormula_mem_embeddingEndSequent (hp : p ∈ fstIdx d) :
    embeddedFormula e X M p ∈ embeddingEndSequent d M e X :=
  mem_embeddingEndSequent_iff.mpr (Or.inr ⟨p, hp, rfl⟩)

/-- The end-sequent of the embedding of `d'` with `M'`, `e'` and `X' ⊇ X` is included in `Δ` when
`Δ` contains `natNotMem M'` and the end-sequent of the embedding of `d`, and each formula of `d'`
is closed either to the closed form of a formula of `d` or to a formula of `Δ`. -/
lemma embeddingEndSequent_subset {e' : V} (hX : X ⊆ X') (hM : natNotMem M' ∈ Δ)
    (hΔ : embeddingEndSequent d M e X ⊆ Δ)
    (h : ∀ r ∈ fstIdx d', (∃ r' ∈ fstIdx d, nf (fvSubst ℒₒᵣ e' r) = nf (fvSubst ℒₒᵣ e r')) ∨
      nf (fvSubst ℒₒᵣ e' r) ∈ Δ) :
    embeddingEndSequent d' M' e' X' ⊆ Δ := by
  intro ψ hψ
  rcases mem_embeddingEndSequent_iff.mp hψ with rfl | ⟨r, hr, rfl⟩
  · exact hM
  · unfold embeddedFormula hide
    split_ifs with hh
    · exact hM
    · rcases h r hr with ⟨r', hr', hrr'⟩ | h'
      · have hn : ¬∃ x ∈ X, π₁ x = nf (fvSubst ℒₒᵣ e r') := by
          rintro ⟨x, hx, hxe⟩
          exact hh ⟨x, hX hx, by rw [hxe, hrr']⟩
        have : embeddedFormula e X M r' = nf (fvSubst ℒₒᵣ e' r) := by
          simp only [embeddedFormula, hide, hn, hrr', ite_false]
        exact hΔ (this ▸ embeddedFormula_mem_embeddingEndSequent hr')
      · exact h'

/-! ## Conditions of embeddings of subderivations -/

lemma IsEmbeddingCondition.of_lt (h : IsEmbeddingCondition d M e X c)
    (hd' : CutFreeDerivation (∅ : Theory ℒₒᵣ) d') (ha : HasAtomicAxioms d') (hlt : d' < d)
    (hs : ∀ r ∈ fstIdx d', (ℒₒᵣ).IsSentence (fvSubst ℒₒᵣ e r)) :
    IsEmbeddingCondition d' M e X c :=
  ⟨hd', ha, le_trans hlt.le h.2.2.1, h.2.2.2.1, hs, h.2.2.2.2.2⟩

/-! ## Closed formulas -/

lemma closedFormula_and (he : IsSemitermVec ℒₒᵣ (len (environment D)) 0 (environment D))
    (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q) :
    closedFormula D (p ^⋏ q) = closedFormula D p ^⋏ closedFormula D q := by
  rw [closedFormula, fvSubst_and hp.isUFormula hq.isUFormula,
    nf_and (hp.fvSubst he).isUFormula (hq.fvSubst he).isUFormula]
  rfl

lemma closedFormula_or (he : IsSemitermVec ℒₒᵣ (len (environment D)) 0 (environment D))
    (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q) :
    closedFormula D (p ^⋎ q) = closedFormula D p ^⋎ closedFormula D q := by
  rw [closedFormula, fvSubst_or hp.isUFormula hq.isUFormula,
    nf_or (hp.fvSubst he).isUFormula (hq.fvSubst he).isUFormula]
  rfl

/-! ## Embeddings whose end-sequent is an axiom -/

lemma isLocallyCorrectAt_embedding_of_isAxiom (hA : IsAxiom (embeddingEndSequent d M e X)) (n : V) :
    IsLocallyCorrectAt (embedding d M e X c) n := by
  apply isLocallyCorrectAt_of_lastRule_eq_axiomLeaf
  · simp [embeddingRule, hA]
  · simpa using hA
  · rw [ordinalTag_embedding, lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _)]
    simp [zero_lt]

/-! ## Embeddings with an inflated immediate subproof -/

lemma cutRank_embeddingRule (D : V) : RuleTag.cutRank (embeddingRule D) = 0 := by
  unfold embeddingRule
  split_ifs <;> simp [RuleTag.cutRank_of_ne]

/-- An embedding whose `n`-th immediate subproof is a proper embedding of a smaller derivation
raised to `ω * (2 * d)`, introduced by a rule other than the axiom rule and the existential rule
with the step-down argument `fund 0`, is locally correct at `n` when its end-sequents fit. -/
lemma isLocallyCorrectAt_embedding_of_inflate {e' X' : V}
    (hr : embeddingRule ⟪d, M, e, X, c⟫ ≠ RuleTag.axiomLeaf)
    (h₅ : fstIdx (embeddingRule ⟪d, M, e, X, c⟫) ≠ 5)
    (hs : embeddingStep ⟪d, M, e, X, c⟫ = fund 0 (embeddingTag ⟪d, M, e, X, c⟫))
    (hp : embeddingPremise ⟪d, M, e, X, c⟫ n =
      inflate (omegaMulAdd (2 * d) 0) (embedding d' M' e' X' c))
    (hd : d' < d) (hq : IsEmbeddingCondition d' M' e' X' c)
    (hE : IsEndCorrectAt (embedding d M e X c) n) :
    IsLocallyCorrectAt (embedding d M e X c) n := by
  have hpr : premise (embedding d M e X c) n =
      inflate (omegaMulAdd (2 * d) 0) (embedding d' M' e' X' c) := by
    rw [premise_embedding hr, hp]
  have hα := (isProper_inflate_embedding hd (isProper_embedding.mpr hq)).2
  have hcut : IsCutCorrectAt (embedding d M e X c) n := by
    simp [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpr]
  have hacc : IsAccumulationCorrectAt (embedding d M e X c) n := by
    simp [IsAccumulationCorrectAt, hpr]
  have hτ : oadd (oadd 0 1 0) (2 * d + 1) 0 = omegaMulAdd (2 * d + 1) 0 := by
    simp [omegaMulAdd_of_ne_zero]
  have hstep : Shows (lastStep (embedding d M e X c))
      (addTerm (ordinalTag (premise (embedding d M e X c) n)) 0 1)
      (stepBase (embedding d M e X c)) (ordinalTag (embedding d M e X c)) := by
    have h := Shows.fund (nf_omegaMulAdd (2 * d + 1) 0) 0
    rw [stepDown_omegaMulAdd_zero] at h
    rw [lastStep_embedding, hs, hpr, hα, omegaMulAdd_add_one, ordinalTag_embedding, embeddingTag,
      embeddedDerivation_pair, hτ]
    exact h.mono (zero_le (a := stepBase (embedding d M e X c)))
  exact ⟨hcut, hacc, isStepCorrectAt_of_shows (by rwa [lastRule_embedding])
    (by rwa [lastRule_embedding]) hstep, hE⟩

/-! ## The conjunction rule -/

lemma isLocallyCorrectAt_embedding_andIntro
    (h : IsEmbeddingCondition (andIntro s p q dp dq) M e X c) (hpq : p ^⋏ q ∈ s)
    (hdp : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) dp (insert p s))
    (hdq : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) dq (insert q s)) (n : V) :
    IsLocallyCorrectAt (embedding (andIntro s p q dp dq) M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (andIntro s p q dp dq) M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  obtain ⟨hd, ha, hM, he, hs, hX⟩ := h
  have hfs := (CutFreeDerivation.case hd).1
  obtain ⟨hpf, hqf⟩ : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q :=
    IsSemiformula.and.mp (hfs _ (by simpa using hpq))
  have hev := isSemitermVec_of_eq_numeral fun i hi ↦ (he i hi).imp fun _ h ↦ h.2
  obtain ⟨hps, hqs⟩ : (ℒₒᵣ).IsSentence (fvSubst ℒₒᵣ e p) ∧ (ℒₒᵣ).IsSentence (fvSubst ℒₒᵣ e q) := by
    have := hs _ (by simpa using hpq)
    rw [fvSubst_and hpf.isUFormula hqf.isUFormula] at this
    exact Language.IsSemisentence.and_iff.mp this
  have hcond {d' r : V} (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert r s))
      (ha' : HasAtomicAxioms d') (hlt : d' < andIntro s p q dp dq)
      (hr : (ℒₒᵣ).IsSentence (fvSubst ℒₒᵣ e r)) : IsEmbeddingCondition d' M e X c := by
    apply IsEmbeddingCondition.of_lt ⟨hd, ha, hM, he, hs, hX⟩ hd'.2 ha' hlt
    rw [hd'.1]
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact hr
    · exact hs x (by simpa using hx)
  obtain ⟨hap, haq⟩ := HasAtomicAxioms.andIntro_iff.mp ha
  have hcD (x : V) : closedFormula ⟪andIntro s p q dp dq, M, e, X, c⟫ x = nf (fvSubst ℒₒᵣ e x) := by
    simp [closedFormula]
  have hrule : embeddingRule ⟪andIntro s p q dp dq, M, e, X, c⟫ =
      RuleTag.conjunction (nf (fvSubst ℒₒᵣ e p) ^⋏ nf (fvSubst ℒₒᵣ e q)) := by
    rw [← hcD, ← hcD, ← closedFormula_and (by simpa using hev) hpf hqf]
    simp [embeddingRule, hA, lastInference]
  have hstep : embeddingStep ⟪andIntro s p q dp dq, M, e, X, c⟫ =
      fund 0 (embeddingTag ⟪andIntro s p q dp dq, M, e, X, c⟫) := by
    simp [embeddingStep, hA, lastInference]
  have hmem : nf (fvSubst ℒₒᵣ e p) ^⋏ nf (fvSubst ℒₒᵣ e q) ∈
      embeddingEndSequent (andIntro s p q dp dq) M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := andIntro s p q dp dq) (p := p ^⋏ q) (by simpa using hpq)
    rwa [embeddedFormula, fvSubst_and hpf.isUFormula hqf.isUFormula,
      nf_and (hpf.fvSubst hev).isUFormula (hqf.fvSubst hev).isUFormula,
      hide_of_ne_exs hX (by simp [qqAnd, qqExs])] at this
  have hsub {d' r : V} (hd' : fstIdx d' = insert r s) :
      embeddingEndSequent d' M e X ⊆
        insert (nf (fvSubst ℒₒᵣ e r)) (embeddingEndSequent (andIntro s p q dp dq) M e X) := by
    apply embeddingEndSequent_subset (d := andIntro s p q dp dq) (M := M) (e := e) (X := X)
      (fun _ h ↦ h) (by simp [natNotMem_mem_embeddingEndSequent]) (fun _ h ↦ by simp [h])
    intro x hx
    rw [hd'] at hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · right
      simp
    · left
      exact ⟨x, by simpa using hx, rfl⟩
  have h₅ : fstIdx (embeddingRule ⟪andIntro s p q dp dq, M, e, X, c⟫) ≠ 5 := by simp [hrule]
  have hr : embeddingRule ⟪andIntro s p q dp dq, M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.conjunction, RuleTag.axiomLeaf]
  have hE : IsEndCorrectAt (embedding (andIntro s p q dp dq) M e X c) n := by
    apply isEndCorrectAt_of_lastRule_eq_conjunction (by rw [lastRule_embedding, hrule])
      (by simpa using hmem)
    · simpa [premise_embedding hr, embeddingPremise, lastInference, inflatedPremise, premiseLevel,
        embedWith] using hsub hdp.1
    · simpa [premise_embedding hr, embeddingPremise, lastInference, inflatedPremise, premiseLevel,
        embedWith] using hsub hdq.1
  rcases eq_or_ne n 1 with rfl | hn
  · exact isLocallyCorrectAt_embedding_of_inflate hr h₅ hstep
      (by simp [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith])
      (by simp) (hcond hdq haq (by simp) hqs) hE
  · exact isLocallyCorrectAt_embedding_of_inflate hr h₅ hstep
      (by simp [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith, hn])
      (by simp) (hcond hdp hap (by simp) hps) hE

/-! ## The disjunction rule -/

lemma isLocallyCorrectAt_embedding_orIntro
    (h : IsEmbeddingCondition (orIntro s p q d') M e X c) (hpq : p ^⋎ q ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert p (insert q s))) (n : V) :
    IsLocallyCorrectAt (embedding (orIntro s p q d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (orIntro s p q d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  have hX := h.2.2.2.2.2
  have hs := h.2.2.2.2.1
  obtain ⟨hpf, hqf⟩ : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q :=
    IsSemiformula.or.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hpq))
  have hev := isSemitermVec_of_eq_numeral fun i hi ↦ (h.2.2.2.1 i hi).imp fun _ h ↦ h.2
  obtain ⟨hps, hqs⟩ : (ℒₒᵣ).IsSentence (fvSubst ℒₒᵣ e p) ∧ (ℒₒᵣ).IsSentence (fvSubst ℒₒᵣ e q) := by
    have := hs _ (by simpa using hpq)
    rw [fvSubst_or hpf.isUFormula hqf.isUFormula] at this
    exact Language.IsSemisentence.or_iff.mp this
  have hcond : IsEmbeddingCondition d' M e X c := by
    apply h.of_lt hd'.2 (HasAtomicAxioms.orIntro_iff.mp h.2.1) (by simp)
    rw [hd'.1]
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact hps
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact hqs
    · exact hs x (by simpa using hx)
  have hcD (x : V) : closedFormula ⟪orIntro s p q d', M, e, X, c⟫ x = nf (fvSubst ℒₒᵣ e x) := by
    simp [closedFormula]
  have hrule : embeddingRule ⟪orIntro s p q d', M, e, X, c⟫ =
      RuleTag.disjunction (nf (fvSubst ℒₒᵣ e p) ^⋎ nf (fvSubst ℒₒᵣ e q)) := by
    rw [← hcD, ← hcD, ← closedFormula_or (by simpa using hev) hpf hqf]
    simp [embeddingRule, hA, lastInference]
  have hstep : embeddingStep ⟪orIntro s p q d', M, e, X, c⟫ =
      fund 0 (embeddingTag ⟪orIntro s p q d', M, e, X, c⟫) := by
    simp [embeddingStep, hA, lastInference]
  have hmem : nf (fvSubst ℒₒᵣ e p) ^⋎ nf (fvSubst ℒₒᵣ e q) ∈
      embeddingEndSequent (orIntro s p q d') M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := orIntro s p q d') (p := p ^⋎ q) (by simpa using hpq)
    rwa [embeddedFormula, fvSubst_or hpf.isUFormula hqf.isUFormula,
      nf_or (hpf.fvSubst hev).isUFormula (hqf.fvSubst hev).isUFormula,
      hide_of_ne_exs hX (by simp [qqOr, qqExs])] at this
  have hsub : embeddingEndSequent d' M e X ⊆ insert (nf (fvSubst ℒₒᵣ e p))
      (insert (nf (fvSubst ℒₒᵣ e q)) (embeddingEndSequent (orIntro s p q d') M e X)) := by
    apply embeddingEndSequent_subset (d := orIntro s p q d') (M := M) (e := e) (X := X)
      (fun _ h ↦ h) (by simp [natNotMem_mem_embeddingEndSequent]) (fun _ h ↦ by simp [h])
    intro x hx
    rw [hd'.1] at hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · right
      simp
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · right
      simp
    · left
      exact ⟨x, by simpa using hx, rfl⟩
  have hr : embeddingRule ⟪orIntro s p q d', M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.disjunction, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise ⟪orIntro s p q d', M, e, X, c⟫ n =
      inflate (omegaMulAdd (2 * orIntro s p q d') 0) (embedding d' M e X c) := by
    simp [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith]
  have hE : IsEndCorrectAt (embedding (orIntro s p q d') M e X c) n := by
    apply isEndCorrectAt_of_lastRule_eq_disjunction (by rw [lastRule_embedding, hrule])
      (by simpa using hmem)
    simpa [premise_embedding hr, hpre] using hsub
  exact isLocallyCorrectAt_embedding_of_inflate hr (by simp [hrule]) hstep (hpre n) (by simp) hcond
    hE

/-! ## Weakening -/

lemma isLocallyCorrectAt_embedding_wkRule (h : IsEmbeddingCondition (wkRule s d') M e X c)
    (hs' : fstIdx d' ⊆ s) (hd' : CutFreeDerivation (∅ : Theory ℒₒᵣ) d') (n : V) :
    IsLocallyCorrectAt (embedding (wkRule s d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (wkRule s d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  have hcond : IsEmbeddingCondition d' M e X c := by
    apply h.of_lt hd' (HasAtomicAxioms.wkRule_iff.mp h.2.1) (by simp)
    intro x hx
    exact h.2.2.2.2.1 x (by simpa using hs' hx)
  have hrule : embeddingRule ⟪wkRule s d', M, e, X, c⟫ = RuleTag.accumulation 0 := by
    have h₄ : (4 : V) ≤ 6 := by norm_num
    have h₇ : (6 : V) ≤ 7 := by norm_num
    simp [embeddingRule, hA, lastInference, h₄, h₇]
  have hr : embeddingRule ⟪wkRule s d', M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise ⟪wkRule s d', M, e, X, c⟫ n =
      inflate (omegaMulAdd (2 * wkRule s d') 0) (embedding d' M e X c) := by
    simp [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith]
  have hsub : embeddingEndSequent d' M e X ⊆ embeddingEndSequent (wkRule s d') M e X := by
    apply embeddingEndSequent_subset (fun _ h ↦ h) (natNotMem_mem_embeddingEndSequent _ _ _ _)
      (fun _ h ↦ h)
    intro x hx
    left
    exact ⟨x, by simpa using hs' hx, rfl⟩
  have hE : IsEndCorrectAt (embedding (wkRule s d') M e X c) n :=
    isEndCorrectAt_of_lastRule_eq_accumulation (by rw [lastRule_embedding, hrule])
      (by simpa [premise_embedding hr, hpre] using hsub) n
  exact isLocallyCorrectAt_embedding_of_inflate hr (by simp [hrule])
    (by simp [embeddingStep, hA, lastInference]) (hpre n) (by simp) hcond hE

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
