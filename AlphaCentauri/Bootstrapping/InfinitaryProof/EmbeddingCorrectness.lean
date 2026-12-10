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

variable {a b c d d' e i k m n p q r s t w x y A D M M' X X' Δ ψ dp dq : V}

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

lemma entry_spec (h : ∃ x ∈ X, π₁ x = ψ) : entry X ψ ∈ X ∧ π₁ (entry X ψ) = ψ := by
  have hP : 𝚺ᴬ₁-Predicate fun x : V ↦ x ∈ π₁ ⟪X, ψ⟫ ∧ π₁ x = π₂ ⟪X, ψ⟫ := by definability
  obtain ⟨x, hx, hxψ⟩ := h
  simpa [entry, entryBelow] using leastBelow_spec hP ⟨x, lt_of_mem hx, by simpa using ⟨hx, hxψ⟩⟩

lemma IsInductionEntry.mono (h : IsInductionEntry c X x) (hX : X ⊆ X') :
    IsInductionEntry c X' x := by
  obtain ⟨φ, hφ, m, hm, Z, hZ, j, hj, v, hv, rfl, hZs, hc, hjm, h₀, h₁⟩ := h
  exact ⟨φ, hφ, m, hm, Z, hZ, j, hj, v, hv, rfl, hZs, hc, hjm, h₀,
    fun hj ↦ (h₁ hj).imp fun _ hy ↦ ⟨hX hy.1, hy.2⟩⟩

/-- An entry `⟪φ, m, Z, j, w⟫` with `j < m` gives the entry `⟪φ', m, Z, j + 1, v⟫` of the instance
`φ'` of `φ` at `v`. -/
lemma IsInductionEntry.succ {φ m Z j w : V} (hy : IsInductionEntry c X ⟪φ, m, Z, j, w⟫)
    (hyX : ⟪φ, m, Z, j, w⟫ ∈ X') (hj : j < m) (v : V) :
    IsInductionEntry c X' ⟪allInstance φ v, m, Z, j + 1, v⟫ := by
  obtain ⟨φ', -, m', -, Z', -, j', -, w', -, he, hZ, hc, -, -, -⟩ := hy
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : φ = φ' ∧ m = m' ∧ Z = Z' ∧ j = j' ∧ w = w' := by simpa using he
  have h₁ := le_pair_right (allInstance φ v) ⟪m, Z, j + 1, v⟫
  have h₂ := le_pair_right m ⟪Z, j + 1, v⟫
  have h₃ := le_pair_right Z ⟪j + 1, v⟫
  exact ⟨allInstance φ v, by simp, m, le_trans (by simp) h₁, Z, le_trans (by simp) (h₂.trans h₁),
    j + 1, le_trans (by simp) (h₃.trans (h₂.trans h₁)), v,
    le_trans (by simp) (h₃.trans (h₂.trans h₁)), rfl, hZ, hc, lt_iff_succ_le.mp hj,
    fun h ↦ absurd h (by simp), fun _ ↦ ⟨⟪φ, m, Z, j, w⟫, hyX, by simp⟩⟩

/-! ## End-sequents of embeddings -/

lemma natNotMem_mem_embeddingEndSequent (d M e X : V) :
    natNotMem M ∈ embeddingEndSequent d M e X :=
  mem_embeddingEndSequent_iff.mpr (Or.inl rfl)

lemma embeddedFormula_mem_embeddingEndSequent (hp : p ∈ fstIdx d) :
    embeddedFormula e X M p ∈ embeddingEndSequent d M e X :=
  mem_embeddingEndSequent_iff.mpr (Or.inr ⟨p, hp, rfl⟩)

/-- The end-sequent of the embedding of `d'` with `M'`, `e'` and `X' ⊇ X` is included in `Δ` when
`Δ` contains `natNotMem M'` and the end-sequent of the embedding of `d`, and each formula of `d'`
whose closed form is not hidden by `X'` is closed either to the closed form of a formula of `d` or
to a formula of `Δ`. -/
lemma embeddingEndSequent_subset {e' : V} (hX : X ⊆ X') (hM : natNotMem M' ∈ Δ)
    (hΔ : embeddingEndSequent d M e X ⊆ Δ)
    (h : ∀ r ∈ fstIdx d', (¬∃ x ∈ X', π₁ x = nf (fvSubst ℒₒᵣ e' r)) →
      (∃ r' ∈ fstIdx d, nf (fvSubst ℒₒᵣ e' r) = nf (fvSubst ℒₒᵣ e r')) ∨
        nf (fvSubst ℒₒᵣ e' r) ∈ Δ) :
    embeddingEndSequent d' M' e' X' ⊆ Δ := by
  intro ψ hψ
  rcases mem_embeddingEndSequent_iff.mp hψ with rfl | ⟨r, hr, rfl⟩
  · exact hM
  · unfold embeddedFormula hide
    split_ifs with hh
    · exact hM
    · rcases h r hr hh with ⟨r', hr', hrr'⟩ | h'
      · have hn : ¬∃ x ∈ X, π₁ x = nf (fvSubst ℒₒᵣ e r') := by
          rintro ⟨x, hx, hxe⟩
          exact hh ⟨x, hX hx, by rw [hxe, hrr']⟩
        have : embeddedFormula e X M r' = nf (fvSubst ℒₒᵣ e' r) := by
          simp only [embeddedFormula, hide, hn, hrr', ite_false]
        exact hΔ (this ▸ embeddedFormula_mem_embeddingEndSequent hr')
      · exact h'

/-! ## Conditions of embeddings of subderivations -/

lemma IsEmbeddingCondition.of_lt (h : IsEmbeddingCondition d M e X c)
    (hd' : CutFreeDerivation (∅ : Theory ℒₒᵣ) d') (ha : HasAtomicAxioms d') (hlt : d' < d) :
    IsEmbeddingCondition d' M e X c :=
  ⟨hd', ha, le_trans hlt.le h.2.2.1, h.2.2.2.1, le_trans hlt.le h.2.2.2.2.1, h.2.2.2.2.2⟩

lemma IsEmbeddingCondition.isSemitermVec (h : IsEmbeddingCondition d M e X c) :
    IsSemitermVec ℒₒᵣ (len e) 0 e :=
  isSemitermVec_of_eq_numeral fun i hi ↦ (h.2.2.2.1 i hi).imp fun _ h ↦ h.2

lemma IsEmbeddingCondition.termShift_nth (h : IsEmbeddingCondition d M e X c) (hi : i < len e) :
    termShift ℒₒᵣ e.[i] = e.[i] := by
  obtain ⟨a, -, ha⟩ := h.2.2.2.1 i hi
  rw [ha, Arithmetic.numeral_shift]

/-- A semiformula coded by a number at most `d` is closed by `e`. -/
lemma IsEmbeddingCondition.isSemisentence_fvSubst (h : IsEmbeddingCondition d M e X c)
    (hp : IsSemiformula ℒₒᵣ n p) (hpd : p ≤ d) : (ℒₒᵣ).IsSemisentence n (fvSubst ℒₒᵣ e p) :=
  isSemisentence_fvSubst_of_le h.isSemitermVec (fun _ hi ↦ h.termShift_nth hi) hp
    (le_trans hpd h.2.2.2.2.1)

lemma IsEmbeddingCondition.isSentence (h : IsEmbeddingCondition d M e X c) (hp : p ∈ fstIdx d) :
    (ℒₒᵣ).IsSentence (fvSubst ℒₒᵣ e p) :=
  h.isSemisentence_fvSubst ((CutFreeDerivation.case h.1).1 p hp)
    (le_of_lt (lt_of_lt_of_le (lt_of_mem hp) (fstIdx_le_self d)))

/-- Closing an instance of `p` at a term `t` by `e` normalizes to the instance of the closed `p` at
the numeral of the value of `t`. -/
lemma IsEmbeddingCondition.nf_fvSubst_substs1 (h : IsEmbeddingCondition d M e X c)
    (hp : IsSemiformula ℒₒᵣ 1 p) (ht : IsTerm ℒₒᵣ t) (hpd : p ≤ d) (htd : t ≤ d) :
    nf (fvSubst ℒₒᵣ e (substs1 ℒₒᵣ t p)) =
      nf (substs1 ℒₒᵣ (numeral (termValue e t)) (nf (fvSubst ℒₒᵣ e p))) := by
  have hev := h.isSemitermVec
  have ht' : IsSemiterm ℒₒᵣ 0 (termFvSubst ℒₒᵣ e t) := ht.termFvSubst hev
  have hcl : (ℒₒᵣ).IsClosedTerm (termFvSubst ℒₒᵣ e t) :=
    ⟨ht', (termShift_eq_self_iff ht'.isUTerm).mp (termShift_termFvSubst_of_le hev.isUTerm
      (fun _ hi ↦ h.termShift_nth hi) ht (le_trans htd h.2.2.2.2.1))⟩
  have hnum : (ℒₒᵣ).IsClosedTerm (numeral (termValue e t) : V) :=
    ⟨numeral_semiterm 0 _, (termShift_eq_self_iff (numeral_semiterm 0 _).isUTerm).mp
      (Arithmetic.numeral_shift _)⟩
  rw [fvSubst_substs1 hev ht hp]
  apply nf_subst (m := 0) (by simp [ht']) (by simp [numeral_semiterm])
    _ (h.isSemisentence_fvSubst hp hpd).isSemiformula
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  have hv : termNf (numeral (termValue e t) : V) = numeral (termValue e t) := by
    rw [termNf_of_isClosedTerm hnum, termVal_numeral]
  simp [termNf_of_isClosedTerm hcl, hv]
  rfl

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

lemma closedFormula_all (he : IsSemitermVec ℒₒᵣ (len (environment D)) 0 (environment D))
    (hp : IsSemiformula ℒₒᵣ 1 p) : closedFormula D (^∀ p) = ^∀ closedFormula D p := by
  rw [closedFormula, fvSubst_all hp.isUFormula,
    nf_all (hp.fvSubst (he.weaken (zero_le (a := 1)))).isUFormula]
  rfl

lemma closedFormula_exs (he : IsSemitermVec ℒₒᵣ (len (environment D)) 0 (environment D))
    (hp : IsSemiformula ℒₒᵣ 1 p) : closedFormula D (^∃ p) = ^∃ closedFormula D p := by
  rw [closedFormula, fvSubst_exs hp.isUFormula,
    nf_exs (hp.fvSubst (he.weaken (zero_le (a := 1)))).isUFormula]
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
  have hX := h.2.2.2.2.2
  obtain ⟨hpf, hqf⟩ : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q :=
    IsSemiformula.and.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hpq))
  have hev := h.isSemitermVec
  obtain ⟨hap, haq⟩ := HasAtomicAxioms.andIntro_iff.mp h.2.1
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
    intro x hx _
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
      (by simp) (h.of_lt hdq.2 haq (by simp)) hE
  · exact isLocallyCorrectAt_embedding_of_inflate hr h₅ hstep
      (by simp [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith, hn])
      (by simp) (h.of_lt hdp.2 hap (by simp)) hE

/-! ## The disjunction rule -/

lemma isLocallyCorrectAt_embedding_orIntro
    (h : IsEmbeddingCondition (orIntro s p q d') M e X c) (hpq : p ^⋎ q ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert p (insert q s))) (n : V) :
    IsLocallyCorrectAt (embedding (orIntro s p q d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (orIntro s p q d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  have hX := h.2.2.2.2.2
  obtain ⟨hpf, hqf⟩ : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q :=
    IsSemiformula.or.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hpq))
  have hev := h.isSemitermVec
  have hcond := h.of_lt hd'.2 (HasAtomicAxioms.orIntro_iff.mp h.2.1) (by simp)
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
    intro x hx _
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
  have hcond := h.of_lt hd' (HasAtomicAxioms.wkRule_iff.mp h.2.1) (by simp)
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
    intro x hx _
    left
    exact ⟨x, by simpa using hs' hx, rfl⟩
  have hE : IsEndCorrectAt (embedding (wkRule s d') M e X c) n :=
    isEndCorrectAt_of_lastRule_eq_accumulation (by rw [lastRule_embedding, hrule])
      (by simpa [premise_embedding hr, hpre] using hsub) n
  exact isLocallyCorrectAt_embedding_of_inflate hr (by simp [hrule])
    (by simp [embeddingStep, hA, lastInference]) (hpre n) (by simp) hcond hE

/-! ## The shift rule -/

lemma isLocallyCorrectAt_embedding_shiftRule (h : IsEmbeddingCondition (shiftRule s d') M e X c)
    (hs' : s = setShift ℒₒᵣ (fstIdx d')) (hd' : CutFreeDerivation (∅ : Theory ℒₒᵣ) d') (n : V) :
    IsLocallyCorrectAt (embedding (shiftRule s d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (shiftRule s d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  have hev := h.isSemitermVec
  have hfs := (CutFreeDerivation.case hd').1
  have hsh {r : V} (hr : r ∈ fstIdx d') : shift ℒₒᵣ r ∈ fstIdx (shiftRule s d') := by
    rw [fstIdx_shiftRule, hs']
    exact shift_mem_setShift hr
  have heq {r : V} (hr : r ∈ fstIdx d') :
      fvSubst ℒₒᵣ (sndIdx e) r = fvSubst ℒₒᵣ e (shift ℒₒᵣ r) :=
    fvSubst_sndIdx hev (hfs r hr) (h.isSentence (hsh hr))
  have hcond : IsEmbeddingCondition d' M (sndIdx e) X c := by
    have hn : ∀ i < len (sndIdx e), ∃ a ≤ M, (sndIdx e).[i] = numeral a := by
      intro i hi
      rcases nil_or_adjoin e with rfl | ⟨y, e', rfl⟩
      · simp [sndIdx, pi₂_zero] at hi
      · rw [sndIdx_adjoin] at hi ⊢
        obtain ⟨a, ha, hae⟩ := h.2.2.2.1 (i + 1) (by simp [hi])
        exact ⟨a, ha, by simpa using hae⟩
    have hlen : d' ≤ len (sndIdx e) := by
      have hlt : d' < len e := lt_of_lt_of_le (by simp) h.2.2.2.2.1
      rcases nil_or_adjoin e with rfl | ⟨y, e', rfl⟩
      · simp at hlt
      · simpa [sndIdx_adjoin, lt_succ_iff_le] using hlt
    exact ⟨hd', HasAtomicAxioms.shiftRule_iff.mp h.2.1, le_trans (le_of_lt (by simp)) h.2.2.1, hn,
      hlen, h.2.2.2.2.2⟩
  have hrule : embeddingRule ⟪shiftRule s d', M, e, X, c⟫ = RuleTag.accumulation 0 := by
    have h₄ : (4 : V) ≤ 7 := by norm_num
    simp [embeddingRule, hA, lastInference, h₄]
  have hr : embeddingRule ⟪shiftRule s d', M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise ⟪shiftRule s d', M, e, X, c⟫ n =
      inflate (omegaMulAdd (2 * shiftRule s d') 0) (embedding d' M (sndIdx e) X c) := by
    simp [embeddingPremise, lastInference, shiftPremise, premiseLevel]
  have hsub :
      embeddingEndSequent d' M (sndIdx e) X ⊆ embeddingEndSequent (shiftRule s d') M e X := by
    apply embeddingEndSequent_subset (fun _ h ↦ h) (natNotMem_mem_embeddingEndSequent _ _ _ _)
      (fun _ h ↦ h)
    intro r hr _
    left
    exact ⟨shift ℒₒᵣ r, hsh hr, by rw [heq hr]⟩
  have hE : IsEndCorrectAt (embedding (shiftRule s d') M e X c) n :=
    isEndCorrectAt_of_lastRule_eq_accumulation (by rw [lastRule_embedding, hrule])
      (by simpa [premise_embedding hr, hpre] using hsub) n
  exact isLocallyCorrectAt_embedding_of_inflate hr (by simp [hrule])
    (by simp [embeddingStep, hA, lastInference]) (hpre n) (by simp) hcond hE

/-! ## Derivations of membership in `N` -/

lemma endSequent_natMemCuts_subset
    (ha : endSequent a ⊆ insert (natMem (argumentValue x 0)) {natNotMem M})
    (hb : endSequent b ⊆ insert (natMem (argumentValue x 1)) {natNotMem M}) (w : V) :
    endSequent (natMemCuts x a b w) ⊆ insert (natMem w) {natNotMem M} := by
  intro φ hφ
  simp only [natMemCuts, endSequent_cut, endSequent_axiomLeaf, endSequent_inflate, mem_cup_iff,
    mem_bitRemove_iff, complement_natMem] at hφ
  rcases hφ with ⟨h₁, ⟨h₀, hφ⟩ | ⟨h₀, hφ⟩⟩ | ⟨h₁, hφ⟩
  · simp [h₀, h₁] at hφ
    simp [hφ]
  · rcases mem_bitInsert_iff.mp (ha hφ) with rfl | hφ'
    · exact absurd rfl h₀
    · simp [mem_singleton_iff.mp hφ']
  · rcases mem_bitInsert_iff.mp (hb hφ) with rfl | hφ'
    · exact absurd rfl h₁
    · simp [mem_singleton_iff.mp hφ']

/-- The derivation `natMemDerivation e M t` of `termValue e t ∈ N` for a term `t` has an end-sequent
included in `{termValue e t ∈ N, M ∉ N}`, and cut rank and accumulation rank `0`. -/
lemma natMemDerivation_spec (he : IsUTermVec ℒₒᵣ (len e) e) (ht : IsUTerm ℒₒᵣ t) :
    endSequent (natMemDerivation e M t) ⊆ insert (natMem (termValue e t)) {natNotMem M} ∧
      cutRank (natMemDerivation e M t) = 0 ∧ accumulationRank (natMemDerivation e M t) = 0 := by
  induction t using ISigma1.sigma1_order_induction
  · definability
  case ind t ih =>
  have ht0 : t ≠ 0 := by
    rcases ht.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, -, -, rfl⟩ <;> simp [qqBvar, qqFvar, qqFunc]
  have hx (i : V) : argumentValue ⟪t, e, M⟫ i = termValue e (argument i t) := by
    simp [argumentValue]
  have hcuts {w : V} (hargs : IsUTerm ℒₒᵣ (argument 0 t) ∧ IsUTerm ℒₒᵣ (argument 1 t))
      (hw : w = termValue e t) :
      endSequent (natMemCuts ⟪t, e, M⟫ (natMemDerivation e M (argument 0 t))
          (natMemDerivation e M (argument 1 t)) w) ⊆ insert (natMem (termValue e t)) {natNotMem M} ∧
        cutRank (natMemCuts ⟪t, e, M⟫ (natMemDerivation e M (argument 0 t))
          (natMemDerivation e M (argument 1 t)) w) = 0 ∧
        accumulationRank (natMemCuts ⟪t, e, M⟫ (natMemDerivation e M (argument 0 t))
          (natMemDerivation e M (argument 1 t)) w) = 0 := by
    obtain ⟨h₀, h₀c, h₀a⟩ := ih _ (argument_lt ht0 0) hargs.1
    obtain ⟨h₁, h₁c, h₁a⟩ := ih _ (argument_lt ht0 1) hargs.2
    and_intros
    · rw [← hw]
      exact endSequent_natMemCuts_subset (by rwa [hx]) (by rwa [hx]) w
    · simp [natMemCuts, cutRank_cut, cutRank_inflate, h₀c, h₁c]
    · simp [natMemCuts, accumulationRank_cut, accumulationRank_inflate, h₀a, h₁a]
  rw [natMemDerivation_eq (argument_lt ht0 0) (argument_lt ht0 1), natMemDerivationStep]
  simp only [pi₁_pair]
  split_ifs with hs hp
  · have hargs : IsUTerm ℒₒᵣ (argument 0 t) ∧ IsUTerm ℒₒᵣ (argument 1 t) := by
      rw [hs, sumOfArguments] at ht
      simpa [Arithmetic.qqAdd] using ht
    apply hcuts hargs
    rw [hx, hx, ← termValue_qqAdd he hargs.1 hargs.2]
    exact congrArg _ hs.symm
  · have hargs : IsUTerm ℒₒᵣ (argument 0 t) ∧ IsUTerm ℒₒᵣ (argument 1 t) := by
      rw [hp, productOfArguments] at ht
      simpa [Arithmetic.qqMul] using ht
    apply hcuts hargs
    rw [hx, hx, ← termValue_qqMul he hargs.1 hargs.2]
    exact congrArg _ hp.symm
  · simp [natMemLeaf]

lemma ordinalTag_natMemDerivation (ht : IsUTerm ℒₒᵣ t) :
    ordinalTag (natMemDerivation e M t) = finiteOrdinal (2 * t + 2) := by
  induction t using ISigma1.sigma1_order_induction
  · definability
  case ind t ih =>
  have ht0 : t ≠ 0 := by
    rcases ht.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, -, -, rfl⟩ <;> simp [qqBvar, qqFvar, qqFunc]
  have h₂ : 2 * t + 1 + 1 = 2 * t + 2 := by rw [add_assoc, one_add_one_eq_two]
  rw [natMemDerivation_eq (argument_lt ht0 0) (argument_lt ht0 1), natMemDerivationStep]
  split_ifs <;>
    simp only [sumCuts, productCuts, natMemCuts, natMemLeaf, ordinalTag_cut, ordinalTag_axiomLeaf,
      pi₁_pair, omegaMulAdd_add_one, h₂]

/-! ## The `ω`-rule -/

lemma fvSubst_numeral_cons_free (he : IsSemitermVec ℒₒᵣ (len e) 0 e)
    (hp : IsSemiformula ℒₒᵣ 1 p) (hs : (ℒₒᵣ).IsSemisentence 1 (fvSubst ℒₒᵣ e p)) (n : V) :
    fvSubst ℒₒᵣ (numeral n ∷ e) (free ℒₒᵣ p) = substs1 ℒₒᵣ (numeral n) (fvSubst ℒₒᵣ e p) := by
  have hw : IsSemitermVec ℒₒᵣ (len (numeral n ∷ e)) 0 (numeral n ∷ e) := by
    simpa using IsSemitermVec.cons_iff.mpr ⟨numeral_semiterm 0 n, he⟩
  rw [free, fvSubst_substs1 hw (by simp : IsSemiterm ℒₒᵣ 0 (^&0 : V)) hp.shift,
    fvSubst_adjoin_shift he hp hs]
  simp [termFvSubst_fvar]

lemma universalFormula_allIntro (h : IsEmbeddingCondition (allIntro s p d') M e X c)
    (hp : ^∀ p ∈ s) :
    universalFormula ⟪allIntro s p d', M, e, X, c⟫ = ^∀ nf (fvSubst ℒₒᵣ e p) := by
  have hev := h.isSemitermVec
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.all.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
  rw [universalFormula, closedFormula_all (by simpa using hev) (by simpa using hpf)]
  simp [closedFormula]

lemma IsEmbeddingCondition.allIntro_instance (h : IsEmbeddingCondition (allIntro s p d') M e X c)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))
    (n : V) : IsEmbeddingCondition d' (max M n) (numeral n ∷ e) X c := by
  have hn : ∀ i < len (numeral n ∷ e), ∃ a ≤ max M n, (numeral n ∷ e).[i] = numeral a := by
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · exact ⟨n, le_max_right _ _, by simp⟩
    · obtain ⟨a, ha, hae⟩ := h.2.2.2.1 i (by simpa using hi)
      exact ⟨a, le_trans ha (le_max_left _ _), by simpa using hae⟩
  have hlt : d' < allIntro s p d' := by simp
  exact ⟨hd'.2, HasAtomicAxioms.allIntro_iff.mp h.2.1,
    le_trans hlt.le (le_trans h.2.2.1 (le_max_left _ _)), hn,
    le_trans hlt.le (le_trans h.2.2.2.2.1 (by simp)), h.2.2.2.2.2⟩

lemma embeddingEndSequent_allIntro_instance_subset
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))
    (n : V) :
    embeddingEndSequent d' (max M n) (numeral n ∷ e) X ⊆
      insert (natNotMem n) (insert (allInstance (universalFormula ⟪allIntro s p d', M, e, X, c⟫) n)
        (embeddingEndSequent (allIntro s p d') M e X)) := by
  rw [universalFormula_allIntro h hp]
  have hev := h.isSemitermVec
  have hfs := (CutFreeDerivation.case h.1).1
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.all.mp (hfs _ (by simpa using hp))
  have hps := h.isSemisentence_fvSubst hpf (le_of_lt (by simp))
  have hM' : natNotMem (max M n) ∈ insert (natNotMem n) (insert (allInstance (^∀ nf
      (fvSubst ℒₒᵣ e p)) n) (embeddingEndSequent (allIntro s p d') M e X)) := by
    rcases le_total M n with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h, natNotMem_mem_embeddingEndSequent]
  apply embeddingEndSequent_subset (d := allIntro s p d') (M := M) (e := e) (X := X)
    (fun _ h ↦ h) hM' (fun _ h ↦ by simp [h])
  intro r hr _
  rw [hd'.1] at hr
  rcases mem_bitInsert_iff.mp hr with rfl | hr
  · right
    have : nf (substs1 ℒₒᵣ (numeral n) (fvSubst ℒₒᵣ e p)) =
        nf (substs1 ℒₒᵣ (numeral n) (nf (fvSubst ℒₒᵣ e p))) :=
      nf_subst (m := 0) (by simp) (by simp) (fun _ _ ↦ rfl) hps.isSemiformula
    simp [fvSubst_numeral_cons_free hev hpf hps, allInstance, this, qqAll, sndIdx]
  · obtain ⟨r', hr', rfl⟩ := mem_setShift_iff.mp hr
    left
    exact ⟨r', by simpa using hr', by
      rw [fvSubst_adjoin_shift hev (hfs r' (by simpa using hr'))
        (h.isSentence (by simpa using hr'))]⟩

lemma isLocallyCorrectAt_embedding_allIntro_of_not_isBounded
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))
    (hb : ¬IsBounded (universalFormula ⟪allIntro s p d', M, e, X, c⟫)) (n : V) :
    IsLocallyCorrectAt (embedding (allIntro s p d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (allIntro s p d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  have hev := h.isSemitermVec
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.all.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
  have hrule : embeddingRule ⟪allIntro s p d', M, e, X, c⟫ =
      RuleTag.universal (universalFormula ⟪allIntro s p d', M, e, X, c⟫) := by
    simp [embeddingRule, hA, lastInference, hb]
  have hr : embeddingRule ⟪allIntro s p d', M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.universal, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise ⟪allIntro s p d', M, e, X, c⟫ n =
      inflate (omegaMulAdd (2 * allIntro s p d') 0)
        (embedding d' (max M n) (numeral n ∷ e) X c) := by
    simp [embeddingPremise, lastInference, universalPremise, hb, universalInstance, premiseLevel]
  have hmem : universalFormula ⟪allIntro s p d', M, e, X, c⟫ ∈
      embeddingEndSequent (allIntro s p d') M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := allIntro s p d') (p := ^∀ p) (by simpa using hp)
    rwa [embeddedFormula, fvSubst_all hpf.isUFormula,
      nf_all (hpf.fvSubst (hev.weaken (zero_le (a := 1)))).isUFormula,
      hide_of_ne_exs h.2.2.2.2.2 (by simp [qqAll, qqExs]), ← universalFormula_allIntro h hp] at this
  have hE : IsEndCorrectAt (embedding (allIntro s p d') M e X c) n :=
    isEndCorrectAt_of_lastRule_eq_universal (by rw [lastRule_embedding, hrule])
      (by simpa using hmem) (by
        simpa [premise_embedding hr, hpre] using
          embeddingEndSequent_allIntro_instance_subset h hp hd' n)
  exact isLocallyCorrectAt_embedding_of_inflate hr (by simp [hrule])
    (by simp [embeddingStep, hA, lastInference, hb]) (hpre n) (by simp)
    (h.allIntro_instance hd' n) hE

lemma isLocallyCorrectAt_embedding_allIntro_of_isBounded
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))
    (hb : IsBounded (universalFormula ⟪allIntro s p d', M, e, X, c⟫)) (n : V) :
    IsLocallyCorrectAt (embedding (allIntro s p d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (allIntro s p d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  set D := ⟪allIntro s p d', M, e, X, c⟫ with hD
  have hU := universalFormula_allIntro h hp
  have hev := h.isSemitermVec
  have hps : (ℒₒᵣ).IsSemisentence 1 (fvSubst ℒₒᵣ e p) := by
    apply h.isSemisentence_fvSubst _ (le_of_lt (by simp))
    simpa using IsSemiformula.all.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
  have h₄ : (4 : V) ≤ 7 := by norm_num
  have hrule : embeddingRule D = RuleTag.accumulation 0 := by
    simp [D, embeddingRule, hA, lastInference, hb, h₄]
  have hr : embeddingRule D ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hpre (n : V) :
      premise (embedding (allIntro s p d') M e X c) n = boundedUniversalPremise D := by
    rw [premise_embedding hr]
    simp [D, embeddingPremise, lastInference, universalPremise, hb]
  have hbound : IsUTerm ℒₒᵣ (universalBoundTerm D) := by
    obtain ⟨u, q, ⟨t, ht, rfl⟩, -, hq⟩ := IsBounded.of_all (by rwa [hU] at hb)
    rw [universalBoundTerm, hU, hq]
    simpa [argument, Arithmetic.qqNLT, qqNRel, qqOr, qqAll, sndIdx] using
      ht.isSemiterm.termBShift.isUTerm
  obtain ⟨hnE, hnc, hna⟩ := natMemDerivation_spec (M := M) hev.isUTerm hbound
  obtain ⟨m, hm⟩ : ∃ m, m = universalCounterexample D := ⟨_, rfl⟩
  have hcond := h.allIntro_instance hd' m
  have hα := (isProper_inflate_embedding (d := allIntro s p d') (by simp)
    (isProper_embedding.mpr hcond)).2
  have hsub := embeddingEndSequent_allIntro_instance_subset h hp hd' m
  rw [← hD] at hU hsub
  have hinst : inflate (premiseLevel D) (universalInstance D m) =
      inflate (omegaMulAdd (2 * allIntro s p d') 0)
        (embedding d' (max M m) (numeral m ∷ e) X c) := by
    simp [D, premiseLevel, universalInstance]
  have hcc : complement (complement (allInstance (universalFormula D) m)) =
      allInstance (universalFormula D) m := by
    have hu : IsUFormula ℒₒᵣ (allInstance (universalFormula D) m) := by
      rw [hU, allInstance]
      simpa [qqAll, sndIdx] using (hps.nf.substs1_numeral m).nf.isSemiformula.isUFormula
    rw [complement_of_isUFormula hu, complement_of_isUFormula hu.neg, hu.neg_neg]
  have henv : environment D = e := by simp [D]
  have hbd : bound D = M := by simp [D]
  have hcnm : counterexampleNatMem D = cut 0 (natMem (termValue e (universalBoundTerm D)))
      (axiomLeaf (ordinalTag (natMemDerivation e M (universalBoundTerm D)))
        (insert (natNotMem (termValue e (universalBoundTerm D))) {natMem m}))
      (natMemDerivation e M (universalBoundTerm D)) := by
    rw [counterexampleNatMem, henv, hbd, ← hm]
  have hbup : boundedUniversalPremise D =
      cut 0 (natMem m)
        (cut 0 (complement (allInstance (universalFormula D) m))
          (inflate (omegaMulAdd (2 * allIntro s p d') 0)
            (embedding d' (max M m) (numeral m ∷ e) X c))
          (axiomLeaf (premiseLevel D) {complement (allInstance (universalFormula D) m)}))
        (inflate (addTerm (premiseLevel D) 0 1) (counterexampleNatMem D)) := by
    rw [boundedUniversalPremise, ← hm, hinst]
  have hcut : IsCutCorrectAt (embedding (allIntro s p d') M e X c) n := by
    simp [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpre, hbup, hcnm, cutRank_cut,
      cutRank_inflate, hnc]
  have hacc : IsAccumulationCorrectAt (embedding (allIntro s p d') M e X c) n := by
    simp [IsAccumulationCorrectAt, hpre, hbup, hcnm,
      accumulationRank_cut, accumulationRank_inflate, hna]
  have h₂ : (2 : V) ≤ stepBase (embedding (allIntro s p d') M e X c) :=
    calc (2 : V) ≤ allIntro s p d' :=
          le_trans (le_trans (by norm_num : (2 : V) ≤ 3) le_add_self)
            (two_mul_add_three_le (by rw [tag_allIntro]; norm_num))
      _ ≤ M := h.2.2.1
      _ ≤ natBound (endSequent (embedding (allIntro s p d') M e X c)) := by
          rw [endSequent_embedding]
          exact le_natBound (natNotMem_mem_embeddingEndSequent _ _ _ _)
      _ ≤ stepBase (embedding (allIntro s p d') M e X c) := natBound_le_stepBase _
  have hτ : oadd (oadd 0 1 0) (2 * allIntro s p d' + 1) 0 =
      omegaMulAdd (2 * allIntro s p d' + 1) 0 := by
    simp [omegaMulAdd_of_ne_zero]
  have hstepD : embeddingStep D = fund 2 (embeddingTag D) := by
    simp [D, embeddingStep, hA, lastInference, hb]
  have hET : embeddingTag D = omegaMulAdd (2 * allIntro s p d' + 1) 0 := by
    rw [← hτ]
    simp [D, embeddingTag]
  have hstep : Shows (lastStep (embedding (allIntro s p d') M e X c))
      (addTerm (ordinalTag (premise (embedding (allIntro s p d') M e X c) n)) 0 1)
      (stepBase (embedding (allIntro s p d') M e X c))
      (ordinalTag (embedding (allIntro s p d') M e X c)) := by
    have hs := Shows.fund (nf_omegaMulAdd (2 * allIntro s p d' + 1) 0) 2
    rw [stepDown_omegaMulAdd_zero] at hs
    have h₃ : (0 : V) + 1 + 1 + 1 = 2 + 1 := by norm_num
    rw [lastStep_embedding, hstepD, hpre, hbup, ordinalTag_cut, ordinalTag_cut,
      hα, omegaMulAdd_add_one, omegaMulAdd_add_one, omegaMulAdd_add_one, h₃, ordinalTag_embedding,
      hET, hτ]
    exact hs.mono h₂
  have hE : IsEndCorrectAt (embedding (allIntro s p d') M e X c) n := by
    apply isEndCorrectAt_of_lastRule_eq_accumulation (by rw [lastRule_embedding, hrule])
    rw [hpre, hbup, hcnm, endSequent_embedding]
    intro φ hφ
    simp only [endSequent_cut, endSequent_inflate, endSequent_axiomLeaf, endSequent_embedding,
      mem_cup_iff, mem_bitRemove_iff, complement_natMem, hcc] at hφ
    rcases hφ with ⟨hφm, ⟨hφA, hφ⟩ | ⟨hφC, hφ⟩⟩ | ⟨hφm, ⟨hφv, hφ⟩ | ⟨hφv, hφ⟩⟩
    · rcases mem_bitInsert_iff.mp (hsub hφ) with rfl | hφ
      · exact absurd rfl hφm
      rcases mem_bitInsert_iff.mp hφ with rfl | hφ
      · exact absurd rfl hφA
      · exact hφ
    · exact absurd (mem_singleton_iff.mp hφ) hφC
    · rcases mem_bitInsert_iff.mp hφ with rfl | hφ
      · exact absurd rfl hφv
      · exact absurd (mem_singleton_iff.mp hφ) hφm
    · rcases mem_bitInsert_iff.mp (hnE hφ) with rfl | hφ
      · exact absurd rfl hφv
      · rw [mem_singleton_iff.mp hφ]
        exact natNotMem_mem_embeddingEndSequent _ _ _ _
  exact ⟨hcut, hacc, isStepCorrectAt_of_shows (by rwa [lastRule_embedding])
    (by rw [lastRule_embedding, hrule]; simp [RuleTag.accumulation]) hstep, hE⟩

/-! ## The existential rule -/

lemma existentialFormula_exsIntro (h : IsEmbeddingCondition (exsIntro s p t d') M e X c)
    (hp : ^∃ p ∈ s) :
    existentialFormula ⟪exsIntro s p t d', M, e, X, c⟫ = ^∃ nf (fvSubst ℒₒᵣ e p) := by
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.exs.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
  rw [existentialFormula, closedFormula_exs (by simpa using h.isSemitermVec) (by simpa using hpf)]
  simp [closedFormula]

lemma isLocallyCorrectAt_embedding_exsIntro_of_not_isHiddenExistential
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hH : ¬IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫) (n : V) :
    IsLocallyCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (exsIntro s p t d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hev := h.isSemitermVec
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.exs.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
  have hE := existentialFormula_exsIntro h hp
  rw [← hD] at hE
  have hw : witnessValue D = termValue e t := by simp [D, witnessValue]
  have hP : ¬IsParameterExistential D := fun h' ↦ hH h'.1
  have hrule : embeddingRule D = RuleTag.existential (witnessValue D) (existentialFormula D) := by
    simp [D, embeddingRule, hA, lastInference, hH]
  have hr : embeddingRule D ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.existential, RuleTag.axiomLeaf]
  have hstepD : embeddingStep D = fund 1 (embeddingTag D) := by
    simp [D, embeddingStep, hA, lastInference, hP]
  have hcond := h.of_lt hd'.2 (HasAtomicAxioms.exsIntro_iff.mp h.2.1) (by simp)
  obtain ⟨hnE, hnc, hna⟩ := natMemDerivation_spec (M := M) hev.isUTerm ht.isUTerm
  have hpre₀ (n : V) (hn : n ≠ 1) : premise (embedding (exsIntro s p t d') M e X c) n =
      inflate (omegaMulAdd (2 * exsIntro s p t d') 0) (natMemDerivation e M t) := by
    rw [premise_embedding hr]
    simp [D, embeddingPremise, lastInference, existentialPremiseAt, hP, hH, premiseLevel, hn]
  have hpre₁ (n : V) (hn : n = 1) : premise (embedding (exsIntro s p t d') M e X c) n =
      inflate (omegaMulAdd (2 * exsIntro s p t d') 0) (embedding d' M e X c) := by
    rw [premise_embedding hr]
    simp [D, embeddingPremise, lastInference, existentialPremiseAt, hP, hH, premiseLevel,
      existentialPremise, embedWith, hn]
  have hd0 : (0 : V) < 2 * exsIntro s p t d' :=
    mul_pos two_pos (pos_of_gt (d_lt_exsIntro s p t d'))
  have htag (n : V) : ordinalTag (premise (embedding (exsIntro s p t d') M e X c) n) =
      omegaMulAdd (2 * exsIntro s p t d') 0 := by
    rcases eq_or_ne n 1 with hn | hn
    · rw [hpre₁ n hn]
      exact (isProper_inflate_embedding (by simp) (isProper_embedding.mpr hcond)).2
    · rw [hpre₀ n hn]
      exact ordinalTag_inflate_omegaMulAdd (ordinalTag_natMemDerivation ht.isUTerm) (Or.inl hd0)
  have hcut : IsCutCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
    rcases eq_or_ne n 1 with hn | hn
    · simp [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpre₁ n hn]
    · simp [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpre₀ n hn, hnc]
  have hacc : IsAccumulationCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
    rcases eq_or_ne n 1 with hn | hn
    · simp [IsAccumulationCorrectAt, hpre₁ n hn]
    · simp [IsAccumulationCorrectAt, hpre₀ n hn, hna]
  have hτ : oadd (oadd 0 1 0) (2 * exsIntro s p t d' + 1) 0 =
      omegaMulAdd (2 * exsIntro s p t d' + 1) 0 := by
    simp [omegaMulAdd_of_ne_zero]
  have hET : embeddingTag D = omegaMulAdd (2 * exsIntro s p t d' + 1) 0 := by
    rw [← hτ]
    simp [D, embeddingTag]
  have hstep : Shows (lastStep (embedding (exsIntro s p t d') M e X c))
      (addTerm (ordinalTag (premise (embedding (exsIntro s p t d') M e X c) n)) 0 2)
      (stepBase (embedding (exsIntro s p t d') M e X c))
      (ordinalTag (embedding (exsIntro s p t d') M e X c)) := by
    have hs := Shows.fund (nf_omegaMulAdd (2 * exsIntro s p t d' + 1) 0) 1
    rw [stepDown_omegaMulAdd_zero, one_add_one_eq_two] at hs
    rw [lastStep_embedding, hstepD, htag, omegaMulAdd_zero_addTerm, ordinalTag_embedding, hET, hτ]
    exact hs.mono (le_trans (one_le_natBound _) (natBound_le_stepBase _))
  have hmem : existentialFormula D ∈ embeddingEndSequent (exsIntro s p t d') M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := exsIntro s p t d') (p := ^∃ p) (by simpa using hp)
    have hH' : ¬∃ x ∈ X, π₁ x = nf (fvSubst ℒₒᵣ e (^∃ p)) := by
      simpa [IsHiddenExistential, D, existentialFormula, closedFormula] using hH
    simp only [embeddedFormula, hide, hH', ite_false] at this
    simpa [D, existentialFormula, closedFormula] using this
  have hE₀ : endSequent (premise (embedding (exsIntro s p t d') M e X c) 0) ⊆
      insert (natMem (witnessValue D)) (endSequent (embedding (exsIntro s p t d') M e X c)) := by
    rw [hpre₀ 0 (by simp), endSequent_inflate, endSequent_embedding, hw]
    intro φ hφ
    rcases mem_bitInsert_iff.mp (hnE hφ) with rfl | hφ
    · simp
    · rw [mem_singleton_iff.mp hφ]
      simp [natNotMem_mem_embeddingEndSequent]
  have hE₁ : endSequent (premise (embedding (exsIntro s p t d') M e X c) 1) ⊆
      insert (allInstance (existentialFormula D) (witnessValue D))
        (endSequent (embedding (exsIntro s p t d') M e X c)) := by
    rw [hpre₁ 1 rfl, endSequent_inflate, endSequent_embedding, endSequent_embedding, hE, hw]
    apply embeddingEndSequent_subset (d := exsIntro s p t d') (M := M) (e := e) (X := X)
      (fun _ h ↦ h) (by simp [natNotMem_mem_embeddingEndSequent]) (fun _ h ↦ by simp [h])
    intro r hr _
    rw [hd'.1] at hr
    rcases mem_bitInsert_iff.mp hr with rfl | hr
    · right
      rw [h.nf_fvSubst_substs1 hpf ht (le_of_lt (by simp)) (le_of_lt (by simp))]
      simp [allInstance, qqExs, sndIdx]
    · left
      exact ⟨r, by simpa using hr, rfl⟩
  exact ⟨hcut, hacc, isStepCorrectAt_of_shows_existential
    (by rw [lastRule_embedding, hrule]; simp [RuleTag.existential]) hstep,
    isEndCorrectAt_of_lastRule_eq_existential (by rw [lastRule_embedding, hrule])
      (by simpa using hmem) hE₀ hE₁ n⟩

lemma isLocallyCorrectAt_embedding_exsIntro_of_isParameterExistential
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hP : IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (n : V) :
    IsLocallyCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (exsIntro s p t d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.exs.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
  have hE := existentialFormula_exsIntro h hp
  rw [← hD] at hE
  have hXD : hidden D = X := by simp [D]
  obtain ⟨hy, hyφ⟩ := entry_spec (by simpa [IsHiddenExistential, hXD] using hP.1)
  have hX' : ∀ x ∈ insert (instanceEntry D) X,
      IsInductionEntry c (insert (instanceEntry D) X) x := by
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · obtain ⟨φ, -, m, -, Z, -, j, -, w, -, hyeq, -⟩ := h.2.2.2.2.2 _ hy
      rw [hyeq] at hy hyφ
      have hj : j < m := by simpa [hidingEntry, hXD, hyeq] using hP.2
      have := (h.2.2.2.2.2 _ hy).succ (X' := insert (instanceEntry D) X)
        (mem_bitInsert_iff.mpr (Or.inr hy)) hj (witnessValue D)
      simp only [pi₁_pair] at hyφ
      simpa [instanceEntry, hidingEntry, hXD, hyeq, hyφ] using this
    · exact (h.2.2.2.2.2 x hx).mono fun _ h ↦ mem_bitInsert_iff.mpr (Or.inr h)
  have hcond : IsEmbeddingCondition d' M e (insert (instanceEntry D) X) c :=
    ⟨hd'.2, HasAtomicAxioms.exsIntro_iff.mp h.2.1, le_trans (le_of_lt (by simp)) h.2.2.1,
      h.2.2.2.1, le_trans (le_of_lt (by simp)) h.2.2.2.2.1, hX'⟩
  have h₄ : (4 : V) ≤ 5 := by norm_num
  have h₇ : (5 : V) ≤ 7 := by norm_num
  have hrule : embeddingRule D = RuleTag.accumulation 0 := by
    simp [D, embeddingRule, hA, lastInference, hP.1, h₄, h₇]
  have hr : embeddingRule D ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise D n = inflate (omegaMulAdd (2 * exsIntro s p t d') 0)
      (embedding d' M e (insert (instanceEntry D) X) c) := by
    simp [D, embeddingPremise, lastInference, existentialPremiseAt, hP, parameterPremise,
      premiseLevel]
  have hinst : nf (fvSubst ℒₒᵣ e (substs1 ℒₒᵣ t p)) = π₁ (instanceEntry D) := by
    rw [h.nf_fvSubst_substs1 hpf ht (le_of_lt (by simp)) (le_of_lt (by simp))]
    simp [instanceEntry, hE, allInstance, qqExs, sndIdx, D, witnessValue]
  have hsub : embeddingEndSequent d' M e (insert (instanceEntry D) X) ⊆
      embeddingEndSequent (exsIntro s p t d') M e X := by
    apply embeddingEndSequent_subset (d := exsIntro s p t d') (M := M) (e := e) (X := X)
      (fun _ h ↦ mem_bitInsert_iff.mpr (Or.inr h)) (natNotMem_mem_embeddingEndSequent _ _ _ _)
      (fun _ h ↦ h)
    intro r hr hh
    rw [hd'.1] at hr
    rcases mem_bitInsert_iff.mp hr with rfl | hr
    · exact absurd ⟨instanceEntry D, by simp, hinst.symm⟩ hh
    · left
      exact ⟨r, by simpa using hr, rfl⟩
  have hE' : IsEndCorrectAt (embedding (exsIntro s p t d') M e X c) n :=
    isEndCorrectAt_of_lastRule_eq_accumulation (by rw [lastRule_embedding, hrule])
      (by
        rw [premise_embedding hr, hpre, endSequent_inflate, endSequent_embedding,
          endSequent_embedding]
        exact hsub) n
  exact isLocallyCorrectAt_embedding_of_inflate hr (by rw [hrule]; simp [RuleTag.accumulation])
    (by simp [D, embeddingStep, hA, lastInference, hP]) (hpre n) (by simp) hcond hE'

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
