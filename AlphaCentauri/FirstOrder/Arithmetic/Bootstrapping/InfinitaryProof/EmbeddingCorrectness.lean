module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.Embedding
/-!
# Correctness of the embedding

The immediate subproofs of an embedding are proper and locally correct.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof

open OrdinalNotation StepDownArgument InternalMeasures
open Arithmetic (numeral numeral_semiterm)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

open EmbeddingData

variable {a b c d d' e i k m n p q r s t w x y A D M M' X X' Δ ψ dp dq : V}

/-! ## Hidden formulas -/

/-- The formula of an entry `⟪φ, m, Z, j, v⟫` of `X` is the closed normal form of the negated
prenex induction axiom of some `Q` of rank at most `c` with `m - j` parameters. -/
lemma exists_eq_nf_of_isInductionEntry (hX : ∀ x ∈ X, IsInductionEntry c X x) (hx : x ∈ X) :
    ∃ Q, IsSemiformula ℒₒᵣ (π₁ (π₂ x) - π₁ (π₂ (π₂ (π₂ x))) + 1) Q ∧
      (∃ i ≤ c, IsSigmaPrenex i Q) ∧
        π₁ x = nf (neg ℒₒᵣ (prenexInductionAxiom (π₁ (π₂ x) - π₁ (π₂ (π₂ (π₂ x)))) Q)) := by
  suffices ∀ j, ∀ x ∈ X, π₁ (π₂ (π₂ (π₂ x))) = j → ∃ Q, IsSemiformula ℒₒᵣ (π₁ (π₂ x) - j + 1) Q ∧
      (∃ i ≤ c, IsSigmaPrenex i Q) ∧ π₁ x = nf (neg ℒₒᵣ (prenexInductionAxiom (π₁ (π₂ x) - j) Q)) by
    exact this _ x hx rfl
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro x hx hj
    obtain ⟨φ, -, m, -, Z, -, j, -, v, -, rfl, hZ, hZk, -, h₀, -⟩ := hX x hx
    simp only [pi₂_pair, pi₁_pair] at hj ⊢
    subst hj
    rw [tsub_zero]
    exact ⟨Z, hZ.isSemiformula, hZk, h₀ rfl⟩
  case succ j ih =>
    intro x hx hj
    obtain ⟨φ, -, m, -, Z, -, j', -, v, -, rfl, -, -, hjm, -, h₁⟩ := hX x hx
    simp only [pi₂_pair, pi₁_pair] at hj ⊢
    subst hj
    obtain ⟨y, hy, rfl, -, hyj, rfl⟩ := h₁ (by simp)
    obtain ⟨Q, hQ, ⟨k, hk, hQk⟩, hyQ⟩ := ih y hy (by simpa using hyj)
    obtain ⟨r, hr⟩ := exists_add_of_le hjm
    rw [hr] at hQ hyQ ⊢
    have e₁ : j + 1 + r - j = r + 1 := by rw [add_assoc, add_tsub_cancel_left, add_comm]
    rw [e₁] at hQ hyQ
    rw [add_tsub_cancel_left]
    have ht : IsSemiterm ℒₒᵣ 0 (numeral v : V) := numeral_semiterm _ _
    obtain ⟨w, hwl, hwb, hwr⟩ := exists_vec_bvar_term r (numeral v : V)
    have hws : IsSemitermVec ℒₒᵣ (r + 1) r w := by
      apply IsSemitermVec.iff.mpr ⟨hwl, ?_⟩
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hir | rfl
      · simp [hwb i hir, hir]
      · rw [hwr]
        exact numeral_semiterm _ _
    have hQ' : IsSemiformula ℒₒᵣ (r + 1 + 1) Q := by simpa [add_assoc] using hQ
    have hQs := hQ'.subst hws.qVec
    have hM := isSemiformula_prenexInductionMatrix hQ'
    have hM' := isSemiformula_prenexInductionMatrix hQs
    have hC : IsSemiformula ℒₒᵣ (r + 1 + 1) (^∀ neg ℒₒᵣ (prenexInductionMatrix (r + 1) Q)) :=
      IsSemiformula.all.mpr (by rw [add_assoc (r + 1) 1 1, one_add_one_eq_two]; exact hM.neg)
    have hC' : IsSemiformula ℒₒᵣ (r + 1)
        (^∀ neg ℒₒᵣ (prenexInductionMatrix r (subst ℒₒᵣ (qVec ℒₒᵣ w) Q))) :=
      IsSemiformula.all.mpr (by rw [add_assoc r 1 1, one_add_one_eq_two]; exact hM'.neg)
    have hqq : IsSemitermVec ℒₒᵣ (r + 1 + 2) (r + 2) (qVec ℒₒᵣ (qVec ℒₒᵣ w)) := by
      have := hws.qVec.qVec
      rwa [show r + 1 + 1 + 1 = r + 1 + 2 by rw [add_assoc (r + 1), one_add_one_eq_two],
        show r + 1 + 1 = r + 2 by rw [add_assoc, one_add_one_eq_two]] at this
    use subst ℒₒᵣ (qVec ℒₒᵣ w) Q, hQs, ⟨k, hk, IsSigmaPrenex.subst hws.qVec hQ' hQk⟩
    rw [neg_prenexInductionAxiom (by simpa [add_assoc] using hQ)] at hyQ
    rw [allInstance, hyQ, neg_prenexInductionAxiom hQs, nf_qqExss (by simpa using hC.isUFormula),
      nf_exs hC.isUFormula, qqExss_succ, sndIdx_qqExs,
      substs1_qqExss ht (IsSemiformula.exs.mpr hC.nf) hwl hwb hwr, substs_ex hC.nf.isUFormula,
      nf_qqExss (by simpa using (hC.nf.subst hws.qVec).isUFormula),
      nf_exs (hC.nf.subst hws.qVec).isUFormula, nf_qqExss (by simpa using hC'.isUFormula),
      nf_exs hC'.isUFormula, ← nf_subst hws.qVec hws.qVec (fun _ _ ↦ rfl) hC,
      substs_all (by simpa using hM.neg.isUFormula), substs_neg hM hqq,
      subst_qVec_qVec_prenexInductionMatrix hQ' hwl hwb hwr]

/-- Instantiating the negated prenex induction axiom of `Q` without parameters at `s`. -/
lemma allInstance_nf_neg_prenexInductionAxiom {Q : V} (hQ : IsSemiformula ℒₒᵣ 1 Q) (s : V) :
    allInstance (nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q))) s =
      ^∀ nf (subst ℒₒᵣ (qVec ℒₒᵣ ?[numeral s]) (neg ℒₒᵣ (prenexInductionMatrix 0 Q))) := by
  have hM : IsSemiformula ℒₒᵣ 2 (prenexInductionMatrix 0 Q) := by
    simpa using isSemiformula_prenexInductionMatrix (V := V) (m := 0) (by simpa using hQ)
  have hN := hM.neg
  have hs : IsSemitermVec ℒₒᵣ 1 0 (?[numeral s] : V) := by simp [numeral_semiterm]
  have hqs : IsSemitermVec ℒₒᵣ 2 1 (qVec ℒₒᵣ ?[numeral s] : V) := by
    simpa only [zero_add, one_add_one_eq_two] using hs.qVec
  rw [neg_prenexInductionAxiom (by simpa using hQ), qqExss_zero, nf_exs (by simp [hN.isUFormula]),
    nf_all hN.isUFormula, allInstance, sndIdx_qqExs, substs1, substs_all hN.isUFormula.nf,
    nf_all (hN.nf.subst hqs).isUFormula, ← nf_subst hqs hqs (fun _ _ ↦ rfl) hN]

/-- Instantiating the negated prenex induction axiom of `Q` without parameters at `s` and then
at `i`. -/
lemma allInstance_allInstance_nf_neg_prenexInductionAxiom {Q : V} (hQ : IsSemiformula ℒₒᵣ 1 Q)
    (s i : V) :
    allInstance (allInstance (nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q))) s) i =
      nf (substs1 ℒₒᵣ (numeral 0) Q) ^⋏
        ((neg ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral i) Q)) ^⋎ nf (substs1 ℒₒᵣ (numeral (i + 1)) Q)) ^⋏
          neg ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral s) Q))) := by
  have hM : IsSemiformula ℒₒᵣ 2 (prenexInductionMatrix 0 Q) := by
    simpa using isSemiformula_prenexInductionMatrix (V := V) (m := 0) (by simpa using hQ)
  have hN := hM.neg
  have hs : IsSemitermVec ℒₒᵣ 1 0 (?[numeral s] : V) := by simp [numeral_semiterm]
  have hqs : IsSemitermVec ℒₒᵣ 2 1 (qVec ℒₒᵣ ?[numeral s] : V) := by
    simpa only [zero_add, one_add_one_eq_two] using hs.qVec
  have hNs := hN.subst hqs
  have hi : IsSemitermVec ℒₒᵣ 1 0 (?[numeral i] : V) := by simp [numeral_semiterm]
  have hw : termSubstVec ℒₒᵣ 2 ?[numeral i] (qVec ℒₒᵣ ?[numeral s]) =
      (?[numeral i, numeral s] : V) := by
    simp [qVec, Arithmetic.numeral_substs hi]
  have hw₂ : IsSemitermVec ℒₒᵣ 2 0 (?[numeral i, numeral s] : V) := by simp [numeral_semiterm]
  have hA {t : V} (ht : IsSemiterm ℒₒᵣ 2 t) : IsSemiformula ℒₒᵣ 2 (prenexInductionAtom 0 Q t) := by
    rw [prenexInductionAtom, bvarVec_zero]
    exact hQ.subst (by simp [ht])
  have h₀ : IsSemiterm ℒₒᵣ 2 (numeral 0 : V) := numeral_semiterm _ _
  have h₁ : IsSemiterm ℒₒᵣ 2 (^#0 : V) := by simp
  have h₂ : IsSemiterm ℒₒᵣ 2 (^#0 ^+ numeral 1 : V) := by simp [Arithmetic.qqAdd]
  have h₃ : IsSemiterm ℒₒᵣ 2 (^#1 : V) := IsSemiterm.bvar.mpr one_lt_two
  have h₁₂ := IsSemiformula.and.mpr ⟨hA h₁, (hA h₂).neg⟩
  have e {t : V} (ht : IsSemiterm ℒₒᵣ 2 t) := subst_prenexInductionAtom_zero hQ hw₂ ht
  rw [allInstance_nf_neg_prenexInductionAxiom hQ, allInstance, sndIdx_qqAll, substs1,
    ← nf_subst hi hi (fun _ _ ↦ rfl) hNs,
    substs_substs hN hi hqs, hw, substs_neg hM hw₂, prenexInductionMatrix,
    substs_or (hA h₀).neg.isUFormula (IsSemiformula.or.mpr ⟨h₁₂, hA h₃⟩).isUFormula,
    substs_or h₁₂.isUFormula (hA h₃).isUFormula,
    substs_and (hA h₁).isUFormula (hA h₂).neg.isUFormula, substs_neg (hA h₀) hw₂,
    substs_neg (hA h₂) hw₂, e h₀, e h₁, e h₂, e h₃]
  have ht₁ : termSubst ℒₒᵣ ?[numeral i, numeral s] (^#0 : V) = numeral i := by simp
  have ht₃ : termSubst ℒₒᵣ ?[numeral i, numeral s] (^#1 : V) = numeral s := by simp
  have ht₂ : termSubst ℒₒᵣ ?[numeral i, numeral s] (^#0 ^+ numeral 1 : V) =
      numeral i ^+ numeral 1 := by
    rw [Arithmetic.qqAdd, Arithmetic.qqAdd,
      termSubst_func (by simp) (IsUTermVec.mkSeq₂_iff.mpr ⟨by simp, Arithmetic.numeral_uterm 1⟩),
      termSubstVec_cons₂ (by simp) (Arithmetic.numeral_uterm 1), ht₁,
      Arithmetic.numeral_substs hw₂]
  have hS {t : V} (ht : IsSemiterm ℒₒᵣ 0 t) : IsUFormula ℒₒᵣ (substs1 ℒₒᵣ t Q) :=
    (hQ.subst (m := 0) (by simp [ht])).isUFormula
  have hc : (ℒₒᵣ).IsClosedTerm (numeral i ^+ numeral 1 : V) := by
    rw [Arithmetic.qqAdd]
    apply (Language.IsClosedSemiterm.func_iff (by simp) (IsUTermVec.mkSeq₂_iff.mpr
      ⟨Arithmetic.numeral_uterm i, Arithmetic.numeral_uterm 1⟩)).mpr
    intro j hj
    rcases zero_or_succ j with rfl | ⟨j, rfl⟩
    · simp
    · obtain rfl : j = 0 := by simpa [← one_add_one_eq_two] using hj
      simpa using Language.IsClosedSemiterm.numeral (V := V) 0 1
  have hsucc : termNf (numeral i ^+ numeral 1 : V) = termNf (numeral (i + 1)) := by
    rw [termNf_of_isClosedTerm hc, termNf_of_isClosedTerm (.numeral 0 _), termVal_numeral,
      termVal_add (Arithmetic.numeral_uterm i) (Arithmetic.numeral_uterm 1), termVal_numeral,
      termVal_numeral]
  rw [Arithmetic.numeral_substs hw₂ 0, ht₁, ht₂, ht₃]
  simp only [neg_or, neg_and, nf_and, nf_or, nf_neg, IsUFormula.neg_neg, hS (numeral_semiterm 0 0),
    hS (numeral_semiterm 0 i), hS (numeral_semiterm 0 s), hS (t := numeral i ^+ numeral 1)
    (by simp [Arithmetic.qqAdd, numeral_semiterm]), IsUFormula.neg, IsUFormula.and, IsUFormula.or,
    and_self]
  rw [nf_substs1_congr hQ (by simp [Arithmetic.qqAdd, numeral_semiterm]) (numeral_semiterm 0 _)
    hsucc]

/-- The closed normal form of the negated prenex induction axiom of `Q` without parameters. -/
lemma nf_neg_prenexInductionAxiom_zero {Q : V} (hQ : IsSemiformula ℒₒᵣ 1 Q) :
    nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q)) =
      ^∃ ^∀ (nf (prenexInductionAtom 0 Q (numeral 0)) ^⋏
        ((neg ℒₒᵣ (nf Q) ^⋎ nf (prenexInductionAtom 0 Q (^#0 ^+ numeral 1))) ^⋏
          neg ℒₒᵣ (nf (prenexInductionAtom 0 Q ^#1)))) := by
  have hA {t : V} (ht : IsSemiterm ℒₒᵣ 2 t) : IsSemiformula ℒₒᵣ 2 (prenexInductionAtom 0 Q t) := by
    rw [prenexInductionAtom, bvarVec_zero]
    exact hQ.subst (by simp [ht])
  have h₀ : IsSemiterm ℒₒᵣ 2 (numeral 0 : V) := numeral_semiterm _ _
  have h₂ : IsSemiterm ℒₒᵣ 2 (^#0 ^+ numeral 1 : V) := by simp [Arithmetic.qqAdd]
  have h₃ : IsSemiterm ℒₒᵣ 2 (^#1 : V) := IsSemiterm.bvar.mpr one_lt_two
  have hQ₀ : prenexInductionAtom 0 Q ^#0 = Q := by
    rw [prenexInductionAtom, bvarVec_zero]
    apply subst_eq_self_of_le hQ (by simp) le_rfl
    intro i hi
    rw [lt_one_iff_eq_zero.mp hi]
    simp
  have hM : IsSemiformula ℒₒᵣ 2 (prenexInductionMatrix 0 Q) := by
    simpa using isSemiformula_prenexInductionMatrix (V := V) (m := 0) (by simpa using hQ)
  rw [neg_prenexInductionAxiom (by simpa using hQ), qqExss_zero,
    nf_exs (by simp [hM.neg.isUFormula]), nf_all hM.neg.isUFormula, prenexInductionMatrix, hQ₀]
  simp only [neg_or, neg_and, nf_and, nf_or, nf_neg, IsUFormula.neg_neg, hQ.isUFormula,
    (hA h₀).isUFormula, (hA h₂).isUFormula, (hA h₃).isUFormula, IsUFormula.neg, IsUFormula.and,
    IsUFormula.or, and_self]

lemma isSentence_inductionAxiomInstance {Q : V} (hQ : (ℒₒᵣ).IsSemisentence 1 Q) (v : V) :
    (ℒₒᵣ).IsSentence (inductionAxiomInstance Q v) := by
  have hM := isSemisentence_prenexInductionMatrix (m := 0) (Z := Q) (by simpa using hQ)
  have hφ : (ℒₒᵣ).IsSentence (nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q))) := by
    rw [neg_prenexInductionAxiom (by simpa using hQ.isSemiformula)]
    apply Language.IsSemisentence.nf
    simpa [Language.IsSemisentence.exs_iff, Language.IsSemisentence.all_iff,
      one_add_one_eq_two] using hM
  rw [nf_neg_prenexInductionAxiom_zero hQ.isSemiformula] at hφ
  rw [inductionAxiomInstance, nf_neg_prenexInductionAxiom_zero hQ.isSemiformula]
  exact isSentence_allInstance_exs (by simpa using Language.IsSemisentence.exs_iff.mp hφ) v

lemma hide_of_ne_exs (hX : ∀ x ∈ X, IsInductionEntry c X x) (hψ : ∀ C, ψ ≠ ^∃ C) :
    hide X M ψ = ψ := by
  unfold hide
  split_ifs with h
  · obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨Q, hQ, -, hC⟩ := exists_eq_nf_of_isInductionEntry hX hx
    have hM := isSemiformula_prenexInductionMatrix hQ
    rw [neg_prenexInductionAxiom hQ, nf_qqExss (by simp [hM.isUFormula]),
      nf_exs (by simp [hM.isUFormula])] at hC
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

lemma IsEmbeddingCondition.isSemiformula_allIntro
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s) :
    IsSemiformula ℒₒᵣ 1 p := by
  simpa using IsSemiformula.all.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))

lemma IsEmbeddingCondition.isSemiformula_exsIntro
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) :
    IsSemiformula ℒₒᵣ 1 p := by
  simpa using IsSemiformula.exs.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))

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

/-! ## Embeddings whose end-sequent is an axiom -/

lemma isLocallyCorrectAt_embedding_of_isAxiom (hA : IsAxiom (embeddingEndSequent d M e X)) (n : V) :
    IsLocallyCorrectAt (embedding d M e X c) n := by
  apply isLocallyCorrectAt_of_lastRule_eq_axiomLeaf
  · simp [embeddingRule, hA]
  · simpa using hA
  · rw [ordinalTag_embedding]
    exact one_lt_embeddingOrdinal d c

/-! ## Embeddings with an inflated immediate subproof -/

lemma cutRank_embeddingRule (D : V) : RuleTag.cutRank (embeddingRule D) = 0 := by
  unfold embeddingRule
  split_ifs <;> simp [RuleTag.cutRank_of_ne]

/-- The last step-down argument of the embedding of `d` with `embeddingStep` equal to
`levelStep i` shows `premiseOrdinal d c + (i + 1)` below its ordinal tag. -/
lemma shows_lastStep_embedding {i : V}
    (hs : embeddingStep ⟪d, M, e, X, c⟫ = levelStep i ⟪d, M, e, X, c⟫) (hi : i ≤ 2)
    (hb : i ≤ stepBase (embedding d M e X c)) :
    Shows (lastStep (embedding d M e X c)) (addTerm (premiseOrdinal d c) 0 (i + 1))
      (stepBase (embedding d M e X c)) (ordinalTag (embedding d M e X c)) := by
  have h := shows_levelStep hi ⟪d, M, e, X, c⟫
  simp only [premiseLevel, embeddingTag, embeddedDerivation_pair, rank_pair] at h
  rw [lastStep_embedding, hs, ordinalTag_embedding]
  exact h.mono hb

/-- An embedding whose `n`-th immediate subproof is an embedding of a smaller derivation raised to
`premiseOrdinal d c`, introduced by a rule other than the axiom rule and the existential rule with
the step-down argument `levelStep 0`, is locally correct at `n` when its end-sequents fit. -/
lemma isLocallyCorrectAt_embedding_of_inflate {e' X' : V}
    (hr : embeddingRule ⟪d, M, e, X, c⟫ ≠ RuleTag.axiomLeaf)
    (h₅ : fstIdx (embeddingRule ⟪d, M, e, X, c⟫) ≠ 5)
    (hs : embeddingStep ⟪d, M, e, X, c⟫ = levelStep 0 ⟪d, M, e, X, c⟫)
    (hp : embeddingPremise ⟪d, M, e, X, c⟫ n =
      inflate (premiseOrdinal d c) (embedding d' M' e' X' c))
    (hd : d' < d) (hE : IsEndCorrectAt (embedding d M e X c) n) :
    IsLocallyCorrectAt (embedding d M e X c) n := by
  have hpr : premise (embedding d M e X c) n =
      inflate (premiseOrdinal d c) (embedding d' M' e' X' c) := by
    rw [premise_embedding hr, hp]
  have hcut : IsCutCorrectAt (embedding d M e X c) n := by
    simp [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpr]
  have hacc : IsAccumulationCorrectAt (embedding d M e X c) n := by
    simp [IsAccumulationCorrectAt, hpr]
  have hstep : Shows (lastStep (embedding d M e X c))
      (addTerm (ordinalTag (premise (embedding d M e X c) n)) 0 1)
      (stepBase (embedding d M e X c)) (ordinalTag (embedding d M e X c)) := by
    rw [hpr, ordinalTag_inflate_embedding hd, ← zero_add (1 : V)]
    exact shows_lastStep_embedding hs zero_le zero_le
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
  have hcl : nf (fvSubst ℒₒᵣ e (p ^⋏ q)) = nf (fvSubst ℒₒᵣ e p) ^⋏ nf (fvSubst ℒₒᵣ e q) := by
    rw [fvSubst_and hpf.isUFormula hqf.isUFormula,
      nf_and (hpf.fvSubst hev).isUFormula (hqf.fvSubst hev).isUFormula]
  have hrule : embeddingRule ⟪andIntro s p q dp dq, M, e, X, c⟫ =
      RuleTag.conjunction (nf (fvSubst ℒₒᵣ e p) ^⋏ nf (fvSubst ℒₒᵣ e q)) := by
    rw [← hcl, ← hcD]
    simp [embeddingRule, hA, lastInference]
  have hstep : embeddingStep ⟪andIntro s p q dp dq, M, e, X, c⟫ =
      levelStep 0 ⟪andIntro s p q dp dq, M, e, X, c⟫ := by
    simp [embeddingStep, hA, lastInference]
  have hmem : nf (fvSubst ℒₒᵣ e p) ^⋏ nf (fvSubst ℒₒᵣ e q) ∈
      embeddingEndSequent (andIntro s p q dp dq) M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := andIntro s p q dp dq) (p := p ^⋏ q) (by simpa using hpq)
    rwa [embeddedFormula, hcl, hide_of_ne_exs hX (by simp [qqAnd, qqExs])] at this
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
  · exact isLocallyCorrectAt_embedding_of_inflate (d' := dq) (M' := M) (e' := e) (X' := X) hr h₅
      hstep (by simp [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith])
      (by simp) hE
  · exact isLocallyCorrectAt_embedding_of_inflate (d' := dp) (M' := M) (e' := e) (X' := X) hr h₅
      hstep
      (by simp [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith, hn])
      (by simp) hE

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
  have hcD (x : V) : closedFormula ⟪orIntro s p q d', M, e, X, c⟫ x = nf (fvSubst ℒₒᵣ e x) := by
    simp [closedFormula]
  have hcl : nf (fvSubst ℒₒᵣ e (p ^⋎ q)) = nf (fvSubst ℒₒᵣ e p) ^⋎ nf (fvSubst ℒₒᵣ e q) := by
    rw [fvSubst_or hpf.isUFormula hqf.isUFormula,
      nf_or (hpf.fvSubst hev).isUFormula (hqf.fvSubst hev).isUFormula]
  have hrule : embeddingRule ⟪orIntro s p q d', M, e, X, c⟫ =
      RuleTag.disjunction (nf (fvSubst ℒₒᵣ e p) ^⋎ nf (fvSubst ℒₒᵣ e q)) := by
    rw [← hcl, ← hcD]
    simp [embeddingRule, hA, lastInference]
  have hstep : embeddingStep ⟪orIntro s p q d', M, e, X, c⟫ =
      levelStep 0 ⟪orIntro s p q d', M, e, X, c⟫ := by
    simp [embeddingStep, hA, lastInference]
  have hmem : nf (fvSubst ℒₒᵣ e p) ^⋎ nf (fvSubst ℒₒᵣ e q) ∈
      embeddingEndSequent (orIntro s p q d') M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := orIntro s p q d') (p := p ^⋎ q) (by simpa using hpq)
    rwa [embeddedFormula, hcl, hide_of_ne_exs hX (by simp [qqOr, qqExs])] at this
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
      inflate (premiseOrdinal (orIntro s p q d') c) (embedding d' M e X c) := by
    simp [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith]
  have hE : IsEndCorrectAt (embedding (orIntro s p q d') M e X c) n := by
    apply isEndCorrectAt_of_lastRule_eq_disjunction (by rw [lastRule_embedding, hrule])
      (by simpa using hmem)
    simpa [premise_embedding hr, hpre] using hsub
  exact isLocallyCorrectAt_embedding_of_inflate hr (by simp [hrule]) hstep (hpre n) (by simp) hE

/-! ## Weakening -/

lemma isLocallyCorrectAt_embedding_wkRule (hs' : fstIdx d' ⊆ s) (n : V) :
    IsLocallyCorrectAt (embedding (wkRule s d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (wkRule s d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  have hrule : embeddingRule ⟪wkRule s d', M, e, X, c⟫ = RuleTag.accumulation 0 := by
    have h₄ : (4 : V) ≤ 6 := by norm_num
    have h₇ : (6 : V) ≤ 7 := by norm_num
    simp [embeddingRule, hA, lastInference, h₄, h₇]
  have hr : embeddingRule ⟪wkRule s d', M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise ⟪wkRule s d', M, e, X, c⟫ n =
      inflate (premiseOrdinal (wkRule s d') c) (embedding d' M e X c) := by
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
    (by simp [embeddingStep, hA, lastInference]) (hpre n) (by simp) hE

/-! ## The shift rule -/

lemma IsEmbeddingCondition.of_shiftRule (h : IsEmbeddingCondition (shiftRule s d') M e X c)
    (hd' : CutFreeDerivation (∅ : Theory ℒₒᵣ) d') : IsEmbeddingCondition d' M (sndIdx e) X c := by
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
  exact ⟨hd', HasAtomicAxioms.shiftRule_iff.mp h.2.1, le_trans (le_of_lt (by simp)) h.2.2.1,
    hn, hlen, h.2.2.2.2.2⟩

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
  have hrule : embeddingRule ⟪shiftRule s d', M, e, X, c⟫ = RuleTag.accumulation 0 := by
    have h₄ : (4 : V) ≤ 7 := by norm_num
    simp [embeddingRule, hA, lastInference, h₄]
  have hr : embeddingRule ⟪shiftRule s d', M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise ⟪shiftRule s d', M, e, X, c⟫ n =
      inflate (premiseOrdinal (shiftRule s d') c) (embedding d' M (sndIdx e) X c) := by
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
    (by simp [embeddingStep, hA, lastInference]) (hpre n) (by simp) hE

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

lemma universalFormula_allIntro (h : IsEmbeddingCondition (allIntro s p d') M e X c)
    (hp : ^∀ p ∈ s) :
    universalFormula ⟪allIntro s p d', M, e, X, c⟫ = ^∀ nf (fvSubst ℒₒᵣ e p) := by
  have hev := h.isSemitermVec
  have hpf := h.isSemiformula_allIntro hp
  simp [universalFormula, closedFormula, fvSubst_all hpf.isUFormula,
    nf_all (hpf.fvSubst (hev.weaken (zero_le (a := 1)))).isUFormula]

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
    le_trans (le_trans hlt.le h.2.2.1) (le_max_left _ _), hn,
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
  have hpf := h.isSemiformula_allIntro hp
  have hps := h.isSemisentence_fvSubst hpf (le_of_lt (by simp))
  have hcons : fvSubst ℒₒᵣ (numeral n ∷ e) (free ℒₒᵣ p) =
      substs1 ℒₒᵣ (numeral n) (fvSubst ℒₒᵣ e p) := by
    have hw : IsSemitermVec ℒₒᵣ (len (numeral n ∷ e)) 0 (numeral n ∷ e) := by
      simpa using IsSemitermVec.cons_iff.mpr ⟨numeral_semiterm 0 n, hev⟩
    rw [free, fvSubst_substs1 hw (by simp : IsSemiterm ℒₒᵣ 0 (^&0 : V)) hpf.shift,
      fvSubst_adjoin_shift hev hpf hps]
    simp [termFvSubst_fvar]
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
    simp [hcons, allInstance, this, qqAll, sndIdx]
  · obtain ⟨r', hr', rfl⟩ := mem_setShift_iff.mp hr
    left
    exact ⟨r', by simpa using hr', by
      rw [fvSubst_adjoin_shift hev (hfs r' (by simpa using hr'))
        (h.isSentence (by simpa using hr'))]⟩

lemma isLocallyCorrectAt_embedding_allIntro_of_not_isBounded
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))
    (hb : ¬IsBounded (^∀ p)) (n : V) :
    IsLocallyCorrectAt (embedding (allIntro s p d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (allIntro s p d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  have hev := h.isSemitermVec
  have hpf := h.isSemiformula_allIntro hp
  have hrule : embeddingRule ⟪allIntro s p d', M, e, X, c⟫ =
      RuleTag.universal (universalFormula ⟪allIntro s p d', M, e, X, c⟫) := by
    simp [embeddingRule, hA, lastInference, hb]
  have hr : embeddingRule ⟪allIntro s p d', M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.universal, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise ⟪allIntro s p d', M, e, X, c⟫ n =
      inflate (premiseOrdinal (allIntro s p d') c)
        (embedding d' (max M n) (numeral n ∷ e) X c) := by
    simp [embeddingPremise, lastInference, universalPremise, hb, universalInstance, premiseLevel]
  have hmem : universalFormula ⟪allIntro s p d', M, e, X, c⟫ ∈
      embeddingEndSequent (allIntro s p d') M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := allIntro s p d') (p := ^∀ p) (by simpa using hp)
    rwa [embeddedFormula, fvSubst_all hpf.isUFormula,
      nf_all (hpf.fvSubst (hev.weaken (zero_le (a := 1)))).isUFormula,
      hide_of_ne_exs h.2.2.2.2.2 (by simp [qqAll, qqExs]), ← universalFormula_allIntro h hp] at this
  have hnb : ¬IsBounded (universalFormula ⟪allIntro s p d', M, e, X, c⟫) := by
    have hpe := hpf.fvSubst (hev.weaken (zero_le (a := 1)))
    rw [universalFormula_allIntro h hp, ← nf_all hpe.isUFormula, ← fvSubst_all hpf.isUFormula]
    intro hb'
    apply hb
    have hpa : IsSemiformula ℒₒᵣ 0 (^∀ p) := IsSemiformula.all.mpr (by simpa using hpf)
    have hpea : IsSemiformula ℒₒᵣ 0 (fvSubst ℒₒᵣ e (^∀ p)) := by
      rw [fvSubst_all hpf.isUFormula]
      exact IsSemiformula.all.mpr (by simpa using hpe)
    exact IsBounded.of_fvSubst hev hpa (IsBounded.of_nf hpea hb')
  have hE : IsEndCorrectAt (embedding (allIntro s p d') M e X c) n :=
    isEndCorrectAt_of_lastRule_eq_universal (by rw [lastRule_embedding, hrule])
      (by rw [universalFormula_allIntro h hp]; exact ⟨_, lt_forall _, rfl⟩) hnb
      (by simpa using hmem) (by
        simpa [premise_embedding hr, hpre] using
          embeddingEndSequent_allIntro_instance_subset h hp hd' n)
  exact isLocallyCorrectAt_embedding_of_inflate hr (by simp [hrule])
    (by simp [embeddingStep, hA, lastInference, hb]) (hpre n) (by simp) hE

lemma isLocallyCorrectAt_embedding_allIntro_of_isBounded
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))
    (hb : IsBounded (^∀ p)) (n : V) :
    IsLocallyCorrectAt (embedding (allIntro s p d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (allIntro s p d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  set D := ⟪allIntro s p d', M, e, X, c⟫ with hD
  have hU := universalFormula_allIntro h hp
  have hev := h.isSemitermVec
  have hps := h.isSemisentence_fvSubst (h.isSemiformula_allIntro hp) (le_of_lt (by simp))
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
    obtain ⟨u, q, ⟨t, ht, rfl⟩, -, hq⟩ := IsBounded.of_all hb
    simpa [D, universalBoundTerm, hq, argument, Arithmetic.qqNLT, qqNRel, qqOr, sndIdx] using
      ht.isSemiterm.termBShift.isUTerm
  obtain ⟨hnE, hnc, hna⟩ := natMemDerivation_spec (M := M) hev.isUTerm hbound
  obtain ⟨m, hm⟩ : ∃ m, m = universalCounterexample D := ⟨_, rfl⟩
  have hα := ordinalTag_inflate_embedding (d' := d') (d := allIntro s p d') (by simp) (max M m)
    (numeral m ∷ e) X c
  have hsub := embeddingEndSequent_allIntro_instance_subset h hp hd' m
  rw [← hD] at hU hsub
  have hinst : inflate (premiseLevel D) (universalInstance D m) =
      inflate (premiseOrdinal (allIntro s p d') c)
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
          (inflate (premiseOrdinal (allIntro s p d') c)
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
  have hstepD : embeddingStep D = levelStep 2 D := by
    simp [D, embeddingStep, hA, lastInference, hb]
  have hstep : Shows (lastStep (embedding (allIntro s p d') M e X c))
      (addTerm (ordinalTag (premise (embedding (allIntro s p d') M e X c) n)) 0 1)
      (stepBase (embedding (allIntro s p d') M e X c))
      (ordinalTag (embedding (allIntro s p d') M e X c)) := by
    rw [hpre, hbup, ordinalTag_cut, ordinalTag_cut, hα, addTerm_addTerm, addTerm_addTerm,
      show (1 : V) + (1 + 1) = 2 + 1 by norm_num]
    exact shows_lastStep_embedding hstepD le_rfl h₂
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
  have hpf := h.isSemiformula_exsIntro hp
  simp [existentialFormula, closedFormula, fvSubst_exs hpf.isUFormula,
    nf_exs (hpf.fvSubst (h.isSemitermVec.weaken (zero_le (a := 1)))).isUFormula]

lemma isLocallyCorrectAt_embedding_exsIntro_of_not_isHiddenExistential
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hH : ¬IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫) (n : V) :
    IsLocallyCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (exsIntro s p t d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hev := h.isSemitermVec
  have hpf := h.isSemiformula_exsIntro hp
  have hE := existentialFormula_exsIntro h hp
  rw [← hD] at hE
  have hw : witnessValue D = termValue e t := by simp [D, witnessValue]
  have hP : ¬IsParameterExistential D := fun h' ↦ hH h'.1
  have hrule : embeddingRule D = RuleTag.existential (witnessValue D) (existentialFormula D) := by
    simp [D, embeddingRule, hA, lastInference, hH]
  have hr : embeddingRule D ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.existential, RuleTag.axiomLeaf]
  have hstepD : embeddingStep D = levelStep 1 D := by
    simp [D, embeddingStep, hA, lastInference, hP]
  obtain ⟨hnE, hnc, hna⟩ := natMemDerivation_spec (M := M) hev.isUTerm ht.isUTerm
  have hpre₀ (n : V) (hn : n ≠ 1) : premise (embedding (exsIntro s p t d') M e X c) n =
      inflate (premiseOrdinal (exsIntro s p t d') c) (natMemDerivation e M t) := by
    rw [premise_embedding hr]
    simp [D, embeddingPremise, lastInference, existentialPremiseAt, hP, hH, premiseLevel, hn]
  have hpre₁ (n : V) (hn : n = 1) : premise (embedding (exsIntro s p t d') M e X c) n =
      inflate (premiseOrdinal (exsIntro s p t d') c) (embedding d' M e X c) := by
    rw [premise_embedding hr]
    simp [D, embeddingPremise, lastInference, existentialPremiseAt, hP, hH, premiseLevel,
      existentialPremise, embedWith, hn]
  have htag (n : V) : ordinalTag (premise (embedding (exsIntro s p t d') M e X c) n) =
      premiseOrdinal (exsIntro s p t d') c := by
    rcases eq_or_ne n 1 with hn | hn
    · rw [hpre₁ n hn]
      exact ordinalTag_inflate_embedding (by simp) M e X c
    · rw [hpre₀ n hn]
      simpa using ordinalTag_inflate_premiseOrdinal (ordinalTag_natMemDerivation ht.isUTerm)
        (pos_of_gt (d_lt_exsIntro s p t d')) (lt_trans ((add_lt_add_iff_left _).mpr (by norm_num))
          (two_mul_add_three_lt_eight_mul (t_lt_exsIntro s p t d'))) c 0
  have hcut : IsCutCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
    rcases eq_or_ne n 1 with hn | hn
    · simp [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpre₁ n hn]
    · simp [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpre₀ n hn, hnc]
  have hacc : IsAccumulationCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
    rcases eq_or_ne n 1 with hn | hn
    · simp [IsAccumulationCorrectAt, hpre₁ n hn]
    · simp [IsAccumulationCorrectAt, hpre₀ n hn, hna]
  have hstep : Shows (lastStep (embedding (exsIntro s p t d') M e X c))
      (addTerm (ordinalTag (premise (embedding (exsIntro s p t d') M e X c) n)) 0 2)
      (stepBase (embedding (exsIntro s p t d') M e X c))
      (ordinalTag (embedding (exsIntro s p t d') M e X c)) := by
    rw [htag, ← one_add_one_eq_two]
    exact shows_lastStep_embedding hstepD one_le_two
      (le_trans (one_le_natBound _) (natBound_le_stepBase _))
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
      (by rw [hE]; exact ⟨_, lt_exists _, rfl⟩) (by simpa using hmem) hE₀ hE₁ n⟩

/-- The embedding condition of the immediate subproof of the embedded `d = exsIntro s p t d'` whose
principal formula is hidden by an entry `⟪φ, m, Z, j, v⟫` with `j < m`. -/
lemma IsEmbeddingCondition.exsIntro_instanceEntry
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hP : IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) :
    IsEmbeddingCondition d' M e (insert (instanceEntry ⟪exsIntro s p t d', M, e, X, c⟫) X) c := by
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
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
      rw [pi₁_pair] at hyφ
      simpa [instanceEntry, hidingEntry, hXD, hyeq, hyφ] using this
    · exact (h.2.2.2.2.2 x hx).mono fun _ h ↦ mem_bitInsert_iff.mpr (Or.inr h)
  exact ⟨hd'.2, HasAtomicAxioms.exsIntro_iff.mp h.2.1, le_trans (le_of_lt (by simp)) h.2.2.1,
    h.2.2.2.1, le_trans (le_of_lt (by simp)) h.2.2.2.2.1, hX'⟩

lemma isLocallyCorrectAt_embedding_exsIntro_of_isParameterExistential
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hP : IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (n : V) :
    IsLocallyCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (exsIntro s p t d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hpf := h.isSemiformula_exsIntro hp
  have hE := existentialFormula_exsIntro h hp
  rw [← hD] at hE
  have h₄ : (4 : V) ≤ 5 := by norm_num
  have h₇ : (5 : V) ≤ 7 := by norm_num
  have hrule : embeddingRule D = RuleTag.accumulation 0 := by
    simp [D, embeddingRule, hA, lastInference, hP.1, h₄, h₇]
  have hr : embeddingRule D ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hpre (n : V) : embeddingPremise D n = inflate (premiseOrdinal (exsIntro s p t d') c)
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
    (by simp [D, embeddingStep, hA, lastInference, hP]) (hpre n) (by simp) hE'


/-! ## The induction chain -/

section inductionChain

variable {B N P : V} {K : V → V}
  (hB : ∀ i, allInstance B i = K 0 ^⋏ ((neg ℒₒᵣ (K i) ^⋎ K (i + 1)) ^⋏ neg ℒₒᵣ (K s)))
include hB

lemma inductionFormula_eq_of_allInstance (hK : ∀ i, IsUFormula ℒₒᵣ (K i)) (i : V) :
    inductionFormula B i = K i := by
  have h : π₁ (sndIdx (π₁ (sndIdx (π₂ (sndIdx (allInstance B i)))))) = neg ℒₒᵣ (K i) := by
    simp [hB]
  rw [inductionFormula, h, complement_of_isUFormula (hK i).neg, (hK i).neg_neg]

lemma endSequent_inductionBase_subset (P : V) :
    endSequent (inductionBase B P) ⊆ insert (K 0) (bitRemove B (endSequent P)) := by
  intro x hx
  simp [inductionBase, hB, complement_natMem, mem_cup_iff, mem_bitRemove_iff,
    mem_bitInsert_iff] at hx ⊢
  tauto

lemma endSequent_inductionStep_subset (P N i : V) :
    endSequent (inductionStep B P N i) ⊆ insert (neg ℒₒᵣ (K i))
      (insert (K (i + 1)) (insert (natNotMem N) (bitRemove B (endSequent P)))) := by
  intro x hx
  simp [inductionStep, hB, complement_natMem, mem_cup_iff, mem_bitRemove_iff,
    mem_bitInsert_iff] at hx ⊢
  tauto

lemma endSequent_inductionNegation_subset (P : V) :
    endSequent (inductionNegation B P) ⊆ insert (neg ℒₒᵣ (K s)) (bitRemove B (endSequent P)) := by
  intro x hx
  simp [inductionNegation, hB, complement_natMem, mem_cup_iff, mem_bitRemove_iff,
    mem_bitInsert_iff] at hx ⊢
  tauto

lemma endSequent_inductionChain_subset (hK : ∀ i, IsUFormula ℒₒᵣ (K i)) (c P N i : V) :
    endSequent (inductionChain ⟪c, B, P, N⟫ i) ⊆
      insert (K i) (insert (natNotMem N) (bitRemove B (endSequent P))) := by
  have hF := inductionFormula_eq_of_allInstance hB hK
  suffices endSequent (inductionChain ⟪c, B, P, N⟫ i) ⊆
      insert (inductionFormula B i) (insert (natNotMem N) (bitRemove B (endSequent P))) by
    rwa [hF] at this
  induction i using ISigma1.sigma1_succ_induction
  · clear hF hB hK
    definability
  case zero =>
    rw [inductionChain_zero, endSequent_inflate, hF]
    intro x hx
    have := endSequent_inductionBase_subset hB P hx
    grind [mem_bitInsert_iff]
  case succ i ih =>
    rw [inductionChain_succ, hF]
    rw [hF] at ih
    intro x hx
    simp only [inductionLink, pi₁_pair, pi₂_pair, add_tsub_cancel_right, endSequent_cut,
      endSequent_inflate, mem_cup_iff, mem_bitRemove_iff, hF,
      complement_of_isUFormula (hK i)] at hx
    rcases hx with ⟨hne, hx⟩ | ⟨hne, hx⟩
    · have := endSequent_inductionStep_subset hB P N i hx
      grind [mem_bitInsert_iff]
    · have := ih hx
      grind [mem_bitInsert_iff]

end inductionChain

lemma cutRank_inductionChain_le (c B P N i : V) :
    cutRank (inductionChain ⟪c, B, P, N⟫ i) ≤ max c (cutRank P) := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [inductionChain_zero, inductionBase]
  case succ i ih =>
    rw [inductionChain_succ]
    simp only [inductionLink, inductionStep, pi₁_pair, pi₂_pair, cutRank_cut, cutRank_inflate,
      cutRank_inversionOr, cutRank_inversionAnd, cutRank_inversionAll, cutRank_axiomLeaf]
    exact max_le (le_max_left _ _) (max_le (by simp) ih)

lemma accumulationRank_inductionChain (c B P N i : V) :
    accumulationRank (inductionChain ⟪c, B, P, N⟫ i) = accumulationRank P := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [inductionChain_zero, inductionBase]
  case succ i ih =>
    rw [inductionChain_succ]
    simp [inductionLink, inductionStep, ih]

lemma endSequent_natSucc_subset (w p : V) :
    endSequent (natSucc w p) ⊆ insert (natMem (w + 1)) (bitRemove (natMem w) (endSequent p)) := by
  intro x hx
  simp [natSucc, complement_natMem, mem_cup_iff, mem_bitRemove_iff, mem_bitInsert_iff] at hx ⊢
  tauto

lemma endSequent_witnessNatMem_subset (he : IsUTermVec ℒₒᵣ (len (environment D)) (environment D))
    (ht : IsUTerm ℒₒᵣ (pre₃ (embeddedDerivation D))) :
    endSequent (witnessNatMem D) ⊆ insert (natMem (witnessValue D + 3)) {natNotMem (bound D)} := by
  have h₀ : endSequent (natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D))) ⊆
      insert (natMem (witnessValue D)) {natNotMem (bound D)} :=
    (natMemDerivation_spec he ht).1
  have h₁ := endSequent_natSucc_subset (witnessValue D)
    (natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D)))
  have h₂ := endSequent_natSucc_subset (witnessValue D + 1) (natSucc (witnessValue D)
    (natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D))))
  have h₃ := endSequent_natSucc_subset (witnessValue D + 2) (natSucc (witnessValue D + 1)
    (natSucc (witnessValue D)
      (natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D)))))
  rw [add_assoc, one_add_one_eq_two] at h₂
  rw [add_assoc, show (2 + 1 : V) = 3 by norm_num] at h₃
  intro x hx
  have := h₃ hx
  simp only [mem_bitInsert_iff, mem_bitRemove_iff, mem_singleton_iff] at this ⊢
  rcases this with h | ⟨hne₂, hx⟩
  · exact Or.inl h
  have := h₂ hx
  simp only [mem_bitInsert_iff, mem_bitRemove_iff] at this
  rcases this with h | ⟨hne₁, hx⟩
  · exact absurd h hne₂
  have := h₁ hx
  simp only [mem_bitInsert_iff, mem_bitRemove_iff] at this
  rcases this with h | ⟨hne₀, hx⟩
  · exact absurd h hne₁
  have := h₀ hx
  simp only [mem_bitInsert_iff, mem_singleton_iff] at this
  rcases this with h | h
  · exact absurd h hne₀
  · exact Or.inr h

lemma endSequent_inductionConclusion_subset {K : V → V} (hK : ∀ i, IsUFormula ℒₒᵣ (K i))
    (hB : ∀ i, allInstance (inductionMatrix D) i =
      K 0 ^⋏ ((neg ℒₒᵣ (K i) ^⋎ K (i + 1)) ^⋏ neg ℒₒᵣ (K (witnessValue D)))) :
    endSequent (inductionConclusion D) ⊆ insert (natNotMem (witnessValue D + 3))
      (bitRemove (inductionMatrix D) (endSequent (existentialPremise D))) := by
  intro x hx
  simp only [inductionConclusion, endSequent_cut, endSequent_inflate, mem_cup_iff,
    mem_bitRemove_iff, inductionFormula_eq_of_allInstance hB hK,
    complement_of_isUFormula (hK _)] at hx
  rcases hx with ⟨hne, hx⟩ | ⟨hne, hx⟩
  · have := endSequent_inductionNegation_subset hB _ hx
    grind [mem_bitInsert_iff, mem_bitRemove_iff]
  · have := endSequent_inductionChain_subset hB hK _ _ _ _ hx
    grind [mem_bitInsert_iff, mem_bitRemove_iff]

/-! ## The existential rule hiding an induction axiom -/

/-- The closed normal form of the instance of the hidden principal formula of the embedded
`d = exsIntro s p t d'` at `t` is the instance at the value of `t` of the negated prenex induction
axiom of some `Q` of rank at most `c` without parameters. -/
lemma exists_inductionMatrix_eq
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫)
    (hP : ¬IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) :
    ∃ Q, IsSemiformula ℒₒᵣ 1 Q ∧ (∃ i ≤ c, IsSigmaPrenex i Q) ∧
      existentialFormula ⟪exsIntro s p t d', M, e, X, c⟫ =
        nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q)) ∧
      inductionMatrix ⟪exsIntro s p t d', M, e, X, c⟫ =
        allInstance (nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q)))
          (witnessValue ⟪exsIntro s p t d', M, e, X, c⟫) := by
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hpf := h.isSemiformula_exsIntro hp
  have hE := existentialFormula_exsIntro h hp
  rw [← hD] at hE
  have hXD : hidden D = X := by simp [D]
  obtain ⟨hy, hyφ⟩ := entry_spec (by simpa [IsHiddenExistential, hXD] using hH)
  obtain ⟨Q, hQ, hQk, hφQ⟩ := exists_eq_nf_of_isInductionEntry h.2.2.2.2.2 hy
  obtain ⟨φ, -, m, -, Z, -, j, -, v, -, hyeq, -, -, hjm, -, -⟩ := h.2.2.2.2.2 _ hy
  have hj : j = m := by
    have : ¬j < m := by simpa [IsParameterExistential, hH, hidingEntry, hXD, hyeq] using hP
    exact le_antisymm hjm (not_lt.mp this)
  rw [hyeq] at hQ hφQ hyφ
  simp only [pi₁_pair, pi₂_pair, hj, tsub_self, zero_add] at hQ hφQ hyφ
  have hw : witnessValue D = termValue e t := by simp [D, witnessValue]
  use Q, hQ, hQk, by rw [← hφQ, hyφ]
  rw [← hφQ, hyφ, hE, allInstance, sndIdx_qqExs, hw,
    ← h.nf_fvSubst_substs1 hpf ht (le_of_lt (by simp)) (le_of_lt (by simp))]
  simp [D, inductionMatrix, closedFormula]

/-- For the embedded `d = exsIntro s p t d'` of cut rank at most `1` whose principal formula is
hidden by an entry without parameters left, `inductionRuleMatrix` is a `𝚺ᴬ₁` prenex semisentence
whose negated induction axiom instantiated at the value of `t` is `inductionMatrix`. -/
lemma inductionRuleMatrix_spec
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫)
    (hP : ¬IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (hc : c ≤ 1) :
    (ℒₒᵣ).IsSemisentence 1 (inductionRuleMatrix ⟪exsIntro s p t d', M, e, X, c⟫) ∧
      (∃ i ≤ 1, IsSigmaPrenex i (inductionRuleMatrix ⟪exsIntro s p t d', M, e, X, c⟫)) ∧
      inductionAxiomInstance (inductionRuleMatrix ⟪exsIntro s p t d', M, e, X, c⟫)
        (witnessValue ⟪exsIntro s p t d', M, e, X, c⟫) =
          inductionMatrix ⟪exsIntro s p t d', M, e, X, c⟫ := by
  obtain ⟨Q, hQ, ⟨k, hk, hQk⟩, hφ, hBQ⟩ := exists_inductionMatrix_eq h hp ht hH hP
  have hpf := h.isSemiformula_exsIntro hp
  have hφs : (ℒₒᵣ).IsSentence (existentialFormula ⟪exsIntro s p t d', M, e, X, c⟫) := by
    rw [existentialFormula_exsIntro h hp]
    simpa using (h.isSemisentence_fvSubst hpf (le_of_lt (by simp))).nf
  rw [hφ, nf_neg_prenexInductionAxiom_zero hQ] at hφs
  simp only [Language.IsSemisentence.exs_iff, Language.IsSemisentence.all_iff,
    Language.IsSemisentence.and_iff, Language.IsSemisentence.or_iff,
    Language.IsSemisentence.neg_iff] at hφs
  have hR : inductionRuleMatrix ⟪exsIntro s p t d', M, e, X, c⟫ = nf Q := by
    rw [inductionRuleMatrix, hφ, nf_neg_prenexInductionAxiom_zero hQ]
    simp [hQ.isUFormula.nf.neg_neg]
  have hN : nf (neg ℒₒᵣ (prenexInductionAxiom 0 (nf Q))) =
      nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q)) := by
    have hA {t : V} (ht : IsSemiterm ℒₒᵣ 2 t) :
        nf (prenexInductionAtom 0 (nf Q) t) = nf (prenexInductionAtom 0 Q t) := by
      have hw : IsSemitermVec ℒₒᵣ 1 2 (t ∷ bvarVec 2 0 : V) := by simp [bvarVec_zero, ht]
      rw [prenexInductionAtom, prenexInductionAtom, nf_subst hw hw (fun _ _ ↦ rfl) hQ]
    rw [nf_neg_prenexInductionAxiom_zero hQ.nf, nf_neg_prenexInductionAxiom_zero hQ,
      nf_nf hQ.isUFormula, hA (numeral_semiterm _ _), hA (by simp [Arithmetic.qqAdd]),
      hA (IsSemiterm.bvar.mpr one_lt_two)]
  rw [hR, inductionAxiomInstance, hN, hBQ]
  exact ⟨⟨hQ.nf, hφs.2.1.1.freeVariables_eq⟩, ⟨k, le_trans hk hc, hQk.nf hQ.isUFormula⟩, rfl⟩

/-- The end-sequent of the embedding of `d'` for `d = exsIntro s p t d'` lies in that of `d` up to
the closed instance `inductionMatrix` of the principal formula of `d`. -/
lemma embeddingEndSequent_subset_insert_inductionMatrix
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s)) :
    embeddingEndSequent d' M e X ⊆ insert (inductionMatrix ⟪exsIntro s p t d', M, e, X, c⟫)
      (embeddingEndSequent (exsIntro s p t d') M e X) := by
  intro x hx
  rcases mem_embeddingEndSequent_iff.mp hx with rfl | ⟨r, hr, rfl⟩
  · exact mem_bitInsert_iff.mpr (Or.inr (natNotMem_mem_embeddingEndSequent _ _ _ _))
  rw [hd'.1] at hr
  rcases mem_bitInsert_iff.mp hr with rfl | hr
  · unfold embeddedFormula hide
    split_ifs
    · exact mem_bitInsert_iff.mpr (Or.inr (natNotMem_mem_embeddingEndSequent _ _ _ _))
    · exact mem_bitInsert_iff.mpr (Or.inl (by simp [inductionMatrix, closedFormula]))
  · exact mem_bitInsert_iff.mpr
      (Or.inr (embeddedFormula_mem_embeddingEndSequent (by simpa using hr)))

lemma isLocallyCorrectAt_embedding_exsIntro_of_isHiddenExistential_of_le_one
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫)
    (hP : ¬IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (hc : c ≤ 1) (n : V) :
    IsLocallyCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent (exsIntro s p t d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  obtain ⟨-, -, hB⟩ := inductionRuleMatrix_spec h hp ht hH hP hc
  have hsub := embeddingEndSequent_subset_insert_inductionMatrix (M := M) (e := e) (X := X)
    (c := c) hd'
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hev := h.isSemitermVec
  have h₄ : (4 : V) ≤ 5 := by norm_num
  have h₇ : (5 : V) ≤ 7 := by norm_num
  have hrule : embeddingRule D = RuleTag.accumulation 0 := by
    simp [D, embeddingRule, hA, lastInference, hH, h₄, h₇]
  have hr : embeddingRule D ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hstepD : embeddingStep D = levelStep 1 D := by
    simp [D, embeddingStep, hA, lastInference, hP]
  have hpre (n : V) : premise (embedding (exsIntro s p t d') M e X c) n = inductionCut D := by
    rw [premise_embedding hr]
    simp [D, embeddingPremise, lastInference, existentialPremiseAt, hP, hH, hc]
  have hEP : existentialPremise D = embedding d' M e X c := by
    simp [D, existentialPremise, embedWith]
  have hN : natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D)) =
      natMemDerivation e M t := by
    simp [D]
  have hw : witnessValue D = termValue e t := by simp [D, witnessValue]
  have hLD : premiseLevel D = premiseOrdinal (exsIntro s p t d') c := by simp [D, premiseLevel]
  obtain ⟨hnE, hnc, hna⟩ := natMemDerivation_spec (M := M) hev.isUTerm ht.isUTerm
  have hcut : IsCutCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
    simp [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpre, inductionCut,
      cutRank_cut, cutRank_inflate, hEP, hN, hnc]
  have hacc : IsAccumulationCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
    simp [IsAccumulationCorrectAt, hpre, inductionCut, accumulationRank_cut,
      accumulationRank_inflate, hEP, hN, hna]
  have hlt : 8 * d' + 3 + 2 < 8 * exsIntro s p t d' :=
    calc 8 * d' + 3 + 2 < 8 * (d' + 1) := by
          rw [mul_add, mul_one, add_assoc]
          exact (add_lt_add_iff_left _).mpr (by norm_num)
      _ ≤ 8 * exsIntro s p t d' := by
          gcongr
          exact lt_iff_succ_le.mp (d_lt_exsIntro s p t d')
  have hItag : ordinalTag (inflate (premiseLevel D)
      (inductionRule (inductionRuleMatrix D) (witnessValue D) (existentialPremise D))) =
        premiseLevel D := by
    rw [hLD, premiseOrdinal_of_le hc]
    apply ordinalTag_inflate_omegaMulAdd (c' := 8 * d' + 3 + 2) _ (Or.inr ⟨rfl, hlt⟩)
    rw [ordinalTag_inductionRule, hEP, ordinalTag_embedding, embeddingOrdinal_of_le hc,
      omegaMulAdd_addTerm]
  have hstep : Shows (lastStep (embedding (exsIntro s p t d') M e X c))
      (addTerm (ordinalTag (premise (embedding (exsIntro s p t d') M e X c) n)) 0 1)
      (stepBase (embedding (exsIntro s p t d') M e X c))
      (ordinalTag (embedding (exsIntro s p t d') M e X c)) := by
    rw [hpre, inductionCut, ordinalTag_cut, hItag, addTerm_addTerm, hLD]
    exact shows_lastStep_embedding hstepD one_le_two
      (le_trans (one_le_natBound _) (natBound_le_stepBase _))
  have hEnd : endSequent (inductionCut D) ⊆
      endSequent (embedding (exsIntro s p t d') M e X c) := by
    rw [endSequent_embedding]
    intro x hx
    simp only [inductionCut, endSequent_cut, endSequent_inflate, endSequent_inductionRule,
      complement_natMem, hB, hEP, hN, endSequent_embedding, mem_cup_iff, mem_bitRemove_iff,
      mem_bitInsert_iff] at hx
    rcases hx with ⟨hne, rfl | ⟨hxB, hx⟩⟩ | ⟨hne, hx⟩
    · exact absurd rfl hne
    · rcases mem_bitInsert_iff.mp (hsub hx) with rfl | hx
      · exact absurd rfl hxB
      · exact hx
    · rcases mem_bitInsert_iff.mp (hnE hx) with rfl | hx
      · exact absurd (by rw [hw]) hne
      · rw [mem_singleton_iff.mp hx]
        exact natNotMem_mem_embeddingEndSequent _ _ _ _
  exact ⟨hcut, hacc, isStepCorrectAt_of_shows (by rwa [lastRule_embedding])
    (by rw [lastRule_embedding, hrule]; simp [RuleTag.accumulation]) hstep,
    isEndCorrectAt_of_lastRule_eq_accumulation (by rw [lastRule_embedding, hrule])
      (by rw [hpre]; exact hEnd) n⟩

lemma isLocallyCorrectAt_embedding_exsIntro_of_isHiddenExistential_of_one_lt
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫)
    (hP : ¬IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (hc₁ : 1 < c) (n : V) :
    IsLocallyCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
  have hc : ¬c ≤ 1 := not_le.mpr hc₁
  by_cases hA : IsAxiom (embeddingEndSequent (exsIntro s p t d') M e X)
  · exact isLocallyCorrectAt_embedding_of_isAxiom hA n
  obtain ⟨Q, hQ, -, -, hBQ⟩ := exists_inductionMatrix_eq h hp ht hH hP
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hev := h.isSemitermVec
  have hK (k : V) : IsUFormula ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral k) Q)) :=
    (hQ.subst (m := 0) (by simp [numeral_semiterm])).nf.isUFormula
  have hB (i : V) : allInstance (inductionMatrix D) i =
      nf (substs1 ℒₒᵣ (numeral 0) Q) ^⋏ ((neg ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral i) Q)) ^⋎
        nf (substs1 ℒₒᵣ (numeral (i + 1)) Q)) ^⋏
          neg ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral (witnessValue D)) Q))) := by
    rw [hBQ]
    exact allInstance_allInstance_nf_neg_prenexInductionAxiom hQ _ i
  have hIC := endSequent_inductionConclusion_subset (K := fun k ↦ nf (substs1 ℒₒᵣ (numeral k) Q))
    hK hB
  have hWN := endSequent_witnessNatMem_subset (D := D) (by simpa [D] using hev.isUTerm)
    (by simpa [D] using ht.isUTerm)
  have hEP : existentialPremise D = embedding d' M e X c := by
    simp [D, existentialPremise, embedWith]
  have h₄ : (4 : V) ≤ 5 := by norm_num
  have h₇ : (5 : V) ≤ 7 := by norm_num
  have hrule : embeddingRule D = RuleTag.accumulation 0 := by
    simp [D, embeddingRule, hA, lastInference, hH, h₄, h₇]
  have hr : embeddingRule D ≠ RuleTag.axiomLeaf := by
    simp [hrule, RuleTag.accumulation, RuleTag.axiomLeaf]
  have hstepD : embeddingStep D = levelStep 1 D := by
    simp [D, embeddingStep, hA, lastInference, hP]
  have hpre : premise (embedding (exsIntro s p t d') M e X c) n = inductionPremise D := by
    rw [premise_embedding hr]
    simp [D, embeddingPremise, lastInference, existentialPremiseAt, hP, hH, hc]
  obtain ⟨-, hnc, hna⟩ := natMemDerivation_spec (M := M) hev.isUTerm ht.isUTerm
  have hrank : rank D = c := by simp [D]
  have hcut : IsCutCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
    have := cutRank_inductionChain_le (rank D) (inductionMatrix D) (existentialPremise D)
      (witnessValue D + 3) (witnessValue D)
    simp only [IsCutCorrectAt, lastRule_embedding, cutRank_embeddingRule, hpre, cutRank_embedding]
    simpa [inductionPremise, inductionConclusion, inductionNegation, witnessNatMem, natSucc, hEP,
      hrank, D, hnc] using this
  have hacc : IsAccumulationCorrectAt (embedding (exsIntro s p t d') M e X c) n := by
    have := accumulationRank_inductionChain (rank D) (inductionMatrix D) (existentialPremise D)
      (witnessValue D + 3) (witnessValue D)
    simpa [IsAccumulationCorrectAt, hpre, inductionPremise, inductionConclusion, inductionNegation,
      witnessNatMem, natSucc, hEP, D, hna] using this
  have hEPtag : ordinalTag (existentialPremise D) = omegaMulAdd (2 * d' + 1) 0 := by
    rw [hEP, ordinalTag_embedding, embeddingOrdinal_of_not_le hc]
  have hNtag : ordinalTag (inflate (addTerm (ordinalTag (existentialPremise D)) 0
      (witnessValue D + 2)) (inductionNegation (inductionMatrix D) (existentialPremise D))) =
      omegaMulAdd (2 * d' + 1) (witnessValue D + 2) := by
    rw [hEPtag, omegaMulAdd_zero_addTerm]
    apply ordinalTag_inflate_omegaMulAdd (c' := 1) _
      (Or.inr ⟨rfl, lt_of_lt_of_le one_lt_two le_add_self⟩)
    simp [inductionNegation, hEPtag, omegaMulAdd_add_one]
  have hICtag :
      ordinalTag (inductionConclusion D) = omegaMulAdd (2 * d' + 1) (witnessValue D + 3) := by
    rw [inductionConclusion, ordinalTag_cut, hNtag, omegaMulAdd_add_one, add_assoc,
      show (2 + 1 : V) = 3 by norm_num]
  have hlt : 2 * d' + 1 < 2 * exsIntro s p t d' :=
    calc 2 * d' + 1 < 2 * d' + 1 + 1 := lt_add_one _
      _ = 2 * (d' + 1) := by grind
      _ ≤ 2 * exsIntro s p t d' := by gcongr; exact lt_iff_succ_le.mp (d_lt_exsIntro s p t d')
  have hPtag : ordinalTag (inductionPremise D) = omegaMulAdd (2 * exsIntro s p t d') 1 := by
    rw [inductionPremise, ordinalTag_cut, ordinalTag_accumulation, ← ordinalTag_inflate,
      show premiseLevel D = omegaMulAdd (2 * exsIntro s p t d') 0 by
        simp [D, premiseLevel, premiseOrdinal_of_not_le hc],
      ordinalTag_inflate_omegaMulAdd hICtag (Or.inl hlt), omegaMulAdd_add_one, zero_add]
  have hstep : Shows (lastStep (embedding (exsIntro s p t d') M e X c))
      (addTerm (ordinalTag (premise (embedding (exsIntro s p t d') M e X c) n)) 0 1)
      (stepBase (embedding (exsIntro s p t d') M e X c))
      (ordinalTag (embedding (exsIntro s p t d') M e X c)) := by
    have hs := shows_lastStep_embedding hstepD one_le_two
      (le_trans (one_le_natBound _) (natBound_le_stepBase _))
    rwa [premiseOrdinal_of_not_le hc, omegaMulAdd_zero_addTerm, ← omegaMulAdd_add_one, ← hPtag,
      ← hpre] at hs
  have hMat : nf (fvSubst ℒₒᵣ e (substs1 ℒₒᵣ t p)) = inductionMatrix D := by
    simp [D, inductionMatrix, closedFormula]
  have hEnd : endSequent (inductionPremise D) ⊆
      endSequent (embedding (exsIntro s p t d') M e X c) := by
    rw [endSequent_embedding]
    intro x hx
    rw [inductionPremise, endSequent_cut, endSequent_accumulation (by simp), endSequent_inflate,
      complement_natMem, show witnessValue D + 4 - 1 = witnessValue D + 3 by
        rw [show (4 : V) = 3 + 1 by norm_num, ← add_assoc, add_tsub_cancel_right]] at hx
    simp only [mem_cup_iff, mem_bitRemove_iff, mem_bitInsert_iff] at hx
    rcases hx with ⟨hne, rfl | hx⟩ | ⟨hne, hx⟩
    · exact absurd rfl hne
    · have := hIC hx
      rw [hEP, endSequent_embedding] at this
      simp only [mem_bitInsert_iff, mem_bitRemove_iff] at this
      rcases this with rfl | ⟨hB', hx⟩
      · exact absurd rfl hne
      rcases mem_embeddingEndSequent_iff.mp hx with rfl | ⟨r, hr, rfl⟩
      · exact natNotMem_mem_embeddingEndSequent _ _ _ _
      rw [hd'.1] at hr
      rcases mem_bitInsert_iff.mp hr with rfl | hr
      · unfold embeddedFormula hide at hB' ⊢
        split_ifs at hB' ⊢ with hh
        · exact natNotMem_mem_embeddingEndSequent _ _ _ _
        · exact absurd hMat hB'
      · exact embeddedFormula_mem_embeddingEndSequent (by simpa using hr)
    · have := hWN hx
      simp only [mem_bitInsert_iff, mem_singleton_iff] at this
      rcases this with rfl | rfl
      · exact absurd rfl hne
      · simpa [D] using natNotMem_mem_embeddingEndSequent (exsIntro s p t d') M e X
  exact ⟨hcut, hacc, isStepCorrectAt_of_shows (by rwa [lastRule_embedding])
    (by rw [lastRule_embedding, hrule]; simp [RuleTag.accumulation]) hstep,
    isEndCorrectAt_of_lastRule_eq_accumulation (by rw [lastRule_embedding, hrule])
      (by rw [premise_embedding hr]; simpa [D, embeddingPremise, lastInference,
        existentialPremiseAt, hP, hH, hc] using hEnd) n⟩

/-! ## Derivations of membership in `N` -/

lemma argument_add_one_lt (hs : t = sumOfArguments t ∨ t = productOfArguments t) (hi : i < 2) :
    argument i t + 1 < t := by
  have hf {k f v : V} (hv : i < len v) : argument i (^func k f v) + 1 < ^func k f v := by
    have : argument i (^func k f v) = v.[i] := by simp [argument, qqFunc]
    rw [this]
    exact lt_of_le_of_lt (lt_iff_succ_le.mp (nth_lt_self hv)) (terms_lt_qqFunc k f v)
  rcases hs with h | h <;> rw [h] <;> exact hf (by simpa [one_add_one_eq_two] using hi)

lemma termValue_le_of_ne (he : ∀ i < len e, ∃ a ≤ M, e.[i] = numeral a) (ht : IsUTerm ℒₒᵣ t)
    (htl : t ≤ len e) (hM : 1 ≤ M) (hs : t ≠ sumOfArguments t) (hp : t ≠ productOfArguments t) :
    termValue e t ≤ M := by
  rcases ht.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩
  · simp [termValue]
  · have hx : x < len e := lt_of_lt_of_le (lt_of_le_of_lt (le_pair_right 1 x) (lt_add_one _)) htl
    obtain ⟨a, ha, hea⟩ := he x hx
    simpa [termValue, hea, hx, termVal_numeral] using ha
  · rcases Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := IsUTermVec.empty_iff.mp hv
      rw [termValue, termFvSubst_func hf (by simp), termFvSubstVec_nil, ← Arithmetic.coe_zero_eq,
        termVal_zero]
      exact zero_le
    · obtain rfl := IsUTermVec.empty_iff.mp hv
      rw [termValue, termFvSubst_func hf (by simp), termFvSubstVec_nil, ← Arithmetic.coe_one_eq,
        termVal_one]
      exact hM
    · obtain ⟨a, b, -, -, rfl⟩ := IsUTermVec.two_iff.mp hv
      have e : (^func 2 ⌜(Language.Add.add : (ℒₒᵣ).Func 2)⌝ ?[a, b] : V) = a ^+ b := rfl
      rw [e] at hs
      exact absurd (by simp [sumOfArguments]) hs
    · obtain ⟨a, b, -, -, rfl⟩ := IsUTermVec.two_iff.mp hv
      have e : (^func 2 ⌜(Language.Mul.mul : (ℒₒᵣ).Func 2)⌝ ?[a, b] : V) = a ^* b := rfl
      rw [e] at hp
      exact absurd (by simp [productOfArguments]) hp

lemma isProper_natMemCuts (ha : IsProper a) (hb : IsProper b)
    (hαa : ordinalTag a = finiteOrdinal (2 * argument 0 (π₁ x) + 2))
    (hαb : ordinalTag b = finiteOrdinal (2 * argument 1 (π₁ x) + 2))
    (hs : π₁ x = sumOfArguments (π₁ x) ∨ π₁ x = productOfArguments (π₁ x))
    (haM : natNotMem M ∈ endSequent a) (hbM : natNotMem M ∈ endSequent b) (hM : 2 * π₁ x + 2 ≤ M)
    (hw : w = argumentValue x 0 + argumentValue x 1 ∨ w = argumentValue x 0 * argumentValue x 1) :
    IsProper (natMemCuts x a b w) ∧ natNotMem M ∈ endSequent (natMemCuts x a b w) := by
  have hlt {i : V} (hi : i < 2) : 2 * argument i (π₁ x) + 2 < 2 * π₁ x := by
    have := mul_lt_mul_of_pos_left (argument_add_one_lt hs hi) (two_pos : (0 : V) < 2)
    rwa [mul_add, mul_one] at this
  have h₀ := hlt (i := 0) two_pos
  have h₁ := hlt (i := 1) one_lt_two
  have hbase {q n : V} (hq : natNotMem M ∈ endSequent q) (hn : n < 2 * π₁ x) :
      n ≤ natBound (endSequent q) :=
    le_trans (le_trans hn.le le_self_add) (le_trans hM (le_natBound hq))
  obtain ⟨hpa, hta⟩ := isProper_inflate ha hαa (Or.inr ⟨rfl, h₀⟩)
    (fun _ ↦ hbase haM h₀)
  obtain ⟨hpb, htb⟩ := isProper_inflate hb hαb (Or.inr ⟨rfl, lt_trans h₁ (lt_add_one _)⟩)
    (fun _ ↦ hbase hbM h₁)
  have hax : IsProper (axiomLeaf (finiteOrdinal (2 * π₁ x))
      (insert (natNotMem (argumentValue x 0)) (insert (natNotMem (argumentValue x 1))
        {natMem w}))) := by
    rw [isProper_axiomLeaf]
    use by simp
    use by
      right; right
      use argumentValue x 0, lt_trans (lt_natNotMem _) (lt_of_mem (by simp)),
        argumentValue x 1, lt_trans (lt_natNotMem _) (lt_of_mem (by simp)), by simp, by simp
      rcases hw with rfl | rfl <;> simp
    use nf_omegaMulAdd _ _
    exact one_lt_omegaMulAdd (Or.inr (lt_of_le_of_lt (le_trans one_le_two le_add_self) h₀))
  constructor
  · simp only [natMemCuts, isProper_cut]
    exact ⟨isCutFormula_natMem _ _,
      by rw [ordinalTag_cut, ordinalTag_axiomLeaf, omegaMulAdd_add_one, htb],
      ⟨isCutFormula_natMem _ _, by rw [ordinalTag_axiomLeaf, hta], hax, hpa⟩, hpb⟩
  · rw [natMemCuts, endSequent_cut]
    exact mem_cup_iff.mpr (Or.inr (mem_bitRemove_iff.mpr ⟨by simp, by simpa using hbM⟩))

lemma two_mul_add_five_le_exsIntro {t : V} (ht : 0 < t) (s p d : V) :
    2 * t + 5 ≤ exsIntro s p t d := by
  have h : t < π₂ (sndIdx (exsIntro s p t d)) := by
    simpa [exsIntro, sndIdx] using lt_of_lt_of_le (lt_pair_left_of_pos ht d) (le_pair_right p _)
  calc 2 * t + 5 = 2 * (t + 1) + 3 := by grind
    _ ≤ 2 * π₂ (sndIdx (exsIntro s p t d)) + 3 := by gcongr; exact lt_iff_succ_le.mp h
    _ ≤ exsIntro s p t d := two_mul_add_three_le (by rw [tag_exsIntro]; norm_num)

lemma isProper_natMemDerivation (he : ∀ i < len e, ∃ a ≤ M, e.[i] = numeral a)
    (ht : IsUTerm ℒₒᵣ t) (htl : t ≤ len e) (htM : 2 * t + 2 ≤ M) :
    IsProper (natMemDerivation e M t) ∧ natNotMem M ∈ endSequent (natMemDerivation e M t) := by
  have hev : IsUTermVec ℒₒᵣ (len e) e :=
    (isSemitermVec_of_eq_numeral fun i hi ↦ (he i hi).imp fun _ h ↦ h.2).isUTerm
  induction t using ISigma1.sigma1_order_induction
  · definability
  case ind t ih =>
  have ht0 : t ≠ 0 := by
    rcases ht.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, -, -, rfl⟩ <;> simp [qqBvar, qqFvar, qqFunc]
  have hcuts {w : V} (hs : t = sumOfArguments t ∨ t = productOfArguments t)
      (hw : w = argumentValue ⟪t, e, M⟫ 0 + argumentValue ⟪t, e, M⟫ 1 ∨
        w = argumentValue ⟪t, e, M⟫ 0 * argumentValue ⟪t, e, M⟫ 1) :
      IsProper (natMemCuts ⟪t, e, M⟫ (natMemDerivation e M (argument 0 t))
          (natMemDerivation e M (argument 1 t)) w) ∧
        natNotMem M ∈ endSequent (natMemCuts ⟪t, e, M⟫ (natMemDerivation e M (argument 0 t))
          (natMemDerivation e M (argument 1 t)) w) := by
    have hargs : IsUTerm ℒₒᵣ (argument 0 t) ∧ IsUTerm ℒₒᵣ (argument 1 t) := by
      rcases hs with h | h
      · rw [h, sumOfArguments] at ht
        simpa [Arithmetic.qqAdd] using ht
      · rw [h, productOfArguments] at ht
        simpa [Arithmetic.qqMul] using ht
    have IH (i : V) (hu : IsUTerm ℒₒᵣ (argument i t)) :=
      ih (argument i t) (argument_lt ht0 i) hu (le_trans (argument_lt ht0 i).le htl)
        (le_trans (by gcongr; exact (argument_lt ht0 i).le) htM)
    obtain ⟨h₀p, h₀M⟩ := IH 0 hargs.1
    obtain ⟨h₁p, h₁M⟩ := IH 1 hargs.2
    exact isProper_natMemCuts h₀p h₁p
      (by simpa using ordinalTag_natMemDerivation (e := e) (M := M) hargs.1)
      (by simpa using ordinalTag_natMemDerivation (e := e) (M := M) hargs.2) (by simpa using hs)
      h₀M h₁M (by simpa using htM) hw
  rw [natMemDerivation_eq (argument_lt ht0 0) (argument_lt ht0 1), natMemDerivationStep]
  rw [pi₁_pair]
  split_ifs with hs hp
  · exact hcuts (Or.inl hs) (Or.inl rfl)
  · exact hcuts (Or.inr hp) (Or.inr rfl)
  · have hv := termValue_le_of_ne he ht htl (le_trans (le_trans one_le_two le_add_self) htM) hs hp
    simp only [natMemLeaf, isProper_axiomLeaf, endSequent_axiomLeaf, pi₁_pair, pi₂_pair]
    constructor
    · use by simp
      use Or.inr (Or.inl ⟨termValue e t, le_trans hv (le_natBound (by simp)), by simp⟩)
      use nf_omegaMulAdd _ _
      exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two (by simp)))
    · simp

lemma isProper_natSucc (hp : IsProper p) (hα : Lt (oadd 0 1 0) (ordinalTag p))
    (hM : natNotMem M ∈ endSequent p) :
    IsProper (natSucc w p) ∧ ordinalTag (natSucc w p) = addTerm (ordinalTag p) 0 1 ∧
      natNotMem M ∈ endSequent (natSucc w p) := by
  have hax : IsProper (axiomLeaf (ordinalTag p) (insert (natNotMem w) {natMem (w + 1)})) := by
    rw [isProper_axiomLeaf]
    use by simp
    use by
      right; right
      use w, lt_trans (lt_natNotMem _) (lt_of_mem (by simp)), w,
        lt_trans (lt_natNotMem _) (lt_of_mem (by simp)), by simp, by simp
      simp
    exact ⟨hp.nf_ordinalTag, hα⟩
  and_intros
  · simp only [natSucc, isProper_cut]
    exact ⟨isCutFormula_natMem _ _, by rw [ordinalTag_axiomLeaf], hax, hp⟩
  · simp [natSucc, ordinalTag_cut]
  · rw [natSucc, endSequent_cut]
    exact mem_cup_iff.mpr (Or.inr (mem_bitRemove_iff.mpr ⟨by simp, hM⟩))

/-! ## The bounded `ω`-rule -/

/-- If the end-sequent of the embedding of `d = allIntro s p d'` with bounded principal formula
`∀ x < u, q` is not an axiom, some instance of the principal formula below the value of `u` is
false. -/
lemma exists_lt_not_boundedTrue_allInstance
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hb : IsBounded (^∀ p)) (hA : ¬IsAxiom (embeddingEndSequent (allIntro s p d') M e X)) :
    ∃ x < termValue e (universalBoundTerm ⟪allIntro s p d', M, e, X, c⟫),
      ¬BoundedTrue (allInstance (universalFormula ⟪allIntro s p d', M, e, X, c⟫) x) := by
  have hev := h.isSemitermVec
  have hpf := h.isSemiformula_allIntro hp
  have hU := universalFormula_allIntro h hp
  have hmem : universalFormula ⟪allIntro s p d', M, e, X, c⟫ ∈
      embeddingEndSequent (allIntro s p d') M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := allIntro s p d') (p := ^∀ p) (by simpa using hp)
    rwa [embeddedFormula, fvSubst_all hpf.isUFormula,
      nf_all (hpf.fvSubst (hev.weaken (zero_le (a := 1)))).isUFormula,
      hide_of_ne_exs h.2.2.2.2.2 (by simp [qqAll, qqExs]), ← hU] at this
  have hps : IsSemiformula ℒₒᵣ 0 (^∀ p) := by simpa using hpf
  have hUb : IsBounded (universalFormula ⟪allIntro s p d', M, e, X, c⟫) := by
    simpa [universalFormula, closedFormula] using
      (IsBounded.fvSubst hev hps.isUFormula hb).nf (hps.fvSubst hev).isUFormula
  have hF : ¬BoundedTrue (universalFormula ⟪allIntro s p d', M, e, X, c⟫) := by
    intro hT
    exact hA (Or.inl ⟨_, hmem, hUb, hT⟩)
  obtain ⟨u, q, ⟨t, htu, rfl⟩, hqb, rfl⟩ := IsBounded.of_all hb
  obtain ⟨hlt, hqf⟩ := IsSemiformula.or.mp hpf
  have ht0 : IsSemiterm ℒₒᵣ 0 t :=
    IsSemiterm.of_termBShift htu (by simpa [Arithmetic.qqNLT] using hlt)
  have hτ0 : IsSemiterm ℒₒᵣ 0 (termFvSubst ℒₒᵣ e t) := ht0.termFvSubst hev
  have hQf : IsSemiformula ℒₒᵣ 1 (fvSubst ℒₒᵣ e q) := hqf.fvSubst (hev.weaken (zero_le (a := 1)))
  have hQb : IsBounded (fvSubst ℒₒᵣ e q) := IsBounded.fvSubst hev hqf.isUFormula hqb
  have hY : fvSubst ℒₒᵣ e (Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ t) ^⋎ q) =
      Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ (termFvSubst ℒₒᵣ e t)) ^⋎ fvSubst ℒₒᵣ e q := by
    rw [fvSubst_or hlt.isUFormula hqf.isUFormula, termBShift_zero ht0, termBShift_zero hτ0]
    simp only [Arithmetic.qqNLT]
    rw [fvSubst_nrel (by simp) (by simp [ht0.isUTerm])]
    rw [show (2 : V) = 0 + 1 + 1 by norm_num, termFvSubstVec_cons (by simp) (by simp [ht0.isUTerm]),
      termFvSubstVec_cons ht0.isUTerm (by simp), termFvSubstVec_nil, termFvSubst_bvar]
  set τ := termFvSubst ℒₒᵣ e t
  set Q := fvSubst ℒₒᵣ e q
  set Z := Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ τ) ^⋎ Q
  have hτu : IsUTerm ℒₒᵣ (termBShift ℒₒᵣ τ) := hτ0.isUTerm.termBShift
  have hNb : IsBounded (Arithmetic.qqNLT (^#0 : V) (termBShift ℒₒᵣ τ)) := by simp [Arithmetic.qqNLT]
  have hNu : IsUFormula ℒₒᵣ (Arithmetic.qqNLT (^#0 : V) (termBShift ℒₒᵣ τ)) := by
    simp [Arithmetic.qqNLT, hτu]
  have hZf : IsSemiformula ℒₒᵣ 1 Z := hY ▸ hpf.fvSubst (hev.weaken (zero_le (a := 1)))
  have hZb : IsBounded Z := by simp [Z, hNb, hQb]
  have hball : fvSubst ℒₒᵣ e (^∀ (Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ t) ^⋎ q)) =
      qqBall (termBShift ℒₒᵣ τ) Q := by
    rw [fvSubst_all hpf.isUFormula, hY]
    rfl
  have hBb : IsBounded (qqBall (termBShift ℒₒᵣ τ) Q) :=
    hball ▸ IsBounded.fvSubst hev hps.isUFormula hb
  have hBu : IsUFormula ℒₒᵣ (qqBall (termBShift ℒₒᵣ τ) Q) := hball ▸ (hps.fvSubst hev).isUFormula
  have hUf :
      universalFormula ⟪allIntro s (Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ t) ^⋎ q) d', M, e, X, c⟫ =
      nf (qqBall (termBShift ℒₒᵣ τ) Q) := by
    rw [← hball]
    simp [universalFormula, closedFormula]
  have hT : universalBoundTerm
      ⟪allIntro s (Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ t) ^⋎ q) d', M, e, X, c⟫ = t := by
    simpa [universalBoundTerm, argument, Arithmetic.qqNLT, qqNRel, qqOr, sndIdx] using
      termBShift_zero ht0
  obtain ⟨x, hx, hxQ⟩ : ∃ x < termVal 0 τ, ¬BoundedSatisfied (x ∷ 0) Q := by
    by_contra hc
    apply hF
    rw [hUf, BoundedTrue, BoundedSatisfied.nf_iff hBu hBb,
      BoundedSatisfied.ball_iff hτ0.isUTerm hQb hQf.isUFormula]
    intro y hy
    by_contra hn
    exact hc ⟨y, hy, hn⟩
  use x
  rw [hT]
  use hx
  rw [hUf, show qqBall (termBShift ℒₒᵣ τ) Q = ^∀ Z from rfl, nf_all hZf.isUFormula, allInstance,
    show sndIdx (^∀ nf Z : V) = nf Z by simp [qqAll, sndIdx], substs1]
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral x] : V) := by simp [numeral_semiterm]
  have hnZ := hZf.nf
  have hnZb := hZb.nf hZf.isUFormula
  rw [BoundedTrue, BoundedSatisfied.nf_iff (hnZ.subst hw).isUFormula (IsBounded.subst hw hnZ hnZb),
    BoundedSatisfied.subst hw hnZ hnZb, termValVec_cons₁ (numeral_semiterm 0 x).isUTerm,
    termVal_numeral, BoundedSatisfied.nf_iff hZf.isUFormula hZb,
    BoundedSatisfied.or_iff hNb hNu hQb hQf.isUFormula, BoundedSatisfied.nlt_iff (by simp) hτu,
    termVal_termBShift hτ0.isUTerm, not_or, not_not]
  exact ⟨by simpa using hx, hxQ⟩

lemma isProper_boundedUniversalPremise
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))
    (hb : IsBounded (^∀ p)) (hA : ¬IsAxiom (embeddingEndSequent (allIntro s p d') M e X)) :
    IsProper (boundedUniversalPremise ⟪allIntro s p d', M, e, X, c⟫) := by
  have hex := exists_lt_not_boundedTrue_allInstance h hp hb hA
  set D := ⟪allIntro s p d', M, e, X, c⟫ with hD
  have hev := h.isSemitermVec
  have hpf := h.isSemiformula_allIntro hp
  have hps : (ℒₒᵣ).IsSemisentence 1 (fvSubst ℒₒᵣ e p) :=
    h.isSemisentence_fvSubst hpf (le_of_lt (by simp))
  obtain ⟨u, q, ⟨t, htu, rfl⟩, hqb, hpq⟩ := IsBounded.of_all hb
  have hpb : IsBounded p := by simp [hpq, hqb, Arithmetic.qqNLT]
  have hU := universalFormula_allIntro h hp
  rw [← hD] at hU
  have hP : 𝚺ᴬ₁-Predicate fun x ↦ ¬BoundedTrue (allInstance (universalFormula D) x) := by
    definability
  obtain ⟨m, hm⟩ : ∃ m, m = universalCounterexample D := ⟨_, rfl⟩
  have hmlt : m < termValue e (universalBoundTerm D) := by
    simpa [hm, universalCounterexample, counterexample, D] using leastBelow_lt_of_exists hP hex
  have hmF : ¬BoundedTrue (allInstance (universalFormula D) m) := by
    simpa [hm, universalCounterexample, counterexample, D] using leastBelow_spec hP hex
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral m] : V) := by simp [numeral_semiterm]
  have hIe : allInstance (universalFormula D) m =
      nf (substs1 ℒₒᵣ (numeral m) (nf (fvSubst ℒₒᵣ e p))) := by
    simp [hU, allInstance, qqAll, sndIdx]
  have hIq : IsSequentFormula (allInstance (universalFormula D) m) := by
    simpa [hIe] using isSequentFormula_nf (hps.nf.substs1_numeral m)
  have hIu : IsUFormula ℒₒᵣ (allInstance (universalFormula D) m) := by
    simpa [hIe] using (hps.nf.substs1_numeral m).nf.isSemiformula.isUFormula
  have hIb : IsBounded (allInstance (universalFormula D) m) := by
    have hY := hps.isSemiformula.nf
    have hYb := (IsBounded.fvSubst hev hpf.isUFormula hpb).nf hps.isSemiformula.isUFormula
    rw [hIe, substs1]
    exact (IsBounded.subst hw hY hYb).nf (hY.subst hw).isUFormula
  have hC : complement (allInstance (universalFormula D) m) =
      neg ℒₒᵣ (allInstance (universalFormula D) m) := complement_of_isUFormula hIu
  have hL : premiseLevel D = premiseOrdinal (allIntro s p d') c := by simp [D, premiseLevel]
  have hlt : d' < allIntro s p d' := by simp
  have hd0 : 0 < allIntro s p d' := pos_of_gt hlt
  have hT : universalBoundTerm D = termBShift ℒₒᵣ t := by
    simp [D, universalBoundTerm, hpq, argument, Arithmetic.qqNLT, qqNRel, qqOr, sndIdx]
  have hTu : IsUTerm ℒₒᵣ (universalBoundTerm D) := by
    simpa [hT] using htu.isSemiterm.termBShift.isUTerm
  have hTp : universalBoundTerm D < p := by
    rw [hT]
    exact lt_trans (Arithmetic.lt_qqNLT_right _ _) (hpq ▸ lt_or_left _ _)
  have hTd : universalBoundTerm D < allIntro s p d' := lt_trans hTp (p_lt_allIntro s p d')
  have hT3 : 2 * universalBoundTerm D + 3 ≤ M :=
    calc 2 * universalBoundTerm D + 3 ≤ 2 * pre₂ (allIntro s p d') + 3 := by
          rw [pre₂_allIntro]; gcongr
      _ ≤ allIntro s p d' := two_mul_pre₂_add_three_le (by rw [tag_allIntro]; norm_num)
      _ ≤ M := h.2.2.1
  obtain ⟨hnP, hnM⟩ := isProper_natMemDerivation h.2.2.2.1 hTu
    (le_trans hTd.le h.2.2.2.2.1) (le_trans (by gcongr; norm_num) hT3)
  have hnα := ordinalTag_natMemDerivation (e := e) (M := M) hTu
  have hcnm : counterexampleNatMem D = cut 0 (natMem (termValue e (universalBoundTerm D)))
      (axiomLeaf (ordinalTag (natMemDerivation e M (universalBoundTerm D)))
        (insert (natNotMem (termValue e (universalBoundTerm D))) {natMem m}))
      (natMemDerivation e M (universalBoundTerm D)) := by
    simp [counterexampleNatMem, D, hm]
  have hcP : IsProper (counterexampleNatMem D) := by
    have hax : IsProper (axiomLeaf (ordinalTag (natMemDerivation e M (universalBoundTerm D)))
        (insert (natNotMem (termValue e (universalBoundTerm D))) {natMem m})) := by
      rw [isProper_axiomLeaf, hnα]
      use by simp
      use Or.inr (Or.inl ⟨m, le_trans hmlt.le (le_natBound (by simp)), by simp⟩)
      use nf_omegaMulAdd _ _
      exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two le_add_self))
    rw [hcnm, isProper_cut]
    exact ⟨isCutFormula_natMem _ _, by rw [ordinalTag_axiomLeaf], hax, hnP⟩
  have hcα : ordinalTag (counterexampleNatMem D) =
      omegaMulAdd 0 (2 * universalBoundTerm D + 2 + 1) := by
    rw [hcnm, ordinalTag_cut, ordinalTag_axiomLeaf, hnα, omegaMulAdd_add_one]
  have hcM : natNotMem M ∈ endSequent (counterexampleNatMem D) := by
    rw [hcnm, endSequent_cut]
    exact mem_cup_iff.mpr (Or.inr (mem_bitRemove_iff.mpr ⟨by simp, hnM⟩))
  obtain ⟨hRP, hRα⟩ := isProper_inflate_premiseOrdinal hcP hcα hd0
    (by rw [add_assoc, show (2 : V) + 1 = 3 by norm_num]; exact two_mul_add_three_lt_eight_mul hTd)
    (le_trans (by rw [add_assoc]; norm_num) (le_trans hT3 (le_natBound hcM))) c 1
  obtain ⟨hIP, hIα⟩ := isProper_inflate_embedding hlt (isProper_embedding.mpr
    (h.allIntro_instance hd' m))
  have hinst : inflate (premiseLevel D) (universalInstance D m) =
      inflate (premiseOrdinal (allIntro s p d') c)
        (embedding d' (max M m) (numeral m ∷ e) X c) := by
    simp [D, premiseLevel, universalInstance]
  have hax : IsProper (axiomLeaf (premiseOrdinal (allIntro s p d') c)
      {complement (allInstance (universalFormula D) m)}) := by
    rw [isProper_axiomLeaf]
    use isSequent_singleton.mpr hIq.complement
    use Or.inl ⟨_, by simp, hC ▸ hIb.neg hIu, by
      rwa [hC, BoundedTrue, BoundedSatisfied.neg_iff hIb hIu]⟩
    exact ⟨nf_premiseOrdinal _ _, one_lt_premiseOrdinal hd0 c⟩
  rw [boundedUniversalPremise, ← hm, hinst, hL, isProper_cut, isProper_cut]
  exact ⟨isCutFormula_natMem _ _, by rw [ordinalTag_cut, hIα, hRα],
    ⟨⟨hIq.complement, Or.inl ⟨0, le_rfl, isSigmaPrenex_zero_iff.mpr (hC ▸ hIb.neg hIu)⟩⟩,
      by rw [hIα, ordinalTag_axiomLeaf], hIP, hax⟩, hRP⟩

/-! ## The induction chain -/

section inductionChain

variable {B N P : V} {K : V → V}
  (hB : ∀ i, allInstance B i = K 0 ^⋏ ((neg ℒₒᵣ (K i) ^⋎ K (i + 1)) ^⋏ neg ℒₒᵣ (K s)))
  (hBa : ∃ B' < B, B = ^∀ B') (hP : IsProper P) (hα : Lt (oadd 0 1 0) (ordinalTag P))
  (hBs : (ℒₒᵣ).IsSentence B)
include hB hBa hP hα hBs

omit hP hα in
lemma isSentence_allInstance_inductionFormula (i : V) :
    (ℒₒᵣ).IsSentence (K 0 ^⋏ ((neg ℒₒᵣ (K i) ^⋎ K (i + 1)) ^⋏ neg ℒₒᵣ (K s))) := by
  obtain ⟨B', -, rfl⟩ := hBa
  rw [← hB]
  exact isSentence_allInstance hBs i

lemma isProper_inductionBase :
    IsProper (inductionBase B P) ∧ ordinalTag (inductionBase B P) = addTerm (ordinalTag P) 0 1 := by
  rw [inductionBase, isProper_cut, isProper_inversionAnd, isProper_inversionAll, isProper_axiomLeaf,
    ordinalTag_cut, ordinalTag_inversionAnd, ordinalTag_inversionAll, ordinalTag_axiomLeaf, hB]
  exact ⟨⟨isCutFormula_natMem _ _, rfl, ⟨by simp,
    isSentence_allInstance_inductionFormula hB hBa hBs 0,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, hBs, hBa, hP⟩,
    by simp, Or.inr (Or.inl ⟨0, zero_le, by simp⟩), hP.nf_ordinalTag, hα⟩, rfl⟩

lemma isProper_inductionStep (hi : i ≤ N) :
    IsProper (inductionStep B P N i) ∧
      ordinalTag (inductionStep B P N i) = addTerm (ordinalTag P) 0 1 := by
  have h₁ : π₂ (sndIdx (allInstance B i)) = (neg ℒₒᵣ (K i) ^⋎ K (i + 1)) ^⋏ neg ℒₒᵣ (K s) := by
    simp [hB]
  have h₂ : π₁ (sndIdx (π₂ (sndIdx (allInstance B i)))) = neg ℒₒᵣ (K i) ^⋎ K (i + 1) := by
    simp [hB]
  have hI := isSentence_allInstance_inductionFormula hB hBa hBs i
  have hY := (Language.IsSemisentence.and_iff.mp hI).2
  rw [inductionStep, isProper_cut, isProper_inversionOr, isProper_inversionAnd,
    isProper_inversionAnd, isProper_inversionAll, isProper_axiomLeaf, ordinalTag_cut,
    ordinalTag_inversionOr, ordinalTag_inversionAnd, ordinalTag_inversionAnd,
    ordinalTag_inversionAll, ordinalTag_axiomLeaf, h₂, h₁, hB]
  exact ⟨⟨isCutFormula_natMem _ _, rfl, ⟨(Language.IsSemisentence.and_iff.mp hY).1,
    ⟨_, lt_or_left _ _, _, lt_or_right _ _, rfl⟩, by simp, hY,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, by simp, hI,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, hBs, hBa, hP⟩, by simp,
    Or.inr (Or.inl ⟨i, le_trans hi (le_natBound (by simp)), by simp⟩),
    hP.nf_ordinalTag, hα⟩, rfl⟩

lemma isProper_inductionNegation :
    IsProper (inductionNegation B P) ∧
      ordinalTag (inductionNegation B P) = addTerm (ordinalTag P) 0 1 := by
  have h₁ : π₂ (sndIdx (allInstance B 0)) = (neg ℒₒᵣ (K 0) ^⋎ K (0 + 1)) ^⋏ neg ℒₒᵣ (K s) := by
    simp [hB]
  have hI := isSentence_allInstance_inductionFormula hB hBa hBs 0
  rw [inductionNegation, isProper_cut, isProper_inversionAnd, isProper_inversionAnd,
    isProper_inversionAll, isProper_axiomLeaf, ordinalTag_cut, ordinalTag_inversionAnd,
    ordinalTag_inversionAnd, ordinalTag_inversionAll, ordinalTag_axiomLeaf, h₁, hB]
  exact ⟨⟨isCutFormula_natMem _ _, rfl, ⟨by simp, (Language.IsSemisentence.and_iff.mp hI).2,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, by simp, hI,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, hBs, hBa, hP⟩,
    by simp, Or.inr (Or.inl ⟨0, zero_le, by simp⟩), hP.nf_ordinalTag, hα⟩, rfl⟩

/-- The induction chain from a proper `P` with ordinal tag `ω * a` is proper with ordinal tag
`ω * a + (i + 2)` up to `N`.
- [Fre15, Lemma 2.8] -/
lemma isProper_inductionChain (hK : ∀ i, IsUFormula ℒₒᵣ (K i)) (hKc : ∀ i, IsCutFormula c (K i))
    (hPα : ordinalTag P = omegaMulAdd a 0) (i : V) (hi : i ≤ N) :
    IsProper (inductionChain ⟪c, B, P, N⟫ i) ∧
      ordinalTag (inductionChain ⟪c, B, P, N⟫ i) = omegaMulAdd a (i + 2) := by
  have hF := inductionFormula_eq_of_allInstance hB hK
  revert hi
  induction i using ISigma1.sigma1_succ_induction
  · clear hF hB hBa hP hα hBs hK hKc hPα
    definability
  case zero =>
    intro _
    obtain ⟨hbP, hbα⟩ := isProper_inductionBase hB hBa hP hα hBs
    rw [hPα, omegaMulAdd_add_one, zero_add] at hbα
    rw [inductionChain_zero, hPα, omegaMulAdd_zero_addTerm, zero_add]
    exact isProper_inflate hbP hbα (Or.inr ⟨rfl, one_lt_two⟩)
      (fun _ ↦ one_le_natBound _)
  case succ i ih =>
    intro hi
    obtain ⟨hcP, hcα⟩ := ih (le_trans le_self_add hi)
    obtain ⟨hsP, hsα⟩ := isProper_inductionStep hB hBa hP hα hBs (le_trans le_self_add hi)
    rw [hPα, omegaMulAdd_add_one, zero_add] at hsα
    obtain ⟨hiP, hiα⟩ := isProper_inflate (b := a) (j := i + 2) hsP hsα
      (Or.inr ⟨rfl, lt_of_lt_of_le one_lt_two le_add_self⟩) (fun _ ↦ one_le_natBound _)
    rw [inductionChain_succ]
    simp only [inductionLink, pi₁_pair, pi₂_pair, add_tsub_cancel_right, hF, hPα,
      omegaMulAdd_zero_addTerm, isProper_cut, ordinalTag_cut, show i + 1 + 1 = i + 2 by
        rw [add_assoc, one_add_one_eq_two]]
    exact ⟨⟨hKc i, by rw [hiα, hcα], hiP, hcP⟩, by
      rw [hiα, omegaMulAdd_add_one, add_right_comm]⟩

end inductionChain

/-! ## The existential rule hiding an induction axiom -/

/-- The immediate subproof of the embedded `d = exsIntro s p t d'` whose principal formula is
hidden by an induction entry without parameters left is proper.
- [Fre15, Lemma 2.8] -/
lemma isProper_inductionPremise
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫)
    (hP : ¬IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (hc₁ : 1 < c) :
    IsProper (inductionPremise ⟪exsIntro s p t d', M, e, X, c⟫) := by
  have hc : ¬c ≤ 1 := not_le.mpr hc₁
  obtain ⟨Q, hQ, ⟨k, hk, hQk⟩, -, hBQ⟩ := exists_inductionMatrix_eq h hp ht hH hP
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hB (i : V) : allInstance (inductionMatrix D) i =
      nf (substs1 ℒₒᵣ (numeral 0) Q) ^⋏ ((neg ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral i) Q)) ^⋎
        nf (substs1 ℒₒᵣ (numeral (i + 1)) Q)) ^⋏
          neg ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral (witnessValue D)) Q))) := by
    rw [hBQ]
    exact allInstance_allInstance_nf_neg_prenexInductionAxiom hQ _ i
  obtain ⟨B', hB'lt, hB'⟩ : ∃ B' < inductionMatrix D, inductionMatrix D = ^∀ B' := by
    rw [hBQ, allInstance_nf_neg_prenexInductionAxiom hQ]
    exact ⟨_, lt_forall _, rfl⟩
  have hBs : (ℒₒᵣ).IsSentence (inductionMatrix D) := by
    have hpf := h.isSemiformula_exsIntro hp
    have hps := h.isSemisentence_fvSubst hpf (le_of_lt (by simp))
    rw [show inductionMatrix D = nf (fvSubst ℒₒᵣ e (substs1 ℒₒᵣ t p)) by
        simp [D, inductionMatrix, closedFormula],
      h.nf_fvSubst_substs1 hpf ht (le_of_lt (by simp)) (le_of_lt (by simp))]
    exact (hps.nf.substs1_numeral _).nf
  have hKs (i : V) : (ℒₒᵣ).IsSentence (nf (substs1 ℒₒᵣ (numeral i) Q)) := by
    have hAs := isSentence_allInstance (hB' ▸ hBs) i
    rw [← hB', hB] at hAs
    exact Language.IsSemisentence.neg_iff.mp (Language.IsSemisentence.or_iff.mp
      (Language.IsSemisentence.and_iff.mp (Language.IsSemisentence.and_iff.mp hAs).2).1).1
  have hK (i : V) := (hKs i).isSemiformula.isUFormula
  have hKc (i : V) : IsCutFormula c (nf (substs1 ℒₒᵣ (numeral i) Q)) := by
    have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral i] : V) := by simp [numeral_semiterm]
    exact ⟨Or.inl ⟨hKs i, nf_nf (hQ.subst hw).isUFormula⟩, Or.inl ⟨k, hk,
      IsSigmaPrenex.nf (hQ.subst hw).isUFormula (IsSigmaPrenex.subst hw hQ hQk)⟩⟩
  have hBa : ∃ B' < inductionMatrix D, inductionMatrix D = ^∀ B' := ⟨B', hB'lt, hB'⟩
  have hEP : existentialPremise D = embedding d' M e X c := by
    simp [D, existentialPremise, embedWith]
  have hPP : IsProper (existentialPremise D) := by
    rw [hEP, isProper_embedding]
    exact h.of_lt hd'.2 (HasAtomicAxioms.exsIntro_iff.mp h.2.1) (by simp)
  have hEα : ordinalTag (existentialPremise D) = omegaMulAdd (2 * d' + 1) 0 := by
    rw [hEP, ordinalTag_embedding, embeddingOrdinal_of_not_le hc]
  have hα1 : Lt (oadd 0 1 0) (ordinalTag (existentialPremise D)) := by
    rw [hEα]
    exact one_lt_omegaMulAdd (Or.inl (by simp))
  obtain ⟨hCP, hCα⟩ := isProper_inductionChain hB hBa hPP hα1 hBs hK hKc hEα (witnessValue D)
    le_self_add
  obtain ⟨hNP, hNα⟩ := isProper_inductionNegation
    (K := fun i ↦ nf (substs1 ℒₒᵣ (numeral i) Q)) hB hBa hPP hα1 hBs
  rw [hEα, omegaMulAdd_add_one, zero_add] at hNα
  obtain ⟨hNIP, hNIα⟩ := isProper_inflate (b := 2 * d' + 1) (j := witnessValue D + 2) hNP hNα
    (Or.inr ⟨rfl, lt_of_lt_of_le one_lt_two le_add_self⟩) (fun _ ↦ one_le_natBound _)
  have hrank : rank D = c := by simp [D]
  have hICP : IsProper (inductionConclusion D) := by
    rw [inductionConclusion, isProper_cut, hrank, hEα, omegaMulAdd_zero_addTerm,
      inductionFormula_eq_of_allInstance hB hK]
    exact ⟨hKc _, by rw [hNIα, hCα], hNIP, hCP⟩
  have hICα :
      ordinalTag (inductionConclusion D) = omegaMulAdd (2 * d' + 1) (witnessValue D + 3) := by
    rw [inductionConclusion, ordinalTag_cut, hEα, omegaMulAdd_zero_addTerm, hNIα,
      omegaMulAdd_add_one, add_assoc, show (2 + 1 : V) = 3 by norm_num]
  have hlt : 2 * d' + 1 < 2 * exsIntro s p t d' :=
    calc 2 * d' + 1 < 2 * d' + 1 + 1 := lt_add_one _
      _ = 2 * (d' + 1) := by grind
      _ ≤ 2 * exsIntro s p t d' := by gcongr; exact lt_iff_succ_le.mp (d_lt_exsIntro s p t d')
  have hL : premiseLevel D = omegaMulAdd (2 * exsIntro s p t d') 0 := by
    simp [D, premiseLevel, premiseOrdinal_of_not_le hc]
  have hs := shows_descend (c := witnessValue D + 3) (j := 0) (Or.inl hlt)
  rw [← hICα, ← omegaMulAdd_add_one, ← hICα, ← hL] at hs
  have hAP : IsProper (accumulation (witnessValue D + 4)
      (descend (ordinalTag (inductionConclusion D)) (premiseLevel D)) (inductionConclusion D)) := by
    rw [isProper_accumulation, IsAccumulationCondition, hs.2.2.2]
    use hs.mono (le_natBound (by
      rw [endSequent_accumulation (by simp), show witnessValue D + 4 - 1 = witnessValue D + 3 by
        rw [show (4 : V) = 3 + 1 by norm_num, ← add_assoc, add_tsub_cancel_right]]
      simp))
  have hev := h.isSemitermVec
  have htd : t < exsIntro s p t d' := t_lt_exsIntro s p t d'
  have ht5 : 2 * t + 5 ≤ M := le_trans (two_mul_add_five_le_exsIntro ht.isUTerm.pos s p d') h.2.2.1
  obtain ⟨hnP, hnM⟩ := isProper_natMemDerivation h.2.2.2.1 ht.isUTerm
    (le_trans htd.le h.2.2.2.2.1) (le_trans (by gcongr; norm_num) ht5)
  have hnα := ordinalTag_natMemDerivation (e := e) (M := M) ht.isUTerm
  have h₀ := isProper_natSucc (w := witnessValue D) hnP
    (by rw [hnα]; exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two le_add_self))) hnM
  rw [hnα, omegaMulAdd_add_one] at h₀
  have h₁ := isProper_natSucc (w := witnessValue D + 1) h₀.1
    (by rw [h₀.2.1]; exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two
      (le_add_self.trans le_self_add)))) h₀.2.2
  rw [h₀.2.1, omegaMulAdd_add_one] at h₁
  have h₂ := isProper_natSucc (w := witnessValue D + 2) h₁.1
    (by rw [h₁.2.1]; exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two
      ((le_add_self.trans le_self_add).trans le_self_add)))) h₁.2.2
  rw [h₁.2.1, omegaMulAdd_add_one] at h₂
  have hW : witnessNatMem D = natSucc (witnessValue D + 2) (natSucc (witnessValue D + 1)
      (natSucc (witnessValue D) (natMemDerivation e M t))) := by
    simp [witnessNatMem, D]
  obtain ⟨hWP, hWα⟩ := isProper_inflate (b := 2 * exsIntro s p t d') (j := 0) h₂.1 h₂.2.1
    (Or.inl (pos_of_gt hlt))
    (fun _ ↦ le_trans (le_of_eq (by grind)) (le_trans ht5 (le_natBound h₂.2.2)))
  rw [inductionPremise, isProper_cut, ordinalTag_accumulation, hs.2.2.2, hW, hL]
  exact ⟨isCutFormula_natMem _ _, hWα.symm, hL ▸ hAP, hWP⟩

/-- The immediate subproof of the embedded `d = exsIntro s p t d'` of cut rank at most `1` whose
principal formula is hidden by an induction entry without parameters left is proper. -/
lemma isProper_inductionCut
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫)
    (hP : ¬IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (hc : c ≤ 1) :
    IsProper (inductionCut ⟪exsIntro s p t d', M, e, X, c⟫) := by
  obtain ⟨hQs, hQk, -⟩ := inductionRuleMatrix_spec h hp ht hH hP hc
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hEP : existentialPremise D = embedding d' M e X c := by
    simp [D, existentialPremise, embedWith]
  have hPP : IsProper (existentialPremise D) := by
    rw [hEP, isProper_embedding]
    exact h.of_lt hd'.2 (HasAtomicAxioms.exsIntro_iff.mp h.2.1) (by simp)
  have hEα : ordinalTag (existentialPremise D) = omegaMulAdd 0 (8 * d' + 3) := by
    rw [hEP, ordinalTag_embedding, embeddingOrdinal_of_le hc]
  have hIP : IsProper (inductionRule (inductionRuleMatrix D) (witnessValue D)
      (existentialPremise D)) := by
    rw [isProper_inductionRule, hEP, ordinalTag_embedding]
    exact ⟨⟨hQs, hQk, one_lt_embeddingOrdinal _ _⟩, hEP ▸ hPP⟩
  have hIα : ordinalTag (inductionRule (inductionRuleMatrix D) (witnessValue D)
      (existentialPremise D)) = omegaMulAdd 0 (8 * d' + 3 + 2) := by
    rw [ordinalTag_inductionRule, hEα, omegaMulAdd_addTerm]
  have hlt : 8 * d' + 3 + 2 < 8 * exsIntro s p t d' :=
    calc 8 * d' + 3 + 2 < 8 * (d' + 1) := by
          rw [mul_add, mul_one, add_assoc]
          exact (add_lt_add_iff_left _).mpr (by norm_num)
      _ ≤ 8 * exsIntro s p t d' := by
          gcongr
          exact lt_iff_succ_le.mp (d_lt_exsIntro s p t d')
  have hL : premiseLevel D = omegaMulAdd 0 (8 * exsIntro s p t d') := by
    simp [D, premiseLevel, premiseOrdinal_of_le hc]
  obtain ⟨hLP, hLα⟩ := isProper_inflate hIP hIα (Or.inr ⟨rfl, hlt⟩) (fun h ↦ absurd h (lt_irrefl 0))
  have htd : t < exsIntro s p t d' := t_lt_exsIntro s p t d'
  have ht2 : 2 * t + 2 ≤ M := le_trans (by gcongr; norm_num)
    (le_trans (two_mul_add_five_le_exsIntro ht.isUTerm.pos s p d') h.2.2.1)
  obtain ⟨hnP, hnM⟩ := isProper_natMemDerivation h.2.2.2.1 ht.isUTerm
    (le_trans htd.le h.2.2.2.2.1) ht2
  obtain ⟨hRP, hRα⟩ := isProper_inflate hnP (ordinalTag_natMemDerivation ht.isUTerm)
    (Or.inr ⟨rfl, lt_trans ((add_lt_add_iff_left _).mpr (by norm_num))
      (two_mul_add_three_lt_eight_mul htd)⟩) (fun h ↦ absurd h (lt_irrefl 0))
  have hN : natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D)) =
      natMemDerivation e M t := by
    simp [D]
  rw [inductionCut, isProper_cut, hL, hN]
  exact ⟨isCutFormula_natMem _ _, hLα.trans hRα.symm, hLP, hRP⟩

/-! ## Embeddings of axioms -/

lemma isAxiom_embeddingEndSequent_axL (h : IsEmbeddingCondition (axL s p) M e X c) (hp : p ∈ s)
    (hnp : neg ℒₒᵣ p ∈ s) : IsAxiom (embeddingEndSequent (axL s p) M e X) := by
  have hev := h.isSemitermVec
  have hpf : IsFormula ℒₒᵣ p := (CutFreeDerivation.case h.1).1 p (by simpa using hp)
  have hl := HasAtomicAxioms.axL_iff.mp h.2.1
  have hmem {r : V} (hr : r ∈ s) : embeddedFormula e X M r ∈ embeddingEndSequent (axL s p) M e X :=
    embeddedFormula_mem_embeddingEndSequent (by simpa using hr)
  have key {k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v)
      (h₁ : ^rel k R v ∈ s) (h₂ : ^nrel k R v ∈ s) :
      IsAxiom (embeddingEndSequent (axL s p) M e X) := by
    have hw := (hev.isUTerm.termFvSubstVec hv).termNfVec
    have e₁ : embeddedFormula e X M (^rel k R v) =
        ^rel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v)) := by
      rw [embeddedFormula, fvSubst_rel hR hv, nf_rel hR (hev.isUTerm.termFvSubstVec hv),
        hide_of_ne_exs h.2.2.2.2.2 (by simp [qqRel, qqExs])]
    have e₂ : embeddedFormula e X M (^nrel k R v) =
        ^nrel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v)) := by
      rw [embeddedFormula, fvSubst_nrel hR hv, nf_nrel hR (hev.isUTerm.termFvSubstVec hv),
        hide_of_ne_exs h.2.2.2.2.2 (by simp [qqNRel, qqExs])]
    have hu : IsUFormula ℒₒᵣ (^rel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v))) := by
      simp [hR, hw]
    by_cases ht : BoundedTrue (^rel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v)))
    · exact Or.inl ⟨_, e₁ ▸ hmem h₁, IsBounded.rel, ht⟩
    · apply Or.inl
      use ^nrel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v)), e₂ ▸ hmem h₂, IsBounded.nrel
      rw [BoundedTrue, ← neg_rel hR hw, BoundedSatisfied.neg_iff IsBounded.rel hu]
      exact ht
  rcases hpf.isUFormula.case with ⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, -, -, rfl⟩ | ⟨p₁, p₂, -, -, rfl⟩ | ⟨p₁, -, rfl⟩ | ⟨p₁, -, rfl⟩
  · exact key hR hv hp (by simpa [neg_rel hR hv] using hnp)
  · exact key hR hv (by simpa [neg_nrel hR hv] using hnp) hp
  all_goals simp [IsLiteral, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs, fstIdx] at hl

/-! ## Properness of the immediate subproofs -/

lemma embeddingRule_ne_axiomLeaf (hA : ¬IsAxiom (embeddingEndSequent d M e X))
    (h₂ : 2 ≤ tag d) (h₇ : tag d ≤ 7) : embeddingRule ⟪d, M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
  have hA' : ¬IsAxiom (embeddingEndSequentOfData ⟪d, M, e, X, c⟫) := by
    simpa [embeddingEndSequentOfData] using hA
  have hl : lastInference ⟪d, M, e, X, c⟫ = tag d := by simp [lastInference]
  simp only [embeddingRule, hA', ↓reduceIte, hl]
  split_ifs with h₁ h₂' h₃ h₄ h₅
  · simp [RuleTag.conjunction, RuleTag.axiomLeaf]
  · simp [RuleTag.disjunction, RuleTag.axiomLeaf]
  · simp [RuleTag.universal, RuleTag.axiomLeaf]
  · simp [RuleTag.existential, RuleTag.axiomLeaf]
  · simp [RuleTag.accumulation, RuleTag.axiomLeaf]
  · exfalso
    have h₃' : 3 ≤ tag d := by
      simpa [lt_iff_succ_le, show (2 : V) + 1 = 3 by norm_num] using lt_of_le_of_ne h₂ (Ne.symm h₁)
    have h₄' : 4 ≤ tag d := by
      simpa [lt_iff_succ_le, show (3 : V) + 1 = 4 by norm_num] using
        lt_of_le_of_ne h₃' (Ne.symm h₂')
    exact h₅ ⟨h₄', h₇⟩

/-- An embedding satisfying its side condition is locally correct at its `n`-th immediate
subproof, which is proper.
- [Fre15, Proposition 2.15] -/
theorem IsEmbeddingCondition.isProper_premise_and_isLocallyCorrectAt
    (h : IsEmbeddingCondition d M e X c) (n : V) :
    IsProper (premise (embedding d M e X c) n) ∧ IsLocallyCorrectAt (embedding d M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent d M e X)
  · rw [premise_eq_self (by simp [lastRule_embedding, embeddingRule, hA])]
    exact ⟨isProper_embedding.mpr h, isLocallyCorrectAt_embedding_of_isAxiom hA n⟩
  have hinf {d' M' e' X' : V} (hd : d' < d) (hq : IsEmbeddingCondition d' M' e' X' c) :
      IsProper (inflate (premiseOrdinal d c) (embedding d' M' e' X' c)) :=
    (isProper_inflate_embedding hd (isProper_embedding.mpr hq)).1
  have hpre (h₂ : 2 ≤ tag d) (h₇ : tag d ≤ 7) :
      premise (embedding d M e X c) n = embeddingPremise ⟪d, M, e, X, c⟫ n :=
    premise_embedding (embeddingRule_ne_axiomLeaf hA h₂ h₇) n
  rcases (CutFreeDerivation.case h.1).2 with ⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hs⟩ |
    ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, d', rfl, hpq, hd'⟩ |
    ⟨s, p, d', rfl, hp, hd'⟩ |
    ⟨s, p, t, d', rfl, hp, ht, hd'⟩ | ⟨s, d', rfl, hs', hd'⟩ | ⟨s, d', rfl, hs', hd'⟩ |
    ⟨s, p, rfl, -, hT⟩
  · exact absurd (isAxiom_embeddingEndSequent_axL h hp hnp) hA
  · apply absurd _ hA
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := verumIntro s) (p := ^⊤) (by simpa using hs)
    rw [embeddedFormula, fvSubst_verum, nf_verum,
      hide_of_ne_exs h.2.2.2.2.2 (by simp [qqVerum, qqExs])] at this
    exact Or.inl ⟨_, this, by simp, by simp [BoundedTrue]⟩
  · obtain ⟨hap, haq⟩ := HasAtomicAxioms.andIntro_iff.mp h.2.1
    use by
      rw [hpre (by norm_num) (by norm_num)]
      rcases eq_or_ne n 1 with rfl | hn
      · simpa [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith] using
          hinf (by simp) (h.of_lt hdq.2 haq (by simp))
      · simpa [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith, hn] using
          hinf (by simp) (h.of_lt hdp.2 hap (by simp))
    exact isLocallyCorrectAt_embedding_andIntro h hpq hdp hdq n
  · use by
      rw [hpre (by norm_num) (by norm_num)]
      simpa [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith] using
        hinf (by simp) (h.of_lt hd'.2 (HasAtomicAxioms.orIntro_iff.mp h.2.1) (by simp))
    exact isLocallyCorrectAt_embedding_orIntro h hpq hd' n
  · by_cases hb : IsBounded (^∀ p)
    · use by
        rw [hpre (by norm_num) (by norm_num)]
        simpa [embeddingPremise, lastInference, universalPremise, hb] using
          isProper_boundedUniversalPremise h hp hd' hb hA
      exact isLocallyCorrectAt_embedding_allIntro_of_isBounded h hp hd' hb n
    · use by
        rw [hpre (by norm_num) (by norm_num)]
        simpa [embeddingPremise, lastInference, universalPremise, hb, universalInstance,
          premiseLevel] using hinf (by simp) (h.allIntro_instance hd' n)
      exact isLocallyCorrectAt_embedding_allIntro_of_not_isBounded h hp hd' hb n
  · have hpre' := hpre (by norm_num) (by norm_num)
    by_cases hP : IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫
    · use by
        rw [hpre']
        simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, parameterPremise,
          premiseLevel] using hinf (by simp) (h.exsIntro_instanceEntry hd' hP)
      exact isLocallyCorrectAt_embedding_exsIntro_of_isParameterExistential h hp ht hd' hP n
    by_cases hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫
    · rcases le_or_gt c 1 with hc | hc
      · use by
          rw [hpre']
          simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, hH, hc] using
            isProper_inductionCut h hp ht hd' hH hP hc
        exact isLocallyCorrectAt_embedding_exsIntro_of_isHiddenExistential_of_le_one h hp ht hd' hH
          hP hc n
      · use by
          rw [hpre']
          simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, hH, not_le.mpr hc]
            using isProper_inductionPremise h hp ht hd' hH hP hc
        exact isLocallyCorrectAt_embedding_exsIntro_of_isHiddenExistential_of_one_lt h hp ht hd' hH
          hP hc n
    use by
      rw [hpre']
      rcases eq_or_ne n 1 with rfl | hn
      · simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, hH, premiseLevel,
          existentialPremise, embedWith] using
          hinf (by simp) (h.of_lt hd'.2 (HasAtomicAxioms.exsIntro_iff.mp h.2.1) (by simp))
      · have htd : t < exsIntro s p t d' := t_lt_exsIntro s p t d'
        have ht2 : 2 * t + 2 ≤ M := le_trans (by gcongr; norm_num)
          (le_trans (two_mul_add_five_le_exsIntro ht.isUTerm.pos s p d') h.2.2.1)
        obtain ⟨hnP, hnM⟩ := isProper_natMemDerivation h.2.2.2.1 ht.isUTerm
          (le_trans htd.le h.2.2.2.2.1) ht2
        simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, hH, premiseLevel, hn]
          using (isProper_inflate_premiseOrdinal hnP (ordinalTag_natMemDerivation ht.isUTerm)
            (pos_of_gt (d_lt_exsIntro s p t d')) (lt_trans ((add_lt_add_iff_left _).mpr
              (by norm_num)) (two_mul_add_three_lt_eight_mul htd)) (le_trans ht2 (le_natBound hnM))
            c 0).1
    exact isLocallyCorrectAt_embedding_exsIntro_of_not_isHiddenExistential h hp ht hd' hH n
  · use by
      rw [hpre (by norm_num) (by norm_num)]
      simpa [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith] using
        hinf (by simp) (h.of_lt hd' (HasAtomicAxioms.wkRule_iff.mp h.2.1) (by simp))
    exact isLocallyCorrectAt_embedding_wkRule hs' n
  · use by
      rw [hpre (by norm_num) (by norm_num)]
      simpa [embeddingPremise, lastInference, shiftPremise, premiseLevel] using
        hinf (by simp) (h.of_shiftRule hd')
    exact isLocallyCorrectAt_embedding_shiftRule h hs' hd' n
  · exact absurd hT (not_mem_empty_Δ₁Class p)

end PreProof

end FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof
