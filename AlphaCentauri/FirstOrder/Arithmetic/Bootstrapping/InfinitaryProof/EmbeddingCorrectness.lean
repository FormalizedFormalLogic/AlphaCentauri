module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.LocalCorrectness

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

lemma nf_neg_prenexInductionAxiom_nf {Q : V} (hQ : IsSemiformula ℒₒᵣ 1 Q) :
    nf (neg ℒₒᵣ (prenexInductionAxiom 0 (nf Q))) = nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q)) := by
  have hA {t : V} (ht : IsSemiterm ℒₒᵣ 2 t) :
      nf (prenexInductionAtom 0 (nf Q) t) = nf (prenexInductionAtom 0 Q t) := by
    have hw : IsSemitermVec ℒₒᵣ 1 2 (t ∷ bvarVec 2 0 : V) := by simp [bvarVec_zero, ht]
    rw [prenexInductionAtom, prenexInductionAtom, nf_subst hw hw (fun _ _ ↦ rfl) hQ]
  rw [nf_neg_prenexInductionAxiom_zero hQ.nf, nf_neg_prenexInductionAxiom_zero hQ,
    nf_nf hQ.isUFormula, hA (numeral_semiterm _ _), hA (by simp [Arithmetic.qqAdd]),
    hA (IsSemiterm.bvar.mpr one_lt_two)]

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
  have hrule : embeddingRule ⟪andIntro s p q dp dq, M, e, X, c⟫ =
      RuleTag.conjunction (nf (fvSubst ℒₒᵣ e p) ^⋏ nf (fvSubst ℒₒᵣ e q)) := by
    rw [← hcD, ← hcD, ← closedFormula_and (by simpa using hev) hpf hqf]
    simp [embeddingRule, hA, lastInference]
  have hstep : embeddingStep ⟪andIntro s p q dp dq, M, e, X, c⟫ =
      levelStep 0 ⟪andIntro s p q dp dq, M, e, X, c⟫ := by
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
  have hrule : embeddingRule ⟪orIntro s p q d', M, e, X, c⟫ =
      RuleTag.disjunction (nf (fvSubst ℒₒᵣ e p) ^⋎ nf (fvSubst ℒₒᵣ e q)) := by
    rw [← hcD, ← hcD, ← closedFormula_or (by simpa using hev) hpf hqf]
    simp [embeddingRule, hA, lastInference]
  have hstep : embeddingStep ⟪orIntro s p q d', M, e, X, c⟫ =
      levelStep 0 ⟪orIntro s p q d', M, e, X, c⟫ := by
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
    (hb : ¬IsBounded (^∀ p)) (n : V) :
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
      simp only [pi₁_pair] at hyφ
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
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.exs.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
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
    simp only [mem_bitInsert_iff] at this ⊢
    tauto
  case succ i ih =>
    rw [inductionChain_succ, hF]
    rw [hF] at ih
    intro x hx
    simp only [inductionLink, pi₁_pair, pi₂_pair, add_tsub_cancel_right, endSequent_cut,
      endSequent_inflate, mem_cup_iff, mem_bitRemove_iff, hF,
      complement_of_isUFormula (hK i)] at hx
    rcases hx with ⟨hne, hx⟩ | ⟨hne, hx⟩
    · have := endSequent_inductionStep_subset hB P N i hx
      simp only [mem_bitInsert_iff] at this ⊢
      tauto
    · have := ih hx
      simp only [mem_bitInsert_iff] at this ⊢
      tauto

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
    simp only [mem_bitInsert_iff, mem_bitRemove_iff] at this ⊢
    tauto
  · have := endSequent_inductionChain_subset hB hK _ _ _ _ hx
    simp only [mem_bitInsert_iff, mem_bitRemove_iff] at this ⊢
    tauto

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
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.exs.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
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
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.exs.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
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
  rw [hR, inductionAxiomInstance, nf_neg_prenexInductionAxiom_nf hQ, hBQ]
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


end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
