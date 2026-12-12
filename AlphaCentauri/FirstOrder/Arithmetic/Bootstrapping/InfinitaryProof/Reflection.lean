module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.BadPair
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.AxiomReplacement
public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.TransfiniteInduction

/-!
# Reflection for `𝚺ᴬ₁` sentences by infinitary proofs
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation PreProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {j : ℕ} {K χ : V}

/-! ## Existential blocks -/

lemma isExistsBlock_qqExss (hχ : IsBounded χ) : ∀ m : ℕ, IsExistsBlock m (qqExss χ (m : V))
  | 0 => by
    rw [Nat.cast_zero, qqExss_zero]
    exact hχ
  | m + 1 => by
    rw [Nat.cast_succ, qqExss_succ]
    exact Or.inr ⟨_, by simp, rfl, isExistsBlock_qqExss hχ m⟩

/-- If the instance by closed terms `w` of `m` existential quantifiers over a bounded `χ` is true
with a bound, then so is an instance of `χ` by closed terms that extends `w`. -/
lemma IsTrueFormulaAt.exists_boundedTrue_subst (hb : IsBounded χ) :
    ∀ (m : ℕ) {n w : V}, (ℒₒᵣ).IsSemisentence (n + m) χ → IsSemitermVec ℒₒᵣ n 0 w →
      termShiftVec ℒₒᵣ n w = w → IsTrueFormulaAt j K (nf (subst ℒₒᵣ w (qqExss χ m))) →
      ∃ w', IsSemitermVec ℒₒᵣ (n + m) 0 w' ∧ (∀ i < n, w'.[i + m] = w.[i]) ∧
        BoundedTrue (subst ℒₒᵣ w' χ)
  | 0, n, w, hχ, hw, hws, h => by
    rw [Nat.cast_zero, add_zero] at hχ ⊢
    rw [Nat.cast_zero, qqExss_zero] at h
    have hbs := IsBounded.subst hw hχ.isSemiformula hb
    have ht := h.boundedTrue (hχ.subst hw hws).nf
      (IsBounded.nf (hχ.isSemiformula.subst hw).isUFormula hbs)
    rw [BoundedTrue, BoundedSatisfied.nf_iff (hχ.isSemiformula.subst hw).isUFormula hbs] at ht
    use w
    and_intros
    · exact hw
    · intro i _
      rw [add_zero]
    · exact ht
  | m + 1, n, w, hχ, hw, hws, h => by
    have hχ' : (ℒₒᵣ).IsSemisentence (n + 1 + m) χ := by
      rwa [Nat.cast_succ, add_comm (m : V) 1, ← add_assoc] at hχ
    have hX : IsSemiformula ℒₒᵣ (n + 1) (qqExss χ m) := IsSemiformula.qqExss hχ'.isSemiformula
    have hXs : (ℒₒᵣ).IsSemisentence n (qqExss χ ((m + 1 : ℕ) : V)) :=
      .of_shift_eq (IsSemiformula.qqExss hχ.isSemiformula)
        (by rw [shift_qqExss hχ.isSemiformula.isUFormula, hχ.shift_eq])
    have hq : IsSemitermVec ℒₒᵣ (n + 1) 1 (qVec ℒₒᵣ w) := by simpa using hw.qVec
    have hs := (hXs.subst hw hws).nf
    rw [Nat.cast_succ, qqExss_succ, substs_ex hX.isUFormula,
      nf_exs (hX.subst hq).isUFormula] at h hs
    obtain ⟨a, ha⟩ := h.exists_allInstance_exs hs
    have ht : IsSemiterm ℒₒᵣ 0 (Arithmetic.numeral a) := Arithmetic.numeral_semiterm 0 a
    have hv : IsSemitermVec ℒₒᵣ 1 0 (?[Arithmetic.numeral a] : V) := by simp [ht]
    have hvv : ∀ i < (1 : V), termNf (?[Arithmetic.numeral a] : V).[i] =
        termNf (?[Arithmetic.numeral a] : V).[i] := by
      intro i _
      rfl
    rw [allInstance, sndIdx_qqExs, substs1, ← nf_subst hv hv hvv (hX.subst hq),
      ← substs1, substs1_subst_qVec hw hX ht] at ha
    have hw' : IsSemitermVec ℒₒᵣ (n + 1) 0 (Arithmetic.numeral a ∷ w) :=
      IsSemitermVec.cons_iff.mpr ⟨ht, hw⟩
    have hws' : termShiftVec ℒₒᵣ (n + 1) (Arithmetic.numeral a ∷ w) = Arithmetic.numeral a ∷ w := by
      rw [termShiftVec_cons ht.isUTerm hw.isUTerm, Arithmetic.numeral_shift, hws]
    obtain ⟨w', hw'', hi, hT⟩ := exists_boundedTrue_subst hb m hχ' hw' hws' ha
    use w'
    and_intros
    · rwa [Nat.cast_succ, add_comm (m : V) 1, ← add_assoc]
    · intro i hin
      have := hi (i + 1) (by simpa using hin)
      rwa [nth_adjoin_succ, add_assoc, add_comm 1 (m : V), ← Nat.cast_succ] at this
    · exact hT

/-! ## Negated axioms of `𝗣𝗔⁻` -/

section PeanoMinus

variable {m : ℕ} {θ : ArithmeticSemisentence m}

lemma isSigma1Formula_nf_neg_quote_allClosure (hθ : ℬ[<, ℒₒᵣ].Closure θ) (hm : m ≤ j + 1) :
    IsSigma1Formula j (nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V))) := by
  have hs : (ℒₒᵣ).IsSentence (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) :=
    Language.IsSemisentence.neg_iff.mpr (Language.IsSentence.quote _)
  have hb : IsBounded (⌜∼θ⌝ : V) := (isBounded_quote_iff _).mpr hθ.neg
  have hu : IsUFormula ℒₒᵣ (⌜∼θ⌝ : V) := Sentence.quote_isUFormula _
  constructor
  · exact isSequentFormula_nf hs
  · right
    rw [neg_quote_allClosure, nf_qqExss hu]
    exact (isExistsBlock_qqExss (IsBounded.nf hu hb) m).mono hm

lemma not_isTrueFormulaAt_nf_neg_quote_allClosure (hθ : ℬ[<, ℒₒᵣ].Closure θ)
    (hσ : V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence)) (j : ℕ) (K : V) :
    ¬IsTrueFormulaAt j K (nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V))) := by
  intro h
  have hχ : (ℒₒᵣ).IsSemisentence ((0 : V) + m) (⌜∼θ⌝ : V) := by simp
  have hb : IsBounded (⌜∼θ⌝ : V) := (isBounded_quote_iff _).mpr hθ.neg
  have hX : IsSemiformula ℒₒᵣ 0 (qqExss (⌜∼θ⌝ : V) (m : V)) :=
    IsSemiformula.qqExss hχ.isSemiformula
  have H : ∀ i < (0 : V), (0 : V).[i] = ^#i := by simp
  rw [neg_quote_allClosure, ← subst_eq_self hX (IsSemitermVec.empty 0) H] at h
  obtain ⟨w, hw, -, hT⟩ := h.exists_boundedTrue_subst hb m hχ (IsSemitermVec.empty 0) (by simp)
  rw [zero_add] at hw
  have hf := (boundedTrue_subst_quote_iff hθ.neg hw).mp hT
  rw [models_iff, Semiformula.eval_allClosure] at hσ
  simp only [LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq] at hf
  exact hf (hσ _)

end PeanoMinus

/-! ## Instances of `𝚺ᴬ₁` formulas -/

section Sigma1

open Arithmetic (numeral substNumerals)

variable {k : ℕ}

private lemma substNumerals_eq (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k) (v : Fin k → V) :
    IsSemitermVec ℒₒᵣ (k : V) 0 (matrixToVec fun i ↦ numeral (v i)) ∧
      termShiftVec ℒₒᵣ (k : V) (matrixToVec fun i ↦ numeral (v i)) =
        (matrixToVec fun i ↦ numeral (v i)) ∧
      (ℒₒᵣ).IsSemisentence ((k : V) + (1 : ℕ)) (⌜φ.sigmaInv.val⌝ : V) ∧
      IsBounded (⌜φ.sigmaInv.val⌝ : V) ∧
      substNumerals (⌜φ.val⌝ : V) v =
        subst ℒₒᵣ (matrixToVec fun i ↦ numeral (v i)) (qqExss ⌜φ.sigmaInv.val⌝ ((1 : ℕ) : V)) := by
  have hw : IsSemitermVec ℒₒᵣ (k : V) 0 (matrixToVec fun i ↦ numeral (v i)) :=
    SemitermVec.isSemitermVec (V := V) (L := ℒₒᵣ) (k := k) (n := 0)
      fun i ↦ Arithmetic.typedNumeral (v i)
  have hws : termShiftVec ℒₒᵣ (k : V) (matrixToVec fun i ↦ numeral (v i)) =
      matrixToVec fun i ↦ numeral (v i) := by
    apply nth_ext' (k : V) (len_termShiftVec hw.isUTerm) hw.lh
    intro i hi
    obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
    have hj : j < k := by exact_mod_cast hi
    have e := matrixToVec_nth (fun i : Fin k ↦ numeral (v i)) ⟨j, hj⟩
    rw [nth_termShiftVec hw.isUTerm hi, e, Arithmetic.numeral_shift]
  have hχ : (ℒₒᵣ).IsSemisentence ((k : V) + (1 : ℕ)) (⌜φ.sigmaInv.val⌝ : V) := by
    simpa using Language.IsSemisentence.quote (V := V) φ.sigmaInv.val
  have hb : IsBounded (⌜φ.sigmaInv.val⌝ : V) := (isBounded_quote_iff _).mpr
    (Bounding.Hierarchy.zero_iff_bounded.mp Bounding.Prenex.val_deltaZero)
  have he : substNumerals (⌜φ.val⌝ : V) v =
      subst ℒₒᵣ (matrixToVec fun i ↦ numeral (v i)) (qqExss ⌜φ.sigmaInv.val⌝ ((1 : ℕ) : V)) := by
    rw [substNumerals, φ.val_sigmaInv, Sentence.quote_ex, Nat.cast_one, ← zero_add (1 : V),
      qqExss_succ, qqExss_zero]
  exact ⟨hw, hws, hχ, hb, he⟩

lemma isSigma1Formula_nf_substNumerals (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k) (v : Fin k → V) :
    IsSigma1Formula j (nf (substNumerals (⌜φ.val⌝ : V) v)) := by
  obtain ⟨hw, hws, hχ, hb, e⟩ := substNumerals_eq φ v
  rw [e]
  have hX : (ℒₒᵣ).IsSemisentence (k : V) (qqExss (⌜φ.sigmaInv.val⌝ : V) ((1 : ℕ) : V)) :=
    .of_shift_eq (IsSemiformula.qqExss hχ.isSemiformula)
      (by rw [shift_qqExss hχ.isSemiformula.isUFormula, hχ.shift_eq])
  constructor
  · exact isSequentFormula_nf (hX.subst hw hws)
  · right
    exact ((isExistsBlock_qqExss hb 1).nf_subst hX.isSemiformula hw).mono (by omega)

/-- If the instance by the numerals of `v` of a prenex `𝚺ᴬ₁` formula is true with a bound, then
the formula holds of `v`. -/
lemma models_of_isTrueFormulaAt_nf_substNumerals (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k)
    (v : Fin k → V) (h : IsTrueFormulaAt j K (nf (substNumerals (⌜φ.val⌝ : V) v))) :
    V ⊧/v φ.val := by
  obtain ⟨hw, hws, hχ, hb, e⟩ := substNumerals_eq φ v
  rw [e] at h
  obtain ⟨w', hw', hi, hT⟩ := h.exists_boundedTrue_subst hb 1 hχ hw hws
  rw [← Nat.cast_add] at hw'
  have hf := (boundedTrue_subst_quote_iff
    (Bounding.Hierarchy.zero_iff_bounded.mp Bounding.Prenex.val_deltaZero) hw').mp hT
  rw [φ.val_sigmaInv, Semiformula.eval_ex]
  use termVal 0 w'.[0]
  convert hf using 3
  rename_i i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    have := hi (i : V) (by exact_mod_cast i.isLt)
    rw [Nat.cast_one] at this
    simp [this, matrixToVec_nth, termVal_numeral]

end Sigma1

/-! ## Iterated cut elimination -/

section CutElimination

variable {p α β : V}

namespace PreProof

lemma isProper_iterate_cutElimination : ∀ i : ℕ, IsProper (cutElimination^[i] p) ↔ IsProper p
  | 0 => Iff.rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', isProper_cutElimination, isProper_iterate_cutElimination i]

lemma endSequent_iterate_cutElimination :
    ∀ i : ℕ, endSequent (cutElimination^[i] p) = endSequent p
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', endSequent_cutElimination,
      endSequent_iterate_cutElimination i]

lemma cutRank_iterate_cutElimination :
    ∀ i : ℕ, cutRank (cutElimination^[i] p) = cutRank p - i
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply', cutRank_cutElimination, cutRank_iterate_cutElimination i,
      tsub_tsub, Nat.cast_succ]

lemma ordinalTag_iterate_cutElimination :
    ∀ i : ℕ, ordinalTag (cutElimination^[i] p) = (fun x ↦ oadd x 1 0)^[i] (ordinalTag p)
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', ordinalTag_cutElimination,
      ordinalTag_iterate_cutElimination i, Function.iterate_succ_apply']

/-- The ordinal tag of `E^k(E₀[d])` is below `ω_(k + 2)(1)` for `1 < c`. -/
lemma lt_ordinalTag_iterate_cutElimination_embedding (k : ℕ) {c : V} (hc : 1 < c) (d M e X : V) :
    Lt (ordinalTag (cutElimination^[k] (cutEliminationZero (embedding d M e X c))))
      (⌜ONote.omegaTower (k + 2) 1⌝ : V) := by
  have hd : (2 * d + 1 : V) ≠ 0 := by simp
  rw [ordinalTag_iterate_cutElimination, quote_omegaTower_one, Function.iterate_add_apply,
    ordinalTag_cutEliminationZero, ordinalTag_embedding, embeddingOrdinal_of_not_le hc.not_ge]
  apply lt_iterate_oadd
  rw [ordinalThreePow_omegaMulAdd, threePow_zero, addTerm_zero_left one_ne_zero,
    addTerm_zero_left hd]
  change Lt (oadd (oadd 0 (2 * d + 1) 0) 1 0) (oadd (oadd (oadd 0 1 0) 1 0) 1 0)
  rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
    lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd]
  exact Or.inl (Or.inl (zero_lt (oadd_ne_zero _ _ _)))

end PreProof

end CutElimination

/-! ## Hiding induction axioms -/

/-- For any set `a` there is a set `X` of induction entries of rank `n` that lists the negation of
every prenex induction axiom of a prenex `𝚺ᴬ_[n]` matrix in `a`. -/
lemma exists_inductionEntrySet (n : ℕ) (a : V) :
    ∃ X, (∀ x ∈ X, PreProof.IsInductionEntry (n : V) X x) ∧
      ∀ m Z, IsInductionMatrix n m Z → neg ℒₒᵣ (prenexInductionAxiom m Z) ∈ a →
        ∃ x ∈ X, π₁ x = nf (neg ℒₒᵣ (prenexInductionAxiom m Z)) := by
  obtain ⟨s, hsa, hs⟩ := finset_comprehension₁ (Γ := 𝚺) (P := fun q : V ↦
    q ∈ a ∧ ∃ m Z, IsInductionMatrix n m Z ∧ q = neg ℒₒᵣ (prenexInductionAxiom m Z))
    (by definability) a
  have H : ∀ q ∈ s, ∃ x, ∃ m Z, IsInductionMatrix n m Z ∧
      q = neg ℒₒᵣ (prenexInductionAxiom m Z) ∧ x = ⟪nf q, m, Z, 0, 0⟫ := by
    intro q hq
    have hqa : q < a := exp_monotone.mp (lt_of_le_of_lt (exp_le_of_mem hq) hsa)
    obtain ⟨-, m, Z, hM, rfl⟩ := (hs q hqa).mp hq
    exact ⟨_, m, Z, hM, rfl, rfl⟩
  obtain ⟨f, -, hdom, hf⟩ := sigmaOne_skolem (by definability) H
  use range f
  constructor
  · intro x hx
    obtain ⟨q, hq⟩ := mem_range_iff.mp hx
    obtain ⟨m, Z, hM, rfl, rfl⟩ := hf q x hq
    have hZ : IsUFormula ℒₒᵣ Z := hM.1.isSemiformula.isUFormula
    have hm : m ≤ ⟪nf (neg ℒₒᵣ (prenexInductionAxiom m Z)), m, Z, (0 : V), (0 : V)⟫ :=
      le_trans (le_pair_left _ _) (le_pair_right _ _)
    have hZ' : Z ≤ ⟪nf (neg ℒₒᵣ (prenexInductionAxiom m Z)), m, Z, (0 : V), (0 : V)⟫ :=
      le_trans (le_pair_left _ _) (le_trans (le_pair_right _ _) (le_pair_right _ _))
    use nf (neg ℒₒᵣ (prenexInductionAxiom m Z)), le_pair_left _ _, m, hm, Z, hZ', 0, zero_le, 0,
      zero_le
    and_intros
    · rfl
    · exact hM.1.isSemiformula
    · exact hM.1.freeVariables_eq
    · exact ⟨n, le_rfl, (isSigmaPrenex_natCast_iff hZ).mpr hM.2⟩
    · exact zero_le
    · intro _
      rfl
    · intro h
      exact absurd rfl h
  · intro m Z hM hq
    have hqs : neg ℒₒᵣ (prenexInductionAxiom m Z) ∈ s :=
      (hs _ (lt_of_mem hq)).mpr ⟨hq, m, Z, hM, rfl⟩
    rw [← hdom] at hqs
    obtain ⟨x, hx⟩ := mem_domain_iff.mp hqs
    obtain ⟨m', Z', -, -, rfl⟩ := hf _ x hx
    exact ⟨_, mem_range_iff.mpr ⟨_, hx⟩, by simp⟩

/-! ## Reflection -/

section Reflection

open Arithmetic (numeral substNumerals)

lemma isSentence_substNumerals {k : ℕ} (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k) (v : Fin k → V) :
    (ℒₒᵣ).IsSentence (substNumerals (⌜φ.val⌝ : V) v) := by
  obtain ⟨hw, hws, hχ, -, e⟩ := substNumerals_eq φ v
  rw [e]
  have hX : (ℒₒᵣ).IsSemisentence (k : V) (qqExss (⌜φ.sigmaInv.val⌝ : V) ((1 : ℕ) : V)) :=
    .of_shift_eq (IsSemiformula.qqExss hχ.isSemiformula)
      (by rw [shift_qqExss hχ.isSemiformula.isUFormula, hχ.shift_eq])
  exact hX.subst hw hws

/-- In a model of `𝗜𝚺₁` in which `ONote.fastGrowing (ONote.omegaTower n 1)` is total for `1 ≤ n`,
a prenex `𝚺ᴬ₁` formula holds of `v` if `𝗜𝚺 n` proves its instance by the numerals of `v`.
- [Som95, Proposition 6.8] -/
theorem models_of_provable_substNumerals_of_fastGrowing {n k : ℕ} (hn : 1 ≤ n)
    (htot : ∀ x : V, ∃ y, FastGrowing (⌜ONote.omegaTower n 1⌝ : V) x y)
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k) (v : Fin k → V)
    (h : Provable 𝗜𝚺n (substNumerals (⌜φ.val⌝ : V) v)) : V ⊧/v φ.val := by
  by_contra hV
  obtain ⟨N, hN⟩ := exists_bound_allClosure_closure_of_peanoMinus
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (s := 1)
  obtain ⟨d₀, hd₀s, hd₀⟩ := h
  obtain ⟨a, ha, hcf⟩ := Derivation.exists_cutFreeDerivable_ISigma hd₀
  obtain ⟨d, ⟨hds, hd⟩, hat⟩ := hcf.atomicCutFreeDerivable
  obtain ⟨X, hX, hXa⟩ := exists_inductionEntrySet n a
  set e : V := repeatVec (numeral 0) d with he
  have hemb : IsEmbeddingCondition d d e X (n : V) := by
    have hne : ∀ j < len e, ∃ b ≤ d, e.[j] = numeral b := by
      intro j hj
      exact ⟨0, zero_le, nth_repeatVec _ _ (by simpa [he] using hj)⟩
    exact ⟨hd, hat, le_rfl, hne, by simp [he], hX⟩
  obtain ⟨p, hp, hpc, hseq, hlt⟩ : ∃ p, IsProper p ∧ cutRank p ≤ 1 ∧
      endSequent p = embeddingEndSequent d d e X ∧
      Lt (ordinalTag p) (⌜ONote.omegaTower n 1⌝ : V) := by
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    rcases i with (_ | i)
    · have hd : (8 * d + 3 : V) ≠ 0 := by simp
      use embedding d d e X ((0 + 1 : ℕ) : V), isProper_embedding.mpr hemb
      use by simp [cutRank_embedding], endSequent_embedding _ _ _ _ _
      rw [ordinalTag_embedding, embeddingOrdinal_of_le (by simp), omegaMulAdd_zero_left,
        addTerm_zero_left hd, quote_omegaTower_one, Function.iterate_one,
        lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd]
      exact Or.inl (zero_lt (oadd_ne_zero _ _ _))
    have hlt : Lt (oadd (oadd 0 1 0) (2 * d + 1) 0 : V) (oadd (oadd 0 2 0) 1 0) := by
      rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
        lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
        coefficient_oadd _ _ one_ne_zero, coefficient_oadd _ _ two_ne_zero]
      exact Or.inl (Or.inr ⟨rfl, Or.inl one_lt_two⟩)
    have hc : (1 : V) < ((i + 1 + 1 : ℕ) : V) := by
      exact_mod_cast (by omega : 1 < i + 1 + 1)
    have he₂ : embeddingOrdinal d ((i + 1 + 1 : ℕ) : V) = oadd (oadd 0 1 0) (2 * d + 1) 0 := by
      rw [embeddingOrdinal_of_not_le hc.not_ge, omegaMulAdd_of_ne_zero (by simp),
        addTerm_zero_right]
    use cutElimination^[i] (cutEliminationZero (embedding d d e X ((i + 1 + 1 : ℕ) : V)))
    and_intros
    · rw [isProper_iterate_cutElimination, isProper_cutEliminationZero]
      exact ⟨⟨accumulationRank_embedding _ _ _ _ _, by rwa [ordinalTag_embedding, he₂]⟩,
        isProper_embedding.mpr hemb⟩
    · rw [cutRank_iterate_cutElimination, cutRank_cutEliminationZero, cutRank_embedding,
        tsub_tsub, tsub_le_iff_right]
      exact_mod_cast (by omega : i + 1 + 1 ≤ 1 + (1 + i))
    · rw [endSequent_iterate_cutElimination, endSequent_cutEliminationZero, endSequent_embedding]
    · exact lt_ordinalTag_iterate_cutElimination_embedding i hc d d e X
  have hcl : ∀ A ∈ endSequent p, A = natNotMem d ∨ A = nf (substNumerals (⌜φ.val⌝ : V) v) ∨
      ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m, ℬ[<, ℒₒᵣ].Closure θ ∧
        V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ A = nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) := by
    intro A hA
    rw [hseq, mem_embeddingEndSequent_iff] at hA
    rcases hA with (rfl | ⟨ψ, hψ, rfl⟩)
    · exact Or.inl rfl
    rw [hds, mem_cup_iff, hd₀s, mem_singleton_iff] at hψ
    have hψs : (ℒₒᵣ).IsSentence ψ := by
      rcases hψ with (rfl | hψ)
      · exact isSentence_substNumerals φ v
      · obtain ⟨q₀, q, hq, rfl⟩ := ha ψ hψ
        exact hq.isSentence_neg
    rw [embeddedFormula, hψs.fvSubst_eq_self]
    unfold hide
    split_ifs with hh
    · exact Or.inl rfl
    rcases hψ with (rfl | hψ)
    · exact Or.inr (Or.inl rfl)
    obtain ⟨q₀, q, hq, rfl⟩ := ha ψ hψ
    rcases hq.2 with (⟨hq₀, rfl⟩ | ⟨m, -, Z, -, hM, rfl⟩)
    · obtain ⟨σ, hσ, rfl⟩ := (mem_peanoMinus_Δ₁Class_iff _).mp hq₀
      obtain ⟨m, hm, θ, rfl, hθ⟩ := hN σ hσ
      exact Or.inr (Or.inr ⟨m, hm, θ, hθ, Semantics.ModelsSet.models _ hσ, rfl⟩)
    · exact absurd (hXa m Z hM hψ) hh
  obtain ⟨K, hK⟩ := FastGrowing.total_of_lt (nf_quote_omegaTower_one n) hp.nf_ordinalTag hlt htot
    (threePow (natBound (endSequent p) + 1))
  apply not_isBadPair (j := N) p K
  and_intros
  · exact hp
  · exact hpc
  · intro A hA
    rcases hcl A hA with (rfl | rfl | ⟨m, hm, θ, hθ, -, rfl⟩)
    · exact isSigma1Formula_natNotMem d
    · exact isSigma1Formula_nf_substNumerals φ v
    · exact isSigma1Formula_nf_neg_quote_allClosure hθ (by omega)
  · exact hK
  · rintro ⟨A, hA, hT⟩
    rcases hcl A hA with (rfl | rfl | ⟨m, -, θ, hθ, hσ, rfl⟩)
    · exact not_isTrueFormulaAt_natNotMem _ K d hT
    · exact hV (models_of_isTrueFormulaAt_nf_substNumerals φ v hT)
    · exact not_isTrueFormulaAt_nf_neg_quote_allClosure hθ hσ _ K hT

end Reflection

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
