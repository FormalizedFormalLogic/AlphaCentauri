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

private lemma not_isBounded_exs_exs (B : V) : ¬IsBounded (^∃ ^∃ B) := by
  intro h
  rcases h.case with (h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ |
    ⟨_, _, -, -, h⟩ | ⟨_, _, -, -, h⟩) <;>
    simp [qqVerum, qqFalsum, qqRel, qqNRel, qqAnd, qqOr, qqAll, qqExs, qqBall, qqBex] at h

/-- If the instance by the numerals of `v` of a prenex `𝚺ᴬ₁` formula `∃ x, ∃ y, ρ` is true with a
bound `K`, then the formula holds of `v` with a witness `x < K`. -/
lemma exists_lt_models_of_isTrueFormulaAt_nf_substNumerals (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k)
    (hφ : ∃ ρ, φ.sigmaInv.val = ∃¹ ρ) (v : Fin k → V)
    (h : IsTrueFormulaAt j K (nf (substNumerals (⌜φ.val⌝ : V) v))) :
    ∃ a < K, V ⊧/(a :> v) φ.sigmaInv.val := by
  obtain ⟨ρ, hρ⟩ := hφ
  obtain ⟨hw, hws, hχ, hb, e⟩ := substNumerals_eq φ v
  have hX : IsSemiformula ℒₒᵣ ((k : V) + 1) (⌜φ.sigmaInv.val⌝ : V) := by
    simpa using hχ.isSemiformula
  have hq : IsSemitermVec ℒₒᵣ ((k : V) + 1) 1 (qVec ℒₒᵣ (matrixToVec fun i ↦ numeral (v i))) := by
    simpa using hw.qVec
  rw [e, Nat.cast_one, ← zero_add (1 : V), qqExss_succ, qqExss_zero, substs_ex hX.isUFormula,
    nf_exs (hX.subst hq).isUFormula] at h
  have hnb : ¬IsBounded (^∃ nf (subst ℒₒᵣ (qVec ℒₒᵣ (matrixToVec fun i ↦ numeral (v i)))
      (⌜φ.sigmaInv.val⌝ : V))) := by
    have hρ' : IsSemiformula ℒₒᵣ ((k : V) + 1 + 1) (⌜ρ⌝ : V) := by
      simpa using (Language.IsSemisentence.quote (V := V) ρ).isSemiformula
    have hρu : IsUFormula ℒₒᵣ (⌜ρ⌝ : V) := hρ'.isUFormula
    have hqq : IsSemitermVec ℒₒᵣ ((k : V) + 1 + 1) 2
        (qVec ℒₒᵣ (qVec ℒₒᵣ (matrixToVec fun i ↦ numeral (v i)))) := by
      simpa [one_add_one_eq_two] using hq.qVec
    rw [hρ, Sentence.quote_ex, substs_ex hρu, nf_exs (hρ'.subst hqq).isUFormula]
    exact not_isBounded_exs_exs _
  obtain ⟨m, hm, -, ht⟩ := h.exists_allInstance hnb fun n ↦ (exs_ne_natMem _ n).1
  have ha : IsSemiterm ℒₒᵣ 0 (numeral m) := Arithmetic.numeral_semiterm 0 m
  have hv : IsSemitermVec ℒₒᵣ 1 0 (?[numeral m] : V) := by simp [ha]
  have hvv : ∀ i < (1 : V), termNf (?[numeral m] : V).[i] = termNf (?[numeral m] : V).[i] := by
    intro i _
    rfl
  rw [allInstance, sndIdx_qqExs, substs1, ← nf_subst hv hv hvv (hX.subst hq), ← substs1,
    substs1_subst_qVec hw hX ha] at ht
  have hw' : IsSemitermVec ℒₒᵣ ((k : V) + 1) 0 (numeral m ∷ matrixToVec fun i ↦ numeral (v i)) :=
    IsSemitermVec.cons_iff.mpr ⟨ha, hw⟩
  have hbs := IsBounded.subst hw' hX hb
  have hχ' : (ℒₒᵣ).IsSemisentence ((k : V) + 1) (⌜φ.sigmaInv.val⌝ : V) := by simpa using hχ
  have hT := ht.boundedTrue (hχ'.subst hw' (by
      rw [termShiftVec_cons ha.isUTerm hw.isUTerm, Arithmetic.numeral_shift, hws])).nf
    (IsBounded.nf (hX.subst hw').isUFormula hbs)
  rw [BoundedTrue, BoundedSatisfied.nf_iff (hX.subst hw').isUFormula hbs] at hT
  have hf := (boundedTrue_subst_quote_iff
    (Bounding.Hierarchy.zero_iff_bounded.mp Bounding.Prenex.val_deltaZero) hw').mp hT
  use m, hm
  convert hf using 3
  rename_i i
  cases i using Fin.cases with
  | zero => simp [termVal_numeral]
  | succ i => simp [matrixToVec_nth, termVal_numeral]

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

lemma ordinalTag_iterate_cutElimination_embedding (k : ℕ) {c : V} (hc : 1 < c) (d M e X : V) :
    ordinalTag (cutElimination^[k] (cutEliminationZero (embedding d M e X c))) =
      (fun x ↦ oadd x 1 0)^[k] (oadd (oadd 0 (2 * d + 1) 0) 1 0) := by
  have hd : (2 * d + 1 : V) ≠ 0 := by simp
  rw [ordinalTag_iterate_cutElimination, ordinalTag_cutEliminationZero, ordinalTag_embedding,
    embeddingOrdinal_of_not_le hc.not_ge, ordinalThreePow_omegaMulAdd, threePow_zero,
    addTerm_zero_left one_ne_zero, addTerm_zero_left hd]

end PreProof

lemma lt_quote_omegaTower_iterate (k : ℕ) (d : V) :
    Lt ((fun x ↦ oadd x 1 0)^[k] (oadd (oadd 0 (2 * d + 1) 0) 1 0))
      (⌜ONote.omegaTower (k + 2) 1⌝ : V) := by
  rw [quote_omegaTower_one, Function.iterate_add_apply]
  apply lt_iterate_oadd
  change Lt (oadd (oadd 0 (2 * d + 1) 0) 1 0) (oadd (oadd (oadd 0 1 0) 1 0) 1 0)
  rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
    lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd]
  exact Or.inl (Or.inl (zero_lt (oadd_ne_zero _ _ _)))


end CutElimination

/-! ## Inversion of universal blocks -/

open Arithmetic (numeral) in
/-- Inverting the `m` universal quantifiers of the instance by closed terms `w` of `^∀ ⋯ ^∀ χ` at
numerals `≤ M` gives a proper proof of the instance of `χ` by an extension `t` of `w`. -/
lemma PreProof.exists_isProper_inversion_qqAlls {M : V} :
    ∀ (m : ℕ) {n w t χ p : V}, (ℒₒᵣ).IsSemisentence (n + m) χ → IsSemitermVec ℒₒᵣ n 0 w →
      termShiftVec ℒₒᵣ n w = w → IsSemitermVec ℒₒᵣ (n + m) 0 t → (∀ i < n, t.[i + m] = w.[i]) →
      (∀ i < (m : V), ∃ a ≤ M, t.[i] = numeral a) → IsProper p →
      ∃ p', IsProper p' ∧ cutRank p' = cutRank p ∧ ordinalTag p' = ordinalTag p ∧
        ∀ A ∈ endSequent p', A = nf (subst ℒₒᵣ t χ) ∨ (∃ a ≤ M, A = natNotMem a) ∨
          (A ∈ endSequent p ∧ A ≠ nf (subst ℒₒᵣ w (qqAlls χ m)))
  | 0, n, w, t, χ, p, hχ, hw, hws, ht, htw, _, hp => by
    rw [Nat.cast_zero, add_zero] at ht
    have e : t = w := by
      apply nth_ext' n ht.lh hw.lh
      intro i hi
      simpa using htw i hi
    use p, hp, rfl, rfl
    intro A hA
    by_cases h : A = nf (subst ℒₒᵣ w (qqAlls χ ((0 : ℕ) : V)))
    · left
      rw [h, e, Nat.cast_zero, qqAlls_zero]
    · exact Or.inr (Or.inr ⟨hA, h⟩)
  | m + 1, n, w, t, χ, p, hχ, hw, hws, ht, htw, hM, hp => by
    have hχ' : (ℒₒᵣ).IsSemisentence (n + 1 + m) χ := by
      rwa [Nat.cast_succ, add_comm (m : V) 1, ← add_assoc] at hχ
    have hX : IsSemiformula ℒₒᵣ (n + 1) (qqAlls χ m) := IsSemiformula.qqAlls hχ'.isSemiformula
    have hXs : (ℒₒᵣ).IsSemisentence n (qqAlls χ ((m + 1 : ℕ) : V)) :=
      .of_shift_eq (IsSemiformula.qqAlls hχ.isSemiformula)
        (by rw [shift_qqAlls hχ.isSemiformula.isUFormula, hχ.shift_eq])
    have hq : IsSemitermVec ℒₒᵣ (n + 1) 1 (qVec ℒₒᵣ w) := by simpa using hw.qVec
    have e : nf (subst ℒₒᵣ w (qqAlls χ ((m + 1 : ℕ) : V))) =
        ^∀ nf (subst ℒₒᵣ (qVec ℒₒᵣ w) (qqAlls χ m)) := by
      rw [Nat.cast_succ, qqAlls_succ, substs_all hX.isUFormula, nf_all (hX.subst hq).isUFormula]
    have hs := (hXs.subst hw hws).nf
    rw [e] at hs
    obtain ⟨a, haM, hta⟩ := hM m (by simp)
    have ha : IsSemiterm ℒₒᵣ 0 (numeral a) := Arithmetic.numeral_semiterm 0 a
    have hv : IsSemitermVec ℒₒᵣ 1 0 (?[numeral a] : V) := by simp [ha]
    have hvv : ∀ i < (1 : V), termNf (?[numeral a] : V).[i] = termNf (?[numeral a] : V).[i] := by
      intro i _
      rfl
    have hinst : allInstance (^∀ nf (subst ℒₒᵣ (qVec ℒₒᵣ w) (qqAlls χ m))) a =
        nf (subst ℒₒᵣ (numeral a ∷ w) (qqAlls χ m)) := by
      rw [allInstance, sndIdx_qqAll, substs1, ← nf_subst hv hv hvv (hX.subst hq), ← substs1,
        substs1_subst_qVec hw hX ha]
    have hw' : IsSemitermVec ℒₒᵣ (n + 1) 0 (numeral a ∷ w) :=
      IsSemitermVec.cons_iff.mpr ⟨ha, hw⟩
    have hws' : termShiftVec ℒₒᵣ (n + 1) (numeral a ∷ w) = numeral a ∷ w := by
      rw [termShiftVec_cons ha.isUTerm hw.isUTerm, Arithmetic.numeral_shift, hws]
    have ht' : IsSemitermVec ℒₒᵣ (n + 1 + m) 0 t := by
      rwa [Nat.cast_succ, add_comm (m : V) 1, ← add_assoc] at ht
    have htw' : ∀ i < n + 1, t.[i + m] = (numeral a ∷ w).[i] := by
      intro i hi
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · simpa using hta
      · have := htw i (by simpa using hi)
        rwa [nth_adjoin_succ, add_assoc, add_comm 1 (m : V), ← Nat.cast_succ]
    have hM' : ∀ i < (m : V), ∃ a ≤ M, t.[i] = numeral a := by
      intro i hi
      exact hM i (lt_trans hi (by simp))
    have hp₁ : IsProper (inversionAll (^∀ nf (subst ℒₒᵣ (qVec ℒₒᵣ w) (qqAlls χ m))) a p) :=
      isProper_inversionAll.mpr ⟨hs, ⟨_, by simp, rfl⟩, hp⟩
    obtain ⟨p', hp', hc, ho, hcl⟩ :=
      exists_isProper_inversion_qqAlls m hχ' hw' hws' ht' htw' hM' hp₁
    use p', hp'
    use by rw [hc, cutRank_inversionAll], by rw [ho, ordinalTag_inversionAll]
    intro A hA
    rcases hcl A hA with (h | h | ⟨hA₁, hne⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    rw [endSequent_inversionAll, mem_bitInsert_iff, mem_bitInsert_iff, mem_bitRemove_iff,
      hinst] at hA₁
    rcases hA₁ with (rfl | rfl | ⟨hne', hA₁⟩)
    · exact Or.inr (Or.inl ⟨a, haM, rfl⟩)
    · exact absurd rfl hne
    · rw [e]
      exact Or.inr (Or.inr ⟨hA₁, hne'⟩)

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

/-- A proof in `𝗜𝚺 n` of a sentence `D` yields a proper proof of cut rank `≤ 1` whose end-sequent
consists of `natNotMem d`, `nf D` and negations of true bounded `𝗣𝗔⁻` axioms. -/
private lemma exists_isProper_of_provable {n : ℕ} (hn : 1 ≤ n) {D : V}
    (hD : (ℒₒᵣ).IsSentence D) (h : Provable 𝗜𝚺n D) :
    ∃ N : ℕ, ∃ d p : V, IsProper p ∧ cutRank p ≤ 1 ∧
      ((n = 1 ∧ ordinalTag p = oadd 0 (8 * d + 3) 0) ∨ ∃ i : ℕ, n = i + 2 ∧
        ordinalTag p = (fun x ↦ oadd x 1 0)^[i] (oadd (oadd 0 (2 * d + 1) 0) 1 0)) ∧
      ∀ A ∈ endSequent p, A = natNotMem d ∨ A = nf D ∨
        ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m, ℬ[<, ℒₒᵣ].Closure θ ∧
          V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ A = nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) := by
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
  obtain ⟨p, hp, hpc, hseq, htag⟩ : ∃ p, IsProper p ∧ cutRank p ≤ 1 ∧
      endSequent p = embeddingEndSequent d d e X ∧
      ((n = 1 ∧ ordinalTag p = oadd 0 (8 * d + 3) 0) ∨ ∃ i : ℕ, n = i + 2 ∧
        ordinalTag p = (fun x ↦ oadd x 1 0)^[i] (oadd (oadd 0 (2 * d + 1) 0) 1 0)) := by
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    rcases i with (_ | i)
    · have hd : (8 * d + 3 : V) ≠ 0 := by simp
      use embedding d d e X ((0 + 1 : ℕ) : V), isProper_embedding.mpr hemb
      use by simp [cutRank_embedding], endSequent_embedding _ _ _ _ _
      left
      use rfl
      rw [ordinalTag_embedding, embeddingOrdinal_of_le (by simp), omegaMulAdd_zero_left,
        addTerm_zero_left hd]
    have hc : (1 : V) < ((i + 1 + 1 : ℕ) : V) := by
      exact_mod_cast (by omega : 1 < i + 1 + 1)
    have he₂ : embeddingOrdinal d ((i + 1 + 1 : ℕ) : V) = oadd (oadd 0 1 0) (2 * d + 1) 0 := by
      rw [embeddingOrdinal_of_not_le hc.not_ge, omegaMulAdd_of_ne_zero (by simp),
        addTerm_zero_right]
    have hlt : Lt (oadd (oadd 0 1 0) (2 * d + 1) 0 : V) (oadd (oadd 0 2 0) 1 0) := by
      rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
        lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
        coefficient_oadd _ _ one_ne_zero, coefficient_oadd _ _ two_ne_zero]
      exact Or.inl (Or.inr ⟨rfl, Or.inl one_lt_two⟩)
    use cutElimination^[i] (cutEliminationZero (embedding d d e X ((i + 1 + 1 : ℕ) : V)))
    and_intros
    · rw [isProper_iterate_cutElimination, isProper_cutEliminationZero]
      exact ⟨⟨accumulationRank_embedding _ _ _ _ _, by rwa [ordinalTag_embedding, he₂]⟩,
        isProper_embedding.mpr hemb⟩
    · rw [cutRank_iterate_cutElimination, cutRank_cutEliminationZero, cutRank_embedding,
        tsub_tsub, tsub_le_iff_right]
      exact_mod_cast (by omega : i + 1 + 1 ≤ 1 + (1 + i))
    · rw [endSequent_iterate_cutElimination, endSequent_cutEliminationZero, endSequent_embedding]
    · exact Or.inr ⟨i, rfl, ordinalTag_iterate_cutElimination_embedding i hc d d e X⟩
  use N, d, p, hp, hpc, htag
  intro A hA
  rw [hseq, mem_embeddingEndSequent_iff] at hA
  rcases hA with (rfl | ⟨ψ, hψ, rfl⟩)
  · exact Or.inl rfl
  rw [hds, mem_cup_iff, hd₀s, mem_singleton_iff] at hψ
  have hψs : (ℒₒᵣ).IsSentence ψ := by
    rcases hψ with (rfl | hψ)
    · exact hD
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

/-- A `𝚺ᴬ₁` formula `B` is true at `K` if it is the only formula that can be true at `K` in the
end-sequent of a proper proof of cut rank `≤ 1` whose ordinal tag `F` maps the bound of the
end-sequent to `K`. -/
private lemma isTrueFormulaAt_of_isProper {N : ℕ} {p K B M : V} (hp : IsProper p)
    (hpc : cutRank p ≤ 1)
    (hK : FastGrowing (ordinalTag p) (threePow (natBound (endSequent p) + 1)) K)
    (hB : IsSigma1Formula N B)
    (hcl : ∀ A ∈ endSequent p, (∃ a ≤ M, A = natNotMem a) ∨ A = B ∨
      ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m, ℬ[<, ℒₒᵣ].Closure θ ∧
        V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ A = nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V))) :
    IsTrueFormulaAt (N + 1) K B := by
  by_contra hf
  apply not_isBadPair (j := N) p K
  and_intros
  · exact hp
  · exact hpc
  · intro A hA
    rcases hcl A hA with (⟨a, -, rfl⟩ | rfl | ⟨m, hm, θ, hθ, -, rfl⟩)
    · exact isSigma1Formula_natNotMem a
    · exact hB
    · exact isSigma1Formula_nf_neg_quote_allClosure hθ (by omega)
  · exact hK
  · rintro ⟨A, hA, hT⟩
    rcases hcl A hA with (⟨a, -, rfl⟩ | rfl | ⟨m, -, θ, hθ, hσ, rfl⟩)
    · exact not_isTrueFormulaAt_natNotMem _ K a hT
    · exact hf hT
    · exact not_isTrueFormulaAt_nf_neg_quote_allClosure hθ hσ _ K hT

/-- In a model of `𝗜𝚺₁` in which `ONote.fastGrowing (ONote.omegaTower n 1)` is total for `1 ≤ n`,
a prenex `𝚺ᴬ₁` formula holds of `v` if `𝗜𝚺 n` proves its instance by the numerals of `v`.
- [Som95, Proposition 6.8] -/
theorem models_of_provable_substNumerals_of_fastGrowing {n k : ℕ} (hn : 1 ≤ n)
    (htot : ∀ x : V, ∃ y, FastGrowing (⌜ONote.omegaTower n 1⌝ : V) x y)
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k) (v : Fin k → V)
    (h : Provable 𝗜𝚺n (substNumerals (⌜φ.val⌝ : V) v)) : V ⊧/v φ.val := by
  obtain ⟨N, d, p, hp, hpc, htag, hcl⟩ :=
    exists_isProper_of_provable hn (isSentence_substNumerals φ v) h
  have hlt : Lt (ordinalTag p) (⌜ONote.omegaTower n 1⌝ : V) := by
    rcases htag with (⟨rfl, ht⟩ | ⟨i, rfl, ht⟩)
    · rw [ht, quote_omegaTower_one, Function.iterate_one,
        lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd]
      exact Or.inl (zero_lt (oadd_ne_zero _ _ _))
    · rw [ht]
      exact lt_quote_omegaTower_iterate i d
  obtain ⟨K, hK⟩ := FastGrowing.total_of_lt (nf_quote_omegaTower_one n) hp.nf_ordinalTag hlt htot
    (threePow (natBound (endSequent p) + 1))
  have hcl' : ∀ A ∈ endSequent p, (∃ a ≤ d, A = natNotMem a) ∨
      A = nf (substNumerals (⌜φ.val⌝ : V) v) ∨
      ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m, ℬ[<, ℒₒᵣ].Closure θ ∧
        V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ A = nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) := by
    intro A hA
    rcases hcl A hA with (rfl | h | h)
    · exact Or.inl ⟨d, le_rfl, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact models_of_isTrueFormulaAt_nf_substNumerals φ v
    (isTrueFormulaAt_of_isProper hp hpc hK (isSigma1Formula_nf_substNumerals φ v) hcl')

/-- A proof in `𝗜𝚺 n` of the universal closure of a prenex `𝚺ᴬ₁` formula `∃ x, ∃ y, ρ` for
`1 ≤ n` gives `d` and an ordinal `β` such that the witness `x` at `v` is below any value of `F_β`
at `threePow (d + ∑ i, v i + 2)`. -/
private lemma exists_lt_of_provable_allClosure {n k : ℕ} (hn : 1 ≤ n)
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k) (hφ : ∃ ρ, φ.sigmaInv.val = ∃¹ ρ)
    (h : Provable 𝗜𝚺n (⌜∀¹* φ.val⌝ : V)) :
    ∃ d β : V, ((n = 1 ∧ β = oadd 0 (8 * d + 3) 0) ∨ ∃ i : ℕ, n = i + 2 ∧
        β = (fun x ↦ oadd x 1 0)^[i] (oadd (oadd 0 (2 * d + 1) 0) 1 0)) ∧
      ∀ (v : Fin k → V) (K : V), FastGrowing β (threePow (d + ∑ i, v i + 1 + 1)) K →
        ∃ a < K, V ⊧/(a :> v) φ.sigmaInv.val := by
  obtain ⟨N, d, p, hp, hpc, htag, hcl⟩ :=
    exists_isProper_of_provable hn (Language.IsSentence.quote _) h
  use d, ordinalTag p, htag
  intro v K hK
  set M := d + ∑ i, v i
  have hdM : d ≤ M := le_self_add
  have hvM : ∀ i, v i ≤ M := fun i ↦
    le_add_left (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  obtain ⟨hw, -, -, -, -⟩ := substNumerals_eq φ v
  have hM : ∀ i < (k : V), ∃ a ≤ M, (matrixToVec fun i ↦ numeral (v i)).[i] = numeral a := by
    intro i hi
    obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
    have hj : j < k := by exact_mod_cast hi
    exact ⟨v ⟨j, hj⟩, hvM _, matrixToVec_nth (fun i : Fin k ↦ numeral (v i)) ⟨j, hj⟩⟩
  have hχ : (ℒₒᵣ).IsSemisentence (0 + (k : V)) (⌜φ.val⌝ : V) := by
    simpa using Language.IsSemisentence.quote (V := V) φ.val
  obtain ⟨p', hp', hc, ho', hcl'⟩ := PreProof.exists_isProper_inversion_qqAlls k hχ
    (IsSemitermVec.empty 0) (by simp) (by simpa using hw) (by simp) hM hp
  have htop : nf (subst ℒₒᵣ 0 (qqAlls (⌜φ.val⌝ : V) k)) = nf (⌜∀¹* φ.val⌝ : V) := by
    have hX : IsSemiformula ℒₒᵣ 0 (qqAlls (⌜φ.val⌝ : V) k) :=
      IsSemiformula.qqAlls hχ.isSemiformula
    have H : ∀ i < (0 : V), (0 : V).[i] = ^#i := by simp
    rw [subst_eq_self hX (IsSemitermVec.empty 0) H, quote_allClosure_sentence]
  have hu : IsUFormula ℒₒᵣ (nf (substNumerals (⌜φ.val⌝ : V) v)) :=
    (isSentence_substNumerals φ v).nf.isSemiformula.isUFormula
  have hcl'' : ∀ A ∈ endSequent p', (∃ a ≤ M, A = natNotMem a) ∨
      A = nf (substNumerals (⌜φ.val⌝ : V) v) ∨
      ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m, ℬ[<, ℒₒᵣ].Closure θ ∧
        V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ A = nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) := by
    intro A hA
    rcases hcl' A hA with (h | h | ⟨hA, hne⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    rw [htop] at hne
    rcases hcl A hA with (rfl | rfl | h)
    · exact Or.inl ⟨d, hdM, rfl⟩
    · exact absurd rfl hne
    · exact Or.inr (Or.inr h)
  have hbound : natBound (endSequent p') ≤ M + 1 := by
    apply natBound_le_iff.mpr
    use le_add_self
    intro a ha
    rcases hcl'' _ ha with (⟨b, hb, h⟩ | h | ⟨m, -, θ, -, -, h⟩)
    · rw [natNotMem_inj.mp h]
      exact le_trans hb le_self_add
    · exact absurd (h ▸ hu) (natNotMem_not_isUFormula a)
    · have hs : (ℒₒᵣ).IsSentence (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) :=
        Language.IsSemisentence.neg_iff.mpr (Language.IsSentence.quote _)
      exact absurd (h ▸ hs.nf.isSemiformula.isUFormula) (natNotMem_not_isUFormula a)
  rw [← hc] at hpc
  rw [← ho'] at hK
  obtain ⟨K', hK'K, hK'⟩ := FastGrowing.mono hp'.nf_ordinalTag
    (threePow_le_threePow (add_le_add hbound le_rfl)) hK
  obtain ⟨a, haK, ha⟩ := exists_lt_models_of_isTrueFormulaAt_nf_substNumerals φ hφ v
    (isTrueFormulaAt_of_isProper hp' hpc hK' (isSigma1Formula_nf_substNumerals φ v) hcl'')
  exact ⟨a, lt_of_lt_of_le haK hK'K, ha⟩

/-- If `𝗜𝚺 n` proves the universal closure of a prenex `𝚺ᴬ₁` formula `∃ x, ∃ y, ρ` for `1 ≤ n`,
then its witness `x` at `v` is bounded by `ONote.fastGrowing o (3 ^ (c + ∑ i, v i))` for some
`o < ONote.omegaTower n 1` in normal form and some `c`. -/
theorem exists_fastGrowing_bound_of_provable {n k : ℕ} (hn : 1 ≤ n)
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k) (hφ : ∃ ρ, φ.sigmaInv.val = ∃¹ ρ)
    (h : 𝗜𝚺n ⊢ ∀¹* φ.val) :
    ∃ o : ONote, o.NF ∧ o < ONote.omegaTower n 1 ∧ ∃ c : ℕ, ∀ v : Fin k → ℕ,
      ∃ a < ONote.fastGrowing o (3 ^ (c + ∑ i, v i)), ℕ ⊧/(a :> v) φ.sigmaInv.val := by
  obtain ⟨d, β, htag, H⟩ :=
    exists_lt_of_provable_allClosure (V := ℕ) hn φ hφ (internalize_provability h)
  obtain ⟨o, ho, hlt, rfl⟩ : ∃ o : ONote, o.NF ∧ o < ONote.omegaTower n 1 ∧ β = ⌜o⌝ := by
    rcases htag with (⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · use ONote.oadd 0 (8 * d + 2).succPNat 0
      and_intros
      · infer_instance
      · exact ONote.oadd_lt_oadd_1 inferInstance ONote.zero_lt_one
      · rw [quote_oadd]
        simp
        rfl
    · use ONote.omegaTower i (ONote.oadd (ONote.oadd 0 (2 * d).succPNat 0) 1 0)
      and_intros
      · exact ONote.omegaTower_NF inferInstance i
      · rw [show ONote.omegaTower (i + 2) 1 = ONote.omegaTower i (ONote.omegaTower 2 1) from
          Function.iterate_add_apply _ i 2 1]
        apply ONote.omegaTower_lt_omegaTower inferInstance
        rw [ONote.omegaTower_succ, ONote.omegaTower_succ, ONote.omegaTower_zero]
        apply ONote.oadd_lt_oadd_1 inferInstance
        exact ONote.oadd_lt_oadd_1 inferInstance ONote.zero_lt_one
      · rw [quote_omegaTower, quote_oadd, quote_oadd]
        simp
        rfl
  use o, ho, hlt, d + 2
  intro v
  have hthree : ∀ x : ℕ, threePow x = 3 ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ x ih => simp [threePow_succ, ih, pow_succ, mul_comm]
  have hK := (fastGrowing_quote_iff (V := ℕ) o (3 ^ (d + 2 + ∑ i, v i))).mpr rfl
  have hK' : FastGrowing (⌜o⌝ : ℕ) (threePow (d + ∑ i, v i + 1 + 1))
      (ONote.fastGrowing o (3 ^ (d + 2 + ∑ i, v i))) := by
    rw [hthree, show d + ∑ i, v i + 1 + 1 = d + 2 + ∑ i, v i by omega]
    simpa using hK
  obtain ⟨a, ha, hmod⟩ := H v _ hK'
  exact ⟨a, ha, hmod⟩

end Reflection

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
