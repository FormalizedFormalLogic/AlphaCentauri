module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.Correctness
public import AlphaCentauri.FirstOrder.Arithmetic.FastGrowing.Recursion
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.AxiomReplacement
public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.TransfiniteInduction
/-!
# Reflection for `𝚺ᴬ₁` sentences by infinitary proofs

Bad pairs of proper pre-proofs and the reflection principle for `𝚺ᴬ₁` sentences derived from their
absence.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof

open OrdinalNotation StepDownArgument PreProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {j : ℕ} {A A₀ A₁ B Γ Δ K K' m n χ : V}

private lemma pair_add_one_ne_adjoin {a b x y : V} (h : a ≠ b) : ⟪a, x⟫ + 1 ≠ b ∷ y := by
  rw [← adjoin_def]
  intro e
  exact h ((adjoin_inj _ _ _ _).mp e).1

lemma exs_ne_natMem (B n : V) : ^∃ B ≠ natMem n ∧ ^∃ B ≠ natNotMem n :=
  ⟨pair_add_one_ne_adjoin (by norm_num), pair_add_one_ne_adjoin (by norm_num)⟩

/-! ## Existential blocks -/

/-- `A` is a bounded formula preceded by at most `j` existential quantifiers. -/
def IsExistsBlock : ℕ → V → Prop
  | 0, A => IsBounded A
  | j + 1, A => IsBounded A ∨ ∃ B < A, A = ^∃ B ∧ IsExistsBlock j B

instance IsExistsBlock.definable (j : ℕ) : 𝚫ᴬ₁-Predicate (IsExistsBlock j : V → Prop) := by
  induction j with
  | zero => exact (inferInstance : 𝚫ᴬ₁-Predicate (IsBounded : V → Prop))
  | succ j ih =>
    change 𝚫ᴬ₁-Predicate fun A : V ↦ IsBounded A ∨ ∃ B < A, A = ^∃ B ∧ IsExistsBlock j B
    definability

lemma IsExistsBlock.of_isBounded (h : IsBounded A) : ∀ j, IsExistsBlock j A
  | 0 => h
  | _ + 1 => Or.inl h

lemma IsExistsBlock.succ (h : IsExistsBlock j A) : IsExistsBlock (j + 1) A := by
  induction j generalizing A with
  | zero => exact Or.inl h
  | succ j ih =>
    rcases h with (h | ⟨B, hB, rfl, h⟩)
    · exact Or.inl h
    · right
      use B, hB, rfl, ih h

lemma IsExistsBlock.mono {j' : ℕ} (h : IsExistsBlock j A) (hj : j ≤ j') : IsExistsBlock j' A := by
  induction j' generalizing j A with
  | zero =>
    obtain rfl := Nat.le_zero.mp hj
    exact h
  | succ j' ih =>
    cases j with
    | zero => exact Or.inl h
    | succ j =>
      rcases h with (h | ⟨B, hB, rfl, h⟩)
      · exact Or.inl h
      · right
        use B, hB, rfl, ih h (Nat.le_of_succ_le_succ hj)

lemma IsExistsBlock.nf_subst {k w : V} (h : IsExistsBlock j A) (hA : IsSemiformula ℒₒᵣ n A)
    (hw : IsSemitermVec ℒₒᵣ n k w) : IsExistsBlock j (nf (subst ℒₒᵣ w A)) := by
  induction j generalizing A n k w with
  | zero => exact IsBounded.nf (hA.subst hw).isUFormula (IsBounded.subst hw hA h)
  | succ j ih =>
    rcases h with (h | ⟨B, -, rfl, h⟩)
    · exact Or.inl (IsBounded.nf (hA.subst hw).isUFormula (IsBounded.subst hw hA h))
    · have hB : IsSemiformula ℒₒᵣ (n + 1) B := by simpa using hA
      rw [substs_ex hB.isUFormula, nf_exs (hB.subst hw.qVec).isUFormula]
      exact Or.inr ⟨_, by simp, rfl, ih h hB hw.qVec⟩

lemma isExistsBlock_allInstance (h : IsExistsBlock j B) (hB : (ℒₒᵣ).IsSemisentence 1 B) (m : V) :
    IsExistsBlock j (allInstance (^∃ B) m) := by
  rw [allInstance, sndIdx_qqExs, substs1]
  exact h.nf_subst (k := 0) hB.isSemiformula (by simp [Arithmetic.numeral_semiterm])

lemma IsBounded.ne_natMem (h : IsBounded A) (n : V) : A ≠ natMem n ∧ A ≠ natNotMem n := by
  rcases h.case with (rfl | rfl | ⟨k, r, v, rfl⟩ | ⟨k, r, v, rfl⟩ | ⟨p, q, -, -, rfl⟩ |
    ⟨p, q, -, -, rfl⟩ | ⟨u, q, -, -, rfl⟩ | ⟨u, q, -, -, rfl⟩) <;>
    exact ⟨pair_add_one_ne_adjoin (by norm_num), pair_add_one_ne_adjoin (by norm_num)⟩

lemma IsExistsBlock.ne_natMem (h : IsExistsBlock j A) (n : V) :
    A ≠ natMem n ∧ A ≠ natNotMem n := by
  cases j with
  | zero => exact IsBounded.ne_natMem h n
  | succ j =>
    rcases h with (h | ⟨B, -, rfl, -⟩)
    · exact IsBounded.ne_natMem h n
    · exact exs_ne_natMem B n

lemma IsBounded.matrix_of_exs (hb : IsBounded (^∃ B)) : IsBounded B := by
  obtain ⟨_, q, ⟨t, -, rfl⟩, hq, he⟩ := IsBounded.of_ex hb
  rw [he, IsBounded.and_iff]
  exact ⟨by simp [Arithmetic.qqLT], hq⟩

/-! ## Bounded sentences -/

lemma IsSequentFormula.isSentence_of_isBounded (h : IsSequentFormula A) (hb : IsBounded A) :
    (ℒₒᵣ).IsSentence A ∧ nf A = A := by
  rcases h with (h | ⟨n, -, rfl | rfl⟩)
  · exact h
  · exact absurd rfl (IsBounded.ne_natMem hb n).1
  · exact absurd rfl (IsBounded.ne_natMem hb n).2

lemma IsSequentFormula.isSentence_exs (h : IsSequentFormula (^∃ B)) :
    (ℒₒᵣ).IsSentence (^∃ B) := by
  rcases h with (h | ⟨n, -, e | e⟩)
  · exact h.1
  · exact absurd e (exs_ne_natMem B n).1
  · exact absurd e (exs_ne_natMem B n).2

lemma IsSequentFormula.isExistsBlock_one (h : IsSequentFormula A)
    (hA : ∃ i ≤ 1, IsSigmaPrenex i A) : IsExistsBlock 1 A := by
  obtain ⟨i, hi, hAi⟩ := hA
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · exact IsExistsBlock.of_isBounded (isSigmaPrenex_zero_iff.mp hAi) 1
  obtain rfl : i = 0 := by simpa using hi
  obtain ⟨C, rfl, hC⟩ := isSigmaPrenex_succ_iff.mp hAi
  have hCu : IsUFormula ℒₒᵣ C := by
    simpa using (Language.IsSemisentence.exs_iff.mp h.isSentence_exs).isSemiformula.isUFormula
  have hCb := (isSigmaPrenex_zero_iff.mp hC).neg hCu.neg
  rw [IsUFormula.neg_neg hCu] at hCb
  exact Or.inr ⟨C, by simp, rfl, hCb⟩

lemma isBounded_allInstance (hB : (ℒₒᵣ).IsSemisentence 1 B) (hb : IsBounded B) (m : V) :
    IsBounded (allInstance (^∃ B) m) :=
  isExistsBlock_allInstance (j := 0) hb hB m

lemma isBounded_complement (h : IsSequentFormula A) (hb : IsBounded A) :
    IsBounded (complement A) := by
  have hu := (h.isSentence_of_isBounded hb).1.isSemiformula.isUFormula
  rw [complement_of_isUFormula hu]
  exact hb.neg hu

lemma boundedTrue_complement_iff (h : IsSequentFormula A) (hb : IsBounded A) :
    BoundedTrue (complement A) ↔ ¬BoundedTrue A := by
  have hu := (h.isSentence_of_isBounded hb).1.isSemiformula.isUFormula
  rw [complement_of_isUFormula hu]
  exact BoundedSatisfied.neg_iff hb hu

/-- The instances of a false bounded existential sentence are false. -/
lemma not_boundedTrue_allInstance_exs (hs : (ℒₒᵣ).IsSentence (^∃ B)) (hb : IsBounded (^∃ B))
    (hf : ¬BoundedTrue (^∃ B)) (m : V) : ¬BoundedTrue (allInstance (^∃ B) m) := by
  have hB : (ℒₒᵣ).IsSemisentence 1 B := by simpa using Language.IsSemisentence.exs_iff.mp hs
  have hBu := hB.isSemiformula.isUFormula
  have hu : IsUFormula ℒₒᵣ (^∃ B) := hs.isSemiformula.isUFormula
  have hn : neg ℒₒᵣ (^∃ B) = ^∀ neg ℒₒᵣ B := neg_ex hBu
  have hns : (ℒₒᵣ).IsSentence (^∀ neg ℒₒᵣ B) := by
    rw [← hn]
    exact Language.IsSemisentence.neg_iff.mpr hs
  have hnb : IsBounded (^∀ neg ℒₒᵣ B) := hn ▸ hb.neg hu
  have hnt : BoundedTrue (^∀ neg ℒₒᵣ B) := by
    rw [← hn, BoundedTrue, BoundedSatisfied.neg_iff hb hu]
    exact hf
  have hi := (boundedTrue_allInstance hns hnb hnt m).2
  have hiu := (isSentence_allInstance_exs hB m).isSemiformula.isUFormula
  rw [← complement_allInstance_exs hB.isSemiformula, complement_of_isUFormula hiu, BoundedTrue,
    BoundedSatisfied.neg_iff (isBounded_allInstance hB (IsBounded.matrix_of_exs hb) m) hiu] at hi
  exact hi

/-- A true bounded existential sentence has a true instance. -/
lemma exists_boundedTrue_allInstance_exs (hs : (ℒₒᵣ).IsSentence (^∃ B)) (hb : IsBounded (^∃ B))
    (ht : BoundedTrue (^∃ B)) : ∃ m, BoundedTrue (allInstance (^∃ B) m) := by
  have hB : IsSemiformula ℒₒᵣ 1 B := by
    simpa using (Language.IsSemisentence.exs_iff.mp hs).isSemiformula
  obtain ⟨u, q, ⟨t, htu, rfl⟩, hqb, rfl⟩ := IsBounded.of_ex hb
  obtain ⟨hlt, hqf⟩ := IsSemiformula.and.mp hB
  have ht0 : IsSemiterm ℒₒᵣ 0 t :=
    IsSemiterm.of_termBShift htu (by simpa [Arithmetic.qqLT] using hlt)
  have hτu : IsUTerm ℒₒᵣ (termBShift ℒₒᵣ t) := ht0.isUTerm.termBShift
  have hZb : IsBounded ((^#0 ^< termBShift ℒₒᵣ t) ^⋏ q) := (IsBounded.matrix_of_exs hb)
  have hex : BoundedTrue (qqBex (termBShift ℒₒᵣ t) q) := ht
  rw [BoundedTrue, BoundedSatisfied.bex_iff ht0.isUTerm] at hex
  obtain ⟨x, hx, hq⟩ := hex
  use x
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[Arithmetic.numeral x] : V) := by
    simp [Arithmetic.numeral_semiterm]
  have hsb := IsBounded.subst hw hB hZb
  rw [allInstance, sndIdx_qqExs, substs1, BoundedTrue,
    BoundedSatisfied.nf_iff (hB.subst hw).isUFormula hsb, BoundedSatisfied.subst hw hB hZb,
    termValVec_cons₁ (Arithmetic.numeral_semiterm 0 x).isUTerm, termVal_numeral,
    BoundedSatisfied.and_iff, BoundedSatisfied.lt_iff (by simp) hτu,
    termVal_termBShift ht0.isUTerm]
  exact ⟨by simpa using hx, hq⟩

/-! ## Truth with a bound -/

/-- `A` is true with bound `K` after instantiating at most `j` existential quantifiers by values
`m` with `threePow (m + 1) < K`: `A = natMem n` with `threePow (n + 1) < K`, `A` is a true
bounded sentence, or `A = ^∃ B` has such an instance.
- [Fre15, Definition 3.2] -/
def IsTrueFormulaAt : ℕ → V → V → Prop
  | 0, K, A => (∃ n < A, A = natMem n ∧ threePow (n + 1) < K) ∨ (IsBounded A ∧ BoundedTrue A)
  | j + 1, K, A => IsTrueFormulaAt j K A ∨
      ∃ B < A, A = ^∃ B ∧ ∃ m < K, threePow (m + 1) < K ∧ IsTrueFormulaAt j K (allInstance A m)

instance IsTrueFormulaAt.definable (j : ℕ) :
    𝚫ᴬ₁-Relation (IsTrueFormulaAt j : V → V → Prop) := by
  induction j with
  | zero =>
    change 𝚫ᴬ₁-Relation fun K A : V ↦
      (∃ n < A, A = natMem n ∧ threePow (n + 1) < K) ∨ (IsBounded A ∧ BoundedTrue A)
    definability
  | succ j ih =>
    change 𝚫ᴬ₁-Relation fun K A : V ↦ IsTrueFormulaAt j K A ∨
      ∃ B < A, A = ^∃ B ∧ ∃ m < K, threePow (m + 1) < K ∧ IsTrueFormulaAt j K (allInstance A m)
    definability

lemma IsTrueFormulaAt.of_zero (h : IsTrueFormulaAt 0 K A) : ∀ j, IsTrueFormulaAt j K A
  | 0 => h
  | j + 1 => Or.inl (IsTrueFormulaAt.of_zero h j)

lemma IsTrueFormulaAt.mono (h : IsTrueFormulaAt j K A) (hK : K ≤ K') :
    IsTrueFormulaAt j K' A := by
  induction j generalizing A with
  | zero =>
    rcases h with (⟨n, hn, rfl, h⟩ | h)
    · left
      use n, hn, rfl, lt_of_lt_of_le h hK
    · exact Or.inr h
  | succ j ih =>
    rcases h with (h | ⟨B, hB, rfl, m, hm, h, ht⟩)
    · exact Or.inl (ih h)
    · right
      use B, hB, rfl, m, lt_of_lt_of_le hm hK, lt_of_lt_of_le h hK, ih ht

lemma not_isTrueFormulaAt_natNotMem (j : ℕ) (K n : V) : ¬IsTrueFormulaAt j K (natNotMem n) := by
  induction j with
  | zero =>
    rintro (⟨m, -, e, -⟩ | ⟨-, h⟩)
    · exact natNotMem_ne_natMem e
    · exact natNotMem_not_isUFormula n h.dom.2
  | succ j ih =>
    rintro (h | ⟨B, -, e, -⟩)
    · exact ih h
    · exact (exs_ne_natMem B n).2 e.symm

lemma isTrueFormulaAt_natMem_iff : IsTrueFormulaAt j K (natMem n) ↔ threePow (n + 1) < K := by
  constructor
  · intro h
    induction j with
    | zero =>
      rcases h with (⟨m, -, e, h⟩ | ⟨-, h⟩)
      · rwa [natMem_inj.mp e]
      · exact absurd h.dom.2 (natMem_not_isUFormula n)
    | succ j ih =>
      rcases h with (h | ⟨B, -, e, -⟩)
      · exact ih h
      · exact absurd e.symm (exs_ne_natMem B n).1
  · intro h
    exact IsTrueFormulaAt.of_zero (Or.inl ⟨n, lt_natMem n, rfl, h⟩) j

lemma IsTrueFormulaAt.boundedTrue (h : IsTrueFormulaAt j K A) (hs : (ℒₒᵣ).IsSentence A)
    (hb : IsBounded A) : BoundedTrue A := by
  induction j generalizing A with
  | zero =>
    rcases h with (⟨n, -, rfl, -⟩ | ⟨-, h⟩)
    · exact absurd rfl (IsBounded.ne_natMem hb n).1
    · exact h
  | succ j ih =>
    rcases h with (h | ⟨B, -, rfl, m, -, -, ht⟩)
    · exact ih h hs hb
    · have hB : (ℒₒᵣ).IsSemisentence 1 B := by
        simpa using Language.IsSemisentence.exs_iff.mp hs
      by_contra hf
      exact not_boundedTrue_allInstance_exs hs hb hf m
        (ih ht (isSentence_allInstance_exs hB m)
          (isBounded_allInstance hB (IsBounded.matrix_of_exs hb) m))

/-- Truth with a bound of a sentence `^∃ ⋯ ^∃ C` with at most `j` existential quantifiers over a
bounded `C` needs at most `j` instantiations. -/
lemma IsTrueFormulaAt.of_isExistsBlock {j' : ℕ} (h : IsTrueFormulaAt j' K A)
    (hs : (ℒₒᵣ).IsSentence A) (hA : IsExistsBlock j A) : IsTrueFormulaAt j K A := by
  induction j generalizing A j' with
  | zero => exact Or.inr ⟨hA, h.boundedTrue hs hA⟩
  | succ j ih =>
    rcases hA with (hb | ⟨B, -, rfl, hB⟩)
    · exact IsTrueFormulaAt.of_zero (Or.inr ⟨hb, h.boundedTrue hs hb⟩) _
    have hBs : (ℒₒᵣ).IsSemisentence 1 B := by simpa using Language.IsSemisentence.exs_iff.mp hs
    induction j' with
    | zero => exact IsTrueFormulaAt.of_zero h _
    | succ j' ih' =>
      rcases h with (h | ⟨-, -, -, m, hm, h3, ht⟩)
      · exact ih' h
      · right
        use B, by simp, rfl, m, hm, h3,
          ih ht (isSentence_allInstance_exs hBs m) (isExistsBlock_allInstance hB hBs m)

lemma IsTrueFormulaAt.exists_allInstance (h : IsTrueFormulaAt j K A) (hb : ¬IsBounded A)
    (hn : ∀ n, A ≠ natMem n) :
    ∃ m < K, threePow (m + 1) < K ∧ IsTrueFormulaAt j K (allInstance A m) := by
  induction j with
  | zero =>
    rcases h with (⟨n, -, rfl, -⟩ | ⟨h, -⟩)
    · exact absurd rfl (hn n)
    · exact absurd h hb
  | succ j ih =>
    rcases h with (h | ⟨-, -, -, m, hm, h3, ht⟩)
    · obtain ⟨m, hm, h3, ht⟩ := ih h
      use m, hm, h3, Or.inl ht
    · use m, hm, h3, Or.inl ht

lemma IsTrueFormulaAt.exists_allInstance_exs (h : IsTrueFormulaAt j K (^∃ B))
    (hs : (ℒₒᵣ).IsSentence (^∃ B)) : ∃ m, IsTrueFormulaAt j K (allInstance (^∃ B) m) := by
  by_cases hb : IsBounded (^∃ B)
  · have hB : (ℒₒᵣ).IsSemisentence 1 B := by
      simpa using Language.IsSemisentence.exs_iff.mp hs
    obtain ⟨m, ht⟩ := exists_boundedTrue_allInstance_exs hs hb (h.boundedTrue hs hb)
    use m
    exact IsTrueFormulaAt.of_zero
      (Or.inr ⟨isBounded_allInstance hB (IsBounded.matrix_of_exs hb) m, ht⟩) j
  · have hn : ∀ n, ^∃ B ≠ natMem n := by
      intro n
      exact (exs_ne_natMem B n).1
    obtain ⟨m, -, -, ht⟩ := h.exists_allInstance hb hn
    use m, ht

lemma not_isTrueFormulaAt_of_isBounded (hs : IsSequentFormula A) (hb : IsBounded A)
    (hf : ¬BoundedTrue A) (j : ℕ) (K : V) : ¬IsTrueFormulaAt j K A := by
  intro h
  exact hf (h.boundedTrue (hs.isSentence_of_isBounded hb).1 hb)

/-! ## Truth of `𝚺ᴬ₁` sequents -/

/-- `A` is a formula of a `𝚺ᴬ₁` sequent of `Z∞`: `natMem n`, `natNotMem n`, or a sentence
`^∃ ⋯ ^∃ C` with at most `j + 1` existential quantifiers over a bounded `C`.
- [Fre15, Definition 3.2] -/
def IsSigma1Formula (j : ℕ) (A : V) : Prop :=
  IsSequentFormula A ∧ ((∃ n < A, A = natMem n ∨ A = natNotMem n) ∨ IsExistsBlock (j + 1) A)

/-- `Γ` is a `𝚺ᴬ₁` sequent of `Z∞`.
- [Fre15, Definition 3.4] -/
def IsSigma1Sequent (j : ℕ) (Γ : V) : Prop := ∀ A ∈ Γ, IsSigma1Formula j A

/-- Some formula of `Γ` is true with bound `K` after at most `j + 1` instantiations.
- [Fre15, Definition 3.2] -/
def IsTrueAt (j : ℕ) (K Γ : V) : Prop := ∃ A ∈ Γ, IsTrueFormulaAt (j + 1) K A

instance IsSigma1Formula.definable (j : ℕ) : 𝚫ᴬ₁-Predicate (IsSigma1Formula j : V → Prop) := by
  unfold IsSigma1Formula
  definability

instance IsSigma1Sequent.definable (j : ℕ) : 𝚫ᴬ₁-Predicate (IsSigma1Sequent j : V → Prop) := by
  unfold IsSigma1Sequent
  definability

instance IsTrueAt.definable (j : ℕ) : 𝚫ᴬ₁-Relation (IsTrueAt j : V → V → Prop) := by
  unfold IsTrueAt
  definability

/-- Truth with a bound is monotone in the bound and in the sequent.
- [Fre15, Lemma 3.3] -/
lemma IsTrueAt.mono (h : IsTrueAt j K Γ) (hK : K ≤ K') (hΓ : Γ ⊆ Δ) : IsTrueAt j K' Δ := by
  obtain ⟨A, hA, h⟩ := h
  use A, hΓ hA, h.mono hK

lemma IsTrueAt.of_subset_insert (h : IsTrueAt j K Γ) (hΓ : Γ ⊆ insert A Δ) :
    IsTrueFormulaAt (j + 1) K A ∨ IsTrueAt j K Δ := by
  obtain ⟨C, hC, h⟩ := h
  rcases mem_bitInsert_iff.mp (hΓ hC) with (rfl | hC)
  · exact Or.inl h
  · right
    use C, hC, h

lemma IsSigma1Formula.of_isBounded (h : IsSequentFormula A) (hb : IsBounded A) :
    IsSigma1Formula j A :=
  ⟨h, Or.inr (IsExistsBlock.of_isBounded hb _)⟩

@[simp]
lemma isSigma1Formula_natMem (n : V) : IsSigma1Formula j (natMem n) :=
  ⟨isSequentFormula_natMem n, Or.inl ⟨n, lt_natMem n, Or.inl rfl⟩⟩

@[simp]
lemma isSigma1Formula_natNotMem (n : V) : IsSigma1Formula j (natNotMem n) :=
  ⟨isSequentFormula_natNotMem n, Or.inl ⟨n, lt_natNotMem n, Or.inr rfl⟩⟩

lemma IsSigma1Sequent.of_subset_insert (hΔ : IsSigma1Sequent j Δ) (hA : IsSigma1Formula j A)
    (h : Γ ⊆ insert A Δ) : IsSigma1Sequent j Γ := by
  intro C hC
  rcases mem_bitInsert_iff.mp (h hC) with (rfl | hC)
  · exact hA
  · exact hΔ C hC

lemma IsSigma1Sequent.of_subset (hΔ : IsSigma1Sequent j Δ) (h : Γ ⊆ Δ) :
    IsSigma1Sequent j Γ := by
  intro C hC
  exact hΔ C (h hC)

lemma IsSigma1Sequent.insert (hA : IsSigma1Formula j A) (hΔ : IsSigma1Sequent j Δ) :
    IsSigma1Sequent j (insert A Δ) := by
  intro C hC
  rcases mem_bitInsert_iff.mp hC with (rfl | hC)
  · exact hA
  · exact hΔ C hC

lemma isSigma1Formula_complement (h : IsSequentFormula A) (hb : IsBounded A) :
    IsSigma1Formula j (complement A) :=
  IsSigma1Formula.of_isBounded h.complement (isBounded_complement h hb)

/-- An existential `𝚺ᴬ₁` formula is a sentence whose matrix is a bounded formula preceded by at
most `j` existential quantifiers, unless the formula itself is bounded. -/
lemma IsSigma1Formula.of_exs (h : IsSigma1Formula j (^∃ B)) :
    (ℒₒᵣ).IsSentence (^∃ B) ∧ (ℒₒᵣ).IsSemisentence 1 B ∧
      (IsBounded (^∃ B) ∨ IsExistsBlock j B) := by
  obtain ⟨hs, hc⟩ := h
  have hsent : (ℒₒᵣ).IsSentence (^∃ B) := by
    rcases hs with (hs | ⟨n, -, e | e⟩)
    · exact hs.1
    · exact absurd e (exs_ne_natMem B n).1
    · exact absurd e (exs_ne_natMem B n).2
  use hsent, by simpa using Language.IsSemisentence.exs_iff.mp hsent
  rcases hc with (⟨n, -, e | e⟩ | hb | ⟨B', -, e, hB⟩)
  · exact absurd e (exs_ne_natMem B n).1
  · exact absurd e (exs_ne_natMem B n).2
  · exact Or.inl hb
  · obtain rfl : B = B' := by simpa [qqExs] using e
    exact Or.inr hB

lemma IsSigma1Formula.allInstance (h : IsSigma1Formula j (^∃ B)) (m : V) :
    IsSigma1Formula j (PreProof.allInstance (^∃ B) m) := by
  obtain ⟨-, hB, hb | hb⟩ := h.of_exs
  · apply IsSigma1Formula.of_isBounded _ (isBounded_allInstance hB (IsBounded.matrix_of_exs hb) m)
    rw [PreProof.allInstance, sndIdx_qqExs]
    exact isSequentFormula_nf (hB.substs1_numeral m)
  · have hs : IsSequentFormula (PreProof.allInstance (^∃ B) m) := by
      rw [PreProof.allInstance, sndIdx_qqExs]
      exact isSequentFormula_nf (hB.substs1_numeral m)
    exact ⟨hs, Or.inr (isExistsBlock_allInstance hb hB m).succ⟩

private lemma pair_add_one_ne {a b x y : V} (h : a ≠ b) : ⟪a, x⟫ + 1 ≠ ⟪b, y⟫ + 1 := by
  rw [← adjoin_def, ← adjoin_def]
  intro e
  exact h ((adjoin_inj _ _ _ _).mp e).1

private lemma IsSigma1Formula.isBounded_of_tag (h : IsSigma1Formula j A)
    (hA : ∃ t x, A = ⟪t, x⟫ + 1 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 9) : IsBounded A := by
  obtain ⟨t, x, rfl, h₇, h₈, h₉⟩ := hA
  rcases h.2 with (⟨n, -, e | e⟩ | hb | ⟨B, -, e, -⟩)
  · exact absurd e (pair_add_one_ne_adjoin h₈)
  · exact absurd e (pair_add_one_ne_adjoin h₉)
  · exact hb
  · exact absurd e (pair_add_one_ne h₇)

lemma IsSigma1Formula.isBounded_or (h : IsSigma1Formula j (A₀ ^⋎ A₁)) : IsBounded (A₀ ^⋎ A₁) :=
  h.isBounded_of_tag ⟨5, ⟪A₀, A₁⟫, rfl, by norm_num, by norm_num, by norm_num⟩

lemma IsSigma1Formula.isBounded_and (h : IsSigma1Formula j (A₀ ^⋏ A₁)) :
    IsBounded (A₀ ^⋏ A₁) :=
  h.isBounded_of_tag ⟨4, ⟪A₀, A₁⟫, rfl, by norm_num, by norm_num, by norm_num⟩

lemma IsSigma1Formula.isBounded_all (h : IsSigma1Formula j (^∀ B)) : IsBounded (^∀ B) :=
  h.isBounded_of_tag ⟨6, B, rfl, by norm_num, by norm_num, by norm_num⟩

lemma IsSigma1Formula.parts_or (h : IsSigma1Formula j (A₀ ^⋎ A₁)) :
    (IsSequentFormula A₀ ∧ IsBounded A₀) ∧ (IsSequentFormula A₁ ∧ IsBounded A₁) ∧
      (BoundedTrue (A₀ ^⋎ A₁) ↔ BoundedTrue A₀ ∨ BoundedTrue A₁) := by
  have hb := h.isBounded_or
  obtain ⟨hs, hnf⟩ := h.1.isSentence_of_isBounded hb
  obtain ⟨hs₀, hs₁⟩ := Language.IsSemisentence.or_iff.mp hs
  rw [nf_or hs₀.isSemiformula.isUFormula hs₁.isSemiformula.isUFormula, qqOr_inj] at hnf
  obtain ⟨hb₀, hb₁⟩ := IsBounded.or_iff.mp hb
  exact ⟨⟨Or.inl ⟨hs₀, hnf.1⟩, hb₀⟩, ⟨Or.inl ⟨hs₁, hnf.2⟩, hb₁⟩,
    BoundedSatisfied.or_iff hb₀ hs₀.isSemiformula.isUFormula hb₁ hs₁.isSemiformula.isUFormula⟩

lemma IsSigma1Formula.parts_and (h : IsSigma1Formula j (A₀ ^⋏ A₁)) :
    (IsSequentFormula A₀ ∧ IsBounded A₀) ∧ (IsSequentFormula A₁ ∧ IsBounded A₁) ∧
      (BoundedTrue (A₀ ^⋏ A₁) ↔ BoundedTrue A₀ ∧ BoundedTrue A₁) := by
  have hb := h.isBounded_and
  obtain ⟨hs, hnf⟩ := h.1.isSentence_of_isBounded hb
  obtain ⟨hs₀, hs₁⟩ := Language.IsSemisentence.and_iff.mp hs
  rw [nf_and hs₀.isSemiformula.isUFormula hs₁.isSemiformula.isUFormula, qqAnd_inj] at hnf
  obtain ⟨hb₀, hb₁⟩ := IsBounded.and_iff.mp hb
  exact ⟨⟨Or.inl ⟨hs₀, hnf.1⟩, hb₀⟩, ⟨Or.inl ⟨hs₁, hnf.2⟩, hb₁⟩, BoundedSatisfied.and_iff⟩

/-! ## Bad pairs -/

namespace PreProof

variable {p q z X k : V}

/-- `(p, K)` is a bad pair: `p` is a proper pre-proof of cut rank at most `1` with
`FastGrowing (ordinalTag p) (threePow (natBound (endSequent p) + 1)) K` whose end-sequent is a
`𝚺ᴬ₁` sequent not true with bound `K`.
- [Fre15, Definition 3.4] -/
def IsBadPair (j : ℕ) (p K : V) : Prop :=
  IsProper p ∧ cutRank p ≤ 1 ∧ IsSigma1Sequent j (endSequent p) ∧
    FastGrowing (ordinalTag p) (threePow (natBound (endSequent p) + 1)) K ∧
    ¬IsTrueAt j K (endSequent p)

instance IsBadPair.definable (j : ℕ) : 𝚺ᴬ₁-Relation (IsBadPair j : V → V → Prop) := by
  unfold IsBadPair
  definability

private lemma three_le_threePow_succ (x : V) : 3 ≤ threePow (x + 1) := by
  rw [threePow_succ]
  exact le_mul_of_one_le_right zero_le (one_le_threePow x)

private lemma stepBase_le_threePow (p : V) :
    stepBase p ≤ threePow (natBound (endSequent p) + 1) := by
  unfold stepBase
  split_ifs
  · exact (lt_threePow _).le.trans (threePow_le_threePow le_self_add)
  · exact le_rfl

private lemma exists_bound (h : IsBadPair j p K) (hr : lastRule p ≠ RuleTag.axiomLeaf) (n : V) :
    ∃ z < K, threePow (natBound (endSequent p) + 1) ≤ z ∧
      ∀ k ≤ z, ∃ K' < K, FastGrowing (ordinalTag (premise p n)) k K' ∧
        (k ≤ threePow (natBound (endSequent p) + 1) → K' ≤ z) := by
  obtain ⟨hp, -, -, hK, -⟩ := h
  obtain ⟨hpn, -, -, hs, -⟩ := hp.isProper_premise_and_isLocallyCorrectAt n
  have hα := hp.nf_ordinalTag
  have hβ := hpn.nf_ordinalTag
  have hb := stepBase_le_threePow p
  have hsd : StepsDown (threePow (natBound (endSequent p) + 1)) (ordinalTag p)
      (addTerm (ordinalTag (premise p n)) 0 1) := by
    by_cases h₅ : fstIdx (lastRule p) = 5
    · apply ((hs.2.1 h₅).mono hb).stepsDown.trans
      have := stepsDown_stepDown (threePow (natBound (endSequent p) + 1))
        (addTerm (ordinalTag (premise p n)) 0 (1 + 1))
      rwa [stepDown_addTerm_succ hβ, one_add_one_eq_two] at this
    · exact ((hs.2.2 hr h₅).mono hb).stepsDown
  obtain ⟨z, hzK, hz, hzk⟩ :=
    FastGrowing.lt_of_stepsDown_succ hα hβ (three_le_threePow_succ _) hsd hK
  use z, hzK, hz.le
  intro k hk
  by_cases hkb : k ≤ threePow (natBound (endSequent p) + 1)
  · obtain ⟨X, hXz, hX⟩ := FastGrowing.mono hβ hkb hz
    use X, lt_of_le_of_lt hXz hzK, hX
    intro _
    exact hXz
  · obtain ⟨y, hyK, hy⟩ := hzk k hk
    use y, hyK, hy
    intro h
    exact absurd h hkb

private lemma exists_isBadPair (hzk : ∀ k ≤ z, ∃ K' < K, FastGrowing (ordinalTag q) k K' ∧
      (k ≤ threePow (natBound (endSequent p) + 1) → K' ≤ z))
    (hq : IsProper q) (hqc : cutRank q ≤ 1) (hqs : IsSigma1Sequent j (endSequent q))
    (hqz : threePow (natBound (endSequent q) + 1) ≤ z)
    (hF : ∀ K' < K, (natBound (endSequent q) ≤ natBound (endSequent p) → K' ≤ z) →
      ¬IsTrueAt j K' (endSequent q)) :
    ∃ q, ∃ K' < K, IsBadPair j q K' := by
  obtain ⟨K', hK', hq', hz⟩ := hzk _ hqz
  use q, K', hK', hq, hqc, hqs, hq'
  apply hF K' hK'
  intro hn
  exact hz (threePow_le_threePow (add_le_add_left hn 1))

private lemma exists_isBadPair_of_subset_insert (h : IsBadPair j p K)
    (hzk : ∀ k ≤ z, ∃ K' < K, FastGrowing (ordinalTag q) k K' ∧
      (k ≤ threePow (natBound (endSequent p) + 1) → K' ≤ z))
    (hbz : threePow (natBound (endSequent p) + 1) ≤ z)
    (hq : IsProper q) (hqc : cutRank q ≤ 1) (hE : endSequent q ⊆ insert X (endSequent p))
    (hXs : IsSigma1Formula j X) (hXn : ∀ n, X ≠ natNotMem n)
    (hXF : ∀ K' ≤ z, ¬IsTrueFormulaAt (j + 1) K' X) :
    ∃ q, ∃ K' < K, IsBadPair j q K' := by
  have hnb : natBound (endSequent q) ≤ natBound (endSequent p) :=
    (natBound_mono hE).trans (natBound_insert_of_ne hXn _).le
  apply exists_isBadPair hzk hq hqc (h.2.2.1.of_subset_insert hXs hE)
    ((threePow_le_threePow (add_le_add_left hnb 1)).trans hbz)
  intro K' hK' hz ht
  rcases ht.of_subset_insert hE with (ht | ht)
  · exact hXF K' (hz hnb) ht
  · exact h.2.2.2.2 (ht.mono hK'.le (by intro _ h; exact h))

private lemma exists_isBadPair_of_isBounded (h : IsBadPair j p K)
    (hzk : ∀ k ≤ z, ∃ K' < K, FastGrowing (ordinalTag q) k K' ∧
      (k ≤ threePow (natBound (endSequent p) + 1) → K' ≤ z))
    (hbz : threePow (natBound (endSequent p) + 1) ≤ z)
    (hq : IsProper q) (hqc : cutRank q ≤ 1) (hE : endSequent q ⊆ insert X (endSequent p))
    (hXs : IsSequentFormula X) (hXb : IsBounded X) (hXf : ¬BoundedTrue X) :
    ∃ q, ∃ K' < K, IsBadPair j q K' := by
  apply exists_isBadPair_of_subset_insert h hzk hbz hq hqc hE (.of_isBounded hXs hXb)
  · intro n
    exact (IsBounded.ne_natMem hXb n).2
  · intro K' _
    exact not_isTrueFormulaAt_of_isBounded hXs hXb hXf (j + 1) K'

private lemma exists_isBadPair_or_isTrueAt {β z z' : V} (hβ : NF β) (hq : IsProper q)
    (hqc : cutRank q ≤ 1) (hqα : ordinalTag q = β) (hE : endSequent q ⊆ Δ)
    (hΔ : IsSigma1Sequent j Δ) (hΔz : threePow (natBound Δ + 1) ≤ z) (hz : FastGrowing β z z')
    (hzK : z' < K) : (∃ q, ∃ K' < K, IsBadPair j q K') ∨ IsTrueAt j z' Δ := by
  obtain ⟨K', hK'z, hK'⟩ := FastGrowing.mono hβ
    ((threePow_le_threePow (add_le_add_left (natBound_mono hE) 1)).trans hΔz) hz
  by_cases ht : IsTrueAt j K' (endSequent q)
  · exact Or.inr (ht.mono hK'z hE)
  · left
    use q, K', hK'z.trans_lt hzK, hq, hqc, hΔ.of_subset hE
    rw [hqα]
    exact ⟨hK', ht⟩

private lemma exists_isBadPair_or_isTrueAt_of_complement {β z z' : V} (hβ : NF β)
    (hq : IsProper q) (hqc : cutRank q ≤ 1) (hqα : ordinalTag q = β)
    (hE : endSequent q ⊆ insert (complement A) Δ) (hΔ : IsSigma1Sequent j Δ)
    (hΔz : threePow (natBound Δ + 1) ≤ z) (hz : FastGrowing β z z') (hzK : z' < K)
    (hAs : IsSequentFormula A) (hA : IsExistsBlock 1 A) (hAt : IsTrueFormulaAt (j + 1) z A) :
    (∃ q, ∃ K' < K, IsBadPair j q K') ∨ IsTrueAt j z' Δ := by
  by_cases hb : IsBounded A
  · have hcb := isBounded_complement hAs hb
    have hcf : ¬BoundedTrue (complement A) := by
      rw [boundedTrue_complement_iff hAs hb]
      exact not_not_intro (hAt.boundedTrue (hAs.isSentence_of_isBounded hb).1 hb)
    have hcn : ∀ n, complement A ≠ natNotMem n := by
      intro n
      exact (IsBounded.ne_natMem hcb n).2
    rcases exists_isBadPair_or_isTrueAt hβ hq hqc hqα hE
        (hΔ.insert (isSigma1Formula_complement hAs hb))
        (by rwa [natBound_insert_of_ne hcn]) hz hzK with (h | h)
    · exact Or.inl h
    rcases h.of_subset_insert (by intro _ h; exact h) with (h | h)
    · exact absurd h (not_isTrueFormulaAt_of_isBounded hAs.complement hcb hcf _ _)
    · exact Or.inr h
  obtain ⟨C, -, rfl, hCb⟩ : ∃ C < A, A = ^∃ C ∧ IsBounded C := by
    simpa [IsExistsBlock, hb] using hA
  have hs := hAs.isSentence_exs
  have hC : (ℒₒᵣ).IsSemisentence 1 C := by simpa using Language.IsSemisentence.exs_iff.mp hs
  have hCu := hC.isSemiformula.isUFormula
  have hn : ∀ n, ^∃ C ≠ natMem n := by
    intro n
    exact (exs_ne_natMem C n).1
  obtain ⟨m, -, hm, ht⟩ := hAt.exists_allInstance hb hn
  have hIs : IsSequentFormula (allInstance (^∃ C) m) := by
    rw [allInstance, sndIdx_qqExs]
    exact isSequentFormula_nf (hC.substs1_numeral m)
  have hIb := isBounded_allInstance hC hCb m
  have hcf : ¬BoundedTrue (complement (allInstance (^∃ C) m)) := by
    rw [boundedTrue_complement_iff hIs hIb]
    exact not_not_intro (ht.boundedTrue (isSentence_allInstance_exs hC m) hIb)
  have hcn : ∀ n, complement (allInstance (^∃ C) m) ≠ natNotMem n := by
    intro n
    exact (IsBounded.ne_natMem (isBounded_complement hIs hIb) n).2
  have hns : (ℒₒᵣ).IsSentence (^∀ neg ℒₒᵣ C) := by
    rw [← neg_ex hCu]
    exact Language.IsSemisentence.neg_iff.mpr hs
  rw [complement_exs hCu] at hE
  have hE' : endSequent (inversionAll (^∀ neg ℒₒᵣ C) m q) ⊆
      insert (natNotMem m) (insert (complement (allInstance (^∃ C) m)) Δ) := by
    rw [endSequent_inversionAll, complement_allInstance_exs hC.isSemiformula]
    intro x hx
    simp only [mem_bitInsert_iff, mem_bitRemove_iff] at hx ⊢
    rcases hx with (h | h | ⟨hne, hx⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases mem_bitInsert_iff.mp (hE hx) with (e | h)
      · exact absurd e hne
      · exact Or.inr (Or.inr h)
  have hbz : threePow (natBound (insert (natNotMem m)
      (insert (complement (allInstance (^∃ C) m)) Δ)) + 1) ≤ z := by
    rw [natBound_insert_natNotMem, natBound_insert_of_ne hcn]
    rcases max_cases m (natBound Δ) with (⟨e, -⟩ | ⟨e, -⟩)
    · rw [e]
      exact hm.le
    · rw [e]
      exact hΔz
  rcases exists_isBadPair_or_isTrueAt hβ
      (isProper_inversionAll.mpr ⟨hns, ⟨neg ℒₒᵣ C, by simp, rfl⟩, hq⟩)
      (by rwa [cutRank_inversionAll]) (by rwa [ordinalTag_inversionAll]) hE'
      ((hΔ.insert (isSigma1Formula_complement hIs hIb)).insert (isSigma1Formula_natNotMem m))
      hbz hz hzK with (h | h)
  · exact Or.inl h
  rcases h.of_subset_insert (by intro _ h; exact h) with (h | h)
  · exact absurd h (not_isTrueFormulaAt_natNotMem _ _ m)
  rcases h.of_subset_insert (by intro _ h; exact h) with (h | h)
  · exact absurd h
      (not_isTrueFormulaAt_of_isBounded hIs.complement (isBounded_complement hIs hIb) hcf _ _)
  · exact Or.inr h

lemma IsBadPair.not_boundedTrue (h : IsBadPair j p K) (hA : A ∈ endSequent p) (hb : IsBounded A) :
    ¬BoundedTrue A := by
  intro ht
  exact h.2.2.2.2 ⟨A, hA, IsTrueFormulaAt.of_zero (Or.inr ⟨hb, ht⟩) _⟩

private lemma IsBadPair.false_of_axiomLeaf (h : IsBadPair j p K)
    (hr : lastRule p = RuleTag.axiomLeaf) : False := by
  obtain ⟨hp, -, -, hK, hF⟩ := h
  obtain ⟨-, -, -, hs, he⟩ := hp.isProper_premise_and_isLocallyCorrectAt 0
  have hk := one_le_natBound (endSequent p)
  set k := natBound (endSequent p)
  have hK' : ∀ i ≤ k * k + k + 1, threePow (i + 1) < K := by
    intro i hi
    exact FastGrowing.threePow_lt hp.nf_ordinalTag (hs.1 hr) hk hK hi
  have hkk : k ≤ k * k := le_mul_of_one_le_left zero_le hk
  apply hF
  rcases he.1 hr with (⟨A, hA, hb, ht⟩ | ⟨m, hm, hA⟩ | ⟨m, -, n, -, hm, hn, hA⟩)
  · use A, hA, IsTrueFormulaAt.of_zero (Or.inr ⟨hb, ht⟩) _
  · exact ⟨_, hA, isTrueFormulaAt_natMem_iff.mpr
      (hK' m (hm.trans (le_add_self.trans le_self_add)))⟩
  · have hm' := le_natBound hm
    have hn' := le_natBound hn
    rcases hA with (hA | hA | hA)
    · exact ⟨_, hA, isTrueFormulaAt_natMem_iff.mpr
        (hK' _ (add_le_add_left (hn'.trans le_add_self) 1))⟩
    · exact ⟨_, hA, isTrueFormulaAt_natMem_iff.mpr
        (hK' _ ((add_le_add (hm'.trans hkk) hn').trans le_self_add))⟩
    · exact ⟨_, hA, isTrueFormulaAt_natMem_iff.mpr
        (hK' _ ((mul_le_mul hm' hn' zero_le zero_le).trans (le_self_add.trans le_self_add)))⟩

private lemma IsBadPair.exists_of_accumulation (h : IsBadPair j p K)
    (hr : lastRule p = RuleTag.accumulation n) : ∃ q, ∃ K' < K, IsBadPair j q K' := by
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.accumulation, RuleTag.axiomLeaf]
  obtain ⟨z, -, hbz, hzk⟩ := exists_bound h hr₀ n
  obtain ⟨hq, hc, -, -, he⟩ := h.1.isProper_premise_and_isLocallyCorrectAt n
  have hE := he.2.1 hr
  apply exists_isBadPair hzk hq (hc.2.trans h.2.1) (h.2.2.1.of_subset hE)
    ((threePow_le_threePow (add_le_add_left (natBound_mono hE) 1)).trans hbz)
  intro K' hK' _ ht
  exact h.2.2.2.2 (ht.mono hK'.le hE)

private lemma IsBadPair.exists_of_disjunction (h : IsBadPair j p K)
    (hr : lastRule p = RuleTag.disjunction A) : ∃ q, ∃ K' < K, IsBadPair j q K' := by
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.disjunction, RuleTag.axiomLeaf]
  obtain ⟨z, -, hbz, hzk⟩ := exists_bound h hr₀ 0
  obtain ⟨hq, hc, -, -, he⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 0
  obtain ⟨⟨A₀, -, A₁, -, rfl⟩, hA, hE⟩ :=
    he.2.2.1 _ (by rw [hr, RuleTag.disjunction]; exact lt_adjoin' _ _) hr
  rw [sndIdx_qqOr, pi₁_pair, pi₂_pair] at hE
  obtain ⟨⟨hs₀, hb₀⟩, ⟨hs₁, hb₁⟩, ht⟩ := (h.2.2.1 _ hA).parts_or
  have hf := h.not_boundedTrue hA (IsBounded.or_iff.mpr ⟨hb₀, hb₁⟩)
  rw [ht, not_or] at hf
  have hnb : natBound (endSequent (premise p 0)) ≤ natBound (endSequent p) := by
    apply (natBound_mono hE).trans
    rw [natBound_insert_of_ne, natBound_insert_of_ne]
    · intro n
      exact (IsBounded.ne_natMem hb₁ n).2
    · intro n
      exact (IsBounded.ne_natMem hb₀ n).2
  apply exists_isBadPair hzk hq (hc.2.trans h.2.1)
    ((h.2.2.1.insert (.of_isBounded hs₁ hb₁)).of_subset_insert (.of_isBounded hs₀ hb₀) hE)
    ((threePow_le_threePow (add_le_add_left hnb 1)).trans hbz)
  intro K' hK' _ ht
  rcases ht.of_subset_insert hE with (ht | ht)
  · exact not_isTrueFormulaAt_of_isBounded hs₀ hb₀ hf.1 _ K' ht
  rcases ht.of_subset_insert (by intro _ h; exact h) with (ht | ht)
  · exact not_isTrueFormulaAt_of_isBounded hs₁ hb₁ hf.2 _ K' ht
  · exact h.2.2.2.2 (ht.mono hK'.le (by intro _ h; exact h))

private lemma IsBadPair.exists_of_conjunction (h : IsBadPair j p K)
    (hr : lastRule p = RuleTag.conjunction A) : ∃ q, ∃ K' < K, IsBadPair j q K' := by
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.conjunction, RuleTag.axiomLeaf]
  have he := (h.1.isProper_premise_and_isLocallyCorrectAt 0).2.2.2.2
  obtain ⟨⟨A₀, -, A₁, -, rfl⟩, hA, hE₀, hE₁⟩ :=
    he.2.2.2.1 _ (by rw [hr, RuleTag.conjunction]; exact lt_adjoin' _ _) hr
  rw [sndIdx_qqAnd, pi₁_pair] at hE₀
  rw [sndIdx_qqAnd, pi₂_pair] at hE₁
  obtain ⟨⟨hs₀, hb₀⟩, ⟨hs₁, hb₁⟩, ht⟩ := (h.2.2.1 _ hA).parts_and
  have hf := h.not_boundedTrue hA (IsBounded.and_iff.mpr ⟨hb₀, hb₁⟩)
  rw [ht, not_and_or] at hf
  rcases hf with (hf | hf)
  · obtain ⟨z, -, hbz, hzk⟩ := exists_bound h hr₀ 0
    obtain ⟨hq, hc, -⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 0
    exact exists_isBadPair_of_isBounded h hzk hbz hq (hc.2.trans h.2.1) hE₀ hs₀ hb₀ hf
  · obtain ⟨z, -, hbz, hzk⟩ := exists_bound h hr₀ 1
    obtain ⟨hq, hc, -⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 1
    exact exists_isBadPair_of_isBounded h hzk hbz hq (hc.2.trans h.2.1) hE₁ hs₁ hb₁ hf

private lemma IsBadPair.false_of_universal (h : IsBadPair j p K)
    (hr : lastRule p = RuleTag.universal A) : False := by
  have he := (h.1.isProper_premise_and_isLocallyCorrectAt 0).2.2.2.2
  obtain ⟨⟨B, -, rfl⟩, hnb, hA, -⟩ :=
    he.2.2.2.2.2.2.1 _ (by rw [hr, RuleTag.universal]; exact lt_adjoin' _ _) hr
  exact hnb (h.2.2.1 _ hA).isBounded_all

private lemma IsBadPair.exists_of_existential (h : IsBadPair j p K)
    (hr : lastRule p = RuleTag.existential m A) : ∃ q, ∃ K' < K, IsBadPair j q K' := by
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.existential, RuleTag.axiomLeaf]
  obtain ⟨z, hzK, hbz, hzk⟩ := exists_bound h hr₀ 0
  obtain ⟨hq₀, hc₀, -, hs₀, he⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 0
  obtain ⟨⟨B, -, rfl⟩, hA, hE₀, hE₁⟩ := he.of_existential hr
  have hAs := h.2.2.1 _ hA
  obtain ⟨hs, hB, hb⟩ := hAs.of_exs
  by_cases hm : threePow (m + 1) < z
  · obtain ⟨hq₁, hc₁, -, hs₁, -⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 1
    have h01 : ordinalTag (premise p 1) = ordinalTag (premise p 0) :=
      hs₁.ordinalTag_premise_eq hs₀ hq₁.nf_ordinalTag hq₀.nf_ordinalTag
    rw [← h01] at hzk
    have hmz : m < z := (lt_add_one m).trans ((lt_threePow (m + 1)).trans hm)
    have hIs := isSentence_allInstance_exs hB m
    have hIb : IsExistsBlock (j + 1) (allInstance (^∃ B) m) := by
      rcases hb with (hb | hb)
      · exact IsExistsBlock.of_isBounded
          (isBounded_allInstance hB (IsBounded.matrix_of_exs hb) m) _
      · exact (isExistsBlock_allInstance hb hB m).succ
    apply exists_isBadPair_of_subset_insert h hzk hbz hq₁ (hc₁.2.trans h.2.1) hE₁
      (hAs.allInstance m)
    · intro n
      exact (hIb.ne_natMem n).2
    · intro K' hK' ht
      apply h.2.2.2.2
      use ^∃ B, hA
      rcases hb with (hb | hb)
      · have hIt := ht.boundedTrue hIs (isBounded_allInstance hB (IsBounded.matrix_of_exs hb) m)
        have hAt : BoundedTrue (^∃ B) := by
          by_contra hf
          exact not_boundedTrue_allInstance_exs hs hb hf m hIt
        exact IsTrueFormulaAt.of_zero (Or.inr ⟨hb, hAt⟩) _
      · have hIt := ht.of_isExistsBlock hIs (isExistsBlock_allInstance hb hB m)
        right
        use B, by simp, rfl, m, hmz.trans hzK, hm.trans hzK, hIt.mono (hK'.trans hzK.le)
  · apply exists_isBadPair_of_subset_insert h hzk hbz hq₀ (hc₀.2.trans h.2.1) hE₀
      (isSigma1Formula_natMem m)
    · intro n e
      exact natMem_ne_natNotMem e
    · intro K' hK' ht
      exact hm ((isTrueFormulaAt_natMem_iff.mp ht).trans_le hK')

private lemma IsBadPair.exists_of_cut (h : IsBadPair j p K) (hr : lastRule p = RuleTag.cut k A) :
    ∃ q, ∃ K' < K, IsBadPair j q K' := by
  by_contra H
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.cut, RuleTag.axiomLeaf]
  obtain ⟨z, -, hbz, hzk⟩ := exists_bound h hr₀ 0
  obtain ⟨hq₀, hc₀, -, hs₀, he⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 0
  obtain ⟨hq₁, hc₁, -, hs₁, -⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 1
  have hβ := hq₀.nf_ordinalTag
  have hα := hs₁.ordinalTag_premise_eq hs₀ hq₁.nf_ordinalTag hβ
  have hc₀' := hc₀.2.trans h.2.1
  have hc₁' := hc₁.2.trans h.2.1
  have hk : k ≤ 1 := by
    have := hc₀.1.trans h.2.1
    rwa [hr, RuleTag.cutRank_cut] at this
  obtain ⟨hA, -, hE₀, hE₁⟩ := he.of_cut hr
  obtain ⟨z₁, hz₁K, hz₁, hz₁z⟩ := hzk _ hbz
  obtain ⟨z₂, hz₂K, hz₂, -⟩ := hzk z₁ (hz₁z le_rfl)
  have hbz₁ := hz₁.le
  have hF (z : V) (hz : z < K) (ht : IsTrueAt j z (endSequent p)) : False :=
    h.2.2.2.2 (ht.mono hz.le (by intro _ h; exact h))
  rcases hA.2 with (⟨i, hi, hAi⟩ | ⟨n, -, rfl⟩)
  · have hAe := hA.1.isExistsBlock_one ⟨i, hi.trans hk, hAi⟩
    rcases (exists_isBadPair_or_isTrueAt hβ hq₁ hc₁' hα hE₁
        (h.2.2.1.insert ⟨hA.1, Or.inr (hAe.mono (by omega))⟩)
        (by rw [natBound_insert_of_ne (fun n ↦ (hAe.ne_natMem n).2)]) hz₁ hz₁K).resolve_left H
        |>.of_subset_insert (by intro _ h; exact h) with (ht | ht)
    · exact hF z₂ hz₂K ((exists_isBadPair_or_isTrueAt_of_complement hβ hq₀ hc₀' rfl hE₀ h.2.2.1
        hbz₁ hz₂ hz₂K hA.1 hAe ht).resolve_left H)
    · exact hF z₁ hz₁K ht
  · rw [complement_natMem] at hE₀
    rcases (exists_isBadPair_or_isTrueAt hβ hq₁ hc₁' hα hE₁
        (h.2.2.1.insert (isSigma1Formula_natMem n))
        (by rw [natBound_insert_of_ne (fun _ ↦ natMem_ne_natNotMem)]) hz₁ hz₁K).resolve_left H
        |>.of_subset_insert (by intro _ h; exact h) with (ht | ht)
    · have hbz₁' : threePow (natBound (insert (natNotMem n) (endSequent p)) + 1) ≤ z₁ := by
        rw [natBound_insert_natNotMem]
        rcases max_choice n (natBound (endSequent p)) with (e | e) <;> rw [e]
        · exact (isTrueFormulaAt_natMem_iff.mp ht).le
        · exact hbz₁
      rcases (exists_isBadPair_or_isTrueAt hβ hq₀ hc₀' rfl hE₀
          (h.2.2.1.insert (isSigma1Formula_natNotMem n)) hbz₁' hz₂ hz₂K).resolve_left H
          |>.of_subset_insert (by intro _ h; exact h) with (ht | ht)
      · exact not_isTrueFormulaAt_natNotMem _ _ n ht
      · exact hF z₂ hz₂K ht
    · exact hF z₁ hz₁K ht

private lemma IsBadPair.exists_of_induction {Q v : V} (h : IsBadPair j p K)
    (hr : lastRule p = RuleTag.induction Q v) : ∃ q, ∃ K' < K, IsBadPair j q K' := by
  by_contra H
  obtain ⟨hp, hpc, hΓ, hK, hF⟩ := h
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.induction, RuleTag.axiomLeaf]
  have hr₅ : fstIdx (lastRule p) ≠ 5 := by simp [hr]
  have hprem (n : V) := hp.isProper_premise_and_isLocallyCorrectAt n
  obtain ⟨k, hk⟩ : ∃ k, threePow (natBound (endSequent p) + 1) = k := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, ordinalTag (premise p 0) = β := ⟨_, rfl⟩
  have hβ : NF β := hβdef ▸ (hprem 0).1.nf_ordinalTag
  have hα (n : V) : ordinalTag (premise p n) = β :=
    ((hprem n).2.2.2.1.ordinalTag_premise_eq (hprem 0).2.2.2.1 (hprem n).1.nf_ordinalTag
      (hprem 0).1.nf_ordinalTag).trans hβdef
  have hc (n : V) : cutRank (premise p n) ≤ 1 := (hprem n).2.1.2.trans hpc
  obtain ⟨hQ, hQk, hv, -⟩ := (hprem 0).2.2.2.2.of_induction hr
  have hKs (i : V) : IsSequentFormula (inductionInstance Q i) :=
    isSequentFormula_nf (hQ.substs1_numeral i)
  have hKe (i : V) : IsExistsBlock 1 (inductionInstance Q i) := by
    apply (hKs i).isExistsBlock_one
    obtain ⟨l, hl, hQl⟩ := hQk
    have hw : IsSemitermVec ℒₒᵣ 1 0 (?[Arithmetic.numeral i] : V) := by
      simp [Arithmetic.numeral_semiterm]
    use l, hl
    exact IsSigmaPrenex.nf (hQ.isSemiformula.subst hw).isUFormula
      (IsSigmaPrenex.subst hw hQ.isSemiformula hQl)
  have hKσ (i : V) : IsSigma1Formula j (inductionInstance Q i) :=
    ⟨hKs i, Or.inr ((hKe i).mono (by omega))⟩
  have hKn (i : V) : ∀ n, inductionInstance Q i ≠ natNotMem n := by
    intro n
    exact ((hKe i).ne_natMem n).2
  have hsd := ((hprem 0).2.2.2.1.2.2 hr₀ hr₅).mono (stepBase_le_threePow p)
  rw [hβdef, hk] at hsd
  have hk3 : 3 ≤ k := hk ▸ three_le_threePow_succ _
  have hk₀ : k ≠ 0 := (zero_lt_three.trans_le hk3).ne'
  rw [hk] at hK
  obtain ⟨Z, hZK, hZ⟩ := FastGrowing.of_stepsDown (nf_addTerm_zero hβ 1) hk₀ hsd.stepsDown hK
  rw [fastGrowing_addTerm_one_iff hβ] at hZ
  have hvk : v + 2 < k := by
    have h₁ : v + 1 ≤ threePow (natBound (endSequent p)) :=
      lt_iff_succ_le.mp (lt_of_le_of_lt hv (lt_threePow _))
    have h₂ : v + 2 < 3 * (v + 1) := by
      have e : 3 * (v + 1) = v + 2 + (2 * v + 1) := by grind
      rw [e]
      exact lt_add_of_pos_right _ (zero_lt_one.trans_le le_add_self)
    rw [← hk, threePow_succ]
    exact h₂.trans_le (mul_le_mul_of_nonneg_left h₁ zero_le)
  have hik (i : V) (hi : i ≤ v + 1) : i + 1 < k := by
    have := add_le_add hi (le_refl (1 : V))
    rw [add_assoc, one_add_one_eq_two] at this
    exact this.trans_lt hvk
  have hadv (z i : V) (hi : i + 1 < k) (hkz : k ≤ z) (hzI : FastGrowingIterate β (k - i) z Z) :
      ∃ z', FastGrowing β z z' ∧ FastGrowingIterate β (k - (i + 1)) z' Z ∧ z' < K ∧
        k ≤ z' := by
    have e : k - i = k - (i + 1) + 1 := by
      rw [← tsub_tsub, tsub_add_cancel_of_le (le_tsub_of_add_le_left hi.le)]
    rw [e] at hzI
    obtain ⟨z', hzz', hz'⟩ := fastGrowingIterate_succ_iff.mp hzI
    have hkz' := hkz.trans hzz'.le
    use z', hzz', hz'
    exact ⟨(hz'.lt (tsub_pos_of_lt hi).ne'
      ((pos_iff_ne_zero.mpr hk₀).trans_le hkz').ne').trans_le hZK, hkz'⟩
  have hΓK (z : V) (hz : z ≤ K) : ¬IsTrueAt j z (endSequent p) := by
    intro ht
    exact hF (ht.mono hz (by intro _ h; exact h))
  have hT : ∀ i ≤ v, ∃ z, k ≤ z ∧ IsTrueFormulaAt (j + 1) z (inductionInstance Q i) ∧
      FastGrowingIterate β (k - (i + 1)) z Z := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      intro _
      obtain ⟨z, hz, hzI, hzK, hkz⟩ := hadv k 0 (hik 0 zero_le) le_rfl (by rwa [tsub_zero])
      obtain ⟨-, -, -, h₀, -⟩ := (hprem 0).2.2.2.2.of_induction hr
      rcases (exists_isBadPair_or_isTrueAt hβ (hprem 0).1 (hc 0) (hα 0) (h₀ rfl)
          (hΓ.insert (hKσ 0)) (by rw [natBound_insert_of_ne (hKn 0), hk]) hz hzK).resolve_left H
          |>.of_subset_insert (by intro _ h; exact h) with (ht | ht)
      · exact ⟨z, hkz, ht, hzI⟩
      · exact absurd ht (hΓK z hzK.le)
    case succ i ih =>
      intro hi
      obtain ⟨z, hkz, hzt, hzI⟩ := ih (le_self_add.trans hi)
      obtain ⟨z', hz, hzI', hzK, hkz'⟩ := hadv z (i + 1) (hik _ (hi.trans le_self_add)) hkz hzI
      obtain ⟨-, -, -, -, h₁, -⟩ := (hprem (i + 1)).2.2.2.2.of_induction hr
      have hE := h₁ (zero_lt_one.trans_le le_add_self) hi
      rw [add_tsub_cancel_right] at hE
      rcases (exists_isBadPair_or_isTrueAt_of_complement hβ (hprem _).1 (hc _) (hα _) hE
          (hΓ.insert (hKσ _)) (by rw [natBound_insert_of_ne (hKn _), hk]; exact hkz) hz hzK
          (hKs i) (hKe i) hzt).resolve_left H |>.of_subset_insert (by intro _ h; exact h)
          with (ht | ht)
      · exact ⟨z', hkz', ht, hzI'⟩
      · exact absurd ht (hΓK z' hzK.le)
  obtain ⟨z, hkz, hzt, hzI⟩ := hT v le_rfl
  obtain ⟨z', hz, -, hzK, -⟩ := hadv z (v + 1) (hik _ le_rfl) hkz hzI
  obtain ⟨-, -, -, -, -, h₂⟩ := (hprem (v + 1)).2.2.2.2.of_induction hr
  exact hΓK z' hzK.le ((exists_isBadPair_or_isTrueAt_of_complement hβ (hprem _).1 (hc _) (hα _)
    (h₂ (lt_add_one v)) hΓ (by rw [hk]; exact hkz) hz hzK (hKs v) (hKe v) hzt).resolve_left H)

/-- Every bad pair `(p, K)` yields a bad pair `(q, K')` with `K' < K`.
- [Fre15, Proposition 3.10] -/
lemma IsBadPair.exists_lt (h : IsBadPair j p K) : ∃ q, ∃ K' < K, IsBadPair j q K' := by
  rcases h.1.lastRule_cases with
    (hr | ⟨n, hr⟩ | ⟨A, hr⟩ | ⟨A, hr⟩ | ⟨k, A, hr⟩ | ⟨m, A, hr⟩ | ⟨A, hr⟩ | ⟨Q, v, hr⟩)
  · exact (h.false_of_axiomLeaf hr).elim
  · exact h.exists_of_accumulation hr
  · exact h.exists_of_disjunction hr
  · exact h.exists_of_conjunction hr
  · exact h.exists_of_cut hr
  · exact h.exists_of_existential hr
  · exact (h.false_of_universal hr).elim
  · exact h.exists_of_induction hr

/-- There is no bad pair.
- [Fre15, Corollary 3.11] -/
lemma not_isBadPair (p K : V) : ¬IsBadPair j p K := by
  revert p
  induction K using ISigma1.pi1_order_induction
  · definability
  case ind K ih =>
    intro p h
    obtain ⟨q, K', hK', hq⟩ := h.exists_lt
    exact ih K' hK' q hq

end PreProof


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
    · right
      left
      use a, haM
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
      ∀ A ∈ endSequent p, (∃ a ≤ d, A = natNotMem a) ∨ A = nf D ∨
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
      use 0, zero_le, nth_repeatVec _ _ (by simpa [he] using hj)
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
    · right
      use i, rfl, ordinalTag_iterate_cutElimination_embedding i hc d d e X
  use N, d, p, hp, hpc, htag
  intro A hA
  rw [hseq, mem_embeddingEndSequent_iff] at hA
  rcases hA with (rfl | ⟨ψ, hψ, rfl⟩)
  · left
    use d, le_rfl
  rw [hds, mem_cup_iff, hd₀s, mem_singleton_iff] at hψ
  have hψs : (ℒₒᵣ).IsSentence ψ := by
    rcases hψ with (rfl | hψ)
    · exact hD
    · obtain ⟨q₀, q, hq, rfl⟩ := ha ψ hψ
      exact hq.isSentence_neg
  rw [embeddedFormula, hψs.fvSubst_eq_self]
  unfold hide
  split_ifs with hh
  · left
    use d, le_rfl
  rcases hψ with (rfl | hψ)
  · exact Or.inr (Or.inl rfl)
  obtain ⟨q₀, q, hq, rfl⟩ := ha ψ hψ
  rcases hq.2 with (⟨hq₀, rfl⟩ | ⟨m, -, Z, -, hM, rfl⟩)
  · obtain ⟨σ, hσ, rfl⟩ := (mem_peanoMinus_Δ₁Class_iff _).mp hq₀
    obtain ⟨m, hm, θ, rfl, hθ⟩ := hN σ hσ
    right
    right
    use m, hm, θ, hθ, Semantics.ModelsSet.models _ hσ
  · exact absurd (hXa m Z hM hψ) hh

/-- A `𝚺ᴬ₁` formula `B` is true at `K` if it is the only formula that can be true at `K` in the
end-sequent of a proper proof `p` of cut rank `≤ 1` with
`FastGrowing (ordinalTag p) (threePow (natBound (endSequent p) + 1)) K`. -/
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
  have hnf : NF (⌜ONote.omegaTower n 1⌝ : V) := by
    rw [quote_omegaTower_one]
    exact nf_iterate_oadd nf_one n
  obtain ⟨K, hK⟩ := FastGrowing.total_of_lt hnf hp.nf_ordinalTag hlt htot
    (threePow (natBound (endSequent p) + 1))
  exact models_of_isTrueFormulaAt_nf_substNumerals φ v
    (isTrueFormulaAt_of_isProper hp hpc hK (isSigma1Formula_nf_substNumerals φ v) hcl)

/-- A proof in `𝗜𝚺 n` of the universal closure of a prenex `𝚺ᴬ₁` formula `∃ x, ∃ y, ρ` for
`1 ≤ n` gives `d` and an ordinal `β` such that the witness `x` at `v` is below every `K` with
`FastGrowing β (threePow (d + ∑ i, v i + 1 + 1)) K`. -/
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
  have hvM (i : Fin k) : v i ≤ M :=
    le_add_left (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  obtain ⟨hw, -, -, -, -⟩ := substNumerals_eq φ v
  have hM : ∀ i < (k : V), ∃ a ≤ M, (matrixToVec fun i ↦ numeral (v i)).[i] = numeral a := by
    intro i hi
    obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
    have hj : j < k := by exact_mod_cast hi
    use v ⟨j, hj⟩, hvM _, matrixToVec_nth (fun i : Fin k ↦ numeral (v i)) ⟨j, hj⟩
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
    rcases hcl A hA with (⟨a, ha, rfl⟩ | rfl | h)
    · left
      use a, ha.trans hdM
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
  use a, lt_of_lt_of_le haK hK'K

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
  exact H v _ hK'

end Reflection

end FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof
