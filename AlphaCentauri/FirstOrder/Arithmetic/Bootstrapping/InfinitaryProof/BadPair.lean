module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.Correctness
public import AlphaCentauri.FirstOrder.Arithmetic.FastGrowing.Recursion

/-!
# Bad pairs
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument PreProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {A A₀ A₁ B Γ Δ K K' m n : V}

private lemma pair_add_one_ne_adjoin {a b x y : V} (h : a ≠ b) : ⟪a, x⟫ + 1 ≠ b ∷ y := by
  rw [← adjoin_def]
  intro e
  exact h ((adjoin_inj _ _ _ _).mp e).1

private lemma exs_ne_natMem (B n : V) : ^∃ B ≠ natMem n ∧ ^∃ B ≠ natNotMem n :=
  ⟨pair_add_one_ne_adjoin (by norm_num), pair_add_one_ne_adjoin (by norm_num)⟩

/-! ## Truth of `𝚺ᴬ₁` sequents -/

/-- `A` is a formula of a `𝚺ᴬ₁` sequent of `Z∞`: `natMem n`, `natNotMem n`, a bounded sentence, or
`^∃ B` with `B` bounded.
- [Fre15, Definition 3.2] -/
def IsSigma1Formula (A : V) : Prop :=
  IsSequentFormula A ∧
    ((∃ n < A, A = natMem n ∨ A = natNotMem n) ∨ IsBounded A ∨ ∃ B < A, A = ^∃ B ∧ IsBounded B)

/-- `Γ` is a `𝚺ᴬ₁` sequent of `Z∞`.
- [Fre15, Definition 3.4] -/
def IsSigma1Sequent (Γ : V) : Prop := ∀ A ∈ Γ, IsSigma1Formula A

/-- `A` is true with bound `K`: `A = natMem n` with `threePow (n + 1) < K`, `A` is a true bounded
sentence, or `A = ^∃ B` has a true instance at some `m` with `threePow (m + 1) < K`.
- [Fre15, Definition 3.2] -/
def IsTrueFormulaAt (K A : V) : Prop :=
  (∃ n < A, A = natMem n ∧ threePow (n + 1) < K) ∨ (IsBounded A ∧ BoundedTrue A) ∨
    ∃ B < A, A = ^∃ B ∧ ∃ m < K, threePow (m + 1) < K ∧ BoundedTrue (allInstance A m)

/-- Some formula of `Γ` is true with bound `K`.
- [Fre15, Definition 3.2] -/
def IsTrueAt (K Γ : V) : Prop := ∃ A ∈ Γ, IsTrueFormulaAt K A

instance IsSigma1Formula.definable : 𝚫ᴬ₁-Predicate (IsSigma1Formula : V → Prop) := by
  unfold IsSigma1Formula
  definability

instance IsSigma1Sequent.definable : 𝚫ᴬ₁-Predicate (IsSigma1Sequent : V → Prop) := by
  unfold IsSigma1Sequent
  definability

instance IsTrueFormulaAt.definable : 𝚫ᴬ₁-Relation (IsTrueFormulaAt : V → V → Prop) := by
  unfold IsTrueFormulaAt
  definability

instance IsTrueAt.definable : 𝚫ᴬ₁-Relation (IsTrueAt : V → V → Prop) := by
  unfold IsTrueAt
  definability

lemma IsTrueFormulaAt.mono (h : IsTrueFormulaAt K A) (hK : K ≤ K') : IsTrueFormulaAt K' A := by
  rcases h with (⟨n, hn, rfl, h⟩ | h | ⟨B, hB, rfl, m, hm, h, hb⟩)
  · exact Or.inl ⟨n, hn, rfl, lt_of_lt_of_le h hK⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨B, hB, rfl, m, lt_of_lt_of_le hm hK, lt_of_lt_of_le h hK, hb⟩)

/-- Truth with a bound is monotone in the bound and in the sequent.
- [Fre15, Lemma 3.3] -/
lemma IsTrueAt.mono (h : IsTrueAt K Γ) (hK : K ≤ K') (hΓ : Γ ⊆ Δ) : IsTrueAt K' Δ := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hΓ hA, h.mono hK⟩

lemma not_isTrueFormulaAt_natNotMem (K n : V) : ¬IsTrueFormulaAt K (natNotMem n) := by
  rintro (⟨m, -, e, -⟩ | ⟨-, h⟩ | ⟨B, -, e, -⟩)
  · exact natNotMem_ne_natMem e
  · exact natNotMem_not_isUFormula n h.dom.2
  · exact (exs_ne_natMem B n).2 e.symm

lemma isTrueFormulaAt_natMem_iff : IsTrueFormulaAt K (natMem n) ↔ threePow (n + 1) < K := by
  constructor
  · rintro (⟨m, -, e, h⟩ | ⟨-, h⟩ | ⟨B, -, e, -⟩)
    · rwa [natMem_inj.mp e]
    · exact absurd h.dom.2 (natMem_not_isUFormula n)
    · exact absurd e.symm (exs_ne_natMem B n).1
  · intro h
    exact Or.inl ⟨n, lt_natMem n, rfl, h⟩

lemma isTrueFormulaAt_of_isBounded (hA : IsBounded A) (hn : ∀ n, A ≠ natMem n) :
    IsTrueFormulaAt K A ↔ BoundedTrue A ∨
      ∃ B < A, A = ^∃ B ∧ ∃ m < K, threePow (m + 1) < K ∧ BoundedTrue (allInstance A m) := by
  constructor
  · rintro (⟨n, -, e, -⟩ | ⟨-, h⟩ | h)
    · exact absurd e (hn n)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl ⟨hA, h⟩)
    · exact Or.inr (Or.inr h)

lemma IsTrueAt.of_subset_insert (h : IsTrueAt K Γ) (hΓ : Γ ⊆ insert A Δ) :
    IsTrueFormulaAt K A ∨ IsTrueAt K Δ := by
  obtain ⟨C, hC, h⟩ := h
  rcases mem_bitInsert_iff.mp (hΓ hC) with (rfl | hC)
  · exact Or.inl h
  · exact Or.inr ⟨C, hC, h⟩

/-! ## `𝚺ᴬ₁` formulas -/

lemma IsBounded.ne_natMem (h : IsBounded A) (n : V) : A ≠ natMem n ∧ A ≠ natNotMem n := by
  rcases h.case with (rfl | rfl | ⟨k, r, v, rfl⟩ | ⟨k, r, v, rfl⟩ | ⟨p, q, -, -, rfl⟩ |
    ⟨p, q, -, -, rfl⟩ | ⟨u, q, -, -, rfl⟩ | ⟨u, q, -, -, rfl⟩) <;>
    exact ⟨pair_add_one_ne_adjoin (by norm_num), pair_add_one_ne_adjoin (by norm_num)⟩

lemma IsSequentFormula.isSentence_of_isBounded (h : IsSequentFormula A) (hb : IsBounded A) :
    (ℒₒᵣ).IsSentence A ∧ nf A = A := by
  rcases h with (h | ⟨n, -, rfl | rfl⟩)
  · exact h
  · exact absurd rfl (IsBounded.ne_natMem hb n).1
  · exact absurd rfl (IsBounded.ne_natMem hb n).2

lemma IsSigma1Formula.of_isBounded (h : IsSequentFormula A) (hb : IsBounded A) :
    IsSigma1Formula A :=
  ⟨h, Or.inr (Or.inl hb)⟩

@[simp]
lemma isSigma1Formula_natMem (n : V) : IsSigma1Formula (natMem n) :=
  ⟨isSequentFormula_natMem n, Or.inl ⟨n, lt_natMem n, Or.inl rfl⟩⟩

@[simp]
lemma isSigma1Formula_natNotMem (n : V) : IsSigma1Formula (natNotMem n) :=
  ⟨isSequentFormula_natNotMem n, Or.inl ⟨n, lt_natNotMem n, Or.inr rfl⟩⟩

lemma IsSigma1Sequent.of_subset_insert (hΔ : IsSigma1Sequent Δ) (hA : IsSigma1Formula A)
    (h : Γ ⊆ insert A Δ) : IsSigma1Sequent Γ := by
  intro C hC
  rcases mem_bitInsert_iff.mp (h hC) with (rfl | hC)
  · exact hA
  · exact hΔ C hC

/-- The matrix of an existential `𝚺ᴬ₁` formula is a bounded formula with one free variable. -/
lemma IsSigma1Formula.of_exs (h : IsSigma1Formula (^∃ B)) :
    (ℒₒᵣ).IsSentence (^∃ B) ∧ (ℒₒᵣ).IsSemisentence 1 B ∧ IsBounded B := by
  obtain ⟨hs, hc⟩ := h
  have hsent : (ℒₒᵣ).IsSentence (^∃ B) := by
    rcases hs with (hs | ⟨n, -, e | e⟩)
    · exact hs.1
    · exact absurd e (exs_ne_natMem B n).1
    · exact absurd e (exs_ne_natMem B n).2
  use hsent, by simpa using Language.IsSemisentence.exs_iff.mp hsent
  rcases hc with (⟨n, -, e | e⟩ | hb | ⟨B', -, e, hb⟩)
  · exact absurd e (exs_ne_natMem B n).1
  · exact absurd e (exs_ne_natMem B n).2
  · obtain ⟨_, q, ⟨u, -, rfl⟩, hq, he⟩ := IsBounded.of_ex hb
    rw [he, IsBounded.and_iff]
    exact ⟨by simp [Arithmetic.qqLT], hq⟩
  · obtain rfl : B = B' := by simpa [qqExs] using e
    exact hb

lemma isBounded_allInstance (hB : (ℒₒᵣ).IsSemisentence 1 B) (hb : IsBounded B) (m : V) :
    IsBounded (allInstance (^∃ B) m) := by
  rw [allInstance, sndIdx_qqExs]
  apply IsBounded.nf (hB.substs1_numeral m).isSemiformula.isUFormula
  exact IsBounded.subst (m := 0) (by simp) hB.isSemiformula hb

lemma isSigma1Formula_allInstance (hB : (ℒₒᵣ).IsSemisentence 1 B) (hb : IsBounded B) (m : V) :
    IsSigma1Formula (allInstance (^∃ B) m) := by
  apply IsSigma1Formula.of_isBounded _ (isBounded_allInstance hB hb m)
  rw [allInstance, sndIdx_qqExs]
  exact isSequentFormula_nf (hB.substs1_numeral m)

lemma isBounded_complement (h : IsSequentFormula A) (hb : IsBounded A) :
    IsBounded (complement A) := by
  have hu := (h.isSentence_of_isBounded hb).1.isSemiformula.isUFormula
  rw [complement_of_isUFormula hu]
  exact hb.neg hu

lemma isSigma1Formula_complement (h : IsSequentFormula A) (hb : IsBounded A) :
    IsSigma1Formula (complement A) :=
  IsSigma1Formula.of_isBounded h.complement (isBounded_complement h hb)

lemma boundedTrue_complement_iff (h : IsSequentFormula A) (hb : IsBounded A) :
    BoundedTrue (complement A) ↔ ¬BoundedTrue A := by
  have hu := (h.isSentence_of_isBounded hb).1.isSemiformula.isUFormula
  rw [complement_of_isUFormula hu]
  exact BoundedSatisfied.neg_iff hb hu

lemma IsSigma1Sequent.of_subset (hΔ : IsSigma1Sequent Δ) (h : Γ ⊆ Δ) : IsSigma1Sequent Γ := by
  intro C hC
  exact hΔ C (h hC)

lemma IsSigma1Sequent.insert (hA : IsSigma1Formula A) (hΔ : IsSigma1Sequent Δ) :
    IsSigma1Sequent (insert A Δ) := by
  intro C hC
  rcases mem_bitInsert_iff.mp hC with (rfl | hC)
  · exact hA
  · exact hΔ C hC

private lemma pair_add_one_ne {a b x y : V} (h : a ≠ b) : ⟪a, x⟫ + 1 ≠ ⟪b, y⟫ + 1 := by
  rw [← adjoin_def, ← adjoin_def]
  intro e
  exact h ((adjoin_inj _ _ _ _).mp e).1

private lemma IsSigma1Formula.isBounded_of_tag (h : IsSigma1Formula A) (hA : ∃ t x, A = ⟪t, x⟫ + 1 ∧
    t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 9) : IsBounded A := by
  obtain ⟨t, x, rfl, h₇, h₈, h₉⟩ := hA
  rcases h.2 with (⟨n, -, e | e⟩ | hb | ⟨B, -, e, -⟩)
  · exact absurd e (pair_add_one_ne_adjoin h₈)
  · exact absurd e (pair_add_one_ne_adjoin h₉)
  · exact hb
  · exact absurd e (pair_add_one_ne h₇)

lemma IsSigma1Formula.isBounded_or (h : IsSigma1Formula (A₀ ^⋎ A₁)) : IsBounded (A₀ ^⋎ A₁) :=
  h.isBounded_of_tag ⟨5, ⟪A₀, A₁⟫, rfl, by norm_num, by norm_num, by norm_num⟩

lemma IsSigma1Formula.isBounded_and (h : IsSigma1Formula (A₀ ^⋏ A₁)) : IsBounded (A₀ ^⋏ A₁) :=
  h.isBounded_of_tag ⟨4, ⟪A₀, A₁⟫, rfl, by norm_num, by norm_num, by norm_num⟩

lemma IsSigma1Formula.parts_or (h : IsSigma1Formula (A₀ ^⋎ A₁)) :
    (IsSequentFormula A₀ ∧ IsBounded A₀) ∧ (IsSequentFormula A₁ ∧ IsBounded A₁) ∧
      (BoundedTrue (A₀ ^⋎ A₁) ↔ BoundedTrue A₀ ∨ BoundedTrue A₁) := by
  have hb := h.isBounded_or
  obtain ⟨hs, hnf⟩ := h.1.isSentence_of_isBounded hb
  obtain ⟨hs₀, hs₁⟩ := Language.IsSemisentence.or_iff.mp hs
  rw [nf_or hs₀.isSemiformula.isUFormula hs₁.isSemiformula.isUFormula, qqOr_inj] at hnf
  obtain ⟨hb₀, hb₁⟩ := IsBounded.or_iff.mp hb
  exact ⟨⟨Or.inl ⟨hs₀, hnf.1⟩, hb₀⟩, ⟨Or.inl ⟨hs₁, hnf.2⟩, hb₁⟩,
    BoundedSatisfied.or_iff hb₀ hs₀.isSemiformula.isUFormula hb₁ hs₁.isSemiformula.isUFormula⟩

lemma IsSigma1Formula.parts_and (h : IsSigma1Formula (A₀ ^⋏ A₁)) :
    (IsSequentFormula A₀ ∧ IsBounded A₀) ∧ (IsSequentFormula A₁ ∧ IsBounded A₁) ∧
      (BoundedTrue (A₀ ^⋏ A₁) ↔ BoundedTrue A₀ ∧ BoundedTrue A₁) := by
  have hb := h.isBounded_and
  obtain ⟨hs, hnf⟩ := h.1.isSentence_of_isBounded hb
  obtain ⟨hs₀, hs₁⟩ := Language.IsSemisentence.and_iff.mp hs
  rw [nf_and hs₀.isSemiformula.isUFormula hs₁.isSemiformula.isUFormula, qqAnd_inj] at hnf
  obtain ⟨hb₀, hb₁⟩ := IsBounded.and_iff.mp hb
  exact ⟨⟨Or.inl ⟨hs₀, hnf.1⟩, hb₀⟩, ⟨Or.inl ⟨hs₁, hnf.2⟩, hb₁⟩, BoundedSatisfied.and_iff⟩

lemma IsSigma1Formula.isBounded_all (h : IsSigma1Formula (^∀ B)) : IsBounded (^∀ B) :=
  h.isBounded_of_tag ⟨6, B, rfl, by norm_num, by norm_num, by norm_num⟩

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
  have hBb : IsBounded B := by
    obtain ⟨_, q, ⟨t, -, rfl⟩, hq, he⟩ := IsBounded.of_ex hb
    rw [he, IsBounded.and_iff]
    exact ⟨by simp [Arithmetic.qqLT], hq⟩
  have hiu : IsUFormula ℒₒᵣ (allInstance (^∃ B) m) := by
    rw [allInstance, sndIdx_qqExs]
    exact (hB.substs1_numeral m).nf.isSemiformula.isUFormula
  rw [← complement_allInstance_exs hB.isSemiformula, complement_of_isUFormula hiu, BoundedTrue,
    BoundedSatisfied.neg_iff (isBounded_allInstance hB hBb m) hiu] at hi
  exact hi

lemma not_isTrueFormulaAt_of_isBounded (hs : IsSequentFormula A) (hb : IsBounded A)
    (hf : ¬BoundedTrue A) (K : V) : ¬IsTrueFormulaAt K A := by
  rintro (⟨n, -, rfl, -⟩ | ⟨-, ht⟩ | ⟨B, -, rfl, m, -, -, ht⟩)
  · exact (IsBounded.ne_natMem hb n).1 rfl
  · exact hf ht
  · exact not_boundedTrue_allInstance_exs (hs.isSentence_of_isBounded hb).1 hb hf m ht

/-! ## Bad pairs -/

namespace PreProof

variable {p q z X k : V}

/-- `(p, K)` is a bad pair: `p` is a proper pre-proof of cut rank at most `1` whose end-sequent is a
`𝚺ᴬ₁` sequent not true with bound
`K = F_(ordinalTag p) (threePow (natBound (endSequent p) + 1))`.
- [Fre15, Definition 3.4] -/
def IsBadPair (p K : V) : Prop :=
  IsProper p ∧ cutRank p ≤ 1 ∧ IsSigma1Sequent (endSequent p) ∧
    FastGrowing (ordinalTag p) (threePow (natBound (endSequent p) + 1)) K ∧
    ¬IsTrueAt K (endSequent p)

instance IsBadPair.definable : 𝚺ᴬ₁-Relation (IsBadPair : V → V → Prop) := by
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

private lemma exists_bound (h : IsBadPair p K) (hr : lastRule p ≠ RuleTag.axiomLeaf) (n : V) :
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
    (hq : IsProper q) (hqc : cutRank q ≤ 1) (hqs : IsSigma1Sequent (endSequent q))
    (hqz : threePow (natBound (endSequent q) + 1) ≤ z)
    (hF : ∀ K' < K, (natBound (endSequent q) ≤ natBound (endSequent p) → K' ≤ z) →
      ¬IsTrueAt K' (endSequent q)) :
    ∃ q, ∃ K' < K, IsBadPair q K' := by
  obtain ⟨K', hK', hq', hz⟩ := hzk _ hqz
  use q, K', hK', hq, hqc, hqs, hq'
  apply hF K' hK'
  intro hn
  exact hz (threePow_le_threePow (add_le_add_left hn 1))

private lemma exists_isBadPair_of_subset_insert (h : IsBadPair p K)
    (hzk : ∀ k ≤ z, ∃ K' < K, FastGrowing (ordinalTag q) k K' ∧
      (k ≤ threePow (natBound (endSequent p) + 1) → K' ≤ z))
    (hbz : threePow (natBound (endSequent p) + 1) ≤ z)
    (hq : IsProper q) (hqc : cutRank q ≤ 1) (hE : endSequent q ⊆ insert X (endSequent p))
    (hXs : IsSigma1Formula X) (hXn : ∀ n, X ≠ natNotMem n)
    (hXF : ∀ K' ≤ z, ¬IsTrueFormulaAt K' X) :
    ∃ q, ∃ K' < K, IsBadPair q K' := by
  have hnb : natBound (endSequent q) ≤ natBound (endSequent p) :=
    (natBound_mono hE).trans (natBound_insert_of_ne hXn _).le
  apply exists_isBadPair hzk hq hqc (h.2.2.1.of_subset_insert hXs hE)
    ((threePow_le_threePow (add_le_add_left hnb 1)).trans hbz)
  intro K' hK' hz ht
  rcases ht.of_subset_insert hE with (ht | ht)
  · exact hXF K' (hz hnb) ht
  · exact h.2.2.2.2 (ht.mono hK'.le (by intro _ h; exact h))

private lemma exists_isBadPair_of_isBounded (h : IsBadPair p K)
    (hzk : ∀ k ≤ z, ∃ K' < K, FastGrowing (ordinalTag q) k K' ∧
      (k ≤ threePow (natBound (endSequent p) + 1) → K' ≤ z))
    (hbz : threePow (natBound (endSequent p) + 1) ≤ z)
    (hq : IsProper q) (hqc : cutRank q ≤ 1) (hE : endSequent q ⊆ insert X (endSequent p))
    (hXs : IsSequentFormula X) (hXb : IsBounded X) (hXf : ¬BoundedTrue X) :
    ∃ q, ∃ K' < K, IsBadPair q K' := by
  apply exists_isBadPair_of_subset_insert h hzk hbz hq hqc hE (.of_isBounded hXs hXb)
  · intro n
    exact (IsBounded.ne_natMem hXb n).2
  · intro K' _
    exact not_isTrueFormulaAt_of_isBounded hXs hXb hXf K'

lemma IsBadPair.not_boundedTrue (h : IsBadPair p K) (hA : A ∈ endSequent p) (hb : IsBounded A) :
    ¬BoundedTrue A := by
  intro ht
  exact h.2.2.2.2 ⟨A, hA, Or.inr (Or.inl ⟨hb, ht⟩)⟩

private lemma IsBadPair.false_of_axiomLeaf (h : IsBadPair p K)
    (hr : lastRule p = RuleTag.axiomLeaf) : False := by
  obtain ⟨hp, -, -, hK, hF⟩ := h
  obtain ⟨-, -, -, hs, he⟩ := hp.isProper_premise_and_isLocallyCorrectAt 0
  have hk := one_le_natBound (endSequent p)
  set k := natBound (endSequent p)
  have hK' : ∀ j ≤ k * k + k + 1, threePow (j + 1) < K := by
    intro j hj
    exact FastGrowing.threePow_lt hp.nf_ordinalTag (hs.1 hr) hk hK hj
  have hkk : k ≤ k * k := le_mul_of_one_le_left zero_le hk
  apply hF
  rcases he.1 hr with (⟨A, hA, hb, ht⟩ | ⟨m, hm, hA⟩ | ⟨m, -, n, -, hm, hn, hA⟩)
  · exact ⟨A, hA, Or.inr (Or.inl ⟨hb, ht⟩)⟩
  · exact ⟨_, hA, isTrueFormulaAt_natMem_iff.mpr (hK' m (hm.trans (le_add_self.trans le_self_add)))⟩
  · have hm' := le_natBound hm
    have hn' := le_natBound hn
    rcases hA with (hA | hA | hA)
    · exact ⟨_, hA, isTrueFormulaAt_natMem_iff.mpr
        (hK' _ (add_le_add_left (hn'.trans le_add_self) 1))⟩
    · exact ⟨_, hA, isTrueFormulaAt_natMem_iff.mpr
        (hK' _ ((add_le_add (hm'.trans hkk) hn').trans le_self_add))⟩
    · exact ⟨_, hA, isTrueFormulaAt_natMem_iff.mpr
        (hK' _ ((mul_le_mul hm' hn' zero_le zero_le).trans (le_self_add.trans le_self_add)))⟩

private lemma IsBadPair.exists_of_accumulation (h : IsBadPair p K)
    (hr : lastRule p = RuleTag.accumulation n) : ∃ q, ∃ K' < K, IsBadPair q K' := by
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.accumulation, RuleTag.axiomLeaf]
  obtain ⟨z, -, hbz, hzk⟩ := exists_bound h hr₀ n
  obtain ⟨hq, hc, -, -, he⟩ := h.1.isProper_premise_and_isLocallyCorrectAt n
  have hE := he.2.1 hr
  apply exists_isBadPair hzk hq (hc.2.trans h.2.1) (h.2.2.1.of_subset hE)
    ((threePow_le_threePow (add_le_add_left (natBound_mono hE) 1)).trans hbz)
  intro K' hK' _ ht
  exact h.2.2.2.2 (ht.mono hK'.le hE)

private lemma IsBadPair.exists_of_disjunction (h : IsBadPair p K)
    (hr : lastRule p = RuleTag.disjunction A) : ∃ q, ∃ K' < K, IsBadPair q K' := by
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
  · exact not_isTrueFormulaAt_of_isBounded hs₀ hb₀ hf.1 K' ht
  rcases ht.of_subset_insert (by intro _ h; exact h) with (ht | ht)
  · exact not_isTrueFormulaAt_of_isBounded hs₁ hb₁ hf.2 K' ht
  · exact h.2.2.2.2 (ht.mono hK'.le (by intro _ h; exact h))

private lemma IsBadPair.exists_of_conjunction (h : IsBadPair p K)
    (hr : lastRule p = RuleTag.conjunction A) : ∃ q, ∃ K' < K, IsBadPair q K' := by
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

private lemma IsBadPair.false_of_universal (h : IsBadPair p K)
    (hr : lastRule p = RuleTag.universal A) : False := by
  have he := (h.1.isProper_premise_and_isLocallyCorrectAt 0).2.2.2.2
  obtain ⟨⟨B, -, rfl⟩, hnb, hA, -⟩ :=
    he.2.2.2.2.2.2 _ (by rw [hr, RuleTag.universal]; exact lt_adjoin' _ _) hr
  exact hnb (h.2.2.1 _ hA).isBounded_all

private lemma IsBadPair.exists_of_existential (h : IsBadPair p K)
    (hr : lastRule p = RuleTag.existential m A) : ∃ q, ∃ K' < K, IsBadPair q K' := by
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.existential, RuleTag.axiomLeaf]
  obtain ⟨z, hzK, hbz, hzk⟩ := exists_bound h hr₀ 0
  obtain ⟨hq₀, hc₀, -, hs₀, he⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 0
  obtain ⟨⟨B, -, rfl⟩, hA, hE₀, hE₁⟩ := he.of_existential hr
  obtain ⟨-, hB, hb⟩ := (h.2.2.1 _ hA).of_exs
  by_cases hm : threePow (m + 1) < z
  · obtain ⟨hq₁, hc₁, -, hs₁, -⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 1
    have h01 : ordinalTag (premise p 1) = ordinalTag (premise p 0) :=
      hs₁.ordinalTag_premise_eq hs₀ hq₁.nf_ordinalTag hq₀.nf_ordinalTag
    rw [← h01] at hzk
    apply exists_isBadPair_of_isBounded h hzk hbz hq₁ (hc₁.2.trans h.2.1) hE₁
      (isSigma1Formula_allInstance hB hb m).1 (isBounded_allInstance hB hb m)
    intro ht
    have hmz : m < z := (lt_add_one m).trans ((lt_threePow (m + 1)).trans hm)
    exact h.2.2.2.2 ⟨_, hA, Or.inr (Or.inr ⟨B, by simp, rfl, m, hmz.trans hzK, hm.trans hzK, ht⟩)⟩
  · apply exists_isBadPair_of_subset_insert h hzk hbz hq₀ (hc₀.2.trans h.2.1) hE₀
      (isSigma1Formula_natMem m)
    · intro n e
      exact natMem_ne_natNotMem e
    · intro K' hK' ht
      exact hm ((isTrueFormulaAt_natMem_iff.mp ht).trans_le hK')

private lemma IsBadPair.exists_of_cut (h : IsBadPair p K) (hr : lastRule p = RuleTag.cut k A) :
    ∃ q, ∃ K' < K, IsBadPair q K' := by
  have hr₀ : lastRule p ≠ RuleTag.axiomLeaf := by
    simp [hr, RuleTag.cut, RuleTag.axiomLeaf]
  obtain ⟨z, -, hbz, hzk⟩ := exists_bound h hr₀ 0
  obtain ⟨hq₀, hc₀, -, hs₀, he⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 0
  obtain ⟨hq₁, hc₁, -, hs₁, -⟩ := h.1.isProper_premise_and_isLocallyCorrectAt 1
  have hzk₁ : ∀ k ≤ z, ∃ K' < K, FastGrowing (ordinalTag (premise p 1)) k K' ∧
      (k ≤ threePow (natBound (endSequent p) + 1) → K' ≤ z) := by
    rw [hs₁.ordinalTag_premise_eq hs₀ hq₁.nf_ordinalTag hq₀.nf_ordinalTag]
    exact hzk
  have hk : k ≤ 1 := by
    have := hc₀.1.trans h.2.1
    rwa [hr, RuleTag.cutRank_cut] at this
  have hc₀' := hc₀.2.trans h.2.1
  have hc₁' := hc₁.2.trans h.2.1
  obtain ⟨hA, hkA, hE₀, hE₁⟩ := he.of_cut hr
  by_cases h1k : 1 ≤ k
  · obtain ⟨⟨B, -, rfl⟩, hnb⟩ := hkA h1k
    have hs : (ℒₒᵣ).IsSentence (^∃ B) := by
      rcases hA.1 with (hs | ⟨n, -, e | e⟩)
      · exact hs.1
      · exact absurd e (exs_ne_natMem B n).1
      · exact absurd e (exs_ne_natMem B n).2
    have hB : (ℒₒᵣ).IsSemisentence 1 B := by simpa using Language.IsSemisentence.exs_iff.mp hs
    have hBu := hB.isSemiformula.isUFormula
    have hBb : IsBounded B := by
      rcases hA.2 with (⟨i, hi, hiA⟩ | ⟨n, -, e⟩)
      · rcases zero_or_succ i with (rfl | ⟨j, rfl⟩)
        · exact absurd (isSigmaPrenex_zero_iff.mp hiA) hnb
        obtain rfl : j = 0 := by simpa using hi.trans hk
        obtain ⟨q, e, hq⟩ := isSigmaPrenex_succ_iff.mp hiA
        obtain rfl : B = q := by simpa [qqExs] using e
        have := (isSigmaPrenex_zero_iff.mp hq).neg hBu.neg
        rwa [IsUFormula.neg_neg hBu] at this
      · exact absurd e (exs_ne_natMem B n).1
    have hAs : IsSigma1Formula (^∃ B) := ⟨hA.1, Or.inr (Or.inr ⟨B, by simp, rfl, hBb⟩)⟩
    rw [complement_exs hBu] at hE₀
    by_cases hm : ∃ m, threePow (m + 1) < z ∧ BoundedTrue (allInstance (^∃ B) m)
    · obtain ⟨m, hm, ht⟩ := hm
      have hIs := (isSigma1Formula_allInstance hB hBb m).1
      have hIb := isBounded_allInstance hB hBb m
      have hR : bitRemove (^∀ neg ℒₒᵣ B) (endSequent (premise p 0)) ⊆ endSequent p := by
        intro x hx
        obtain ⟨hne, hx⟩ := mem_bitRemove_iff.mp hx
        rcases mem_bitInsert_iff.mp (hE₀ hx) with (e | hx)
        · exact absurd e hne
        · exact hx
      have hEq : endSequent (inversionAll (^∀ neg ℒₒᵣ B) m (premise p 0)) =
          insert (natNotMem m) (insert (complement (allInstance (^∃ B) m))
            (bitRemove (^∀ neg ℒₒᵣ B) (endSequent (premise p 0)))) := by
        rw [endSequent_inversionAll, complement_allInstance_exs hB.isSemiformula]
      have hnbq : natBound (endSequent (inversionAll (^∀ neg ℒₒᵣ B) m (premise p 0))) ≤
          max m (natBound (endSequent p)) := by
        rw [hEq, natBound_insert_natNotMem, natBound_insert_of_ne]
        · exact max_le_max le_rfl (natBound_mono hR)
        · intro n
          exact (IsBounded.ne_natMem (isBounded_complement hIs hIb) n).2
      have hns : (ℒₒᵣ).IsSentence (^∀ neg ℒₒᵣ B) := by
        rw [← neg_ex hBu]
        exact Language.IsSemisentence.neg_iff.mpr hs
      apply exists_isBadPair (q := inversionAll (^∀ neg ℒₒᵣ B) m (premise p 0))
        (by rw [ordinalTag_inversionAll]; exact hzk)
        (isProper_inversionAll.mpr ⟨hns, ⟨neg ℒₒᵣ B, by simp, rfl⟩, hq₀⟩)
        (by rw [cutRank_inversionAll]; exact hc₀')
      · rw [hEq]
        exact (h.2.2.1.of_subset hR).insert (isSigma1Formula_complement hIs hIb)
          |>.insert (isSigma1Formula_natNotMem m)
      · rcases le_max_iff.mp hnbq with (h' | h')
        · exact (threePow_le_threePow (add_le_add_left h' 1)).trans hm.le
        · exact (threePow_le_threePow (add_le_add_left h' 1)).trans hbz
      · intro K' hK' _ ht'
        rw [hEq] at ht'
        rcases ht'.of_subset_insert (by intro _ h; exact h) with (ht' | ht')
        · exact not_isTrueFormulaAt_natNotMem K' m ht'
        rcases ht'.of_subset_insert (by intro _ h; exact h) with (ht' | ht')
        · apply not_isTrueFormulaAt_of_isBounded hIs.complement (isBounded_complement hIs hIb) _
            K' ht'
          rw [boundedTrue_complement_iff hIs hIb]
          exact not_not_intro ht
        · exact h.2.2.2.2 (ht'.mono hK'.le hR)
    · apply exists_isBadPair_of_subset_insert h hzk₁ hbz hq₁ hc₁' hE₁ hAs
      · intro n
        exact (exs_ne_natMem B n).2
      · intro K' hK' ht
        rcases ht with (⟨n, -, e, -⟩ | ⟨hb', -⟩ | ⟨B', -, -, m, -, hm', ht⟩)
        · exact (exs_ne_natMem B n).1 e
        · exact hnb hb'
        · exact hm ⟨m, hm'.trans_le hK', ht⟩
  · rcases hA.2 with (⟨i, hi, hiA⟩ | ⟨n, -, rfl⟩)
    · obtain rfl : i = 0 := by
        rcases zero_or_succ i with (rfl | ⟨j, rfl⟩)
        · rfl
        · exact absurd (le_add_self.trans hi) h1k
      have hb := isSigmaPrenex_zero_iff.mp hiA
      by_cases ht : BoundedTrue A
      · apply exists_isBadPair_of_isBounded h hzk hbz hq₀ hc₀' hE₀ hA.1.complement
          (isBounded_complement hA.1 hb)
        rw [boundedTrue_complement_iff hA.1 hb]
        exact not_not_intro ht
      · exact exists_isBadPair_of_isBounded h hzk₁ hbz hq₁ hc₁' hE₁ hA.1 hb ht
    · rw [complement_natMem] at hE₀
      by_cases hn : threePow (n + 1) < z
      · have hnb : natBound (endSequent (premise p 0)) ≤ max n (natBound (endSequent p)) := by
          rw [← natBound_insert_natNotMem]
          exact natBound_mono hE₀
        apply exists_isBadPair hzk hq₀ hc₀'
          (h.2.2.1.of_subset_insert (isSigma1Formula_natNotMem n) hE₀)
        · rcases le_max_iff.mp hnb with (h' | h')
          · exact (threePow_le_threePow (add_le_add_left h' 1)).trans hn.le
          · exact (threePow_le_threePow (add_le_add_left h' 1)).trans hbz
        · intro K' hK' _ ht
          rcases ht.of_subset_insert hE₀ with (ht | ht)
          · exact not_isTrueFormulaAt_natNotMem K' n ht
          · exact h.2.2.2.2 (ht.mono hK'.le (by intro _ h; exact h))
      · apply exists_isBadPair_of_subset_insert h hzk₁ hbz hq₁ hc₁' hE₁ (isSigma1Formula_natMem n)
        · intro n' e
          exact natMem_ne_natNotMem e
        · intro K' hK' ht
          exact hn ((isTrueFormulaAt_natMem_iff.mp ht).trans_le hK')

/-- Every bad pair `(p, K)` yields a bad pair `(q, K')` with `K' < K`.
- [Fre15, Proposition 3.10] -/
lemma IsBadPair.exists_lt (h : IsBadPair p K) : ∃ q, ∃ K' < K, IsBadPair q K' := by
  rcases h.1.lastRule_cases with
    (hr | ⟨n, hr⟩ | ⟨A, hr⟩ | ⟨A, hr⟩ | ⟨k, A, hr⟩ | ⟨m, A, hr⟩ | ⟨A, hr⟩)
  · exact (h.false_of_axiomLeaf hr).elim
  · exact h.exists_of_accumulation hr
  · exact h.exists_of_disjunction hr
  · exact h.exists_of_conjunction hr
  · exact h.exists_of_cut hr
  · exact h.exists_of_existential hr
  · exact (h.false_of_universal hr).elim

/-- There is no bad pair.
- [Fre15, Corollary 3.11] -/
lemma not_isBadPair (p K : V) : ¬IsBadPair p K := by
  revert p
  induction K using ISigma1.pi1_order_induction
  · definability
  case ind K ih =>
    intro p h
    obtain ⟨q, K', hK', hq⟩ := h.exists_lt
    exact ih K' hK' q hq

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
