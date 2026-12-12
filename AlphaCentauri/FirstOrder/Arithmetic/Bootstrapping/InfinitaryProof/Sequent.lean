module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Normalization

/-!
# Sequents of the infinitary proof system `Z∞`

A sequent of `Z∞` is a finite set of normalized sentences and of the special formulas `n ∈ N` and
`n ∉ N`.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {Γ Δ k m n p : V}

/-! ## Special formulas -/

/-- The special formula `n ∈ N`.
- [Fre15, §2] -/
noncomputable def natMem (n : V) : V := 8 ∷ n

/-- The special formula `n ∉ N`.
- [Fre15, §2] -/
noncomputable def natNotMem (n : V) : V := 9 ∷ n

@[simp]
lemma natMem_inj : natMem m = natMem n ↔ m = n := by simp [natMem]

@[simp]
lemma natNotMem_inj : natNotMem m = natNotMem n ↔ m = n := by simp [natNotMem]

@[simp]
lemma natMem_ne_natNotMem : natMem m ≠ natNotMem n := by simp [natMem, natNotMem]

@[simp]
lemma natNotMem_ne_natMem : natNotMem m ≠ natMem n := by simp [natMem, natNotMem]

@[simp]
lemma lt_natMem (n : V) : n < natMem n := lt_adjoin' 8 n

@[simp]
lemma lt_natNotMem (n : V) : n < natNotMem n := lt_adjoin' 9 n

def _root_.FFL.FirstOrder.Arithmetic.natMemDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “y n. !adjoinDef y 8 n”

def _root_.FFL.FirstOrder.Arithmetic.natNotMemDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “y n. !adjoinDef y 9 n”

instance natMem.defined : 𝚺ᴬ₀-Function₁ (natMem : V → V) via natMemDef :=
  .mk fun v ↦ by simp [natMemDef, natMem, numeral_eq_natCast]

instance natMem.definable : 𝚺ᴬ₀-Function₁ (natMem : V → V) := natMem.defined.to_definable

instance natMem.definable' {Γ : SigmaPiDelta} {m : ℕ} : Γᴬ_[m]-Function₁ (natMem : V → V) :=
  natMem.definable.of_zero

instance natNotMem.defined : 𝚺ᴬ₀-Function₁ (natNotMem : V → V) via natNotMemDef :=
  .mk fun v ↦ by simp [natNotMemDef, natNotMem, numeral_eq_natCast]

instance natNotMem.definable : 𝚺ᴬ₀-Function₁ (natNotMem : V → V) := natNotMem.defined.to_definable

instance natNotMem.definable' {Γ : SigmaPiDelta} {m : ℕ} :
    Γᴬ_[m]-Function₁ (natNotMem : V → V) :=
  natNotMem.definable.of_zero

lemma fstIdx_lt_eight_of_isUFormula (hp : IsUFormula ℒₒᵣ p) : fstIdx p < 8 := by
  rcases hp.case with ⟨k, R, v, -, -, rfl⟩ | ⟨k, R, v, -, -, rfl⟩ | rfl | rfl |
    ⟨p, q, -, -, rfl⟩ | ⟨p, q, -, -, rfl⟩ | ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩ <;>
  simp only [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs, fstIdx,
    add_tsub_cancel_right, pi₁_pair] <;> norm_cast

lemma natMem_not_isUFormula (n : V) : ¬IsUFormula ℒₒᵣ (natMem n) := by
  intro h
  have := fstIdx_lt_eight_of_isUFormula h
  simp [natMem] at this

lemma natNotMem_not_isUFormula (n : V) : ¬IsUFormula ℒₒᵣ (natNotMem n) := by
  intro h
  have := fstIdx_lt_eight_of_isUFormula h
  simp only [natNotMem, fstIdx_adjoin] at this
  norm_cast at this

/-! ## Formulas and sequents -/

/-- `p` is a formula of `Z∞`: a normalized sentence or a special formula.
- [Fre15, §2] -/
def IsSequentFormula (p : V) : Prop :=
  ((ℒₒᵣ).IsSentence p ∧ nf p = p) ∨ ∃ n < p, p = natMem n ∨ p = natNotMem n

/-- `Γ` is a sequent of `Z∞`: a finite set of formulas of `Z∞`.
- [Fre15, §2] -/
def IsSequent (Γ : V) : Prop := ∀ p ∈ Γ, IsSequentFormula p

instance IsSequentFormula.definable : 𝚫ᴬ₁-Predicate (IsSequentFormula : V → Prop) := by
  unfold IsSequentFormula
  definability

instance IsSequent.definable : 𝚫ᴬ₁-Predicate (IsSequent : V → Prop) := by
  unfold IsSequent
  definability

@[simp]
lemma isSequentFormula_natMem (n : V) : IsSequentFormula (natMem n) := Or.inr ⟨n, by simp⟩

@[simp]
lemma isSequentFormula_natNotMem (n : V) : IsSequentFormula (natNotMem n) := Or.inr ⟨n, by simp⟩

lemma isSequentFormula_nf (hp : (ℒₒᵣ).IsSentence p) : IsSequentFormula (nf p) :=
  Or.inl ⟨hp.nf, nf_nf hp.isSemiformula.isUFormula⟩

@[simp]
lemma isSequent_empty : IsSequent (∅ : V) := by simp [IsSequent]

@[simp]
lemma isSequent_insert : IsSequent (insert p Γ) ↔ IsSequentFormula p ∧ IsSequent Γ := by
  simp [IsSequent]

@[simp]
lemma isSequent_singleton : IsSequent ({p} : V) ↔ IsSequentFormula p := by
  simp [IsSequent]

lemma IsSequent.union (hΓ : IsSequent Γ) (hΔ : IsSequent Δ) : IsSequent (Γ ∪ Δ) := by
  intro p hp
  rcases mem_cup_iff.mp hp with hp | hp
  · exact hΓ p hp
  · exact hΔ p hp

lemma IsSequent.of_subset (hΔ : IsSequent Δ) (h : Γ ⊆ Δ) : IsSequent Γ := by
  intro p hp
  exact hΔ p (h hp)

/-! ## The complement of a formula -/

/-- The complement of a formula of `Z∞`: the negation of a sentence, and the other special
formula of a special formula.
- [Fre15, §2] -/
noncomputable def complement (p : V) : V :=
  if fstIdx p = 8 then natNotMem (sndIdx p)
  else if fstIdx p = 9 then natMem (sndIdx p) else neg ℒₒᵣ p

noncomputable def _root_.FFL.FirstOrder.Arithmetic.complementDef : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “y p. ∃ i, !fstIdxDef i p ∧ ∃ j, !sndIdxDef j p ∧
    ((i = 8 ∧ !natNotMemDef y j) ∨ (i = 9 ∧ !natMemDef y j) ∨
      (i ≠ 8 ∧ i ≠ 9 ∧ !(negGraph ℒₒᵣ) y p))”

instance complement.defined : 𝚺ᴬ₁-Function₁ (complement : V → V) via complementDef :=
  .mk fun v ↦ by
    by_cases h₈ : fstIdx (v 1) = 8
    · simp [complementDef, complement, h₈, numeral_eq_natCast]
    · by_cases h₉ : fstIdx (v 1) = 9
      · simp [complementDef, complement, h₉, numeral_eq_natCast]
      · simp [complementDef, complement, h₈, h₉, numeral_eq_natCast]

instance complement.definable : 𝚺ᴬ₁-Function₁ (complement : V → V) :=
  complement.defined.to_definable

@[simp]
lemma complement_natMem (n : V) : complement (natMem n) = natNotMem n := by
  simp [complement, natMem]

@[simp]
lemma complement_natNotMem (n : V) : complement (natNotMem n) = natMem n := by
  simp [complement, natNotMem]

lemma complement_of_isUFormula (hp : IsUFormula ℒₒᵣ p) : complement p = neg ℒₒᵣ p := by
  have h := fstIdx_lt_eight_of_isUFormula hp
  have h₈ : fstIdx p ≠ 8 := ne_of_lt h
  have h₉ : fstIdx p ≠ 9 := ne_of_lt (h.trans (by norm_cast))
  simp [complement, h₈, h₉]

lemma IsSequentFormula.complement (hp : IsSequentFormula p) : IsSequentFormula (complement p) := by
  rcases hp with ⟨hs, hn⟩ | ⟨n, -, rfl | rfl⟩
  · rw [complement_of_isUFormula hs.isSemiformula.isUFormula]
    left
    use Language.IsSemisentence.neg_iff.mpr hs
    rw [nf_neg hs.isSemiformula.isUFormula, hn]
  · simp
  · simp

lemma IsSequentFormula.complement_complement (hp : IsSequentFormula p) :
    InfinitaryProof.complement (InfinitaryProof.complement p) = p := by
  rcases hp with ⟨hs, -⟩ | ⟨n, -, rfl | rfl⟩
  · have hu := hs.isSemiformula.isUFormula
    rw [complement_of_isUFormula hu, complement_of_isUFormula hu.neg, hu.neg_neg]
  · simp
  · simp

/-! ## The number `k(Γ)` -/

/-- `k` is the maximum of `1` and the numbers `n` such that `n ∉ N` is in `Γ`. -/
def IsNatBound (Γ k : V) : Prop :=
  1 ≤ k ∧ (∀ n, natNotMem n ∈ Γ → n ≤ k) ∧ (k = 1 ∨ natNotMem k ∈ Γ)

lemma IsNatBound.exists_unique (Γ : V) : ∃! k, IsNatBound Γ k := by
  have hP : 𝚺ᴬ₁-Predicate fun b : V ↦ 1 ≤ b ∧ ∀ n < Γ, natNotMem n ∈ Γ → n ≤ b := by
    definability
  obtain ⟨b, ⟨hb₁, hb⟩, hmin⟩ := LeastNumberOnHierarchy.least_number 𝚺 1 hP
    (x := Γ + 1) ⟨by simp, fun n hn _ ↦ (hn.trans (by simp)).le⟩
  have hb' (n : V) (h : natNotMem n ∈ Γ) : n ≤ b :=
    hb n ((lt_natNotMem n).trans (lt_of_mem h)) h
  have hleast (k : V) (hk₁ : 1 ≤ k) (hk : ∀ n, natNotMem n ∈ Γ → n ≤ k) : b ≤ k := by
    by_contra hlt
    exact hmin k (lt_of_not_ge hlt) ⟨hk₁, fun n _ h ↦ hk n h⟩
  have hb₃ : b = 1 ∨ natNotMem b ∈ Γ := by
    by_contra h
    simp only [not_or] at h
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, (sub_add_self_of_le hb₁).symm⟩
    have hc : 1 ≤ c := pos_iff_one_le.mp (pos_iff_ne_zero.mpr fun e ↦ h.1 (by simp [e]))
    have := hleast c hc fun n hn ↦
      lt_succ_iff_le.mp (lt_of_le_of_ne (hb' n hn) fun e ↦ h.2 (e ▸ hn))
    simp at this
  apply ExistsUnique.intro b ⟨hb₁, hb', hb₃⟩
  rintro k ⟨hk₁, hkΓ, hk'⟩
  apply le_antisymm ?_ (hleast k hk₁ hkΓ)
  rcases hk' with rfl | h
  · exact hb₁
  · exact hb' k h

/-- `k(Γ)`: the maximum of `1` and the numbers `n` such that `n ∉ N` is in `Γ`.
- [Fre15, §2] -/
noncomputable def natBound (Γ : V) : V := Classical.choose! (IsNatBound.exists_unique Γ)

lemma isNatBound_natBound (Γ : V) : IsNatBound Γ (natBound Γ) :=
  Classical.choose!_spec (IsNatBound.exists_unique Γ)

def _root_.FFL.FirstOrder.Arithmetic.natBoundDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “k Γ. 1 ≤ k ∧ (∀ c ∈' Γ, ∀ n < c, !natNotMemDef c n → n ≤ k) ∧
    (k = 1 ∨ ∃ c ∈' Γ, !natNotMemDef c k)”

instance natBound.defined : 𝚺ᴬ₀-Function₁ (natBound : V → V) via natBoundDef := .mk fun v ↦ by
  have hiff : IsNatBound (v 1) (v 0) ↔ 1 ≤ v 0 ∧
      (∀ c ∈ v 1, ∀ n < c, c = natNotMem n → n ≤ v 0) ∧ (v 0 = 1 ∨ natNotMem (v 0) ∈ v 1) := by
    unfold IsNatBound
    apply and_congr_right
    intro _
    apply and_congr_left
    intro _
    constructor
    · rintro h c hc n - rfl
      exact h n hc
    · intro h n hn
      exact h _ hn n (lt_natNotMem n) rfl
  have h : v 0 = natBound (v 1) ↔ IsNatBound (v 1) (v 0) :=
    Classical.choose!_eq_iff_right (IsNatBound.exists_unique (v 1))
  simp [natBoundDef, h, hiff, natNotMem]

instance natBound.definable : 𝚺ᴬ₀-Function₁ (natBound : V → V) := natBound.defined.to_definable

instance natBound.definable' {Γ : SigmaPiDelta} {m : ℕ} : Γᴬ_[m]-Function₁ (natBound : V → V) :=
  natBound.definable.of_zero

lemma one_le_natBound (Γ : V) : 1 ≤ natBound Γ := (isNatBound_natBound Γ).1

lemma le_natBound (h : natNotMem n ∈ Γ) : n ≤ natBound Γ := (isNatBound_natBound Γ).2.1 n h

lemma natBound_le_iff : natBound Γ ≤ k ↔ 1 ≤ k ∧ ∀ n, natNotMem n ∈ Γ → n ≤ k := by
  constructor
  · intro h
    exact ⟨(one_le_natBound Γ).trans h, fun n hn ↦ (le_natBound hn).trans h⟩
  · rintro ⟨hk₁, hk⟩
    rcases (isNatBound_natBound Γ).2.2 with h | h
    · rwa [h]
    · exact hk _ h

lemma natBound_mono (h : Γ ⊆ Δ) : natBound Γ ≤ natBound Δ :=
  natBound_le_iff.mpr ⟨one_le_natBound Δ, fun _ hn ↦ le_natBound (h hn)⟩

lemma natBound_insert_natNotMem (n Γ : V) :
    natBound (insert (natNotMem n) Γ) = max n (natBound Γ) := by
  apply le_antisymm
  · apply natBound_le_iff.mpr
    use (one_le_natBound Γ).trans (le_max_right _ _)
    intro m hm
    rcases mem_bitInsert_iff.mp hm with h | h
    · rw [natNotMem_inj.mp h]
      exact le_max_left _ _
    · exact (le_natBound h).trans (le_max_right _ _)
  · apply max_le (le_natBound (by simp))
    apply natBound_mono
    intro p hp
    exact mem_bitInsert_iff.mpr (Or.inr hp)

lemma natBound_insert_of_ne (h : ∀ n, p ≠ natNotMem n) (Γ : V) :
    natBound (insert p Γ) = natBound Γ := by
  apply le_antisymm
  · apply natBound_le_iff.mpr
    use one_le_natBound Γ
    intro m hm
    rcases mem_bitInsert_iff.mp hm with e | hm
    · exact absurd e.symm (h m)
    · exact le_natBound hm
  · apply natBound_mono
    intro q hq
    exact mem_bitInsert_iff.mpr (Or.inr hq)

/-! ## Axioms -/

/-- `Γ` contains a true `𝚫ᴬ₀` sentence.
- [Fre15, §2] -/
def IsTruthAxiom (Γ : V) : Prop := ∃ p ∈ Γ, IsBounded p ∧ BoundedTrue p

/-- `Γ` is an axiom about `N`: it contains `m ∈ N` for some `m ≤ k(Γ)`, or it contains `m ∉ N` and
`n ∉ N` together with one of `n + 1 ∈ N`, `m + n ∈ N` and `m * n ∈ N`.
- [Fre15, §2] -/
def IsNatAxiom (Γ : V) : Prop :=
  (∃ m ≤ natBound Γ, natMem m ∈ Γ) ∨
    ∃ m < Γ, ∃ n < Γ, natNotMem m ∈ Γ ∧ natNotMem n ∈ Γ ∧
      (natMem (n + 1) ∈ Γ ∨ natMem (m + n) ∈ Γ ∨ natMem (m * n) ∈ Γ)

/-- `Γ` is an axiom of `Z∞`.
- [Fre15, §2] -/
def IsAxiom (Γ : V) : Prop := IsTruthAxiom Γ ∨ IsNatAxiom Γ

instance IsTruthAxiom.definable : 𝚫ᴬ₁-Predicate (IsTruthAxiom : V → Prop) := by
  unfold IsTruthAxiom
  definability

instance IsNatAxiom.definable : 𝚫ᴬ₁-Predicate (IsNatAxiom : V → Prop) := by
  unfold IsNatAxiom
  definability

instance IsAxiom.definable : 𝚫ᴬ₁-Predicate (IsAxiom : V → Prop) := by
  unfold IsAxiom
  definability

lemma IsAxiom.mono (h : IsAxiom Γ) (hΓ : Γ ⊆ Δ) : IsAxiom Δ := by
  rcases h with ⟨p, hp, hb, ht⟩ | ⟨m, hm, hmΓ⟩ | ⟨m, -, n, -, hm, hn, h⟩
  · exact Or.inl ⟨p, hΓ hp, hb, ht⟩
  · exact Or.inr (Or.inl ⟨m, hm.trans (natBound_mono hΓ), hΓ hmΓ⟩)
  · right
    right
    use m, (lt_natNotMem m).trans (lt_of_mem (hΓ hm)), n,
      (lt_natNotMem n).trans (lt_of_mem (hΓ hn)), hΓ hm, hΓ hn
    rcases h with h | h | h
    · exact Or.inl (hΓ h)
    · exact Or.inr (Or.inl (hΓ h))
    · exact Or.inr (Or.inr (hΓ h))

/-- Removing a formula `p` of the language from an axiom keeps an axiom unless `p` is the true
`𝚫ᴬ₀` sentence it contains. -/
lemma IsAxiom.of_insert (h : IsAxiom (insert p Δ)) (hp : IsUFormula ℒₒᵣ p)
    (ht : IsBounded p → BoundedTrue p → IsAxiom Δ) : IsAxiom Δ := by
  have hmem {q : V} (hq : q ∈ insert p Δ) (hqp : q ≠ p) : q ∈ Δ := by
    simpa [hqp] using hq
  have hm (n : V) : natMem n ≠ p := by
    rintro rfl
    exact natMem_not_isUFormula n hp
  have hn (n : V) : natNotMem n ≠ p := by
    rintro rfl
    exact natNotMem_not_isUFormula n hp
  rcases h with ⟨q, hq, hb, ht'⟩ | ⟨m, hm', hmΓ⟩ | ⟨m, -, n, -, hmΓ, hnΓ, h⟩
  · rcases eq_or_ne q p with (rfl | hqp)
    · exact ht hb ht'
    · exact Or.inl ⟨q, hmem hq hqp, hb, ht'⟩
  · rw [natBound_insert_of_ne (fun n e ↦ hn n e.symm) Δ] at hm'
    exact Or.inr (Or.inl ⟨m, hm', hmem hmΓ (hm m)⟩)
  · right
    right
    use m, (lt_natNotMem m).trans (lt_of_mem (hmem hmΓ (hn m))), n,
      (lt_natNotMem n).trans (lt_of_mem (hmem hnΓ (hn n))), hmem hmΓ (hn m), hmem hnΓ (hn n)
    rcases h with h | h | h
    · exact Or.inl (hmem h (hm _))
    · exact Or.inr (Or.inl (hmem h (hm _)))
    · exact Or.inr (Or.inr (hmem h (hm _)))

end InfinitaryProof

end Bootstrapping
end FFL.FirstOrder.Arithmetic
