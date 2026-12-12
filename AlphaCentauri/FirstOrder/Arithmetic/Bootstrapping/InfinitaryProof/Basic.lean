module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Normalization
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.CutFree
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.FvSubst
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.InductionAxiom
public import AlphaCentauri.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.CourseOfValues
public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.StepDownArgument
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.AtomicIdentity
/-!
# Pre-proofs of the infinitary proof system `Z∞`

Sequents of `Z∞`, codes of its pre-proofs with their end-sequents, ordinal tags and ranks, and the
proper pre-proofs.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof

open OrdinalNotation StepDownArgument
open Arithmetic (numeral)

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

namespace PreProof

variable {c d e j k m s A M X D Γ p q α : V}

/-! ## Constructors -/

/-- A pre-proof code with tag `t`, data `D` and immediate subterms `p` and `q`. -/
noncomputable def node (t D p q : V) : V := t ∷ ⟪D, p, q⟫

/-- The data of a pre-proof code. -/
noncomputable def data (c : V) : V := π₁ (sndIdx c)

/-- The first immediate subterm of a pre-proof code. -/
noncomputable def left (c : V) : V := π₁ (π₂ (sndIdx c))

/-- The second immediate subterm of a pre-proof code. -/
noncomputable def right (c : V) : V := π₂ (π₂ (sndIdx c))

instance data_definable : 𝚺ᴬ₁-Function₁ (data : V → V) := by unfold data; definability

instance left_definable : 𝚺ᴬ₁-Function₁ (left : V → V) := by unfold left; definability

instance right_definable : 𝚺ᴬ₁-Function₁ (right : V → V) := by unfold right; definability

@[simp]
lemma fstIdx_node (t D p q : V) : fstIdx (node t D p q) = t := by simp [node]

@[simp]
lemma data_node (t D p q : V) : data (node t D p q) = D := by simp [node, data]

@[simp]
lemma left_node (t D p q : V) : left (node t D p q) = p := by simp [node, left]

@[simp]
lemma right_node (t D p q : V) : right (node t D p q) = q := by simp [node, right]

lemma left_lt (hc : c ≠ 0) : left c < c := lt_of_le_of_lt (pi₁_le_self _) (pi₂_sndIdx_lt hc)

lemma right_lt (hc : c ≠ 0) : right c < c := lt_of_le_of_lt (pi₂_le_self _) (pi₂_sndIdx_lt hc)

@[simp]
lemma node_ne_zero (t D p q : V) : node t D p q ≠ 0 := by simp [node]

/-- The embedding `[d]_(M, e)` of a cut-free derivation `d`, whose free variables are evaluated
by the numerals `e`, hiding the formulas listed in the first components of `X`, with cut rank
`c`.
- [Fre15, Definition 2.4] -/
noncomputable def embedding (d M e X c : V) : V := node 1 ⟪d, M, e, X, c⟫ 0 0

/-- The axiom `Ax^α_Γ`.
- [Fre15, Definition 2.4] -/
noncomputable def axiomLeaf (α Γ : V) : V := node 2 ⟪α, Γ⟫ 0 0

/-- The accumulation `Acc_(m, s) p`.
- [Fre15, Definition 2.4] -/
noncomputable def accumulation (m s p : V) : V := node 3 ⟪m, s⟫ p 0

/-- The cut `Cut_A p q` of rank `k`, where `p` contains the complement of `A`.
- [Fre15, Definition 2.4] -/
noncomputable def cut (k A p q : V) : V := node 4 ⟪k, A⟫ p q

/-- The inversion of the universal formula `A` at `m`.
- [Fre15, Definition 2.4] -/
noncomputable def inversionAll (A m p : V) : V := node 5 ⟪A, m⟫ p 0

/-- The inversion of the conjunction `A` to its `j`-th conjunct. -/
noncomputable def inversionAnd (A j p : V) : V := node 6 ⟪A, j⟫ p 0

/-- The inversion of the disjunction `A` to both disjuncts. -/
noncomputable def inversionOr (A p : V) : V := node 7 A p 0

/-- The reduction `R_A p q` of rank `k`.
- [Fre15, Definition 2.4] -/
noncomputable def reduction (k A p q : V) : V := node 8 ⟪k, A⟫ p q

/-- The cut elimination `E₀` for ordinal tags below `ω ^ 2`.
- [Fre15, Definition 2.4] -/
noncomputable def cutEliminationZero (p : V) : V := node 9 0 p 0

/-- The cut elimination `E`.
- [Fre15, Definition 2.4] -/
noncomputable def cutElimination (p : V) : V := node 10 0 p 0

/-- The induction rule `Ind_(Q, v) p` on the instances of `Q` up to `v`. -/
noncomputable def inductionRule (Q v p : V) : V := node 11 ⟪Q, v⟫ p 0

instance node_definable : 𝚺ᴬ₁-Function₄ (node : V → V → V → V → V) := by
  unfold node
  definability

instance axiomLeaf_definable : 𝚺ᴬ₁-Function₂ (axiomLeaf : V → V → V) := by
  unfold axiomLeaf
  definability

instance accumulation_definable : 𝚺ᴬ₁-Function₃ (accumulation : V → V → V → V) := by
  unfold accumulation
  definability

instance cut_definable : 𝚺ᴬ₁-Function₄ (cut : V → V → V → V → V) := by
  unfold cut
  definability

instance inversionAll_definable : 𝚺ᴬ₁-Function₃ (inversionAll : V → V → V → V) := by
  unfold inversionAll
  definability

instance inversionAnd_definable : 𝚺ᴬ₁-Function₃ (inversionAnd : V → V → V → V) := by
  unfold inversionAnd
  definability

instance inversionOr_definable : 𝚺ᴬ₁-Function₂ (inversionOr : V → V → V) := by
  unfold inversionOr
  definability

instance reduction_definable : 𝚺ᴬ₁-Function₄ (reduction : V → V → V → V → V) := by
  unfold reduction
  definability

instance cutEliminationZero_definable : 𝚺ᴬ₁-Function₁ (cutEliminationZero : V → V) := by
  unfold cutEliminationZero
  definability

instance cutElimination_definable : 𝚺ᴬ₁-Function₁ (cutElimination : V → V) := by
  unfold cutElimination
  definability

instance inductionRule_definable : 𝚺ᴬ₁-Function₃ (inductionRule : V → V → V → V) := by
  unfold inductionRule
  definability

lemma lt_accumulation (m s p : V) : p < accumulation m s p := by
  simpa [accumulation] using left_lt (node_ne_zero 3 ⟪m, s⟫ p 0)

lemma lt_cut_left (k A p q : V) : p < cut k A p q := by
  simpa [cut] using left_lt (node_ne_zero 4 ⟪k, A⟫ p q)

lemma lt_cut_right (k A p q : V) : q < cut k A p q := by
  simpa [cut] using right_lt (node_ne_zero 4 ⟪k, A⟫ p q)

lemma lt_inversionAll (A m p : V) : p < inversionAll A m p := by
  simpa [inversionAll] using left_lt (node_ne_zero 5 ⟪A, m⟫ p 0)

lemma lt_inversionAnd (A j p : V) : p < inversionAnd A j p := by
  simpa [inversionAnd] using left_lt (node_ne_zero 6 ⟪A, j⟫ p 0)

lemma lt_inversionOr (A p : V) : p < inversionOr A p := by
  simpa [inversionOr] using left_lt (node_ne_zero 7 A p 0)

lemma lt_reduction_left (k A p q : V) : p < reduction k A p q := by
  simpa [reduction] using left_lt (node_ne_zero 8 ⟪k, A⟫ p q)

lemma lt_reduction_right (k A p q : V) : q < reduction k A p q := by
  simpa [reduction] using right_lt (node_ne_zero 8 ⟪k, A⟫ p q)

lemma lt_cutEliminationZero (p : V) : p < cutEliminationZero p := by
  simpa [cutEliminationZero] using left_lt (node_ne_zero 9 0 p 0)

lemma lt_cutElimination (p : V) : p < cutElimination p := by
  simpa [cutElimination] using left_lt (node_ne_zero 10 0 p 0)

lemma lt_inductionRule (Q v p : V) : p < inductionRule Q v p := by
  simpa [inductionRule] using left_lt (node_ne_zero 11 ⟪Q, v⟫ p 0)

/-- The values of the recursion `step` on pre-proof codes along their immediate subterms. -/
noncomputable abbrev recursion (step : V → V → V → V) [𝚺ᴬ₁-Function₃ step] : V → V :=
  CourseOfValues.TreeRec.result left right step

lemma recursion_eq (step : V → V → V → V) [𝚺ᴬ₁-Function₃ step] (t D p q : V) :
    recursion step (node t D p q) = step (node t D p q) (recursion step p) (recursion step q) := by
  have := CourseOfValues.TreeRec.result_eq_of_lt (l := left) (r := right) (step := step)
    (left_lt (node_ne_zero t D p q)) (right_lt (node_ne_zero t D p q))
  simpa only [left_node, right_node] using this

/-! ## End-sequents -/

open Classical in
/-- The formula `ψ` of an embedded derivation, or `natNotMem M` if `ψ` is listed in the
first components of `X`. -/
noncomputable def hide (X M ψ : V) : V := if ∃ x ∈ X, π₁ x = ψ then natNotMem M else ψ

open Classical in
instance hide_definable : 𝚺ᴬ₁-Function₃ (hide : V → V → V → V) := by
  unfold hide
  apply definableFunction_ite <;> definability

/-- The closed normal form of a formula `p` of an embedded derivation, whose free variables are
evaluated by the numerals `e`, or `natNotMem M` if it is listed in `X`. -/
noncomputable def embeddedFormula (e X M p : V) : V := hide X M (nf (fvSubst ℒₒᵣ e p))

instance embeddedFormula_definable :
    𝚺ᴬ₁-Function₄ (embeddedFormula : V → V → V → V → V) := by
  unfold embeddedFormula
  definability

/-- The end-sequent of the embedding `[d]_(M, e)`: the closed normal forms of the formulas of
the end-sequent of `d` that are not listed in `X`, together with `natNotMem M`.
- [Fre15, Definition 2.5] -/
noncomputable def embeddingEndSequent (d M e X : V) : V :=
  letI : 𝚺ᴬ₁-Function₁ (embeddedFormula e X M) := by definability
  insert (natNotMem M) (hfsImage (embeddedFormula e X M) (fstIdx d))

lemma mem_embeddingEndSequent_iff {ψ : V} :
    ψ ∈ embeddingEndSequent d M e X ↔
      ψ = natNotMem M ∨ ∃ p ∈ fstIdx d, ψ = embeddedFormula e X M p := by
  let _ : 𝚺ᴬ₁-Function₁ (embeddedFormula e X M) := by definability
  simp [embeddingEndSequent, mem_hfsImage_iff]

instance embeddingEndSequent_definable :
    𝚺ᴬ₁-Function₄ (embeddingEndSequent : V → V → V → V → V) := by
  apply Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v ↦ natNotMem (v 2) ∈ v 0 ∧
      (∀ ψ ∈ v 0, ψ = natNotMem (v 2) ∨
        ∃ p ∈ fstIdx (v 1), ψ = embeddedFormula (v 3) (v 4) (v 2) p) ∧
      ∀ p ∈ fstIdx (v 1), embeddedFormula (v 3) (v 4) (v 2) p ∈ v 0)
  · definability
  · intro v
    constructor
    · intro h
      rw [h]
      and_intros
      · exact mem_embeddingEndSequent_iff.mpr (Or.inl rfl)
      · intro ψ hψ
        exact mem_embeddingEndSequent_iff.mp hψ
      · intro p hp
        exact mem_embeddingEndSequent_iff.mpr (Or.inr ⟨p, hp, rfl⟩)
    · rintro ⟨h₁, h₂, h₃⟩
      apply mem_ext
      intro ψ
      rw [mem_embeddingEndSequent_iff]
      constructor
      · exact h₂ ψ
      · rintro (rfl | ⟨p, hp, rfl⟩)
        · exact h₁
        · exact h₃ p hp

/-- `embeddingEndSequent` read off the data `⟪d, M, e, X, c⟫` of an embedding. -/
noncomputable def embeddingEndSequentOfData (D : V) : V :=
  embeddingEndSequent (π₁ D) (π₁ (π₂ D)) (π₁ (π₂ (π₂ D))) (π₁ (π₂ (π₂ (π₂ D))))

instance embeddingEndSequentOfData_definable :
    𝚺ᴬ₁-Function₁ (embeddingEndSequentOfData : V → V) :=
  Bounding.HierarchySymbol.DefinableFunction₄.comp (F := embeddingEndSequent)
    (by definability) (by definability) (by definability) (by definability)

@[simp]
lemma embeddingEndSequentOfData_eq (d M e X c : V) :
    embeddingEndSequentOfData ⟪d, M, e, X, c⟫ = embeddingEndSequent d M e X := by
  simp [embeddingEndSequentOfData]

/-- The instance `B(m)` of a universal formula `A = ∀ x, B(x)`, in normal form. -/
noncomputable def allInstance (A m : V) : V := nf (substs1 ℒₒᵣ (numeral m) (sndIdx A))

instance allInstance_definable : 𝚺ᴬ₁-Function₂ (allInstance : V → V → V) := by
  unfold allInstance
  definability

lemma isSentence_allInstance {B : V} (h : (ℒₒᵣ).IsSentence (^∀ B)) (m : V) :
    (ℒₒᵣ).IsSentence (allInstance (^∀ B) m) := by
  have hB : (ℒₒᵣ).IsSemisentence 1 B := by
    simpa using Language.IsSemisentence.all_iff.mp h
  rw [allInstance, sndIdx_qqAll]
  exact (hB.substs1_numeral m).nf

lemma isSentence_allInstance_exs {B : V} (hB : (ℒₒᵣ).IsSemisentence 1 B) (m : V) :
    (ℒₒᵣ).IsSentence (allInstance (^∃ B) m) := by
  rw [allInstance, sndIdx_qqExs]
  exact (hB.substs1_numeral m).nf

/-- The instances of a true bounded universal sentence are true bounded sentences. -/
lemma boundedTrue_allInstance {B : V} (h : (ℒₒᵣ).IsSentence (^∀ B)) (hb : IsBounded (^∀ B))
    (ht : BoundedTrue (^∀ B)) (m : V) :
    IsBounded (allInstance (^∀ B) m) ∧ BoundedTrue (allInstance (^∀ B) m) := by
  have hB : IsSemiformula ℒₒᵣ 1 B := by
    simpa using (Language.IsSemisentence.all_iff.mp h).isSemiformula
  obtain ⟨u, q, ⟨t, htu, rfl⟩, hqb, rfl⟩ := IsBounded.of_all hb
  obtain ⟨hlt, hqf⟩ := IsSemiformula.or.mp hB
  have ht0 : IsSemiterm ℒₒᵣ 0 t :=
    IsSemiterm.of_termBShift htu (by simpa [Arithmetic.qqNLT] using hlt)
  have hτu : IsUTerm ℒₒᵣ (termBShift ℒₒᵣ t) := ht0.isUTerm.termBShift
  have hNb : IsBounded (Arithmetic.qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by
    simp [Arithmetic.qqNLT]
  have hNu : IsUFormula ℒₒᵣ (Arithmetic.qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by
    simp [Arithmetic.qqNLT, hτu]
  have hZb : IsBounded (Arithmetic.qqNLT (^#0 : V) (termBShift ℒₒᵣ t) ^⋎ q) := by
    simp [hNb, hqb]
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral m] : V) := by simp [Arithmetic.numeral_semiterm]
  have hsb := IsBounded.subst hw hB hZb
  rw [allInstance, sndIdx_qqAll, substs1]
  use hsb.nf (hB.subst hw).isUFormula
  have hall : BoundedTrue (qqBall (termBShift ℒₒᵣ t) q) := ht
  rw [BoundedTrue, BoundedSatisfied.ball_iff ht0.isUTerm hqb hqf.isUFormula] at hall
  rw [BoundedTrue, BoundedSatisfied.nf_iff (hB.subst hw).isUFormula hsb,
    BoundedSatisfied.subst hw hB hZb, termValVec_cons₁ (Arithmetic.numeral_semiterm 0 m).isUTerm,
    termVal_numeral, BoundedSatisfied.or_iff hNb hNu hqb hqf.isUFormula,
    BoundedSatisfied.nlt_iff (by simp) hτu, termVal_termBShift ht0.isUTerm]
  by_cases hm : m < termVal 0 t
  · exact Or.inr (hall m hm)
  · left
    simpa using hm

lemma complement_exs {B : V} (hB : IsUFormula ℒₒᵣ B) : complement (^∃ B) = ^∀ neg ℒₒᵣ B := by
  rw [complement_of_isUFormula (by simpa using hB), neg_ex hB]

lemma complement_allInstance_exs {B : V} (hB : IsSemiformula ℒₒᵣ 1 B) (m : V) :
    complement (allInstance (^∃ B) m) = allInstance (^∀ neg ℒₒᵣ B) m := by
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral m] : V) := by
    simp [Arithmetic.numeral_semiterm]
  rw [allInstance, allInstance, sndIdx_qqExs, sndIdx_qqAll, substs1, substs1,
    complement_of_isUFormula (hB.subst hw).nf.isUFormula, ← nf_neg (hB.subst hw).isUFormula,
    substs_neg hB hw]

/-- The instance `K(m)` of the induction matrix `Q`, in normal form. -/
noncomputable def inductionInstance (Q m : V) : V := nf (substs1 ℒₒᵣ (numeral m) Q)

/-- The instance at `v` of the closed normal form of the negated induction axiom of `Q` without
parameters. -/
noncomputable def inductionAxiomInstance (Q v : V) : V :=
  allInstance (nf (neg ℒₒᵣ (prenexInductionAxiom 0 Q))) v

instance inductionInstance_definable : 𝚺ᴬ₁-Function₂ (inductionInstance : V → V → V) := by
  unfold inductionInstance
  definability

instance inductionAxiomInstance_definable :
    𝚺ᴬ₁-Function₂ (inductionAxiomInstance : V → V → V) := by
  unfold inductionAxiomInstance
  definability

/-- The end-sequent `Γ \ {¬A} ∪ Δ \ {A}` of a cut on `A`. -/
noncomputable def cutEndSequent (A Γ Δ : V) : V := bitRemove (complement A) Γ ∪ bitRemove A Δ

instance cutEndSequent_definable : 𝚺ᴬ₁-Function₃ (cutEndSequent : V → V → V → V) := by
  unfold cutEndSequent
  definability

/-- The end-sequent `{natNotMem m, B(m)} ∪ Γ \ {A}` of the inversion of
`A = ∀ x, B(x)` at `m`. -/
noncomputable def inversionAllEndSequent (A m Γ : V) : V :=
  insert (natNotMem m) (insert (allInstance A m) (bitRemove A Γ))

instance inversionAllEndSequent_definable :
    𝚺ᴬ₁-Function₃ (inversionAllEndSequent : V → V → V → V) := by
  unfold inversionAllEndSequent
  definability

/-- The end-sequent `{A_j} ∪ Γ \ {A}` of the inversion of
`A = A₀ ∧ A₁` to `A_j`. -/
noncomputable def inversionAndEndSequent (A j Γ : V) : V :=
  insert (if j = 0 then π₁ (sndIdx A) else π₂ (sndIdx A)) (bitRemove A Γ)

instance inversionAndEndSequent_definable :
    𝚺ᴬ₁-Function₃ (inversionAndEndSequent : V → V → V → V) := by
  apply Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v ↦ (v 2 = 0 ∧ v 0 = insert (π₁ (sndIdx (v 1))) (bitRemove (v 1) (v 3))) ∨
      (v 2 ≠ 0 ∧ v 0 = insert (π₂ (sndIdx (v 1))) (bitRemove (v 1) (v 3))))
  · definability
  · intro v
    by_cases h : v 2 = 0 <;> simp [inversionAndEndSequent, h]

/-- The end-sequent `{A₀, A₁} ∪ Γ \ {A}` of the inversion of
`A = A₀ ∨ A₁`. -/
noncomputable def inversionOrEndSequent (A Γ : V) : V :=
  insert (π₁ (sndIdx A)) (insert (π₂ (sndIdx A)) (bitRemove A Γ))

instance inversionOrEndSequent_definable :
    𝚺ᴬ₁-Function₂ (inversionOrEndSequent : V → V → V) := by
  unfold inversionOrEndSequent
  definability

/-- The value of `endSequent c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def endSequentStep (c r s : V) : V :=
  if fstIdx c = 1 then embeddingEndSequentOfData (data c)
  else if fstIdx c = 2 then π₂ (data c)
  else if fstIdx c = 3 ∧ π₁ (data c) = 0 then r
  else if fstIdx c = 3 then insert (natNotMem (π₁ (data c) - 1)) r
  else if fstIdx c = 4 ∨ fstIdx c = 8 then cutEndSequent (π₂ (data c)) r s
  else if fstIdx c = 5 then inversionAllEndSequent (π₁ (data c)) (π₂ (data c)) r
  else if fstIdx c = 6 then inversionAndEndSequent (π₁ (data c)) (π₂ (data c)) r
  else if fstIdx c = 7 then inversionOrEndSequent (data c) r
  else if fstIdx c = 9 ∨ fstIdx c = 10 then r
  else if fstIdx c = 11 then
    insert (natNotMem (π₂ (data c)))
      (bitRemove (inductionAxiomInstance (π₁ (data c)) (π₂ (data c))) r)
  else ∅

open Classical in
instance endSequentStep_definable : 𝚺ᴬ₁-Function₃ (endSequentStep : V → V → V → V) := by
  unfold endSequentStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability)
    (Bounding.HierarchySymbol.DefinableFunction₃.comp (F := inversionAndEndSequent)
      (by definability) (by definability) (by definability))
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The end-sequent of a pre-proof.
- [Fre15, Definition 2.5] -/
noncomputable def endSequent : V → V := recursion endSequentStep

instance endSequent_definable : 𝚺ᴬ₁-Function₁ (endSequent : V → V) := by
  unfold endSequent
  infer_instance

@[simp]
lemma endSequent_embedding (d M e X c : V) :
    endSequent (embedding d M e X c) = embeddingEndSequent d M e X := by
  simp [endSequent, embedding, recursion_eq, endSequentStep]

@[simp]
lemma endSequent_axiomLeaf (α Γ : V) : endSequent (axiomLeaf α Γ) = Γ := by
  simp [endSequent, axiomLeaf, recursion_eq, endSequentStep]

@[simp]
lemma endSequent_accumulation_zero (s p : V) :
    endSequent (accumulation 0 s p) = endSequent p := by
  simp [endSequent, accumulation, recursion_eq, endSequentStep]

lemma endSequent_accumulation (hm : m ≠ 0) (s p : V) :
    endSequent (accumulation m s p) = insert (natNotMem (m - 1)) (endSequent p) := by
  simp [endSequent, accumulation, recursion_eq, endSequentStep, hm]

lemma endSequent_subset_accumulation (m s p : V) :
    endSequent p ⊆ endSequent (accumulation m s p) := by
  rcases eq_or_ne m 0 with (rfl | hm)
  · simp
  · intro x hx
    simp [endSequent_accumulation hm, hx]

@[simp]
lemma endSequent_cut (k A p q : V) :
    endSequent (cut k A p q) =
      bitRemove (complement A) (endSequent p) ∪ bitRemove A (endSequent q) := by
  simp [endSequent, cut, recursion_eq, endSequentStep, cutEndSequent]

@[simp]
lemma endSequent_inversionAll (A m p : V) :
    endSequent (inversionAll A m p) =
      insert (natNotMem m) (insert (allInstance A m) (bitRemove A (endSequent p))) := by
  simp [endSequent, inversionAll, recursion_eq, endSequentStep, inversionAllEndSequent]

@[simp]
lemma endSequent_inversionAnd_qqAnd (A₀ A₁ j p : V) :
    endSequent (inversionAnd (A₀ ^⋏ A₁) j p) =
      insert (if j = 0 then A₀ else A₁) (bitRemove (A₀ ^⋏ A₁) (endSequent p)) := by
  simp [endSequent, inversionAnd, recursion_eq, endSequentStep, inversionAndEndSequent, qqAnd,
    sndIdx]

@[simp]
lemma endSequent_inversionOr_qqOr (A₀ A₁ p : V) :
    endSequent (inversionOr (A₀ ^⋎ A₁) p) =
      insert A₀ (insert A₁ (bitRemove (A₀ ^⋎ A₁) (endSequent p))) := by
  simp [endSequent, inversionOr, recursion_eq, endSequentStep, inversionOrEndSequent, qqOr,
    sndIdx]

@[simp]
lemma endSequent_reduction (k A p q : V) :
    endSequent (reduction k A p q) =
      bitRemove (complement A) (endSequent p) ∪ bitRemove A (endSequent q) := by
  simp [endSequent, reduction, recursion_eq, endSequentStep, cutEndSequent]

@[simp]
lemma endSequent_cutEliminationZero (p : V) :
    endSequent (cutEliminationZero p) = endSequent p := by
  simp [endSequent, cutEliminationZero, recursion_eq, endSequentStep]

@[simp]
lemma endSequent_cutElimination (p : V) : endSequent (cutElimination p) = endSequent p := by
  simp [endSequent, cutElimination, recursion_eq, endSequentStep]

@[simp]
lemma endSequent_inductionRule (Q v p : V) :
    endSequent (inductionRule Q v p) =
      insert (natNotMem v) (bitRemove (inductionAxiomInstance Q v) (endSequent p)) := by
  simp [endSequent, inductionRule, recursion_eq, endSequentStep]

/-! ## Ordinal tags -/

open Classical in
/-- The ordinal tag of the embedding of the derivation `d` with cut rank `c`: the finite ordinal
`8 * d + 3` if `c ≤ 1`, and `ω * (2 * d + 1)` otherwise. -/
noncomputable def embeddingOrdinal (d c : V) : V :=
  if c ≤ 1 then omegaMulAdd 0 (8 * d + 3) else omegaMulAdd (2 * d + 1) 0

open Classical in
instance embeddingOrdinal_definable : 𝚺ᴬ₁-Function₂ (embeddingOrdinal : V → V → V) := by
  unfold embeddingOrdinal
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The value of `ordinalTag c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def ordinalTagStep (c r s : V) : V :=
  if fstIdx c = 1 then embeddingOrdinal (π₁ (data c)) (π₂ (π₂ (π₂ (π₂ (data c)))))
  else if fstIdx c = 2 then π₁ (data c)
  else if fstIdx c = 3 then top (π₂ (data c))
  else if fstIdx c = 4 then addTerm r 0 1
  else if fstIdx c = 5 ∨ fstIdx c = 6 ∨ fstIdx c = 7 then r
  else if fstIdx c = 8 then meshingSum r s
  else if fstIdx c = 9 then ordinalThreePow r
  else if fstIdx c = 10 then oadd r 1 0
  else if fstIdx c = 11 then addTerm r 0 2
  else 0

open Classical in
instance ordinalTagStep_definable : 𝚺ᴬ₁-Function₃ (ordinalTagStep : V → V → V → V) := by
  unfold ordinalTagStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The ordinal tag of a pre-proof. The embedding of a derivation `d` with cut rank `c` gets
`embeddingOrdinal d c`, the code `d` bounding the height of the derivation.
- [Fre15, Definition 2.5] -/
noncomputable def ordinalTag : V → V := recursion ordinalTagStep

instance ordinalTag_definable : 𝚺ᴬ₁-Function₁ (ordinalTag : V → V) := by
  unfold ordinalTag
  infer_instance

@[simp]
lemma ordinalTag_embedding (d M e X c : V) :
    ordinalTag (embedding d M e X c) = embeddingOrdinal d c := by
  simp [ordinalTag, embedding, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_axiomLeaf (α Γ : V) : ordinalTag (axiomLeaf α Γ) = α := by
  simp [ordinalTag, axiomLeaf, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_accumulation (m s p : V) : ordinalTag (accumulation m s p) = top s := by
  simp [ordinalTag, accumulation, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_cut (k A p q : V) : ordinalTag (cut k A p q) = addTerm (ordinalTag p) 0 1 := by
  simp [ordinalTag, cut, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_inversionAll (A m p : V) : ordinalTag (inversionAll A m p) = ordinalTag p := by
  simp [ordinalTag, inversionAll, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_inversionAnd (A j p : V) : ordinalTag (inversionAnd A j p) = ordinalTag p := by
  simp [ordinalTag, inversionAnd, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_inversionOr (A p : V) : ordinalTag (inversionOr A p) = ordinalTag p := by
  simp [ordinalTag, inversionOr, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_reduction (k A p q : V) :
    ordinalTag (reduction k A p q) = meshingSum (ordinalTag p) (ordinalTag q) := by
  simp [ordinalTag, reduction, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_cutEliminationZero (p : V) :
    ordinalTag (cutEliminationZero p) = ordinalThreePow (ordinalTag p) := by
  simp [ordinalTag, cutEliminationZero, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_cutElimination (p : V) :
    ordinalTag (cutElimination p) = oadd (ordinalTag p) 1 0 := by
  simp [ordinalTag, cutElimination, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_inductionRule (Q v p : V) :
    ordinalTag (inductionRule Q v p) = addTerm (ordinalTag p) 0 2 := by
  simp [ordinalTag, inductionRule, recursion_eq, ordinalTagStep]

/-! ## Cut ranks and accumulation ranks -/

/-- The value of `cutRank c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def cutRankStep (c r s : V) : V :=
  if fstIdx c = 1 then π₂ (π₂ (π₂ (π₂ (data c))))
  else if fstIdx c = 3 ∨ fstIdx c = 5 ∨ fstIdx c = 6 ∨ fstIdx c = 7 ∨ fstIdx c = 11 then r
  else if fstIdx c = 4 then max (π₁ (data c)) (max r s)
  else if fstIdx c = 8 then max (π₁ (data c) - 1) (max r s)
  else if fstIdx c = 9 ∨ fstIdx c = 10 then r - 1
  else 0

open Classical in
instance cutRankStep_definable : 𝚺ᴬ₁-Function₃ (cutRankStep : V → V → V → V) := by
  unfold cutRankStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The cut rank of a pre-proof.
- [Fre15, Definition 2.5] -/
noncomputable def cutRank : V → V := recursion cutRankStep

instance cutRank_definable : 𝚺ᴬ₁-Function₁ (cutRank : V → V) := by
  unfold cutRank
  infer_instance

@[simp]
lemma cutRank_embedding (d M e X c : V) : cutRank (embedding d M e X c) = c := by
  simp [cutRank, embedding, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_axiomLeaf (α Γ : V) : cutRank (axiomLeaf α Γ) = 0 := by
  simp [cutRank, axiomLeaf, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_accumulation (m s p : V) : cutRank (accumulation m s p) = cutRank p := by
  simp [cutRank, accumulation, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_cut (k A p q : V) :
    cutRank (cut k A p q) = max k (max (cutRank p) (cutRank q)) := by
  simp [cutRank, cut, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_inversionAll (A m p : V) : cutRank (inversionAll A m p) = cutRank p := by
  simp [cutRank, inversionAll, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_inversionAnd (A j p : V) : cutRank (inversionAnd A j p) = cutRank p := by
  simp [cutRank, inversionAnd, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_inversionOr (A p : V) : cutRank (inversionOr A p) = cutRank p := by
  simp [cutRank, inversionOr, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_reduction (k A p q : V) :
    cutRank (reduction k A p q) = max (k - 1) (max (cutRank p) (cutRank q)) := by
  simp [cutRank, reduction, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_cutEliminationZero (p : V) :
    cutRank (cutEliminationZero p) = cutRank p - 1 := by
  simp [cutRank, cutEliminationZero, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_cutElimination (p : V) : cutRank (cutElimination p) = cutRank p - 1 := by
  simp [cutRank, cutElimination, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_inductionRule (Q v p : V) : cutRank (inductionRule Q v p) = cutRank p := by
  simp [cutRank, inductionRule, recursion_eq, cutRankStep]

/-- The value of `accumulationRank c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def accumulationRankStep (c r s : V) : V :=
  if fstIdx c = 3 ∨ fstIdx c = 5 ∨ fstIdx c = 6 ∨ fstIdx c = 7 ∨ fstIdx c = 11 then r
  else if fstIdx c = 4 then max r s
  else if fstIdx c = 8 ∨ fstIdx c = 9 ∨ fstIdx c = 10 then 1
  else 0

open Classical in
instance accumulationRankStep_definable :
    𝚺ᴬ₁-Function₃ (accumulationRankStep : V → V → V → V) := by
  unfold accumulationRankStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The accumulation rank of a pre-proof. Unlike [Fre15], inversions keep the accumulation rank.
- [Fre15, Definition 2.5] -/
noncomputable def accumulationRank : V → V := recursion accumulationRankStep

instance accumulationRank_definable : 𝚺ᴬ₁-Function₁ (accumulationRank : V → V) := by
  unfold accumulationRank
  infer_instance

@[simp]
lemma accumulationRank_embedding (d M e X c : V) :
    accumulationRank (embedding d M e X c) = 0 := by
  simp [accumulationRank, embedding, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_axiomLeaf (α Γ : V) : accumulationRank (axiomLeaf α Γ) = 0 := by
  simp [accumulationRank, axiomLeaf, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_accumulation (m s p : V) :
    accumulationRank (accumulation m s p) = accumulationRank p := by
  simp [accumulationRank, accumulation, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_cut (k A p q : V) :
    accumulationRank (cut k A p q) = max (accumulationRank p) (accumulationRank q) := by
  simp [accumulationRank, cut, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_inversionAll (A m p : V) :
    accumulationRank (inversionAll A m p) = accumulationRank p := by
  simp [accumulationRank, inversionAll, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_inversionAnd (A j p : V) :
    accumulationRank (inversionAnd A j p) = accumulationRank p := by
  simp [accumulationRank, inversionAnd, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_inversionOr (A p : V) :
    accumulationRank (inversionOr A p) = accumulationRank p := by
  simp [accumulationRank, inversionOr, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_reduction (k A p q : V) : accumulationRank (reduction k A p q) = 1 := by
  simp [accumulationRank, reduction, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_cutEliminationZero (p : V) :
    accumulationRank (cutEliminationZero p) = 1 := by
  simp [accumulationRank, cutEliminationZero, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_cutElimination (p : V) : accumulationRank (cutElimination p) = 1 := by
  simp [accumulationRank, cutElimination, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_inductionRule (Q v p : V) :
    accumulationRank (inductionRule Q v p) = accumulationRank p := by
  simp [accumulationRank, inductionRule, recursion_eq, accumulationRankStep]

end PreProof

/-! ## Rules -/

namespace RuleTag

variable {k m n A r : V}

/-- The tag of the axiom rule.
- [Fre15, Definition 2.9] -/
noncomputable def axiomLeaf : V := 0 ∷ 0

/-- The tag of the accumulation rule repeating the `n`-th premise.
- [Fre15, Definition 2.9] -/
noncomputable def accumulation (n : V) : V := 1 ∷ n

/-- The tag of the rule introducing the disjunction `A` from both disjuncts.
- [Fre15, Definition 2.9] -/
noncomputable def disjunction (A : V) : V := 2 ∷ A

/-- The tag of the rule introducing the conjunction `A`.
- [Fre15, Definition 2.9] -/
noncomputable def conjunction (A : V) : V := 3 ∷ A

/-- The tag of the cut on `A` of rank `k`.
- [Fre15, Definition 2.9] -/
noncomputable def cut (k A : V) : V := 4 ∷ ⟪k, A⟫

/-- The tag of the rule introducing the existential formula `A` from its instance at `m`.
- [Fre15, Definition 2.9] -/
noncomputable def existential (m A : V) : V := 5 ∷ ⟪m, A⟫

/-- The tag of the `ω`-rule introducing the universal formula `A`.
- [Fre15, Definition 2.9] -/
noncomputable def universal (A : V) : V := 6 ∷ A

/-- The tag of the induction rule on the instances of `Q` up to `v`. -/
noncomputable def induction (Q v : V) : V := 7 ∷ ⟪Q, v⟫

instance accumulation_definable : 𝚺ᴬ₁-Function₁ (accumulation : V → V) := by
  unfold accumulation
  definability

instance disjunction_definable : 𝚺ᴬ₁-Function₁ (disjunction : V → V) := by
  unfold disjunction
  definability

instance conjunction_definable : 𝚺ᴬ₁-Function₁ (conjunction : V → V) := by
  unfold conjunction
  definability

instance cut_definable : 𝚺ᴬ₁-Function₂ (cut : V → V → V) := by
  unfold cut
  definability

instance existential_definable : 𝚺ᴬ₁-Function₂ (existential : V → V → V) := by
  unfold existential
  definability

instance universal_definable : 𝚺ᴬ₁-Function₁ (universal : V → V) := by
  unfold universal
  definability

instance induction_definable : 𝚺ᴬ₁-Function₂ (induction : V → V → V) := by
  unfold induction
  definability

@[simp]
lemma fstIdx_axiomLeaf : fstIdx (axiomLeaf : V) = 0 := by simp [axiomLeaf]

@[simp]
lemma fstIdx_accumulation (n : V) : fstIdx (accumulation n) = 1 := by simp [accumulation]

@[simp]
lemma fstIdx_disjunction (A : V) : fstIdx (disjunction A) = 2 := by simp [disjunction]

@[simp]
lemma fstIdx_conjunction (A : V) : fstIdx (conjunction A) = 3 := by simp [conjunction]

@[simp]
lemma fstIdx_cut (k A : V) : fstIdx (cut k A) = 4 := by simp [cut]

@[simp]
lemma fstIdx_existential (m A : V) : fstIdx (existential m A) = 5 := by simp [existential]

@[simp]
lemma fstIdx_universal (A : V) : fstIdx (universal A) = 6 := by simp [universal]

@[simp]
lemma fstIdx_induction (Q v : V) : fstIdx (induction Q v) = 7 := by simp [induction]

@[simp]
lemma accumulation_inj : accumulation m = accumulation n ↔ m = n := by simp [accumulation]

@[simp]
lemma disjunction_inj : disjunction A = disjunction n ↔ A = n := by simp [disjunction]

@[simp]
lemma conjunction_inj : conjunction A = conjunction n ↔ A = n := by simp [conjunction]

@[simp]
lemma universal_inj : universal A = universal n ↔ A = n := by simp [universal]

/-- The cut rank of a rule: `k` for the cut of rank `k`, and `0` for the other rules.
- [Fre15, Definition 2.12] -/
noncomputable def cutRank (r : V) : V := if fstIdx r = 4 then π₁ (sndIdx r) else 0

open Classical in
instance cutRank_definable : 𝚺ᴬ₁-Function₁ (cutRank : V → V) := by
  unfold cutRank
  apply definableFunction_ite (by definability) (by definability)
  definability

@[simp]
lemma cutRank_cut (k A : V) : cutRank (cut k A) = k := by simp [cutRank, cut]

lemma cutRank_of_ne (h : fstIdx r ≠ 4) : cutRank r = 0 := by simp [cutRank, h]

end RuleTag

namespace PreProof

variable {c d e j k m s A M X Z Γ p q x α : V}

/-! ## Side conditions -/

/-- `A` may be cut at rank `k`: a formula of `Z∞` with `IsSigmaPrenex i A` for some `i ≤ k`, or
of the form `natMem n`.
- [Fre15, Definition 2.4] -/
def IsCutFormula (k A : V) : Prop :=
  IsSequentFormula A ∧ ((∃ i ≤ k, IsSigmaPrenex i A) ∨ ∃ n < A, A = natMem n)

instance IsCutFormula.definable : 𝚫ᴬ₁-Relation (IsCutFormula : V → V → Prop) := by
  unfold IsCutFormula
  definability

@[simp]
lemma isCutFormula_natMem (k n : V) : IsCutFormula k (natMem n) :=
  ⟨by simp, Or.inr ⟨n, by simp, rfl⟩⟩

lemma isSentence_of_isCutFormula_exs {B : V} (h : IsCutFormula k (^∃ B)) :
    (ℒₒᵣ).IsSentence (^∃ B) := by
  rcases h.1 with ⟨hs, -⟩ | ⟨n, -, e | e⟩
  · exact hs
  · rw [qqExs, natMem, ← adjoin_def, adjoin_inj] at e
    exact absurd e.1 (by norm_num)
  · rw [qqExs, natNotMem, ← adjoin_def, adjoin_inj] at e
    exact absurd e.1 (by norm_num)

/-- The complements of the instances of an unbounded cut formula `^∃ B` of rank `k` are cut
formulas of rank `k - 1`. -/
lemma isCutFormula_complement_allInstance {B : V} (h : IsCutFormula k (^∃ B))
    (hub : ¬IsBounded (^∃ B)) (m : V) :
    IsCutFormula (k - 1) (complement (allInstance (^∃ B) m)) := by
  have hBs : (ℒₒᵣ).IsSemisentence 1 B := by
    simpa using Language.IsSemisentence.exs_iff.mp (isSentence_of_isCutFormula_exs h)
  have hB := hBs.isSemiformula
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral m] : V) := by
    simp [Arithmetic.numeral_semiterm]
  obtain ⟨i, hik, hi⟩ : ∃ i ≤ k, IsSigmaPrenex i (^∃ B) := by
    rcases h.2 with h | ⟨n, -, e⟩
    · exact h
    · rw [qqExs, natMem, ← adjoin_def, adjoin_inj] at e
      exact absurd e.1 (by norm_num)
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := by
    rcases zero_or_succ i with (rfl | h)
    · exact absurd (by simpa using hi) hub
    · exact h
  obtain ⟨q, e, hq⟩ := isSigmaPrenex_succ_iff.mp hi
  obtain rfl : B = q := by simpa [qqExs] using e
  have hs : (ℒₒᵣ).IsSentence (substs1 ℒₒᵣ (numeral m) (neg ℒₒᵣ B)) :=
    (Language.IsSemisentence.neg_iff.mpr hBs).substs1_numeral m
  rw [complement_allInstance_exs hB, allInstance, sndIdx_qqAll]
  use isSequentFormula_nf hs
  left
  use i, le_tsub_of_add_le_right hik
  exact IsSigmaPrenex.nf hs.isSemiformula.isUFormula (IsSigmaPrenex.subst hw hB.neg hq)

/-- `x = ⟪φ, m, Z, j, v⟫` is an entry of `X` recording that `φ` is obtained from the closed normal
form of the negated induction axiom of an induction matrix `Z` of rank at most `c` with `m`
parameters by instantiating its first `j ≤ m` existential quantifiers, the last one by `v`. -/
def IsInductionEntry (c X x : V) : Prop :=
  ∃ φ ≤ x, ∃ m ≤ x, ∃ Z ≤ x, ∃ j ≤ x, ∃ v ≤ x, x = ⟪φ, m, Z, j, v⟫ ∧
    (ℒₒᵣ).IsSemisentence (m + 1) Z ∧ (∃ i ≤ c, IsSigmaPrenex i Z) ∧ j ≤ m ∧
    (j = 0 → φ = nf (neg ℒₒᵣ (prenexInductionAxiom m Z))) ∧
    (j ≠ 0 → ∃ y ∈ X, π₁ (π₂ y) = m ∧ π₁ (π₂ (π₂ y)) = Z ∧ π₁ (π₂ (π₂ (π₂ y))) = j - 1 ∧
      φ = allInstance (π₁ y) v)

instance IsInductionEntry.definable : 𝚫ᴬ₁-Relation₃ (IsInductionEntry : V → V → V → Prop) := by
  unfold IsInductionEntry
  definability

/-- The side condition of the embedding `[d]_(M, e)` hiding the entries of `X` with cut rank
`c`: `d` is a cut-free derivation whose identity axioms are on literals, bounded by `M`, `e` is a
list of at least `d` numerals of values at most `M`, and `X` consists of entries of induction
axioms of rank at most `c`.
- [Fre15, Definition 2.6] -/
def IsEmbeddingCondition (d M e X c : V) : Prop :=
  CutFreeDerivation (∅ : Theory ℒₒᵣ) d ∧ HasAtomicAxioms d ∧ d ≤ M ∧
    (∀ i < len e, ∃ a ≤ M, e.[i] = numeral a) ∧ d ≤ len e ∧ ∀ x ∈ X, IsInductionEntry c X x

instance IsEmbeddingCondition.definable :
    𝚫ᴬ₁-Relation₅ (IsEmbeddingCondition : V → V → V → V → V → Prop) := by
  unfold IsEmbeddingCondition
  definability

/-- The side condition of the axiom `Ax^α_Γ`: `Γ` is an axiom of `Z∞` and `α` is an ordinal
notation at least `2`.
- [Fre15, Definition 2.4] -/
def IsAxiomCondition (α Γ : V) : Prop := IsSequent Γ ∧ IsAxiom Γ ∧ NF α ∧ Lt (oadd 0 1 0) α

instance IsAxiomCondition.definable : 𝚫ᴬ₁-Relation (IsAxiomCondition : V → V → Prop) := by
  unfold IsAxiomCondition
  definability

/-- The side condition of the accumulation `Acc_(m, s) p`:
`s ⊢ Ord(p) + 1 ≤_k(Γ) top(s)` for its end-sequent `Γ`.
- [Fre15, Definition 2.6] -/
def IsAccumulationCondition (m s p : V) : Prop :=
  Shows s (addTerm (ordinalTag p) 0 1) (natBound (endSequent (accumulation m s p))) (top s)

instance IsAccumulationCondition.definable :
    𝚫ᴬ₁-Relation₃ (IsAccumulationCondition : V → V → V → Prop) := by
  unfold IsAccumulationCondition Shows WellTyped accumulation
  definability

/-- The side condition of the cut elimination `E₀`: `p` has accumulation rank `0` and an ordinal
tag below `ω ^ 2`.
- [Fre15, Definition 2.6] -/
def IsCutEliminationZeroCondition (p : V) : Prop :=
  accumulationRank p = 0 ∧ Lt (ordinalTag p) (oadd (oadd 0 2 0) 1 0)

instance IsCutEliminationZeroCondition.definable :
    𝚫ᴬ₁-Predicate (IsCutEliminationZeroCondition : V → Prop) := by
  unfold IsCutEliminationZeroCondition
  definability

/-- The side condition of Definition 2.6 at a node with tag `t`, data `D` and immediate subterms
`p` and `q`, apart from the properness of `p` and `q`; the subterms a constructor does not use are
`0`.
- [Fre15, Definition 2.6] -/
def IsLocallyProperAt (t D p q : V) : Prop :=
  (t = 1 ∧ p = 0 ∧ q = 0 ∧
      IsEmbeddingCondition (π₁ D) (π₁ (π₂ D)) (π₁ (π₂ (π₂ D))) (π₁ (π₂ (π₂ (π₂ D))))
        (π₂ (π₂ (π₂ (π₂ D))))) ∨
    (t = 2 ∧ p = 0 ∧ q = 0 ∧ IsAxiomCondition (π₁ D) (π₂ D)) ∨
    (t = 3 ∧ q = 0 ∧ IsAccumulationCondition (π₁ D) (π₂ D) p) ∨
    (t = 4 ∧ IsCutFormula (π₁ D) (π₂ D) ∧ ordinalTag p = ordinalTag q) ∨
    (t = 5 ∧ q = 0 ∧ (ℒₒᵣ).IsSentence (π₁ D) ∧ ∃ B < π₁ D, π₁ D = ^∀ B) ∨
    (t = 6 ∧ q = 0 ∧ π₂ D ≤ 1 ∧ (ℒₒᵣ).IsSentence (π₁ D) ∧
      ∃ A₀ < π₁ D, ∃ A₁ < π₁ D, π₁ D = A₀ ^⋏ A₁) ∨
    (t = 7 ∧ q = 0 ∧ (ℒₒᵣ).IsSentence D ∧ ∃ A₀ < D, ∃ A₁ < D, D = A₀ ^⋎ A₁) ∨
    (t = 8 ∧ 1 ≤ π₁ D ∧ IsCutFormula (π₁ D) (π₂ D) ∧ (∃ B < π₂ D, π₂ D = ^∃ B) ∧
      ¬IsBounded (π₂ D) ∧ Meshes (ordinalTag p) (ordinalTag q)) ∨
    (t = 9 ∧ D = 0 ∧ q = 0 ∧ IsCutEliminationZeroCondition p) ∨
    (t = 10 ∧ D = 0 ∧ q = 0) ∨
    (t = 11 ∧ q = 0 ∧ (ℒₒᵣ).IsSemisentence 1 (π₁ D) ∧ (∃ i ≤ 1, IsSigmaPrenex i (π₁ D)) ∧
      Lt (oadd 0 1 0) (ordinalTag p))

instance IsLocallyProperAt.definable :
    𝚫ᴬ₁-Relation₄ (IsLocallyProperAt : V → V → V → V → Prop) := by
  unfold IsLocallyProperAt Meshes
  definability

open Classical in
/-- `1` if the pre-proof `c` and, by the values `r` and `s`, its immediate subterms are proper. -/
noncomputable def properIndicatorStep (c r s : V) : V :=
  if IsLocallyProperAt (fstIdx c) (data c) (left c) (right c) ∧
      (fstIdx c = 1 ∨ fstIdx c = 2 ∨ r = 1) ∧ ((fstIdx c ≠ 4 ∧ fstIdx c ≠ 8) ∨ s = 1) then 1
  else 0

open Classical in
instance properIndicatorStep_definable :
    𝚺ᴬ₁-Function₃ (properIndicatorStep : V → V → V → V) := by
  unfold properIndicatorStep
  apply definableFunction_ite _ (by definability) (by definability)
  apply Bounding.HierarchySymbol.Definable.and
  · exact Bounding.HierarchySymbol.DefinableRel₄.comp (P := IsLocallyProperAt) (by definability)
      (by definability) (by definability) (by definability) (by definability)
  · definability

/-- `1` if the pre-proof `p` is proper, `0` otherwise. -/
noncomputable def properIndicator : V → V := recursion properIndicatorStep

instance properIndicator_definable : 𝚺ᴬ₁-Function₁ (properIndicator : V → V) := by
  unfold properIndicator
  infer_instance

/-- The pre-proof `p` is proper: it denotes a proof of `Z∞`.
- [Fre15, Definition 2.6] -/
def IsProper (p : V) : Prop := properIndicator p = 1

instance IsProper.definable : 𝚫ᴬ₁-Predicate (IsProper : V → Prop) := by
  unfold IsProper
  definability

private lemma isProper_node (t D p q : V) :
    IsProper (node t D p q) ↔ IsLocallyProperAt t D p q ∧ (t = 1 ∨ t = 2 ∨ IsProper p) ∧
      ((t ≠ 4 ∧ t ≠ 8) ∨ IsProper q) := by
  have : properIndicator (node t D p q) =
      properIndicatorStep (node t D p q) (properIndicator p) (properIndicator q) :=
    recursion_eq _ _ _ _ _
  rw [IsProper, this, properIndicatorStep]
  split_ifs with h
  · simpa [IsProper] using h
  · simpa [IsProper] using h

@[simp]
lemma isProper_embedding :
    IsProper (embedding d M e X c) ↔ IsEmbeddingCondition d M e X c := by
  simp [embedding, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_axiomLeaf : IsProper (axiomLeaf α Γ) ↔ IsAxiomCondition α Γ := by
  simp [axiomLeaf, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_accumulation :
    IsProper (accumulation m s p) ↔ IsAccumulationCondition m s p ∧ IsProper p := by
  simp [accumulation, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_cut :
    IsProper (cut k A p q) ↔
      IsCutFormula k A ∧ ordinalTag p = ordinalTag q ∧ IsProper p ∧ IsProper q := by
  simp [cut, isProper_node, IsLocallyProperAt, and_assoc]

@[simp]
lemma isProper_inversionAll :
    IsProper (inversionAll A m p) ↔
      (ℒₒᵣ).IsSentence A ∧ (∃ B < A, A = ^∀ B) ∧ IsProper p := by
  simp [inversionAll, isProper_node, IsLocallyProperAt, and_assoc]

@[simp]
lemma isProper_inversionAnd :
    IsProper (inversionAnd A j p) ↔
      j ≤ 1 ∧ (ℒₒᵣ).IsSentence A ∧ (∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋏ A₁) ∧ IsProper p := by
  simp [inversionAnd, isProper_node, IsLocallyProperAt, and_assoc]

@[simp]
lemma isProper_inversionOr :
    IsProper (inversionOr A p) ↔
      (ℒₒᵣ).IsSentence A ∧ (∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋎ A₁) ∧ IsProper p := by
  simp [inversionOr, isProper_node, IsLocallyProperAt, and_assoc]

@[simp]
lemma isProper_reduction :
    IsProper (reduction k A p q) ↔
      1 ≤ k ∧ IsCutFormula k A ∧ (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A ∧
        Meshes (ordinalTag p) (ordinalTag q) ∧ IsProper p ∧ IsProper q := by
  simp [reduction, isProper_node, IsLocallyProperAt, and_assoc]

@[simp]
lemma isProper_cutEliminationZero :
    IsProper (cutEliminationZero p) ↔ IsCutEliminationZeroCondition p ∧ IsProper p := by
  simp [cutEliminationZero, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_cutElimination : IsProper (cutElimination p) ↔ IsProper p := by
  simp [cutElimination, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_inductionRule {Q v : V} :
    IsProper (inductionRule Q v p) ↔ ((ℒₒᵣ).IsSemisentence 1 Q ∧ (∃ i ≤ 1, IsSigmaPrenex i Q) ∧
      Lt (oadd 0 1 0) (ordinalTag p)) ∧ IsProper p := by
  simp [inductionRule, isProper_node, IsLocallyProperAt]

/-- A proper pre-proof is built by one of the constructors. -/
lemma IsProper.cases (h : IsProper p) :
    (∃ d M e X c, p = embedding d M e X c) ∨ (∃ α Γ, p = axiomLeaf α Γ) ∨
      (∃ m s q, p = accumulation m s q) ∨ (∃ k A q r, p = cut k A q r) ∨
      (∃ A m q, p = inversionAll A m q) ∨ (∃ A j q, p = inversionAnd A j q) ∨
      (∃ A q, p = inversionOr A q) ∨ (∃ k A q r, p = reduction k A q r) ∨
      (∃ q, p = cutEliminationZero q) ∨ (∃ q, p = cutElimination q) ∨
      ∃ Q v q, p = inductionRule Q v q := by
  have hp : p ≠ 0 := by
    rintro rfl
    rw [IsProper, properIndicator, recursion, CourseOfValues.TreeRec.result_eq,
      properIndicatorStep] at h
    simp [IsLocallyProperAt, fstIdx_zero] at h
  have e : p = node (fstIdx p) (data p) (left p) (right p) := by
    obtain ⟨t, x, rfl⟩ := (nil_or_adjoin p).resolve_left hp
    simp [node, data, left, right]
  rw [e] at h ⊢
  obtain ⟨hl, -, -⟩ := (isProper_node _ _ _ _).mp h
  generalize fstIdx p = t, data p = D, left p = l, right p = r at hl ⊢
  rcases hl with (⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩)
  · left
    use π₁ D, π₁ (π₂ D), π₁ (π₂ (π₂ D)), π₁ (π₂ (π₂ (π₂ D))), π₂ (π₂ (π₂ (π₂ D)))
    simp [embedding]
  · right; left
    use π₁ D, π₂ D
    simp [axiomLeaf]
  · right; right; left
    use π₁ D, π₂ D, l
    simp [accumulation]
  · right; right; right; left
    use π₁ D, π₂ D, l, r
    simp [cut]
  · right; right; right; right; left
    use π₁ D, π₂ D, l
    simp [inversionAll]
  · right; right; right; right; right; left
    use π₁ D, π₂ D, l
    simp [inversionAnd]
  · right; right; right; right; right; right; left
    use D, l
    simp [inversionOr]
  · right; right; right; right; right; right; right; left
    use π₁ D, π₂ D, l, r
    simp [reduction]
  · right; right; right; right; right; right; right; right; left
    use l
    simp [cutEliminationZero]
  · right; right; right; right; right; right; right; right; right; left
    use l
    simp [cutElimination]
  · right; right; right; right; right; right; right; right; right; right
    use π₁ D, π₂ D, l
    simp [inductionRule]

lemma IsProper.nf_ordinalTag (h : IsProper p) : NF (ordinalTag p) := by
  induction p using ISigma1.sigma1_order_induction
  · definability
  case ind p ih =>
    rcases h.cases with (⟨d, M, e, X, c, rfl⟩ | ⟨α, Γ, rfl⟩ | ⟨m, s, q, rfl⟩ | ⟨k, A, q, r, rfl⟩ |
      ⟨A, m, q, rfl⟩ | ⟨A, j, q, rfl⟩ | ⟨A, q, rfl⟩ | ⟨k, A, q, r, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ |
      ⟨Q, v, q, rfl⟩)
    · have : NF (embeddingOrdinal d c) := by
        unfold embeddingOrdinal
        split_ifs <;> exact nf_omegaMulAdd _ _
      simpa using this
    · simpa using (isProper_axiomLeaf.mp h).2.2.1
    · simpa using (isProper_accumulation.mp h).1.nf_top
    · simpa using nf_addTerm_zero (ih q (lt_cut_left k A q r) (isProper_cut.mp h).2.2.1) 1
    · simpa using ih q (lt_inversionAll A m q) (isProper_inversionAll.mp h).2.2
    · simpa using ih q (lt_inversionAnd A j q) (isProper_inversionAnd.mp h).2.2.2
    · simpa using ih q (lt_inversionOr A q) (isProper_inversionOr.mp h).2.2
    · obtain ⟨-, -, -, -, hm, hq, hr⟩ := isProper_reduction.mp h
      simpa using nf_meshingSum (ih q (lt_reduction_left k A q r) hq)
        (ih r (lt_reduction_right k A q r) hr) hm
    · simpa [ordinalThreePow] using nf_addTerm_zero_left (nf_addTerm_zero_zero _) _
    · simpa [nf_oadd_iff, nf_zero] using
        ih q (lt_cutElimination q) (isProper_cutElimination.mp h)
    · simpa using nf_addTerm_zero (ih q (lt_inductionRule Q v q) (isProper_inductionRule.mp h).2) 2

end PreProof

end FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof
