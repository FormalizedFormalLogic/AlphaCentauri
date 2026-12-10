module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation

/-!
# The order of ordinal notations in models of $\mathsf{I}\Sigma_1$

The comparison `ONote.cmp` and the normal forms `ONote.NF` on codes inside a model of
$\mathsf{I}\Sigma_1$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

variable {a b c d e n x : V}

lemma oadd_exponent_coefficient_tail (h : c ≠ 0) :
    oadd (exponent c) (coefficient c) (tail c) = c := by
  obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left h
  simp [oadd, exponent, coefficient, tail]

lemma coefficient_pos (c : V) : 0 < coefficient c := by simp [coefficient]

lemma coefficient_le (h : c ≠ 0) : coefficient c ≤ c := by
  obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left h
  simpa [coefficient, succ_le_iff_lt] using lt_of_le_of_lt (pi₁_le_self v) (lt_adjoin' x v)

@[simp]
lemma exponent_zero : exponent (0 : V) = 0 := by
  simpa [exponent, fstIdx] using pi₁_le_self (0 : V)

@[simp]
lemma tail_zero : tail (0 : V) = 0 := by
  have : π₂ (0 : V) = 0 := by simpa using pi₂_le_self (0 : V)
  simp [tail, sndIdx, this]

lemma exponent_le (c : V) : exponent c ≤ c := by
  rcases eq_or_ne c 0 with (rfl | h)
  · simp
  · exact (exponent_lt h).le

lemma tail_le (c : V) : tail c ≤ c := by
  rcases eq_or_ne c 0 with (rfl | h)
  · simp
  · exact (tail_lt h).le

section cmp

/-- The comparison at codes `a` and `b`, given the comparisons `r` of their exponents and `s` of
their tails; `0`, `1` and `2` stand for less, equal and greater. -/
noncomputable def cmpAux (a b r s : V) : V :=
  if a = 0 then if b = 0 then 1 else 0
  else if b = 0 then 2
  else if r ≠ 1 then r
  else if coefficient a < coefficient b then 0
  else if coefficient b < coefficient a then 2
  else s

def _root_.FFL.FirstOrder.Arithmetic.cmpAuxDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y a b r s.
    (a = 0 ∧ b = 0 ∧ y = 1) ∨ (a = 0 ∧ b ≠ 0 ∧ y = 0) ∨ (a ≠ 0 ∧ b = 0 ∧ y = 2) ∨
    (a ≠ 0 ∧ b ≠ 0 ∧ ((r ≠ 1 ∧ y = r) ∨
      (r = 1 ∧ ∃ m, !coefficientDef m a ∧ ∃ k, !coefficientDef k b ∧
        ((m < k ∧ y = 0) ∨ (k < m ∧ y = 2) ∨ (m = k ∧ y = s)))))”

instance cmpAux_defined : 𝚺ᴬ₁-Function₄ (cmpAux : V → V → V → V → V) via cmpAuxDef :=
  .mk fun v ↦ by
    simp only [cmpAuxDef, cmpAux]
    by_cases ha : v 1 = 0
    · by_cases hb : v 2 = 0 <;> simp [ha, hb]
    by_cases hb : v 2 = 0
    · simp [ha, hb]
    by_cases hr : v 3 = 1
    · rcases lt_trichotomy (coefficient (v 1)) (coefficient (v 2)) with (h | h | h)
      · simp [ha, hb, hr, h, h.not_gt, h.ne]
      · simp [ha, hb, hr, h]
      · simp [ha, hb, hr, h, h.not_gt, h.ne']
    · simp [ha, hb, hr]

def cmpBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T p. ∃ a, !pi₁Def a p ∧ ∃ b, !pi₂Def b p ∧
    ∃ ea, !exponentDef ea a ∧ ∃ eb, !exponentDef eb b ∧ ∃ q, !pairDef q ea eb ∧
    ∃ r, !znthDef r T q ∧ ∃ ta, !tailDef ta a ∧ ∃ tb, !tailDef tb b ∧ ∃ q', !pairDef q' ta tb ∧
    ∃ s, !znthDef s T q' ∧ !cmpAuxDef y a b r s”

noncomputable def cmpConstruction : CourseOfValues.Construction V cmpBlueprint where
  val _ p T := cmpAux (π₁ p) (π₂ p) (znth T ⟪exponent (π₁ p), exponent (π₂ p)⟫)
    (znth T ⟪tail (π₁ p), tail (π₂ p)⟫)
  val_defined := .mk fun w ↦ by simp [cmpBlueprint]

/-- The code of `ONote.cmp a b`: `0`, `1` and `2` stand for less, equal and greater. -/
noncomputable def cmp (a b : V) : V := cmpConstruction.result ![] ⟪a, b⟫

lemma cmp_eq (a b : V) :
    cmp a b = cmpAux a b (cmp (exponent a) (exponent b)) (cmp (tail a) (tail b)) := by
  let C : CourseOfValues.Construction V cmpBlueprint := cmpConstruction
  change C.result ![] ⟪a, b⟫ =
    cmpAux a b (C.result ![] ⟪exponent a, exponent b⟫) (C.result ![] ⟪tail a, tail b⟫)
  rw [C.result_eq]
  change cmpAux (π₁ ⟪a, b⟫) (π₂ ⟪a, b⟫) (znth (C.table ![] ⟪a, b⟫) ⟪exponent (π₁ ⟪a, b⟫),
    exponent (π₂ ⟪a, b⟫)⟫) (znth (C.table ![] ⟪a, b⟫) ⟪tail (π₁ ⟪a, b⟫), tail (π₂ ⟪a, b⟫)⟫) = _
  simp only [pi₁_pair, pi₂_pair]
  by_cases ha : a = 0
  · simp [cmpAux, ha]
  by_cases hb : b = 0
  · simp [cmpAux, ha, hb]
  rw [C.znth_table (pair_lt_pair (exponent_lt ha) (exponent_lt hb)),
    C.znth_table (pair_lt_pair (tail_lt ha) (tail_lt hb))]

def _root_.FFL.FirstOrder.Arithmetic.cmpDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y a b. ∃ p, !pairDef p a b ∧ !cmpBlueprint.resultDef y p”

instance cmp_defined : 𝚺ᴬ₁-Function₂ (cmp : V → V → V) via cmpDef := .mk fun v ↦ by
  simp [cmpDef, cmp, cmpConstruction.result_defined.iff, Matrix.empty_eq]

instance cmp_definable : 𝚺ᴬ₁-Function₂ (cmp : V → V → V) := cmp_defined.to_definable

@[simp]
lemma cmp_zero_zero : cmp (0 : V) 0 = 1 := by simp [cmp_eq (0 : V), cmpAux]

lemma cmp_zero_left (h : b ≠ 0) : cmp 0 b = 0 := by simp [cmp_eq 0 b, cmpAux, h]

lemma cmp_zero_right (h : a ≠ 0) : cmp a 0 = 2 := by simp [cmp_eq a 0, cmpAux, h]

lemma cmp_of_ne_zero (ha : a ≠ 0) (hb : b ≠ 0) : cmp a b =
    if cmp (exponent a) (exponent b) ≠ 1 then cmp (exponent a) (exponent b)
    else if coefficient a < coefficient b then 0
    else if coefficient b < coefficient a then 2
    else cmp (tail a) (tail b) := by
  simp [cmp_eq a b, cmpAux, ha, hb]

@[simp]
lemma cmp_self (a : V) : cmp a a = 1 := by
  induction a using ISigma1.sigma1_order_induction
  · definability
  case ind a ih =>
    rcases eq_or_ne a 0 with (rfl | ha)
    · simp
    · simp [cmp_of_ne_zero ha ha, ih _ (exponent_lt ha), ih _ (tail_lt ha)]

lemma eq_of_cmp_eq_one : cmp a b = 1 → a = b := by
  induction a using ISigma1.pi1_order_induction generalizing b
  · definability
  case ind a ih =>
    intro h
    rcases eq_or_ne a 0 with (rfl | ha) <;> rcases eq_or_ne b 0 with (rfl | hb)
    · rfl
    · simp [cmp_zero_left hb] at h
    · simp [cmp_zero_right ha] at h
    rw [cmp_of_ne_zero ha hb] at h
    by_cases he : cmp (exponent a) (exponent b) = 1
    · have hc : coefficient a = coefficient b := by
        by_contra hc
        rcases lt_or_gt_of_ne hc with (hc | hc) <;> simp [he, hc, hc.not_gt] at h
      simp only [he, ne_eq, not_true_eq_false, ↓reduceIte, hc, lt_self_iff_false] at h
      rw [← oadd_exponent_coefficient_tail ha, ← oadd_exponent_coefficient_tail hb,
        ih _ (exponent_lt ha) he, ih _ (tail_lt ha) h, hc]
    · simp [he] at h

lemma cmp_swap (a b : V) : cmp b a = 2 - cmp a b := by
  induction a using ISigma1.pi1_order_induction generalizing b
  · definability
  case ind a ih =>
    rcases eq_or_ne a 0 with (rfl | ha) <;> rcases eq_or_ne b 0 with (rfl | hb)
    · simp [one_add_one_eq_two.symm]
    · simp [cmp_zero_left hb, cmp_zero_right hb]
    · simp [cmp_zero_left ha, cmp_zero_right ha]
    rw [cmp_of_ne_zero ha hb, cmp_of_ne_zero hb ha, ih _ (exponent_lt ha), ih _ (tail_lt ha)]
    by_cases he : cmp (exponent a) (exponent b) = 1
    · rcases lt_trichotomy (coefficient a) (coefficient b) with (hc | hc | hc)
      · simp [he, hc, hc.not_gt, one_add_one_eq_two.symm]
      · simp [he, hc, one_add_one_eq_two.symm]
      · simp [he, hc, hc.not_gt, one_add_one_eq_two.symm]
    · have : 2 - cmp (exponent a) (exponent b) ≠ 1 := by
        intro h
        apply he
        rcases le_total (cmp (exponent a) (exponent b)) 2 with (hr | hr)
        · have := sub_add_self_of_le hr
          rw [h, ← one_add_one_eq_two] at this
          exact add_left_cancel this
        · simp [sub_eq_zero_iff_le.mpr hr] at h
      simp [he, this]

lemma cmp_eq_zero_iff (ha : a ≠ 0) (hb : b ≠ 0) : cmp a b = 0 ↔
    cmp (exponent a) (exponent b) = 0 ∨ cmp (exponent a) (exponent b) = 1 ∧
      (coefficient a < coefficient b ∨
        coefficient a = coefficient b ∧ cmp (tail a) (tail b) = 0) := by
  rw [cmp_of_ne_zero ha hb]
  by_cases he : cmp (exponent a) (exponent b) = 1
  · rcases lt_trichotomy (coefficient a) (coefficient b) with (hc | hc | hc)
    · simp [he, hc]
    · simp [he, hc]
    · simp [he, hc, hc.not_gt, hc.ne']
  · simp [he]

lemma cmp_trichotomy (a b : V) : cmp a b = 0 ∨ cmp a b = 1 ∨ cmp a b = 2 := by
  induction a using ISigma1.pi1_order_induction generalizing b
  · definability
  case ind a ih =>
    rcases eq_or_ne a 0 with (rfl | ha) <;> rcases eq_or_ne b 0 with (rfl | hb)
    · simp
    · simp [cmp_zero_left hb]
    · simp [cmp_zero_right ha]
    rw [cmp_of_ne_zero ha hb]
    by_cases he : cmp (exponent a) (exponent b) = 1
    · rcases lt_trichotomy (coefficient a) (coefficient b) with (hc | hc | hc)
      · simp [he, hc]
      · simpa [he, hc] using ih _ (tail_lt ha) (tail b)
      · simp [he, hc, hc.not_gt]
    · simpa [he] using ih _ (exponent_lt ha) (exponent b)

lemma cmp_trans_zero : cmp a b = 0 → cmp b c = 0 → cmp a c = 0 := by
  induction a using ISigma1.pi1_order_induction generalizing b c
  · definability
  case ind a ih =>
    intro hab hbc
    rcases eq_or_ne c 0 with (rfl | hc)
    · rcases eq_or_ne b 0 with (rfl | hb)
      · simp [cmp_zero_right, show a ≠ 0 by rintro rfl; simp at hab] at hab
      · simp [cmp_zero_right hb] at hbc
    rcases eq_or_ne a 0 with (rfl | ha)
    · exact cmp_zero_left hc
    have hb : b ≠ 0 := by rintro rfl; simp [cmp_zero_right ha] at hab
    rw [cmp_eq_zero_iff ha hb] at hab
    rw [cmp_eq_zero_iff hb hc] at hbc
    apply (cmp_eq_zero_iff ha hc).mpr
    rcases hab with (h₁ | ⟨h₁, h₂⟩) <;> rcases hbc with (h₃ | ⟨h₃, h₄⟩)
    · exact Or.inl <| ih _ (exponent_lt ha) h₁ h₃
    · rw [← eq_of_cmp_eq_one h₃]
      exact Or.inl h₁
    · rw [eq_of_cmp_eq_one h₁]
      exact Or.inl h₃
    · rw [eq_of_cmp_eq_one h₁]
      refine Or.inr ⟨h₃, ?_⟩
      rcases h₂ with (h₂ | ⟨h₂, h₅⟩) <;> rcases h₄ with (h₄ | ⟨h₄, h₆⟩)
      · exact Or.inl (h₂.trans h₄)
      · exact Or.inl (h₄ ▸ h₂)
      · exact Or.inl (h₂ ▸ h₄)
      · exact Or.inr ⟨h₂.trans h₄, ih _ (tail_lt ha) h₅ h₆⟩

/-- The code of an `Ordering` in `cmp`. -/
def orderingCode : Ordering → ℕ
  | .lt => 0
  | .eq => 1
  | .gt => 2

lemma cmp_quote (a b : ONote) : cmp (⌜a⌝ : V) ⌜b⌝ = (orderingCode (a.cmp b) : V) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [ONote.cmp, orderingCode]
    | oadd e n a => simp [cmp_zero_left, ONote.cmp, orderingCode]
  | oadd e n a ihe iha =>
    cases b with
    | zero => simp [cmp_zero_right, ONote.cmp, orderingCode]
    | oadd e' n' a' =>
      have hn : ((n : ℕ) : V) ≠ 0 := by simp
      have hn' : ((n' : ℕ) : V) ≠ 0 := by simp
      rw [quote_oadd, quote_oadd, cmp_of_ne_zero (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _)]
      simp only [exponent_oadd, tail_oadd, coefficient_oadd _ _ hn, coefficient_oadd _ _ hn',
        ihe, iha, ONote.cmp]
      rcases e.cmp e'
      · simp [orderingCode]
      · rcases lt_trichotomy n n' with (hc | rfl | hc)
        · simp [orderingCode, hc, _root_.cmp, cmpUsing]
        · simp [orderingCode, _root_.cmp, cmpUsing]
        · simp [orderingCode, hc, hc.not_gt, _root_.cmp, cmpUsing]
      · simp [orderingCode]

end cmp

section lt

/-- `Lt a b` states that the notation coded by `a` is less than that coded by `b`, as compared by
`ONote.cmp`. -/
def Lt (a b : V) : Prop := cmp a b = 0

def _root_.FFL.FirstOrder.Arithmetic.ordinalNotationLtDef : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “a b. ∃ c, !cmpDef c a b ∧ c = 0”)
  (.mkPi “a b. ∀ c, !cmpDef c a b → c = 0”)

instance lt_defined : 𝚫ᴬ₁-Relation (Lt : V → V → Prop) via ordinalNotationLtDef :=
  .mk ⟨by intro v; simp [ordinalNotationLtDef], by intro v; simp [ordinalNotationLtDef, Lt]⟩

instance lt_definable : 𝚫ᴬ₁-Relation (Lt : V → V → Prop) := lt_defined.to_definable

instance lt_definable' (Γ m) : Γᴬ_[m + 1]-Relation (Lt : V → V → Prop) := lt_definable.of_deltaOne

lemma Lt.irrefl (a : V) : ¬Lt a a := by simp [Lt]

lemma Lt.trans (h₁ : Lt a b) (h₂ : Lt b c) : Lt a c := cmp_trans_zero h₁ h₂

lemma Lt.ne (h : Lt a b) : a ≠ b := by
  rintro rfl
  exact Lt.irrefl a h

lemma Lt.asymm (h : Lt a b) : ¬Lt b a := by
  intro h'
  exact Lt.irrefl a (h.trans h')

lemma Lt.trichotomy (a b : V) : Lt a b ∨ a = b ∨ Lt b a := by
  rcases cmp_trichotomy a b with (h | h | h)
  · exact Or.inl h
  · exact Or.inr <| Or.inl <| eq_of_cmp_eq_one h
  · right; right
    change cmp b a = 0
    simp [cmp_swap a b, h]

lemma cmp_eq_one_iff : cmp a b = 1 ↔ a = b := by
  constructor
  · exact eq_of_cmp_eq_one
  · rintro rfl
    exact cmp_self a

lemma lt_iff (ha : a ≠ 0) (hb : b ≠ 0) : Lt a b ↔
    Lt (exponent a) (exponent b) ∨ exponent a = exponent b ∧
      (coefficient a < coefficient b ∨ coefficient a = coefficient b ∧ Lt (tail a) (tail b)) := by
  simp only [Lt, cmp_eq_zero_iff ha hb, cmp_eq_one_iff]

lemma zero_lt (h : b ≠ 0) : Lt 0 b := cmp_zero_left h

@[simp]
lemma not_lt_zero (a : V) : ¬Lt a 0 := by
  rcases eq_or_ne a 0 with (rfl | ha)
  · exact Lt.irrefl 0
  · simp [Lt, cmp_zero_right ha]

lemma Lt.ne_zero (h : Lt a b) : b ≠ 0 := by
  rintro rfl
  exact not_lt_zero a h

lemma Lt.exponent_le (ha : a ≠ 0) (h : Lt a b) :
    Lt (exponent a) (exponent b) ∨ exponent a = exponent b := by
  rcases (lt_iff ha h.ne_zero).mp h with (h | ⟨h, _⟩)
  · exact Or.inl h
  · exact Or.inr h

lemma lt_quote_iff {a b : ONote} [a.NF] [b.NF] : Lt (⌜a⌝ : V) ⌜b⌝ ↔ a < b := by
  rw [Lt, cmp_quote, ← (ONote.cmp_compares a b).eq_lt]
  rcases a.cmp b <;> simp [orderingCode]

end lt

section normalForm

/-- The value of `normalFormIndicator` at `c`, given its values `r` at `exponent c` and `s` at
`tail c`. -/
noncomputable def normalFormIndicatorAux (c r s : V) : V :=
  if c = 0 then 1
  else if r = 1 ∧ s = 1 ∧ (tail c = 0 ∨ cmp (exponent (tail c)) (exponent c) = 0) then 1 else 0

def _root_.FFL.FirstOrder.Arithmetic.normalFormIndicatorAuxDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y c r s. (c = 0 ∧ y = 1) ∨
    (c ≠ 0 ∧ ∃ e, !exponentDef e c ∧ ∃ a, !tailDef a c ∧ ∃ ea, !exponentDef ea a ∧
      ∃ k, !cmpDef k ea e ∧
      ((r = 1 ∧ s = 1 ∧ (a = 0 ∨ k = 0) ∧ y = 1) ∨ (¬(r = 1 ∧ s = 1 ∧ (a = 0 ∨ k = 0)) ∧ y = 0)))”

instance normalFormIndicatorAux_defined :
    𝚺ᴬ₁-Function₃ (normalFormIndicatorAux : V → V → V → V) via normalFormIndicatorAuxDef :=
  .mk fun v ↦ by
    simp only [normalFormIndicatorAuxDef, normalFormIndicatorAux]
    by_cases h : v 1 = 0
    · simp [h]
    by_cases h₁ : v 2 = 1 <;> by_cases h₂ : v 3 = 1 <;> by_cases h₃ : tail (v 1) = 0 <;>
      by_cases h₄ : cmp (exponent (tail (v 1))) (exponent (v 1)) = 0 <;> simp [h, h₁, h₂, h₃, h₄]

def normalFormIndicatorBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ e, !exponentDef e c ∧ ∃ r, !znthDef r T e ∧
    ∃ a, !tailDef a c ∧ ∃ s, !znthDef s T a ∧ !normalFormIndicatorAuxDef y c r s”

noncomputable def normalFormIndicatorConstruction :
    CourseOfValues.Construction V normalFormIndicatorBlueprint where
  val _ c T := normalFormIndicatorAux c (znth T (exponent c)) (znth T (tail c))
  val_defined := .mk fun w ↦ by simp [normalFormIndicatorBlueprint]

/-- `1` if `c` codes a notation in normal form, `0` otherwise. -/
noncomputable def normalFormIndicator (c : V) : V := normalFormIndicatorConstruction.result ![] c

lemma normalFormIndicator_eq (c : V) : normalFormIndicator c =
    normalFormIndicatorAux c (normalFormIndicator (exponent c)) (normalFormIndicator (tail c)) := by
  let C : CourseOfValues.Construction V normalFormIndicatorBlueprint :=
    normalFormIndicatorConstruction
  change C.result ![] c =
    normalFormIndicatorAux c (C.result ![] (exponent c)) (C.result ![] (tail c))
  rw [C.result_eq]
  change normalFormIndicatorAux c (znth (C.table ![] c) (exponent c))
    (znth (C.table ![] c) (tail c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [normalFormIndicatorAux]
  · rw [C.znth_table (tail_lt hc), C.znth_table (exponent_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.normalFormIndicatorDef : 𝚺ᴬ₁.Semisentence 2 :=
  normalFormIndicatorBlueprint.resultDef

instance normalFormIndicator_defined :
    𝚺ᴬ₁-Function₁ (normalFormIndicator : V → V) via normalFormIndicatorDef := .mk fun v ↦ by
  simp [normalFormIndicatorDef, normalFormIndicator,
    normalFormIndicatorConstruction.result_defined.iff, Matrix.empty_eq]

/-- `NF c` states that `c` codes a notation in normal form, as `ONote.NF`. -/
def NF (c : V) : Prop := normalFormIndicator c = 1

def _root_.FFL.FirstOrder.Arithmetic.ordinalNotationNFDef : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “c. ∃ y, !normalFormIndicatorDef y c ∧ y = 1”)
  (.mkPi “c. ∀ y, !normalFormIndicatorDef y c → y = 1”)

instance nf_defined : 𝚫ᴬ₁-Predicate (NF : V → Prop) via ordinalNotationNFDef :=
  .mk ⟨by intro v; simp [ordinalNotationNFDef], by intro v; simp [ordinalNotationNFDef, NF]⟩

instance nf_definable : 𝚫ᴬ₁-Predicate (NF : V → Prop) := nf_defined.to_definable

instance nf_definable' (Γ m) : Γᴬ_[m + 1]-Predicate (NF : V → Prop) := nf_definable.of_deltaOne

@[simp]
lemma nf_zero : NF (0 : V) := by simp [NF, normalFormIndicator_eq (0 : V), normalFormIndicatorAux]

lemma nf_iff (h : c ≠ 0) : NF c ↔
    NF (exponent c) ∧ NF (tail c) ∧ (tail c = 0 ∨ Lt (exponent (tail c)) (exponent c)) := by
  rw [NF, normalFormIndicator_eq c]
  by_cases h₁ : NF (exponent c) <;> by_cases h₂ : NF (tail c) <;> by_cases h₃ : tail c = 0 <;>
    by_cases h₄ : Lt (exponent (tail c)) (exponent c) <;>
    simp_all [normalFormIndicatorAux, NF, Lt]

lemma nf_oadd_iff : NF (oadd e n a) ↔ NF e ∧ NF a ∧ (a = 0 ∨ Lt (exponent a) e) := by
  simpa using nf_iff (oadd_ne_zero e n a)

lemma NF.fst (h : NF c) : NF (exponent c) := by
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp
  · exact ((nf_iff hc).mp h).1

lemma NF.snd (h : NF c) : NF (tail c) := by
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp
  · exact ((nf_iff hc).mp h).2.1

lemma nf_quote (o : ONote) : NF (⌜o⌝ : V) ↔ o.NF := by
  induction o with
  | zero => simpa using ONote.NF.zero
  | oadd e n a ihe iha =>
    rw [quote_oadd, nf_oadd_iff, ihe, iha]
    constructor
    · rintro ⟨he, ha, h⟩
      apply ONote.NF.oadd he n
      apply ONote.nfBelow_iff_topBelow.mpr ⟨ha, ?_⟩
      cases a with
      | zero => trivial
      | oadd e' n' a' =>
        change e'.cmp e = .lt
        simp only [quote_oadd, oadd_ne_zero, false_or, exponent_oadd, Lt, cmp_quote] at h
        rcases hc : e'.cmp e <;> simp_all [orderingCode]
    · intro h
      have he := h.fst
      obtain ⟨ha, ht⟩ := ONote.nfBelow_iff_topBelow.mp h.snd'
      refine ⟨he, ha, ?_⟩
      cases a with
      | zero => simp
      | oadd e' n' a' =>
        change e'.cmp e = .lt at ht
        simp [Lt, cmp_quote, ht, orderingCode]

lemma quote_ofNat_succ (k : ℕ) : (⌜ONote.ofNat (k + 1)⌝ : V) = oadd 0 ((k + 1 : ℕ) : V) 0 := by
  simp [ONote.ofNat_succ]

lemma exists_eq_quote_ofNat_of_lt {c : ℕ} (hd : NF d) (h : Lt d ⌜ONote.ofNat c⌝) :
    ∃ i < c, d = ⌜ONote.ofNat i⌝ := by
  rcases c with (_ | k)
  · simp at h
  rw [quote_ofNat_succ] at h
  rcases eq_or_ne d 0 with (rfl | hd₀)
  · exact ⟨0, by simp, by simp⟩
  have hk : ((k + 1 : ℕ) : V) ≠ 0 := by simp
  rcases (lt_iff hd₀ (oadd_ne_zero _ _ _)).mp h with (h₁ | ⟨h₁, h₂ | ⟨_, h₂⟩⟩)
  · simp at h₁
  · have hde : exponent d = 0 := by simpa using h₁
    have hdt : tail d = 0 := by
      by_contra hdt
      have := ((nf_iff hd₀).mp hd).2.2.resolve_left hdt
      simp [hde] at this
    rw [coefficient_oadd _ _ hk] at h₂
    obtain ⟨m, hm⟩ := eq_nat_of_lt_nat h₂
    have hm₀ : m ≠ 0 := by
      rintro rfl
      exact (coefficient_pos d).ne' (by simpa using hm)
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    refine ⟨j + 1, by simpa [hm] using h₂, ?_⟩
    rw [quote_ofNat_succ, ← oadd_exponent_coefficient_tail hd₀, hde, hm, hdt]
  · simp at h₂


end normalForm

section fundamentalSequence

lemma oaddPred_one (e t : V) : oaddPred e 1 t = t := by simp [oaddPred]

lemma oaddPred_of_ne_one (h : n ≠ 1) (e t : V) : oaddPred e n t = oadd e (n - 1) t := by
  simp [oaddPred, h]

lemma sub_one_ne_zero_of_coefficient (h : coefficient c ≠ 1) : coefficient c - 1 ≠ 0 := by
  intro h'
  have := coefficient_pos c
  have : coefficient c ≤ 1 := by simpa using h'
  exact h (le_antisymm this (pos_iff_one_le.mp (coefficient_pos c)))

lemma fundamentalSequence_zero (x : V) : fundamentalSequence x (0 : V) = ⟪0, 0⟫ := by
  rw [fundamentalSequence_eq]
  simp [fundamentalSequenceAux]

lemma fundamentalSequence_of_tail_ne_zero (h : tail c ≠ 0) : fundamentalSequence x c =
    ⟪π₁ (fundamentalSequence x (tail c)),
      oadd (exponent c) (coefficient c) (π₂ (fundamentalSequence x (tail c)))⟫ := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h
  rw [fundamentalSequence_eq]
  simp [fundamentalSequenceAux, hc, h]

lemma fundamentalSequence_of_tail_eq_zero (hc : c ≠ 0) (h : tail c = 0) : fundamentalSequence x c =
    if π₁ (fundamentalSequence x (exponent c)) = 0 then ⟪1, oaddPred 0 (coefficient c) 0⟫
    else if π₁ (fundamentalSequence x (exponent c)) = 1 then
      ⟪2, oaddPred (exponent c) (coefficient c)
        (oadd (π₂ (fundamentalSequence x (exponent c))) (x + 1) 0)⟫
    else ⟪2, oaddPred (exponent c) (coefficient c)
      (oadd (π₂ (fundamentalSequence x (exponent c))) 1 0)⟫ := by
  rw [fundamentalSequence_eq]
  simp [fundamentalSequenceAux, hc, h]

lemma pi₁_fundamentalSequence_eq_zero_iff : π₁ (fundamentalSequence x c) = 0 ↔ c = 0 := by
  induction c using ISigma1.pi1_order_induction generalizing x
  · definability
  case ind c ih =>
    rcases eq_or_ne c 0 with (rfl | hc)
    · simp [fundamentalSequence_zero]
    simp only [hc, iff_false]
    rcases eq_or_ne (tail c) 0 with (ht | ht)
    · rw [fundamentalSequence_of_tail_eq_zero hc ht]
      split_ifs <;> simp
    · rw [fundamentalSequence_of_tail_ne_zero ht, pi₁_pair, ih _ (tail_lt hc)]
      exact ht

lemma pi₁_fundamentalSequence_of_ne_zero (hc : c ≠ 0) :
    π₁ (fundamentalSequence x c) = 1 ∨ π₁ (fundamentalSequence x c) = 2 := by
  induction c using ISigma1.pi1_order_induction generalizing x
  · definability
  case ind c ih =>
    rcases eq_or_ne (tail c) 0 with (ht | ht)
    · rw [fundamentalSequence_of_tail_eq_zero hc ht]
      split_ifs <;> simp
    · rw [fundamentalSequence_of_tail_ne_zero ht, pi₁_pair]
      exact ih _ (tail_lt hc) ht

lemma pi₁_fundamentalSequence_eq (x y c : V) :
    π₁ (fundamentalSequence x c) = π₁ (fundamentalSequence y c) := by
  induction c using ISigma1.pi1_order_induction generalizing x y
  · definability
  case ind c ih =>
    rcases eq_or_ne c 0 with (rfl | hc)
    · simp [fundamentalSequence_zero]
    rcases eq_or_ne (tail c) 0 with (ht | ht)
    · have h := ih _ (exponent_lt hc) x y
      rw [fundamentalSequence_of_tail_eq_zero hc ht, fundamentalSequence_of_tail_eq_zero hc ht, h]
      split_ifs <;> simp
    · rw [fundamentalSequence_of_tail_ne_zero ht, fundamentalSequence_of_tail_ne_zero ht, pi₁_pair,
        pi₁_pair, ih _ (tail_lt hc)]

lemma fundamentalSequence_eq_of_eq_succ (h : fundamentalSequence x c = ⟪1, d⟫) (y : V) :
    fundamentalSequence y c = ⟪1, d⟫ := by
  replace h : π₁ (fundamentalSequence x c) = 1 ∧ fundamentalSequence x c = ⟪1, d⟫ :=
    ⟨by simp [h], h⟩
  rw [← h.2]
  replace h := h.1
  induction c using ISigma1.pi1_order_induction generalizing x y
  · definability
  case ind c ih =>
    rcases eq_or_ne c 0 with (rfl | hc)
    · simp [fundamentalSequence_zero]
    rcases eq_or_ne (tail c) 0 with (ht | ht)
    · rw [fundamentalSequence_of_tail_eq_zero hc ht] at h ⊢
      rw [fundamentalSequence_of_tail_eq_zero hc ht, pi₁_fundamentalSequence_eq y x]
      split_ifs at h ⊢ <;> simp_all
    · rw [fundamentalSequence_of_tail_ne_zero ht, pi₁_pair] at h
      rw [fundamentalSequence_of_tail_ne_zero ht, fundamentalSequence_of_tail_ne_zero ht,
        ih _ (tail_lt hc) y h]

lemma NF.fundamentalSequence_lt (h : NF c) (hc : c ≠ 0) (x : V) :
    NF (π₂ (fundamentalSequence x c)) ∧ Lt (π₂ (fundamentalSequence x c)) c := by
  induction c using ISigma1.pi1_order_induction generalizing x
  · definability
  case ind c ih =>
    have hn : coefficient c ≠ 0 := (coefficient_pos c).ne'
    rcases eq_or_ne (tail c) 0 with (ht | ht)
    · rw [fundamentalSequence_of_tail_eq_zero hc ht]
      by_cases k₀ : π₁ (fundamentalSequence x (exponent c)) = 0
      · have he : exponent c = 0 := pi₁_fundamentalSequence_eq_zero_iff.mp k₀
        simp only [k₀, ↓reduceIte, pi₂_pair]
        by_cases hn₁ : coefficient c = 1
        · simpa [oaddPred_one, hn₁] using zero_lt hc
        rw [oaddPred_of_ne_one hn₁]
        have hn' := sub_one_ne_zero_of_coefficient hn₁
        refine ⟨by simp [nf_oadd_iff], (lt_iff (oadd_ne_zero _ _ _) hc).mpr ?_⟩
        simp [coefficient_oadd _ _ hn', he, pos_iff_ne_zero.mpr hn]
      have hne : exponent c ≠ 0 := fun h' ↦ k₀ (pi₁_fundamentalSequence_eq_zero_iff.mpr h')
      obtain ⟨hd, hdl⟩ := ih _ (exponent_lt hc) h.fst hne x
      have key : ∀ m ≠ (0 : V), NF (oaddPred (exponent c) (coefficient c)
          (oadd (π₂ (fundamentalSequence x (exponent c))) m 0)) ∧
          Lt (oaddPred (exponent c) (coefficient c)
            (oadd (π₂ (fundamentalSequence x (exponent c))) m 0)) c := by
        intro m hm
        have ht' : NF (oadd (π₂ (fundamentalSequence x (exponent c))) m 0) := by
          simp [nf_oadd_iff, hd]
        by_cases hn₁ : coefficient c = 1
        · rw [hn₁, oaddPred_one]
          refine ⟨ht', (lt_iff (oadd_ne_zero _ _ _) hc).mpr (Or.inl ?_)⟩
          simpa using hdl
        rw [oaddPred_of_ne_one hn₁]
        have hn' := sub_one_ne_zero_of_coefficient hn₁
        refine ⟨nf_oadd_iff.mpr ⟨h.fst, ht', Or.inr (by simpa using hdl)⟩,
          (lt_iff (oadd_ne_zero _ _ _) hc).mpr ?_⟩
        simp [coefficient_oadd _ _ hn', pos_iff_ne_zero.mpr hn]
      by_cases k₁ : π₁ (fundamentalSequence x (exponent c)) = 1
      · simpa [k₀, k₁] using key (x + 1) (by simp)
      · simpa [k₀, k₁] using key 1 (by simp)
    · rw [fundamentalSequence_of_tail_ne_zero ht, pi₂_pair]
      obtain ⟨hd, hdl⟩ := ih _ (tail_lt hc) h.snd ht x
      have hct := ((nf_iff hc).mp h).2.2.resolve_left ht
      refine ⟨nf_oadd_iff.mpr ⟨h.fst, hd, ?_⟩, (lt_iff (oadd_ne_zero _ _ _) hc).mpr ?_⟩
      · rcases eq_or_ne (π₂ (fundamentalSequence x (tail c))) 0 with (h₀ | h₀)
        · exact Or.inl h₀
        · rcases hdl.exponent_le h₀ with (h' | h')
          · exact Or.inr (h'.trans hct)
          · exact Or.inr (h' ▸ hct)
      · simp [coefficient_oadd _ _ hn, hdl]

lemma NF.fundamentalSequence_cases (h : NF c) (x : V) :
    fundamentalSequence x c = ⟪0, 0⟫ ∨ ∃ d, (fundamentalSequence x c = ⟪1, d⟫ ∨
      fundamentalSequence x c = ⟪2, d⟫) ∧ NF d ∧ Lt d c := by
  rcases eq_or_ne c 0 with (rfl | hc)
  · exact Or.inl (fundamentalSequence_zero x)
  right
  use π₂ (fundamentalSequence x c)
  refine ⟨?_, h.fundamentalSequence_lt hc x⟩
  rcases pi₁_fundamentalSequence_of_ne_zero (x := x) hc with (h₁ | h₁)
  · left
    rw [← h₁, pair_unpair]
  · right
    rw [← h₁, pair_unpair]

lemma lt_of_fundamentalSequence_eq_succ {p : V} (hc : NF c) (hp : fundamentalSequence x c = ⟪1, p⟫)
    (hd : NF d) (h : Lt d c) : Lt d p ∨ d = p := by
  induction c using ISigma1.pi1_order_induction generalizing p d
  · definability
  case ind c ih =>
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp [fundamentalSequence_zero] at hp
    have hn : coefficient c ≠ 0 := (coefficient_pos c).ne'
    rcases eq_or_ne (tail c) 0 with (ht | ht)
    · rw [fundamentalSequence_of_tail_eq_zero hc₀ ht] at hp
      by_cases k₀ : π₁ (fundamentalSequence x (exponent c)) = 0
      · have he : exponent c = 0 := pi₁_fundamentalSequence_eq_zero_iff.mp k₀
        simp only [k₀, ↓reduceIte, pair_ext_iff, true_and] at hp
        subst hp
        rcases eq_or_ne d 0 with (rfl | hd₀)
        · by_cases hn₁ : coefficient c = 1
          · simp [hn₁, oaddPred_one]
          · simp [oaddPred_of_ne_one hn₁, zero_lt]
        rcases (lt_iff hd₀ hc₀).mp h with (h₁ | ⟨h₁, h₂ | ⟨_, h₂⟩⟩)
        · simp [he] at h₁
        swap
        · simp [ht] at h₂
        have hde : exponent d = 0 := h₁.trans he
        have hdt : tail d = 0 := by
          by_contra hdt
          have := ((nf_iff hd₀).mp hd).2.2.resolve_left hdt
          simp [hde] at this
        have hn₁ : coefficient c ≠ 1 := by
          intro hn₁
          have := pos_iff_one_le.mp (coefficient_pos d)
          simp only [hn₁] at h₂
          exact (lt_irrefl _) (lt_of_le_of_lt this h₂)
        have hn' := sub_one_ne_zero_of_coefficient hn₁
        rw [oaddPred_of_ne_one hn₁]
        have hle : coefficient d ≤ coefficient c - 1 := by
          rw [← lt_succ_iff_le, sub_add_self_of_le (pos_iff_one_le.mp (coefficient_pos c))]
          exact h₂
        rcases hle.lt_or_eq with (hlt | heq)
        · exact Or.inl <| (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr <| by
            simp [coefficient_oadd _ _ hn', hde, hlt]
        · right
          rw [← oadd_exponent_coefficient_tail hd₀, hde, heq, hdt]
      · split_ifs at hp <;> simp at hp
    · rw [fundamentalSequence_of_tail_ne_zero ht, pair_ext_iff] at hp
      have hp' : fundamentalSequence x (tail c) = ⟪1, π₂ (fundamentalSequence x (tail c))⟫ := by
        rw [← hp.1, pair_unpair]
      rw [← hp.2]
      rcases eq_or_ne d 0 with (rfl | hd₀)
      · exact Or.inl (zero_lt (oadd_ne_zero _ _ _))
      rcases (lt_iff hd₀ hc₀).mp h with (h₁ | ⟨h₁, h₂ | ⟨h₂, h₃⟩⟩)
      · exact Or.inl <| (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr <| by simp [h₁]
      · exact Or.inl <| (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr <| by
          simp [coefficient_oadd _ _ hn, h₁, h₂]
      · rcases ih _ (tail_lt hc₀) hc.snd hp' hd.snd h₃ with (h₄ | h₄)
        · exact Or.inl <| (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr <| by
            simp [coefficient_oadd _ _ hn, h₁, h₂, h₄]
        · right
          rw [← oadd_exponent_coefficient_tail hd₀, h₁, h₂, h₄]

lemma eq_pair_of_pi₁_eq {s j : V} (h : π₁ s = j) : s = ⟪j, π₂ s⟫ := by rw [← h, pair_unpair]

lemma oaddPred_ne_zero {t : V} (h : t ≠ 0) (e n : V) : oaddPred e n t ≠ 0 := by
  unfold oaddPred
  split_ifs <;> simp [h]

lemma ne_zero_of_fundamentalSequence_eq_limit (h : fundamentalSequence x c = ⟪2, d⟫) : d ≠ 0 := by
  replace h : π₁ (fundamentalSequence x c) = 2 ∧ π₂ (fundamentalSequence x c) = d := by simp [h]
  rw [← h.2]
  replace h := h.1
  have hc : c ≠ 0 := by
    rintro rfl
    simp [fundamentalSequence_zero] at h
  rcases eq_or_ne (tail c) 0 with (ht | ht)
  · rw [fundamentalSequence_of_tail_eq_zero hc ht] at h ⊢
    split_ifs at h ⊢ <;> simp_all [oaddPred_ne_zero]
  · rw [fundamentalSequence_of_tail_ne_zero ht]
    simp

lemma exists_lt_fundamentalSequence_of_limit {l : V} (hc : NF c)
    (hl : fundamentalSequence 0 c = ⟪2, l⟫) (hd : NF d) (h : Lt d c) :
    ∃ x ≤ d, Lt d (π₂ (fundamentalSequence x c)) := by
  replace hl : π₁ (fundamentalSequence 0 c) = 2 := by simp [hl]
  induction c using ISigma1.pi1_order_induction generalizing d
  · definability
  case ind c ih =>
    have hl' (x : V) : π₁ (fundamentalSequence x c) = 2 :=
      (pi₁_fundamentalSequence_eq x 0 c).trans hl
    have hc₀ : c ≠ 0 := h.ne_zero
    have hn : coefficient c ≠ 0 := (coefficient_pos c).ne'
    rcases eq_or_ne d 0 with (rfl | hd₀)
    · use 0
      exact ⟨le_rfl, zero_lt (ne_zero_of_fundamentalSequence_eq_limit (eq_pair_of_pi₁_eq (hl' 0)))⟩
    rcases eq_or_ne (tail c) 0 with (ht | ht)
    · have hk (x : V) : π₁ (fundamentalSequence x (exponent c)) ≠ 0 := by
        intro hk
        have := hl' x
        rw [fundamentalSequence_of_tail_eq_zero hc₀ ht] at this
        simp [hk] at this
      have he₀ : exponent c ≠ 0 := fun he ↦ hk 0 (pi₁_fundamentalSequence_eq_zero_iff.mpr he)
      obtain ⟨j, hj⟩ : ∃ j, π₁ (fundamentalSequence 0 (exponent c)) = j := ⟨_, rfl⟩
      have hjx (x : V) : π₁ (fundamentalSequence x (exponent c)) = j :=
        (pi₁_fundamentalSequence_eq x 0 _).trans hj
      have hj₀ : j ≠ 0 := hj ▸ hk 0
      have hcx (x : V) : π₂ (fundamentalSequence x c) = oaddPred (exponent c) (coefficient c)
          (oadd (π₂ (fundamentalSequence x (exponent c))) (if j = 1 then x + 1 else 1) 0) := by
        rw [fundamentalSequence_of_tail_eq_zero hc₀ ht, hjx x]
        by_cases hj₁ : j = 1 <;> simp [hj₀, hj₁]
      have hS : ∀ η, NF η → η ≠ 0 → Lt (exponent η) (exponent c) → ∃ x ≤ η,
          Lt η (oadd (π₂ (fundamentalSequence x (exponent c))) (if j = 1 then x + 1 else 1) 0) := by
        intro η hη hη₀ hηe
        by_cases hj₁ : j = 1
        · have hp : fundamentalSequence 0 (exponent c) =
              ⟪1, π₂ (fundamentalSequence 0 (exponent c))⟫ := by
            rw [← hj₁, ← hj]
            exact (pair_unpair _).symm
          have hpx (x : V) :
              fundamentalSequence x (exponent c) = fundamentalSequence 0 (exponent c) :=
            (fundamentalSequence_eq_of_eq_succ hp x).trans hp.symm
          rcases lt_of_fundamentalSequence_eq_succ hc.fst hp hη.fst hηe with (h₁ | h₁)
          · use 0
            refine ⟨zero_le, (lt_iff hη₀ (oadd_ne_zero _ _ _)).mpr (Or.inl ?_)⟩
            simpa [hpx 0] using h₁
          · use coefficient η
            refine ⟨coefficient_le hη₀,
              (lt_iff hη₀ (oadd_ne_zero _ _ _)).mpr (Or.inr ⟨?_, Or.inl ?_⟩)⟩
            · simp [hpx, h₁]
            · simp [hj₁, coefficient_oadd]
        · have hl₀ : π₁ (fundamentalSequence 0 (exponent c)) = 2 :=
            (pi₁_fundamentalSequence_of_ne_zero he₀).resolve_left (hj ▸ hj₁)
          obtain ⟨x, hx, hlt⟩ := ih _ (exponent_lt hc₀) hc.fst hη.fst hηe hl₀
          use x
          refine ⟨hx.trans (exponent_le η), (lt_iff hη₀ (oadd_ne_zero _ _ _)).mpr (Or.inl ?_)⟩
          simpa [hj₁] using hlt
      rcases (lt_iff hd₀ hc₀).mp h with (h₁ | ⟨h₁, h₂ | ⟨_, h₂⟩⟩)
      · by_cases hn₁ : coefficient c = 1
        · obtain ⟨x, hx, hlt⟩ := hS d hd hd₀ h₁
          use x
          rw [hcx, hn₁, oaddPred_one]
          exact ⟨hx, hlt⟩
        · use 0
          rw [hcx, oaddPred_of_ne_one hn₁]
          exact ⟨zero_le, (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr (Or.inl (by simpa using h₁))⟩
      · have hn₁ : coefficient c ≠ 1 := by
          intro hn₁
          have := pos_iff_one_le.mp (coefficient_pos d)
          simp only [hn₁] at h₂
          exact (lt_irrefl _) (lt_of_le_of_lt this h₂)
        have hn' := sub_one_ne_zero_of_coefficient hn₁
        have hle : coefficient d ≤ coefficient c - 1 := by
          rw [← lt_succ_iff_le, sub_add_self_of_le (pos_iff_one_le.mp (coefficient_pos c))]
          exact h₂
        simp only [hcx, oaddPred_of_ne_one hn₁]
        rcases hle.lt_or_eq with (hlt | heq)
        · use 0
          refine ⟨zero_le, (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr (Or.inr ⟨?_, Or.inl ?_⟩)⟩
          · simp [h₁]
          · simp [coefficient_oadd _ _ hn', hlt]
        rcases eq_or_ne (tail d) 0 with (hdt | hdt)
        · use 0
          refine ⟨zero_le, (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr
            (Or.inr ⟨by simp [h₁], Or.inr ⟨by simp [coefficient_oadd _ _ hn', heq], ?_⟩⟩)⟩
          simpa [hdt] using zero_lt (oadd_ne_zero _ _ _)
        · have := ((nf_iff hd₀).mp hd).2.2.resolve_left hdt
          obtain ⟨x, hx, hlt⟩ := hS (tail d) hd.snd hdt (h₁ ▸ this)
          use x
          refine ⟨hx.trans (tail_le d), (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr
            (Or.inr ⟨by simp [h₁], Or.inr ⟨by simp [coefficient_oadd _ _ hn', heq], ?_⟩⟩)⟩
          simpa using hlt
      · simp [ht] at h₂
    · have hlt' : π₁ (fundamentalSequence 0 (tail c)) = 2 := by
        simpa [fundamentalSequence_of_tail_ne_zero ht] using hl
      simp only [fundamentalSequence_of_tail_ne_zero ht, pi₂_pair]
      rcases (lt_iff hd₀ hc₀).mp h with (h₁ | ⟨h₁, h₂ | ⟨h₂, h₃⟩⟩)
      · use 0
        exact ⟨zero_le, (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr (Or.inl (by simpa using h₁))⟩
      · use 0
        exact ⟨zero_le, (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr
          (Or.inr ⟨by simp [h₁], Or.inl (by simp [coefficient_oadd _ _ hn, h₂])⟩)⟩
      · obtain ⟨x, hx, hlt⟩ := ih _ (tail_lt hc₀) hc.snd hd.snd h₃ hlt'
        use x
        exact ⟨hx.trans (tail_le d), (lt_iff hd₀ (oadd_ne_zero _ _ _)).mpr
          (Or.inr ⟨by simp [h₁],
            Or.inr ⟨by simp [coefficient_oadd _ _ hn, h₂], by simpa using hlt⟩⟩)⟩

end fundamentalSequence

section addTerm

/-- The value of `addTerm γ β k`, given its value `r` at the tail of `γ`. -/
noncomputable def addTermAux (γ β k r : V) : V :=
  if k = 0 then γ
  else if γ = 0 then oadd β k 0
  else if tail γ ≠ 0 then oadd (exponent γ) (coefficient γ) r
  else if exponent γ = β then oadd β (coefficient γ + k) 0
  else oadd (exponent γ) (coefficient γ) (oadd β k 0)

def _root_.FFL.FirstOrder.Arithmetic.addTermAuxDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y γ β k r. (k = 0 ∧ y = γ) ∨ (k ≠ 0 ∧ γ = 0 ∧ !oaddDef y β k 0) ∨
    (k ≠ 0 ∧ γ ≠ 0 ∧ ∃ e, !exponentDef e γ ∧ ∃ n, !coefficientDef n γ ∧ ∃ a, !tailDef a γ ∧
      ((a ≠ 0 ∧ !oaddDef y e n r) ∨ (a = 0 ∧ e = β ∧ !oaddDef y β (n + k) 0) ∨
       (a = 0 ∧ e ≠ β ∧ ∃ t, !oaddDef t β k 0 ∧ !oaddDef y e n t)))”

instance addTermAux_defined : 𝚺ᴬ₁-Function₄ (addTermAux : V → V → V → V → V) via addTermAuxDef :=
  .mk fun v ↦ by
    simp only [addTermAuxDef, addTermAux]
    by_cases hk : v 3 = 0
    · simp [hk]
    by_cases hγ : v 1 = 0
    · simp [hk, hγ]
    by_cases ht : tail (v 1) = 0
    · by_cases he : exponent (v 1) = v 2 <;> simp [hk, hγ, ht, he]
    · simp [hk, hγ, ht]

def addTermBlueprint : CourseOfValues.Blueprint 2 where
  val := .mkSigma “y T γ β k. ∃ a, !tailDef a γ ∧ ∃ r, !znthDef r T a ∧ !addTermAuxDef y γ β k r”

noncomputable def addTermConstruction : CourseOfValues.Construction V addTermBlueprint where
  val v γ T := addTermAux γ (v 0) (v 1) (znth T (tail γ))
  val_defined := .mk fun w ↦ by simp [addTermBlueprint]

/-- The code of $\gamma + \omega^\beta \cdot k$ when every exponent of `γ` is at least `β`: the
term $\omega^\beta \cdot k$ is appended to the last term of `γ`, and merged with it if its exponent
is `β`. -/
noncomputable def addTerm (γ β k : V) : V := addTermConstruction.result ![β, k] γ

lemma addTerm_eq (γ β k : V) : addTerm γ β k = addTermAux γ β k (addTerm (tail γ) β k) := by
  let C : CourseOfValues.Construction V addTermBlueprint := addTermConstruction
  change C.result ![β, k] γ = addTermAux γ β k (C.result ![β, k] (tail γ))
  rw [C.result_eq]
  change addTermAux γ β k (znth (C.table ![β, k] γ) (tail γ)) = _
  rcases eq_or_ne γ 0 with (rfl | hγ)
  · simp [addTermAux]
  · rw [C.znth_table (tail_lt hγ)]

def _root_.FFL.FirstOrder.Arithmetic.addTermDef : 𝚺ᴬ₁.Semisentence 4 := addTermBlueprint.resultDef

instance addTerm_defined : 𝚺ᴬ₁-Function₃ (addTerm : V → V → V → V) via addTermDef := .mk fun v ↦ by
  simp only [addTermDef, addTerm, addTermConstruction.result_defined.iff]
  rw [Matrix.fun_eq_vec_two (fun i : Fin 2 ↦ v i.succ.succ)]
  rfl

instance addTerm_definable : 𝚺ᴬ₁-Function₃ (addTerm : V → V → V → V) :=
  addTerm_defined.to_definable

instance addTerm_definable' (Γ m) : Γᴬ_[m + 1]-Function₃ (addTerm : V → V → V → V) :=
  .of_sigmaOne addTerm_definable

attribute [irreducible] addTerm

variable {γ β k : V}

@[simp]
lemma addTerm_zero_right (γ β : V) : addTerm γ β 0 = γ := by simp [addTerm_eq γ β 0, addTermAux]

@[simp]
lemma addTerm_zero_left (hk : k ≠ 0) : addTerm 0 β k = oadd β k 0 := by
  simp [addTerm_eq 0 β k, addTermAux, hk]

lemma addTerm_of_tail_ne_zero (hk : k ≠ 0) (ht : tail γ ≠ 0) :
    addTerm γ β k = oadd (exponent γ) (coefficient γ) (addTerm (tail γ) β k) := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    simp at ht
  simp [addTerm_eq γ β k, addTermAux, hk, hγ, ht]

lemma addTerm_of_exponent_eq (hk : k ≠ 0) (hγ : γ ≠ 0) (ht : tail γ = 0) (he : exponent γ = β) :
    addTerm γ β k = oadd β (coefficient γ + k) 0 := by
  simp [addTerm_eq γ β k, addTermAux, hk, hγ, ht, he]

lemma addTerm_of_exponent_ne (hk : k ≠ 0) (hγ : γ ≠ 0) (ht : tail γ = 0) (he : exponent γ ≠ β) :
    addTerm γ β k = oadd (exponent γ) (coefficient γ) (oadd β k 0) := by
  simp [addTerm_eq γ β k, addTermAux, hk, hγ, ht, he]

lemma addTerm_ne_zero (hk : k ≠ 0) (γ β : V) : addTerm γ β k ≠ 0 := by
  rw [addTerm_eq]
  simp only [addTermAux, hk, ↓reduceIte]
  split_ifs <;> simp

lemma exponent_addTerm (hγ : γ ≠ 0) : exponent (addTerm γ β k) = exponent γ := by
  rcases eq_or_ne k 0 with (rfl | hk)
  · simp
  rcases eq_or_ne (tail γ) 0 with (ht | ht)
  · by_cases he : exponent γ = β
    · simp [addTerm_of_exponent_eq hk hγ ht he, he]
    · simp [addTerm_of_exponent_ne hk hγ ht he]
  · simp [addTerm_of_tail_ne_zero hk ht]

lemma addTerm_add_one (γ β j : V) : addTerm (addTerm γ β j) β 1 = addTerm γ β (j + 1) := by
  rcases eq_or_ne j 0 with (rfl | hj)
  · simp
  induction γ using ISigma1.sigma1_order_induction
  · definability
  case ind γ ih =>
    rcases eq_or_ne γ 0 with (rfl | hγ)
    · rw [addTerm_zero_left hj, addTerm_zero_left (by simp),
        addTerm_of_exponent_eq one_ne_zero (oadd_ne_zero _ _ _) (by simp) (by simp)]
      simp [hj]
    have hk₀ : j + 1 ≠ 0 := by simp
    rcases eq_or_ne (tail γ) 0 with (ht | ht)
    · by_cases he : exponent γ = β
      · rw [addTerm_of_exponent_eq hj hγ ht he, addTerm_of_exponent_eq hk₀ hγ ht he,
          addTerm_of_exponent_eq one_ne_zero (oadd_ne_zero _ _ _) (by simp) (by simp)]
        simp [add_assoc, (add_pos_of_pos_of_nonneg (coefficient_pos γ) zero_le).ne']
      · rw [addTerm_of_exponent_ne hj hγ ht he, addTerm_of_exponent_ne hk₀ hγ ht he,
          addTerm_of_tail_ne_zero one_ne_zero (by simp)]
        simp only [exponent_oadd, tail_oadd, coefficient_oadd _ _ (coefficient_pos γ).ne']
        rw [addTerm_of_exponent_eq one_ne_zero (oadd_ne_zero _ _ _) (by simp) (by simp)]
        simp [coefficient_oadd _ _ hj]
    · rw [addTerm_of_tail_ne_zero hj ht, addTerm_of_tail_ne_zero hk₀ ht,
        addTerm_of_tail_ne_zero one_ne_zero (by simp [addTerm_ne_zero hj]), ← ih _ (tail_lt hγ)]
      simp [coefficient_oadd _ _ (coefficient_pos γ).ne']

lemma nf_addTerm_of_lt (hγ : NF γ) (hadm : NF (addTerm γ β 1)) (hd : NF d) (hdβ : Lt d β)
    (hk : k ≠ 0) : NF (addTerm γ d k) := by
  induction γ using ISigma1.pi1_order_induction
  · definability
  case ind γ ih =>
    rcases eq_or_ne γ 0 with (rfl | hγ₀)
    · simp [addTerm_zero_left hk, nf_oadd_iff, hd]
    rcases eq_or_ne (tail γ) 0 with (ht | ht)
    · by_cases he : exponent γ = β
      · rw [addTerm_of_exponent_ne hk hγ₀ ht (he ▸ hdβ.ne.symm)]
        exact nf_oadd_iff.mpr ⟨hγ.fst, by simp [nf_oadd_iff, hd], Or.inr (by simpa [he] using hdβ)⟩
      · rw [addTerm_of_exponent_ne one_ne_zero hγ₀ ht he, nf_oadd_iff] at hadm
        have hβe : Lt β (exponent γ) := by simpa using hadm.2.2
        rw [addTerm_of_exponent_ne hk hγ₀ ht (hdβ.trans hβe).ne.symm]
        exact nf_oadd_iff.mpr
          ⟨hγ.fst, by simp [nf_oadd_iff, hd], Or.inr (by simpa using hdβ.trans hβe)⟩
    · rw [addTerm_of_tail_ne_zero one_ne_zero ht, nf_oadd_iff] at hadm
      rw [addTerm_of_tail_ne_zero hk ht]
      refine nf_oadd_iff.mpr ⟨hγ.fst, ih _ (tail_lt hγ₀) hγ.snd hadm.2.1, Or.inr ?_⟩
      rw [exponent_addTerm ht]
      exact ((nf_iff hγ₀).mp hγ).2.2.resolve_left ht

lemma fundamentalSequence_addTerm_zero (hγ : NF γ) (hadm : NF (addTerm γ 0 1)) (x : V) :
    fundamentalSequence x (addTerm γ 0 1) = ⟪1, γ⟫ := by
  induction γ using ISigma1.pi1_order_induction
  · definability
  case ind γ ih =>
    rcases eq_or_ne γ 0 with (rfl | hγ₀)
    · rw [addTerm_zero_left one_ne_zero,
        fundamentalSequence_of_tail_eq_zero (oadd_ne_zero _ _ _) (by simp)]
      simp [fundamentalSequence_zero, oaddPred_one]
    rcases eq_or_ne (tail γ) 0 with (ht | ht)
    · by_cases he : exponent γ = 0
      · rw [addTerm_of_exponent_eq one_ne_zero hγ₀ ht he,
          fundamentalSequence_of_tail_eq_zero (oadd_ne_zero _ _ _) (by simp)]
        have hn : coefficient γ + 1 ≠ 0 := by simp
        have hn₁ : coefficient γ + 1 ≠ 1 := by simpa using (coefficient_pos γ).ne'
        simp only [exponent_oadd, coefficient_oadd _ _ hn, oaddPred_of_ne_one hn₁,
          add_tsub_cancel_right, fundamentalSequence_zero, pi₁_pair, ↓reduceIte]
        conv_rhs => rw [← oadd_exponent_coefficient_tail hγ₀, ht, he]
      · have h₀ := ih 0 (pos_iff_ne_zero.mpr hγ₀) nf_zero (by simp [nf_oadd_iff])
        rw [addTerm_zero_left one_ne_zero] at h₀
        rw [addTerm_of_exponent_ne one_ne_zero hγ₀ ht he,
          fundamentalSequence_of_tail_ne_zero (by simp)]
        simp only [exponent_oadd, tail_oadd, coefficient_oadd _ _ (coefficient_pos γ).ne', h₀,
          pi₁_pair, pi₂_pair]
        conv_rhs => rw [← oadd_exponent_coefficient_tail hγ₀, ht]
    · have hadm' := hadm
      rw [addTerm_of_tail_ne_zero one_ne_zero ht, nf_oadd_iff] at hadm'
      rw [addTerm_of_tail_ne_zero one_ne_zero ht,
        fundamentalSequence_of_tail_ne_zero (by simp [addTerm_ne_zero])]
      simp only [exponent_oadd, tail_oadd, coefficient_oadd _ _ (coefficient_pos γ).ne',
        ih _ (tail_lt hγ₀) hγ.snd hadm'.2.1, pi₁_pair, pi₂_pair]
      rw [oadd_exponent_coefficient_tail hγ₀]

lemma fundamentalSequence_addTerm_of_ne_zero (hγ : NF γ) (hβ : NF β) (hβ₀ : β ≠ 0)
    (hadm : NF (addTerm γ β 1)) {j : V} (hj : fundamentalSequence x β = ⟪j, d⟫) :
    fundamentalSequence x (addTerm γ β 1) = ⟪2, addTerm γ d (if j = 1 then x + 1 else 1)⟫ := by
  obtain ⟨m, hm⟩ : ∃ m, m = if j = 1 then x + 1 else 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm₀ : m ≠ 0 := by
    rw [hm]
    split_ifs <;> simp
  have hj₀ : j ≠ 0 := by
    rintro rfl
    exact hβ₀ ((pi₁_fundamentalSequence_eq_zero_iff (x := x)).mp (by simp [hj]))
  have hdβ : Lt d β := by simpa [hj] using (hβ.fundamentalSequence_lt hβ₀ x).2
  have hterm : fundamentalSequence x (oadd β 1 0) = ⟪2, oadd d m 0⟫ := by
    rw [fundamentalSequence_of_tail_eq_zero (oadd_ne_zero _ _ _) (by simp)]
    simp only [exponent_oadd, coefficient_oadd _ _ one_ne_zero, oaddPred_one, hj, pi₁_pair,
      pi₂_pair, hj₀, ↓reduceIte, hm]
    split_ifs <;> rfl
  induction γ using ISigma1.pi1_order_induction
  · definability
  case ind γ ih =>
    rcases eq_or_ne γ 0 with (rfl | hγ₀)
    · rw [addTerm_zero_left one_ne_zero, addTerm_zero_left hm₀, hterm]
    rcases eq_or_ne (tail γ) 0 with (ht | ht)
    · by_cases he : exponent γ = β
      · rw [addTerm_of_exponent_eq one_ne_zero hγ₀ ht he,
          fundamentalSequence_of_tail_eq_zero (oadd_ne_zero _ _ _) (by simp),
          addTerm_of_exponent_ne hm₀ hγ₀ ht (he ▸ hdβ.ne.symm)]
        have hn : coefficient γ + 1 ≠ 0 := by simp
        have hn₁ : coefficient γ + 1 ≠ 1 := by simpa using (coefficient_pos γ).ne'
        simp only [exponent_oadd, coefficient_oadd _ _ hn, oaddPred_of_ne_one hn₁,
          add_tsub_cancel_right, hj, pi₁_pair, pi₂_pair, hj₀, ↓reduceIte, he]
        rw [hm]
        split_ifs <;> rfl
      · have hadm' := hadm
        rw [addTerm_of_exponent_ne one_ne_zero hγ₀ ht he, nf_oadd_iff] at hadm'
        have hβe : Lt β (exponent γ) := by simpa using hadm'.2.2
        rw [addTerm_of_exponent_ne one_ne_zero hγ₀ ht he,
          fundamentalSequence_of_tail_ne_zero (by simp),
          addTerm_of_exponent_ne hm₀ hγ₀ ht (hdβ.trans hβe).ne.symm]
        simp [hterm, coefficient_oadd _ _ (coefficient_pos γ).ne']
    · have hadm' := hadm
      rw [addTerm_of_tail_ne_zero one_ne_zero ht, nf_oadd_iff] at hadm'
      rw [addTerm_of_tail_ne_zero one_ne_zero ht,
        fundamentalSequence_of_tail_ne_zero (by simp [addTerm_ne_zero]),
        addTerm_of_tail_ne_zero hm₀ ht]
      simp [ih _ (tail_lt hγ₀) hγ.snd hadm'.2.1, coefficient_oadd _ _ (coefficient_pos γ).ne']

end addTerm

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
