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

@[simp]
lemma exponent_zero : exponent (0 : V) = 0 := by
  simpa [exponent, fstIdx] using pi₁_le_self (0 : V)

@[simp]
lemma tail_zero : tail (0 : V) = 0 := by
  have : π₂ (0 : V) = 0 := by simpa using pi₂_le_self (0 : V)
  simp [tail, sndIdx, this]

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
      rcases h : e.cmp e' <;> simp only [orderingCode, Ordering.then] <;> simp
      rcases lt_trichotomy n n' with (hc | rfl | hc)
      · simp [hc, _root_.cmp, cmpUsing]
      · simp [_root_.cmp, cmpUsing]
      · simp [hc, hc.not_gt, _root_.cmp, cmpUsing]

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
  change C.result ![] c = normalFormIndicatorAux c (C.result ![] (exponent c)) (C.result ![] (tail c))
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

lemma NF.exponent (h : NF c) : NF (exponent c) := by
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp
  · exact ((nf_iff hc).mp h).1

lemma NF.tail (h : NF c) : NF (tail c) := by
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

end normalForm

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
