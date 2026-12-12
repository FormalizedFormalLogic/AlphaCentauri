module

public import Foundation.FirstOrder.Arithmetic.HFS
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.Order
public import AlphaCentauri.FirstOrder.Arithmetic.Definability

/-!
# Step-downs and step-down arguments in models of `𝗜𝚺₁`

Iterated step-downs along fundamental sequences, sums of meshing ordinal notations, and codes of
Freund's step-down arguments with their lifting along `3 ^ α` and `ω ^ α`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {x y : V}

/-! ## Powers of three -/

def threePowBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 1”
  succ := .mkSigma “y z i. y = 3 * z”

noncomputable def threePowConstruction : PR.Construction V threePowBlueprint where
  zero _ := 1
  succ _ _ z := 3 * z
  zero_defined := .mk fun v ↦ by simp [threePowBlueprint]
  succ_defined := .mk fun v ↦ by simp [threePowBlueprint]

/-- `threePow x` is `3 ^ x`. -/
noncomputable def threePow (x : V) : V := threePowConstruction.result ![] x

@[simp]
lemma threePow_zero : threePow (0 : V) = 1 := by simp [threePow, threePowConstruction]

lemma threePow_succ (x : V) : threePow (x + 1) = 3 * threePow x := by
  simp [threePow, threePowConstruction]

def _root_.FFL.FirstOrder.Arithmetic.threePowDef : 𝚺ᴬ₁.Semisentence 2 := threePowBlueprint.resultDef

instance threePow_defined : 𝚺ᴬ₁-Function₁ (threePow : V → V) via threePowDef := .mk fun v ↦ by
  simp [threePowDef, threePow, threePowConstruction.result_defined_iff, Matrix.empty_eq]

instance threePow_definable : 𝚺ᴬ₁-Function₁ (threePow : V → V) := threePow_defined.to_definable

lemma one_le_threePow (x : V) : 1 ≤ threePow x := by
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ x ih =>
    rw [threePow_succ]
    exact le_trans ih (le_mul_of_one_le_left (by simp) (by simp))

lemma lt_threePow (x : V) : x < threePow x := by
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ x ih =>
    rw [threePow_succ]
    exact lt_of_le_of_lt (lt_iff_succ_le.mp ih)
      (lt_mul_of_one_lt_left (lt_of_lt_of_le zero_lt_one (one_le_threePow x)) (by simp))

lemma threePow_le_threePow (h : x ≤ y) : threePow x ≤ threePow y := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ d ih =>
    rw [← add_assoc, threePow_succ]
    exact le_trans (ih (by simp)) (le_mul_of_one_le_left (by simp) (by simp))

lemma threePow_mul_add_le (h : x + y ≤ 3) (q : V) :
    threePow q * x + y ≤ threePow (q + 1) := calc
  threePow q * x + y ≤ threePow q * x + threePow q * y :=
    add_le_add le_rfl (le_mul_of_one_le_left zero_le (one_le_threePow q))
  _ = threePow q * (x + y) := (mul_add _ _ _).symm
  _ ≤ threePow q * 3 := mul_le_mul_of_nonneg_left h zero_le
  _ = threePow (q + 1) := by rw [threePow_succ, mul_comm]

namespace OrdinalNotation

/-! ## Step-downs -/

variable {n m e k l b c d j p q p' q' s M N P α β γ : V}

/-- `stepDown n α` is `{α}(n)`: zero at zero, the predecessor at a successor, and the
`n`-th term of the fundamental sequence at a limit.
- [Fre15, p. 11] -/
noncomputable def stepDown (n α : V) : V := π₂ (fundamentalSequence n α)

def _root_.FFL.FirstOrder.Arithmetic.stepDownDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “β n α. ∃ f, !fundamentalSequenceDef f n α ∧ !pi₂Def β f”

instance stepDown_defined : 𝚺ᴬ₁-Function₂ (stepDown : V → V → V) via stepDownDef :=
  .mk fun v ↦ by simp [stepDownDef, stepDown]

instance stepDown_definable : 𝚺ᴬ₁-Function₂ (stepDown : V → V → V) :=
  stepDown_defined.to_definable

@[simp]
lemma stepDown_zero (n : V) : stepDown n (0 : V) = 0 := by
  simp [stepDown, fundamentalSequence_zero]

lemma fundamentalSequence_eq_stepDown {j : V} (h : π₁ fundamentalSequence n α = j) :
    fundamentalSequence n α = ⟪j, stepDown n α⟫ := by
  rw [← h, stepDown, pair_unpair]

lemma NF.stepDown (hα : NF α) (h : α ≠ 0) (n : V) : NF (stepDown n α) ∧ Lt (stepDown n α) α :=
  hα.fundamentalSequence_lt h n

lemma stepDown_of_succ (h : π₁ fundamentalSequence n α = 1) (m : V) :
    stepDown m α = stepDown n α := by
  have := fundamentalSequence_eq_of_eq_succ (fundamentalSequence_eq_stepDown h) m
  simp [stepDown, this]

lemma stepDown_oadd_of_ne_zero (hk : k ≠ 0) (hb : b ≠ 0) :
    stepDown n (oadd e k b) = oadd e k (stepDown n b) := by
  rw [stepDown, fundamentalSequence_of_tail_ne_zero (by simpa using hb)]
  simp [coefficient_oadd _ _ hk, stepDown]

lemma stepDown_oadd_zero_zero (hk : k ≠ 0) : stepDown n (oadd 0 k 0) = oaddPred 0 k 0 := by
  rw [stepDown, fundamentalSequence_of_tail_eq_zero (oadd_ne_zero _ _ _) (by simp)]
  simp [coefficient_oadd _ _ hk, fundamentalSequence_zero]

lemma stepDown_oadd_of_succ (hk : k ≠ 0) (he : π₁ fundamentalSequence n e = 1) :
    stepDown n (oadd e k 0) = oaddPred e k (oadd (stepDown n e) (n + 1) 0) := by
  rw [stepDown, fundamentalSequence_of_tail_eq_zero (oadd_ne_zero _ _ _) (by simp)]
  simp [coefficient_oadd _ _ hk, he, stepDown]

lemma stepDown_oadd_of_limit (hk : k ≠ 0) (he : π₁ fundamentalSequence n e = 2) :
    stepDown n (oadd e k 0) = oaddPred e k (oadd (stepDown n e) 1 0) := by
  rw [stepDown, fundamentalSequence_of_tail_eq_zero (oadd_ne_zero _ _ _) (by simp)]
  simp [coefficient_oadd _ _ hk, he, stepDown]

lemma stepDown_one (n : V) : stepDown n (oadd 0 1 0 : V) = 0 := by
  rw [stepDown_oadd_zero_zero one_ne_zero, oaddPred_one]

lemma stepDown_omega (n : V) : stepDown n (oadd (oadd 0 1 0) 1 0 : V) = oadd 0 (n + 1) 0 := by
  have he : π₁ (fundamentalSequence n (oadd 0 1 0 : V)) = 1 := by
    rw [fundamentalSequence_of_tail_eq_zero (oadd_ne_zero _ _ _) (tail_oadd _ _ _)]
    simp [fundamentalSequence_zero]
  rw [stepDown_oadd_of_succ one_ne_zero he, oaddPred_one, stepDown_one]

def stepDownIterateBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “β n α. β = α”
  succ := .mkSigma “β γ i n α. !stepDownDef β n γ”

noncomputable def stepDownIterateConstruction : PR.Construction V stepDownIterateBlueprint where
  zero v := v 1
  succ v _ γ := stepDown (v 0) γ
  zero_defined := .mk fun v ↦ by
    simp only [stepDownIterateBlueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  succ_defined := .mk fun v ↦ by
    simp only [stepDownIterateBlueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp [stepDown_defined.iff]

/-- `stepDownIterate n α i` is `Fund(α, n, i)`, the result of `i` step-downs
`stepDown n` from `α`.
- [Fre15, Definition 3.6] -/
noncomputable def stepDownIterate (n α i : V) : V := stepDownIterateConstruction.result ![n, α] i

@[simp]
lemma stepDownIterate_zero (n α : V) : stepDownIterate n α 0 = α := by
  simp [stepDownIterate, stepDownIterateConstruction]

@[simp]
lemma stepDownIterate_succ (n α i : V) :
    stepDownIterate n α (i + 1) = stepDown n (stepDownIterate n α i) := by
  simp [stepDownIterate, stepDownIterateConstruction]

def _root_.FFL.FirstOrder.Arithmetic.stepDownIterateDef : 𝚺ᴬ₁.Semisentence 4 :=
  stepDownIterateBlueprint.resultDef.rew (Rew.subst ![#0, #3, #1, #2])

instance stepDownIterate_defined :
    𝚺ᴬ₁-Function₃ (stepDownIterate : V → V → V → V) via stepDownIterateDef := .mk fun v ↦ by
  simp [stepDownIterateDef, stepDownIterate, stepDownIterateConstruction.result_defined_iff,
    Matrix.fun_eq_vec_two]

instance stepDownIterate_definable : 𝚺ᴬ₁-Function₃ (stepDownIterate : V → V → V → V) :=
  stepDownIterate_defined.to_definable

lemma stepDownIterate_one (n α : V) : stepDownIterate n α 1 = stepDown n α := by
  simpa using stepDownIterate_succ n α 0

lemma stepDownIterate_add (n α i j : V) :
    stepDownIterate n α (i + j) = stepDownIterate n (stepDownIterate n α i) j := by
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih => rw [← add_assoc, stepDownIterate_succ, ih, stepDownIterate_succ]

@[simp]
lemma stepDownIterate_zero_left (n i : V) : stepDownIterate n 0 i = 0 := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ i ih => simp [ih]

/-- `StepsDown n α β` is `α ↘ₙ β`: finitely many step-downs `stepDown n` lead
from `α` to `β`.
- [Fre15, Definition 3.6] -/
def StepsDown (n α β : V) : Prop := ∃ i, stepDownIterate n α i = β

instance stepsDown_definable : 𝚺ᴬ₁-Relation₃ (StepsDown : V → V → V → Prop) := by
  unfold StepsDown
  definability

@[refl]
lemma StepsDown.refl (n α : V) : StepsDown n α α := by
  use 0
  simp

/-- The relation `StepsDown n` is transitive.
- [Fre15, Lemma 4.2] -/
lemma StepsDown.trans (h₁ : StepsDown n α β) (h₂ : StepsDown n β γ) : StepsDown n α γ := by
  obtain ⟨i, rfl⟩ := h₁
  obtain ⟨j, rfl⟩ := h₂
  use i + j
  exact stepDownIterate_add n α i j

lemma stepsDown_stepDown (n α : V) : StepsDown n α (stepDown n α) := by
  use 1
  exact stepDownIterate_one n α

lemma StepsDown.of_stepDown (h : StepsDown n (stepDown n α) β) : StepsDown n α β :=
  (stepsDown_stepDown n α).trans h

lemma StepsDown.stepDown (h : StepsDown n α β) (hne : α ≠ β) : StepsDown n (stepDown n α) β := by
  obtain ⟨i, rfl⟩ := h
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp at hne
  · use i
    rw [add_comm, stepDownIterate_add, stepDownIterate_one]

lemma StepsDown.ne_zero (h : StepsDown n α β) (hne : α ≠ β) : α ≠ 0 := by
  rintro rfl
  obtain ⟨i, rfl⟩ := h
  simp at hne

/-- Step-downs are preserved by a definable map that commutes with `stepDown n` along the way. -/
lemma StepsDown.map {F : V → V} [𝚺ᴬ₁-Function₁ F]
    (hF : ∀ x, StepsDown n b x → x ≠ 0 →
      OrdinalNotation.stepDown n (F x) = F (OrdinalNotation.stepDown n x))
    (h : StepsDown n b c) : StepsDown n (F b) (F c) := by
  have hP : 𝚺ᴬ₁-Predicate fun i : V ↦ stepDownIterate n b i = c := by definability
  obtain ⟨i, hi, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hP h.choose_spec
  have key (j : V) : j ≤ i → stepDownIterate n (F b) j = F (stepDownIterate n b j) := by
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ j ih =>
      intro hj
      have hjb : stepDownIterate n b j ≠ 0 := by
        intro h0
        have hzero : stepDownIterate n b i = 0 := by
          obtain ⟨l, hl⟩ := exists_add_of_le (le_trans (by simp) hj : j ≤ i)
          rw [hl, stepDownIterate_add, h0, stepDownIterate_zero_left]
        exact hmin j (lt_of_lt_of_le (by simp) hj) (by rw [h0, ← hzero, hi])
      rw [stepDownIterate_succ, ih (le_trans (by simp) hj), stepDownIterate_succ]
      exact hF _ ⟨j, rfl⟩ hjb
  use i
  rw [key i le_rfl, hi]

/-- Step-downs below a fixed leading term. -/
lemma StepsDown.oadd (h : StepsDown n b c) (hk : k ≠ 0) (e : V) :
    StepsDown n (oadd e k b) (oadd e k c) := by
  have : 𝚺ᴬ₁-Function₁ fun x : V ↦ OrdinalNotation.oadd e k x := by definability
  apply h.map (F := fun x ↦ OrdinalNotation.oadd e k x)
  intro x _ hx
  exact stepDown_oadd_of_ne_zero hk hx

lemma StepsDown.oaddPred (h : StepsDown n b c) (hk : k ≠ 0) (e : V) :
    StepsDown n (oaddPred e k b) (oaddPred e k c) := by
  by_cases hk₁ : k = 1
  · rw [hk₁, oaddPred_one, oaddPred_one]
    exact h
  · rw [oaddPred_of_ne_one hk₁, oaddPred_of_ne_one hk₁]
    apply h.oadd
    intro h'
    have : k ≤ 1 := by simpa using h'
    exact hk₁ (le_antisymm this (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hk)))

/-- The value of `stepDownMeasure n` at `c`, given its values `r` at the exponent and `s` at the
tail of `c`. -/
noncomputable def stepDownMeasureAux (n c r s : V) : V :=
  if c = 0 then 0 else Exp.exp ((n + 1) * r) * coefficient c + s

def _root_.FFL.FirstOrder.Arithmetic.stepDownMeasureAuxDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y n c r s. (c = 0 ∧ y = 0) ∨
    (c ≠ 0 ∧ ∃ p, !expDef p ((n + 1) * r) ∧ ∃ m, !coefficientDef m c ∧ y = p * m + s)”

instance stepDownMeasureAux_defined :
    𝚺ᴬ₁-Function₄ (stepDownMeasureAux : V → V → V → V → V) via stepDownMeasureAuxDef :=
  .mk fun v ↦ by
    by_cases h : v 2 = 0 <;> simp [stepDownMeasureAuxDef, stepDownMeasureAux, h]

def stepDownMeasureBlueprint : CourseOfValues.Blueprint 1 where
  val := .mkSigma “y T c n. ∃ e, !exponentDef e c ∧ ∃ r, !znthDef r T e ∧
    ∃ a, !tailDef a c ∧ ∃ s, !znthDef s T a ∧ !stepDownMeasureAuxDef y n c r s”

noncomputable def stepDownMeasureConstruction :
    CourseOfValues.Construction V stepDownMeasureBlueprint where
  val v c T := stepDownMeasureAux (v 0) c (znth T (exponent c)) (znth T (tail c))
  val_defined := .mk fun w ↦ by simp [stepDownMeasureBlueprint]

/-- The value of the Cantor normal form coded by `c` with `ω` replaced by `2 ^ (n + 1)`. -/
noncomputable def stepDownMeasure (n c : V) : V := stepDownMeasureConstruction.result ![n] c

lemma stepDownMeasure_eq (n c : V) : stepDownMeasure n c =
    stepDownMeasureAux n c (stepDownMeasure n (exponent c)) (stepDownMeasure n (tail c)) := by
  let C : CourseOfValues.Construction V stepDownMeasureBlueprint := stepDownMeasureConstruction
  change C.result ![n] c = stepDownMeasureAux n c (C.result ![n] (exponent c))
    (C.result ![n] (tail c))
  rw [C.result_eq]
  change stepDownMeasureAux n c (znth (C.table ![n] c) (exponent c))
    (znth (C.table ![n] c) (tail c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [stepDownMeasureAux]
  · rw [C.znth_table (exponent_lt hc), C.znth_table (tail_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownMeasureDef : 𝚺ᴬ₁.Semisentence 3 :=
  stepDownMeasureBlueprint.resultDef.rew (Rew.subst ![#0, #2, #1])

instance stepDownMeasure_defined :
    𝚺ᴬ₁-Function₂ (stepDownMeasure : V → V → V) via stepDownMeasureDef := .mk fun v ↦ by
  simp [stepDownMeasureDef, stepDownMeasure, stepDownMeasureConstruction.result_defined.iff,
    Matrix.fun_eq_vec_one]

instance stepDownMeasure_definable : 𝚺ᴬ₁-Function₂ (stepDownMeasure : V → V → V) :=
  stepDownMeasure_defined.to_definable

@[simp]
lemma stepDownMeasure_zero (n : V) : stepDownMeasure n (0 : V) = 0 := by
  simp [stepDownMeasure_eq n 0, stepDownMeasureAux]

lemma stepDownMeasure_oadd (hk : k ≠ 0) (n e a : V) : stepDownMeasure n (oadd e k a) =
    Exp.exp ((n + 1) * stepDownMeasure n e) * k + stepDownMeasure n a := by
  simp [stepDownMeasure_eq n (oadd e k a), stepDownMeasureAux, coefficient_oadd _ _ hk]

lemma stepDownMeasure_stepDown_lt (n : V) (hc : c ≠ 0) :
    stepDownMeasure n (stepDown n c) < stepDownMeasure n c := by
  induction c using ISigma1.sigma1_order_induction
  · definability
  case ind c ih =>
    obtain ⟨j, hj⟩ := (zero_or_succ (coefficient c)).resolve_left (coefficient_pos c).ne'
    have he := ih _ (exponent_lt hc)
    have ha := ih _ (tail_lt hc)
    rw [← oadd_exponent_coefficient_tail hc, hj]
    generalize exponent c = e at he ⊢
    generalize tail c = a at ha ⊢
    set E := Exp.exp ((n + 1) * stepDownMeasure n e)
    rw [stepDownMeasure_oadd (by simp)]
    rcases eq_or_ne a 0 with (rfl | ha₀)
    · have key {t : V} (ht : stepDownMeasure n t < E) :
          stepDownMeasure n (oaddPred e (j + 1) t) < E * (j + 1) + stepDownMeasure n 0 := by
        rcases eq_or_ne j 0 with (rfl | hj)
        · simpa [oaddPred_one] using ht
        rw [oaddPred_of_ne_one (by simpa using hj), add_tsub_cancel_right, stepDownMeasure_oadd hj,
          stepDownMeasure_zero, add_zero, mul_add_one]
        exact add_lt_add_of_le_of_lt le_rfl ht
      rcases eq_or_ne e 0 with (rfl | he₀)
      · rw [stepDown_oadd_zero_zero (by simp)]
        apply key
        simp [E]
      replace he := he he₀
      rcases pi₁_fundamentalSequence_of_ne_zero (x := n) he₀ with (h₁ | h₂)
      · rw [stepDown_oadd_of_succ (by simp) h₁]
        apply key
        rw [stepDownMeasure_oadd (by simp), stepDownMeasure_zero, add_zero]
        have : Exp.exp ((n + 1) * stepDownMeasure n (stepDown n e)) * (n + 1) <
            Exp.exp ((n + 1) * stepDownMeasure n (stepDown n e) + (n + 1)) := by
          rw [exp_add]
          exact (mul_lt_mul_iff_right₀ (exp_pos _)).mpr (lt_exp _)
        apply lt_of_lt_of_le this
        apply exp_monotone_le.mpr
        rw [← mul_add_one]
        exact mul_le_mul_of_nonneg_left (succ_le_iff_lt.mpr he) (by simp)
      · rw [stepDown_oadd_of_limit (by simp) h₂]
        apply key
        rw [stepDownMeasure_oadd one_ne_zero, stepDownMeasure_zero, add_zero, mul_one]
        apply exp_monotone.mpr
        exact (mul_lt_mul_iff_right₀ (by simp)).mpr he
    · rw [stepDown_oadd_of_ne_zero (by simp) ha₀, stepDownMeasure_oadd (by simp)]
      simpa using ha ha₀

/-- Repeated step-downs at a fixed argument reach zero.
- [Fre15, Lemma 4.7] -/
lemma stepsDown_zero (n α : V) : StepsDown n α 0 := by
  have key (i : V) : stepDownIterate n α i = 0 ∨
      stepDownMeasure n (stepDownIterate n α i) + i ≤ stepDownMeasure n α := by
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ i ih =>
      rcases ih with (h | h)
      · left
        simp [h]
      rcases eq_or_ne (stepDownIterate n α i) 0 with (h₀ | h₀)
      · left
        simp [h₀]
      right
      have h' := succ_le_iff_lt.mpr (stepDownMeasure_stepDown_lt n h₀)
      rw [stepDownIterate_succ, ← add_assoc, add_right_comm]
      exact le_trans (add_le_add h' le_rfl) h
  rcases key (stepDownMeasure n α + 1) with (h | h)
  · use stepDownMeasure n α + 1
  · exact absurd h (not_le.mpr (lt_of_lt_of_le (lt_add_one _) le_add_self))

/-- `ω ^ e * k ↘ₙ ω ^ e * l` for `0 < l ≤ k`.
- [Fre15, Lemma 4.5] -/
lemma stepsDown_oadd_coefficient (hl : l ≠ 0) (hlk : l ≤ k) :
    StepsDown n (oadd e k 0) (oadd e l 0) := by
  have step (j : V) (hj : j ≠ 0) : StepsDown n (oadd e (j + 1) 0) (oadd e j 0) := by
    apply StepsDown.of_stepDown
    rcases eq_or_ne e 0 with (rfl | he)
    · rw [stepDown_oadd_zero_zero (by simp), oaddPred_of_ne_one (by simpa using hj),
        add_tsub_cancel_right]
    obtain ⟨T, hT⟩ : ∃ T, stepDown n (oadd e (j + 1) 0) = oaddPred e (j + 1) T := by
      rcases pi₁_fundamentalSequence_of_ne_zero (x := n) he with (h₁ | h₂)
      · use oadd (stepDown n e) (n + 1) 0
        exact stepDown_oadd_of_succ (by simp) h₁
      · use oadd (stepDown n e) 1 0
        exact stepDown_oadd_of_limit (by simp) h₂
    rw [hT, oaddPred_of_ne_one (by simpa using hj), add_tsub_cancel_right]
    exact (stepsDown_zero n T).oadd hj e
  have key (i : V) : StepsDown n (oadd e (l + i) 0) (oadd e l 0) := by
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => simpa using StepsDown.refl n (oadd e l 0)
    case succ i ih =>
      rw [← add_assoc]
      exact (step _ (by simp [hl])).trans ih
  obtain ⟨i, rfl⟩ := exists_add_of_le hlk
  exact key i

/-- Step-downs lift to powers of `ω`.
- [Fre15, Lemma 4.4] -/
lemma StepsDown.omega_pow (h : StepsDown n β γ) :
    StepsDown n (OrdinalNotation.oadd β 1 0) (OrdinalNotation.oadd γ 1 0) := by
  have key (i : V) : StepsDown n (OrdinalNotation.oadd β 1 0)
      (OrdinalNotation.oadd (stepDownIterate n β i) 1 0) := by
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => rw [stepDownIterate_zero]
    case succ i ih =>
      rw [stepDownIterate_succ]
      apply ih.trans
      generalize stepDownIterate n β i = γ
      rcases eq_or_ne γ 0 with (rfl | hγ)
      · rw [OrdinalNotation.stepDown_zero]
      rcases pi₁_fundamentalSequence_of_ne_zero (x := n) hγ with (h₁ | h₂)
      · apply StepsDown.of_stepDown
        rw [stepDown_oadd_of_succ one_ne_zero h₁, oaddPred_one]
        exact stepsDown_oadd_coefficient one_ne_zero (by simp)
      · rw [← oaddPred_one γ (OrdinalNotation.oadd (OrdinalNotation.stepDown n γ) 1 0),
          ← stepDown_oadd_of_limit one_ne_zero h₂]
        exact stepsDown_stepDown n _
  obtain ⟨i, rfl⟩ := h
  exact key i

/-- The Bachmann property: from a normal form `α`, step-downs at `n` lead to the `m`-th term of
the fundamental sequence of `α` for every `m ≤ n`.
- [Fre15, Lemma 4.6] -/
lemma stepsDown_stepDown_of_le (hα : NF α) (hmn : m ≤ n) : StepsDown n α (stepDown m α) := by
  induction α using ISigma1.sigma1_order_induction
  · definability
  case ind α ih =>
    rcases eq_or_ne α 0 with (rfl | hα₀)
    · rw [stepDown_zero]
    have hk : coefficient α ≠ 0 := (coefficient_pos α).ne'
    rw [← oadd_exponent_coefficient_tail hα₀]
    rcases eq_or_ne (tail α) 0 with (ha | ha)
    · rw [ha]
      rcases eq_or_ne (exponent α) 0 with (he | he)
      · rw [he, stepDown_oadd_zero_zero hk, ← stepDown_oadd_zero_zero (n := n) hk]
        exact stepsDown_stepDown n _
      rcases pi₁_fundamentalSequence_of_ne_zero (x := m) he with (h₁ | h₂)
      · have h₁' : π₁ (fundamentalSequence n (exponent α)) = 1 := by
          rw [pi₁_fundamentalSequence_eq n m, h₁]
        rw [stepDown_oadd_of_succ hk h₁, ← stepDown_of_succ h₁ n]
        apply StepsDown.of_stepDown
        rw [stepDown_oadd_of_succ hk h₁']
        exact (stepsDown_oadd_coefficient (by simp) (by simpa using hmn)).oaddPred hk _
      · have h₂' : π₁ (fundamentalSequence n (exponent α)) = 2 := by
          rw [pi₁_fundamentalSequence_eq n m, h₂]
        have hlt := (hα.fst.stepDown he m).2
        have hsd := (ih _ (exponent_lt hα₀) hα.fst).stepDown hlt.ne.symm
        rw [stepDown_oadd_of_limit hk h₂]
        apply StepsDown.of_stepDown
        rw [stepDown_oadd_of_limit hk h₂']
        exact hsd.omega_pow.oaddPred hk _
    · rw [stepDown_oadd_of_ne_zero hk ha]
      exact (ih _ (tail_lt hα₀) hα.snd).oadd hk _

lemma NF.stepDownIterate (hα : NF α) (n i : V) :
    NF (OrdinalNotation.stepDownIterate n α i) ∧ (OrdinalNotation.stepDownIterate n α i = α ∨
      Lt (OrdinalNotation.stepDownIterate n α i) α) := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [hα]
  case succ i ih =>
    obtain ⟨hnf, hle⟩ := ih
    rw [stepDownIterate_succ]
    rcases eq_or_ne (OrdinalNotation.stepDownIterate n α i) 0 with (h₀ | h₀)
    · rw [h₀, OrdinalNotation.stepDown_zero]
      rw [h₀] at hle
      exact ⟨nf_zero, hle⟩
    obtain ⟨hnf', hlt⟩ := hnf.stepDown h₀ n
    use hnf'
    right
    rcases hle with (h | h)
    · rw [h] at hlt ⊢
      exact hlt
    · exact hlt.trans h

lemma StepsDown.eq_or_lt (h : StepsDown n α β) (hα : NF α) : β = α ∨ Lt β α := by
  obtain ⟨i, rfl⟩ := h
  exact (hα.stepDownIterate n i).2

/-- Every normal form `β` below a normal form `α` is reached from `α` by step-downs at any `n`
at least the code of `β`. -/
lemma stepsDown_of_lt (hα : NF α) (hβ : NF β) (h : Lt β α) (hn : β ≤ n) : StepsDown n α β := by
  have hP : 𝚺ᴬ₁-Predicate fun i : V ↦ ¬Lt β (stepDownIterate n α i) := by definability
  obtain ⟨i₀, hi₀⟩ := stepsDown_zero n α
  have h₀ : ¬Lt β (stepDownIterate n α i₀) := by
    rw [hi₀]
    exact not_lt_zero β
  obtain ⟨i, hi, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hP h₀
  rcases zero_or_succ i with (rfl | ⟨j, rfl⟩)
  · rw [stepDownIterate_zero] at hi
    exact absurd h hi
  have hj : Lt β (stepDownIterate n α j) := not_not.mp <| hmin j (by simp)
  rw [stepDownIterate_succ] at hi
  use j + 1
  rw [stepDownIterate_succ]
  obtain ⟨hγ, -⟩ := hα.stepDownIterate n j
  generalize stepDownIterate n α j = γ at hγ hj hi ⊢
  have hγ₀ : γ ≠ 0 := hj.ne_zero
  rcases pi₁_fundamentalSequence_of_ne_zero (x := n) hγ₀ with (h₁ | h₂)
  · rcases lt_of_fundamentalSequence_eq_succ hγ (fundamentalSequence_eq_stepDown h₁) hβ hj with
      (e | e)
    · exact absurd e hi
    · exact e.symm
  have h₂' : π₁ fundamentalSequence 0 γ = 2 := by rw [pi₁_fundamentalSequence_eq 0 n, h₂]
  obtain ⟨x, hx, hlt⟩ :=
    exists_lt_fundamentalSequence_of_limit hγ (fundamentalSequence_eq_stepDown h₂') hβ hj
  have hsd := (stepsDown_stepDown_of_le hγ (le_trans hx hn)).stepDown
    (hγ.stepDown hγ₀ x).2.ne.symm
  rcases hsd.eq_or_lt (hγ.stepDown hγ₀ n).1 with (e | e)
  · exact absurd (e ▸ hlt) hi
  · exact absurd (Lt.trans hlt e) hi

/-! ## Sums of meshing ordinal notations -/

/-- The value of `lastExponent c`, given its value `r` at the tail of `c`. -/
noncomputable def lastExponentAux (c r : V) : V := if tail c = 0 then exponent c else r

def _root_.FFL.FirstOrder.Arithmetic.lastExponentAuxDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y c r. ∃ a, !tailDef a c ∧ ((a = 0 ∧ !exponentDef y c) ∨ (a ≠ 0 ∧ y = r))”

instance lastExponentAux_defined :
    𝚺ᴬ₁-Function₂ (lastExponentAux : V → V → V) via lastExponentAuxDef := .mk fun v ↦ by
  by_cases h : tail (v 1) = 0 <;> simp [lastExponentAuxDef, lastExponentAux, h]

def lastExponentBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ a, !tailDef a c ∧ ∃ r, !znthDef r T a ∧ !lastExponentAuxDef y c r”

noncomputable def lastExponentConstruction :
    CourseOfValues.Construction V lastExponentBlueprint where
  val _ c T := lastExponentAux c (znth T (tail c))
  val_defined := .mk fun w ↦ by simp [lastExponentBlueprint]

/-- The exponent of the last term of the Cantor normal form coded by `c`. -/
noncomputable def lastExponent (c : V) : V := lastExponentConstruction.result ![] c

lemma lastExponent_eq (c : V) : lastExponent c = lastExponentAux c (lastExponent (tail c)) := by
  let C : CourseOfValues.Construction V lastExponentBlueprint := lastExponentConstruction
  change C.result ![] c = lastExponentAux c (C.result ![] (tail c))
  rw [C.result_eq]
  change lastExponentAux c (znth (C.table ![] c) (tail c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [lastExponentAux, tail_zero]
  · rw [C.znth_table (tail_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.lastExponentDef : 𝚺ᴬ₁.Semisentence 2 :=
  lastExponentBlueprint.resultDef

instance lastExponent_defined : 𝚺ᴬ₁-Function₁ (lastExponent : V → V) via lastExponentDef :=
  .mk fun v ↦ by
    simp [lastExponentDef, lastExponent, lastExponentConstruction.result_defined.iff,
      Matrix.empty_eq]

instance lastExponent_definable : 𝚺ᴬ₁-Function₁ (lastExponent : V → V) :=
  lastExponent_defined.to_definable

attribute [irreducible] lastExponent

lemma lastExponent_of_tail_eq_zero (h : tail c = 0) : lastExponent c = exponent c := by
  simp [lastExponent_eq c, lastExponentAux, h]

/-- `α` meshes with `β`: one of them is zero, or the leading exponent of `β` is at most the last
exponent of `α`.
- [FRW13, Definition 2.6] -/
def Meshes (α β : V) : Prop :=
  α = 0 ∨ β = 0 ∨ Lt (exponent β) (lastExponent α) ∨ exponent β = lastExponent α

instance meshes_definable : 𝚺ᴬ₁-Relation (Meshes : V → V → Prop) := by
  unfold Meshes
  definability

instance meshes_definable_pi : 𝚷ᴬ₁-Relation (Meshes : V → V → Prop) := by
  unfold Meshes
  definability

lemma Meshes.tail (h : Meshes α β) (ht : tail α ≠ 0) : Meshes (tail α) β := by
  unfold Meshes at h ⊢
  have hl : lastExponent α = lastExponent (OrdinalNotation.tail α) := by
    simp [lastExponent_eq α, lastExponentAux, ht]
  rw [← hl, or_iff_right ht]
  apply h.resolve_left
  rintro rfl
  simp at ht

lemma Meshes.of_eq_or_lt (h : Meshes α β) (hγ : γ = β ∨ Lt γ β) : Meshes α γ := by
  rcases hγ with (rfl | hγ)
  · exact h
  unfold Meshes at h ⊢
  rcases eq_or_ne γ 0 with (hγ₀ | hγ₀)
  · exact Or.inr <| Or.inl hγ₀
  rcases h with (h | h | h)
  · exact Or.inl h
  · exact absurd (h ▸ hγ) (not_lt_zero γ)
  right
  right
  rcases hγ.exponent_le hγ₀ with (h' | h')
  · rcases h with (h | h)
    · exact Or.inl (h'.trans h)
    · exact Or.inl (h ▸ h')
  · exact h' ▸ h

/-- The value of `meshingSum α β`, given its value `r` at the tail of `α` and `β`. -/
noncomputable def meshingSumAux (α β r : V) : V :=
  if α = 0 then β
  else if tail α ≠ 0 then oadd (exponent α) (coefficient α) r
  else if β = 0 then α
  else if exponent α = exponent β then
    oadd (exponent α) (coefficient α + coefficient β) (tail β)
  else oadd (exponent α) (coefficient α) β

def _root_.FFL.FirstOrder.Arithmetic.meshingSumAuxDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y α β r. (α = 0 ∧ y = β) ∨
    (α ≠ 0 ∧ ∃ e, !exponentDef e α ∧ ∃ k, !coefficientDef k α ∧ ∃ a, !tailDef a α ∧
      ((a ≠ 0 ∧ !oaddDef y e k r) ∨ (a = 0 ∧ β = 0 ∧ y = α) ∨
        (a = 0 ∧ β ≠ 0 ∧ ∃ e', !exponentDef e' β ∧ ∃ k', !coefficientDef k' β ∧
          ∃ t, !tailDef t β ∧ ((e = e' ∧ !oaddDef y e (k + k') t) ∨ (e ≠ e' ∧ !oaddDef y e k β)))))”

instance meshingSumAux_defined :
    𝚺ᴬ₁-Function₃ (meshingSumAux : V → V → V → V) via meshingSumAuxDef := .mk fun v ↦ by
  simp only [meshingSumAuxDef, meshingSumAux]
  by_cases hα : v 1 = 0
  · simp [hα]
  by_cases ht : tail (v 1) = 0
  · by_cases hβ : v 2 = 0
    · simp [hα, ht, hβ]
    · by_cases he : exponent (v 1) = exponent (v 2) <;> simp [hα, ht, hβ, he]
  · simp [hα, ht]

def meshingSumBlueprint : CourseOfValues.Blueprint 1 where
  val := .mkSigma “y T α β. ∃ a, !tailDef a α ∧ ∃ r, !znthDef r T a ∧ !meshingSumAuxDef y α β r”

noncomputable def meshingSumConstruction : CourseOfValues.Construction V meshingSumBlueprint where
  val v α T := meshingSumAux α (v 0) (znth T (tail α))
  val_defined := .mk fun w ↦ by simp [meshingSumBlueprint]

/-- The code of `α + β` when `α` meshes with `β`: the terms of `β` follow those of `α`,
and the first of them is merged with the last of `α` if their exponents agree. -/
noncomputable def meshingSum (α β : V) : V := meshingSumConstruction.result ![β] α

lemma meshingSum_eq (α β : V) : meshingSum α β = meshingSumAux α β (meshingSum (tail α) β) := by
  let C : CourseOfValues.Construction V meshingSumBlueprint := meshingSumConstruction
  change C.result ![β] α = meshingSumAux α β (C.result ![β] (tail α))
  rw [C.result_eq]
  change meshingSumAux α β (znth (C.table ![β] α) (tail α)) = _
  rcases eq_or_ne α 0 with (rfl | hα)
  · simp [meshingSumAux]
  · rw [C.znth_table (tail_lt hα)]

def _root_.FFL.FirstOrder.Arithmetic.meshingSumDef : 𝚺ᴬ₁.Semisentence 3 :=
  meshingSumBlueprint.resultDef

instance meshingSum_defined : 𝚺ᴬ₁-Function₂ (meshingSum : V → V → V) via meshingSumDef :=
  .mk fun v ↦ by
    simp [meshingSumDef, meshingSum, meshingSumConstruction.result_defined.iff,
      Matrix.fun_eq_vec_one]

instance meshingSum_definable : 𝚺ᴬ₁-Function₂ (meshingSum : V → V → V) :=
  meshingSum_defined.to_definable

attribute [irreducible] meshingSum

@[simp]
lemma meshingSum_zero_left (β : V) : meshingSum 0 β = β := by
  simp [meshingSum_eq 0 β, meshingSumAux]

lemma meshingSum_of_tail_ne_zero (ht : tail α ≠ 0) :
    meshingSum α β = oadd (exponent α) (coefficient α) (meshingSum (tail α) β) := by
  have hα : α ≠ 0 := by
    rintro rfl
    simp at ht
  simp [meshingSum_eq α β, meshingSumAux, hα, ht]

@[simp]
lemma meshingSum_zero_right (α : V) : meshingSum α 0 = α := by
  induction α using ISigma1.sigma1_order_induction
  · definability
  case ind α ih =>
    rcases eq_or_ne α 0 with (rfl | hα)
    · simp
    rcases eq_or_ne (tail α) 0 with (ht | ht)
    · simp [meshingSum_eq α 0, meshingSumAux, hα, ht]
    · rw [meshingSum_of_tail_ne_zero ht, ih _ (tail_lt hα), oadd_exponent_coefficient_tail hα]

lemma meshingSum_of_exponent_eq (hα : α ≠ 0) (ht : tail α = 0) (hβ : β ≠ 0)
    (he : exponent α = exponent β) :
    meshingSum α β = oadd (exponent α) (coefficient α + coefficient β) (tail β) := by
  simp [meshingSum_eq α β, meshingSumAux, hα, ht, hβ, he]

lemma meshingSum_of_exponent_ne (hα : α ≠ 0) (ht : tail α = 0) (he : exponent α ≠ exponent β) :
    meshingSum α β = oadd (exponent α) (coefficient α) β := by
  rcases eq_or_ne β 0 with (rfl | hβ)
  · rw [meshingSum_zero_right]
    conv_lhs => rw [← oadd_exponent_coefficient_tail hα, ht]
  · simp [meshingSum_eq α β, meshingSumAux, hα, ht, hβ, he]

lemma meshingSum_ne_zero (hα : α ≠ 0) (β : V) : meshingSum α β ≠ 0 := by
  rw [meshingSum_eq]
  simp only [meshingSumAux, hα, ↓reduceIte]
  split_ifs <;> simp [hα]

lemma exponent_meshingSum (hα : α ≠ 0) (β : V) : exponent (meshingSum α β) = exponent α := by
  rcases eq_or_ne (tail α) 0 with (ht | ht)
  · by_cases he : exponent α = exponent β
    · rcases eq_or_ne β 0 with (rfl | hβ)
      · simp
      · simp [meshingSum_of_exponent_eq hα ht hβ he]
    · simp [meshingSum_of_exponent_ne hα ht he]
  · simp [meshingSum_of_tail_ne_zero ht]

lemma nf_meshingSum (hα : NF α) (hβ : NF β) (h : Meshes α β) : NF (meshingSum α β) := by
  induction α using ISigma1.pi1_order_induction
  · definability
  case ind α ih =>
    rcases eq_or_ne α 0 with (rfl | hα₀)
    · simpa using hβ
    rcases eq_or_ne (tail α) 0 with (ht | ht)
    · rcases eq_or_ne β 0 with (rfl | hβ₀)
      · simpa using hα
      by_cases he : exponent α = exponent β
      · rw [meshingSum_of_exponent_eq hα₀ ht hβ₀ he, nf_oadd_iff, he]
        exact ⟨hβ.fst, hβ.snd, ((nf_iff hβ₀).mp hβ).2.2⟩
      · rw [meshingSum_of_exponent_ne hα₀ ht he, nf_oadd_iff]
        use hα.fst, hβ
        right
        rcases h with (h | h | h | h)
        · exact absurd h hα₀
        · exact absurd h hβ₀
        · rwa [lastExponent_of_tail_eq_zero ht] at h
        · exact absurd (h.trans (lastExponent_of_tail_eq_zero ht)).symm he
    · rw [meshingSum_of_tail_ne_zero ht, nf_oadd_iff, exponent_meshingSum ht]
      exact ⟨hα.fst, ih _ (tail_lt hα₀) hα.snd (h.tail ht),
        Or.inr (((nf_iff hα₀).mp hα).2.2.resolve_left ht)⟩

lemma meshes_oadd_one_oaddPred (hβ : β = 0 ∨ Lt (exponent β) e) (k : V) :
    Meshes (oadd e 1 0) (oaddPred e k β) := by
  unfold Meshes
  rw [lastExponent_of_tail_eq_zero (tail_oadd _ _ _), exponent_oadd]
  rcases eq_or_ne k 1 with (rfl | h)
  · rw [oaddPred_one]
    rcases hβ with (hβ | hβ)
    · exact Or.inr (Or.inl hβ)
    · exact Or.inr (Or.inr (Or.inl hβ))
  · simp [oaddPred_of_ne_one h]

lemma meshingSum_oadd_one_oaddPred (hk : k ≠ 0) (h : k ≠ 1 ∨ β ≠ 0)
    (hβ : β = 0 ∨ Lt (exponent β) e) : meshingSum (oadd e 1 0) (oaddPred e k β) = oadd e k β := by
  rcases eq_or_ne k 1 with (rfl | hk₁)
  · have hβ₀ := h.resolve_left (by simp)
    rw [oaddPred_one, meshingSum_of_exponent_ne (oadd_ne_zero _ _ _) (tail_oadd _ _ _)
      (by simpa using (hβ.resolve_left hβ₀).ne.symm)]
    simp
  · have hk' : k - 1 ≠ 0 := (tsub_pos_of_lt (lt_of_le_of_ne (pos_iff_one_le.mp
      (pos_iff_ne_zero.mpr hk)) (Ne.symm hk₁))).ne'
    rw [oaddPred_of_ne_one hk₁, meshingSum_of_exponent_eq (oadd_ne_zero _ _ _) (tail_oadd _ _ _)
      (oadd_ne_zero _ _ _) (by simp), coefficient_oadd _ _ one_ne_zero, coefficient_oadd _ _ hk',
      add_tsub_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hk))]
    simp

lemma meshingSum_assoc (α β γ : V) :
    meshingSum (meshingSum α β) γ = meshingSum α (meshingSum β γ) := by
  induction α using ISigma1.sigma1_order_induction
  · definability
  case ind α ih =>
    rcases eq_or_ne α 0 with (rfl | hα)
    · simp
    have hcα : coefficient α ≠ 0 := (coefficient_pos α).ne'
    rcases eq_or_ne (tail α) 0 with (ht | ht)
    · rcases eq_or_ne β 0 with (rfl | hβ)
      · simp
      have hcβ : coefficient β ≠ 0 := (coefficient_pos β).ne'
      have hc : coefficient α + coefficient β ≠ 0 := by simp [hcα]
      by_cases he : exponent α = exponent β
      · rw [meshingSum_of_exponent_eq hα ht hβ he]
        rcases eq_or_ne (tail β) 0 with (htβ | htβ)
        · rcases eq_or_ne γ 0 with (rfl | hγ)
          · simp [meshingSum_of_exponent_eq hα ht hβ he]
          by_cases he' : exponent β = exponent γ
          · rw [meshingSum_of_exponent_eq hβ htβ hγ he', htβ,
              meshingSum_of_exponent_eq (oadd_ne_zero _ _ _) (tail_oadd _ _ _) hγ
                (by rw [exponent_oadd, he, he']),
              meshingSum_of_exponent_eq hα ht (oadd_ne_zero _ _ _) (by rw [exponent_oadd, he]),
              coefficient_oadd _ _ hc, coefficient_oadd _ _ (by simp [hcβ]), add_assoc]
            simp
          · rw [meshingSum_of_exponent_ne hβ htβ he', htβ,
              meshingSum_of_exponent_ne (oadd_ne_zero _ _ _) (tail_oadd _ _ _)
                (by rwa [exponent_oadd, he]),
              meshingSum_of_exponent_eq hα ht (oadd_ne_zero _ _ _) (by rw [exponent_oadd, he]),
              coefficient_oadd _ _ hc, coefficient_oadd _ _ hcβ]
            simp
        · rw [meshingSum_of_tail_ne_zero (by rwa [tail_oadd]), meshingSum_of_tail_ne_zero htβ,
            meshingSum_of_exponent_eq hα ht (oadd_ne_zero _ _ _) (by rw [exponent_oadd, he]),
            coefficient_oadd _ _ hc, coefficient_oadd _ _ hcβ]
          simp
      · rw [meshingSum_of_exponent_ne hα ht he, meshingSum_of_tail_ne_zero (by rwa [tail_oadd]),
          meshingSum_of_exponent_ne hα ht (by rwa [exponent_meshingSum hβ])]
        simp [coefficient_oadd _ _ hcα]
    · rw [meshingSum_of_tail_ne_zero ht,
        meshingSum_of_tail_ne_zero (by rw [tail_oadd]; exact meshingSum_ne_zero ht β),
        meshingSum_of_tail_ne_zero ht]
      simp [coefficient_oadd _ _ hcα, ih _ (tail_lt hα)]

lemma one_lt_meshingSum (h : Lt (oadd 0 1 0) β) (α : V) : Lt (oadd 0 1 0) (meshingSum α β) := by
  rcases eq_or_ne α 0 with (rfl | hα)
  · simpa using h
  have hβ : β ≠ 0 := h.ne_zero
  rw [lt_iff (oadd_ne_zero _ _ _) (meshingSum_ne_zero hα β), exponent_oadd,
    exponent_meshingSum hα, coefficient_oadd _ _ one_ne_zero, tail_oadd]
  rcases eq_or_ne (exponent α) 0 with (he | he)
  · right
    use he.symm
    rcases eq_or_ne (tail α) 0 with (ht | ht)
    · by_cases he' : exponent α = exponent β
      · left
        rw [meshingSum_of_exponent_eq hα ht hβ he', coefficient_oadd _ _
          (by simp [(coefficient_pos α).ne'])]
        exact lt_of_le_of_lt (pos_iff_one_le.mp (coefficient_pos α))
          (lt_add_of_pos_right _ (coefficient_pos β))
      · rcases lt_or_eq_of_le (pos_iff_one_le.mp (coefficient_pos α)) with (hc | hc)
        · left
          rwa [meshingSum_of_exponent_ne hα ht he', coefficient_oadd _ _ (coefficient_pos α).ne']
        · right
          rw [meshingSum_of_exponent_ne hα ht he', coefficient_oadd _ _ (coefficient_pos α).ne',
            tail_oadd]
          exact ⟨hc, zero_lt hβ⟩
    · rcases lt_or_eq_of_le (pos_iff_one_le.mp (coefficient_pos α)) with (hc | hc)
      · left
        rwa [meshingSum_of_tail_ne_zero ht, coefficient_oadd _ _ (coefficient_pos α).ne']
      · right
        rw [meshingSum_of_tail_ne_zero ht, coefficient_oadd _ _ (coefficient_pos α).ne', tail_oadd]
        exact ⟨hc, zero_lt (meshingSum_ne_zero ht β)⟩
  · exact Or.inl (zero_lt he)

lemma stepDown_meshingSum (hα : NF α) (hβ : NF β) (h : Meshes α β) (hβ₀ : β ≠ 0) (n : V) :
    stepDown n (meshingSum α β) = meshingSum α (stepDown n β) := by
  induction α using ISigma1.pi1_order_induction
  · definability
  case ind α ih =>
    rcases eq_or_ne α 0 with (rfl | hα₀)
    · simp
    have hk : coefficient α ≠ 0 := (coefficient_pos α).ne'
    rcases eq_or_ne (tail α) 0 with (ht | ht)
    · have hk' : coefficient β ≠ 0 := (coefficient_pos β).ne'
      have hsd := hβ.stepDown hβ₀ n
      by_cases he : exponent α = exponent β
      · rw [meshingSum_of_exponent_eq hα₀ ht hβ₀ he]
        rcases eq_or_ne (tail β) 0 with (htβ | htβ)
        · have hpred {j : V} (hj : j ≠ 0) : stepDown n (oadd (exponent α) j 0) =
              oaddPred (exponent α) j (stepDown n (oadd (exponent α) 1 0)) := by
            rcases eq_or_ne (exponent α) 0 with (he₀ | he₀)
            · rw [he₀, stepDown_oadd_zero_zero hj, stepDown_oadd_zero_zero one_ne_zero,
                oaddPred_one]
            rcases pi₁_fundamentalSequence_of_ne_zero (x := n) he₀ with (h₁ | h₂)
            · rw [stepDown_oadd_of_succ hj h₁, stepDown_oadd_of_succ one_ne_zero h₁, oaddPred_one]
            · rw [stepDown_oadd_of_limit hj h₂, stepDown_oadd_of_limit one_ne_zero h₂, oaddPred_one]
          rw [htβ, hpred (by simp [hk])]
          have hβ' : β = oadd (exponent α) (coefficient β) 0 := by
            rw [he, ← htβ, oadd_exponent_coefficient_tail hβ₀]
          conv_rhs => rw [hβ', hpred hk']
          obtain ⟨Y, hY⟩ : ∃ Y, Y = stepDown n (oadd (exponent α) 1 0) := ⟨_, rfl⟩
          rw [← hY]
          have hYα : Y = 0 ∨ exponent Y ≠ exponent α := by
            rcases eq_or_ne Y 0 with (hY₀ | hY₀)
            · exact Or.inl hY₀
            right
            intro hYe
            have hlt : Lt Y (oadd (exponent α) 1 0) := by
              rw [hY]
              exact ((nf_oadd_iff.mpr ⟨hα.fst, nf_zero, Or.inl rfl⟩).stepDown (by simp) n).2
            rcases (lt_iff hY₀ (oadd_ne_zero _ _ _)).mp hlt with (h' | ⟨-, h' | ⟨-, h'⟩⟩)
            · exact Lt.irrefl _ (by simpa [hYe] using h')
            · rw [coefficient_oadd _ _ one_ne_zero] at h'
              exact not_lt.mpr (pos_iff_one_le.mp (coefficient_pos Y)) h'
            · simp at h'
          have hk₁ : coefficient α + coefficient β ≠ 1 := by
            intro h'
            have := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hk')
            have := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hk)
            have : (1 : V) + 1 ≤ 1 := by
              calc (1 : V) + 1 ≤ coefficient α + coefficient β := add_le_add ‹_› ‹_›
                _ = 1 := h'
            simp at this
          rw [oaddPred_of_ne_one hk₁]
          by_cases hk'₁ : coefficient β = 1
          · rw [hk'₁, oaddPred_one, add_tsub_cancel_right]
            rcases hYα with (hY₀ | hYα)
            · rw [hY₀, meshingSum_zero_right, ← ht, oadd_exponent_coefficient_tail hα₀]
            · rw [meshingSum_of_exponent_ne hα₀ ht (Ne.symm hYα)]
          · rw [oaddPred_of_ne_one hk'₁,
              meshingSum_of_exponent_eq hα₀ ht (by simp) (by simp)]
            have hk'' : coefficient β - 1 ≠ 0 := sub_one_ne_zero_of_coefficient hk'₁
            simp only [coefficient_oadd _ _ hk'', tail_oadd]
            rw [add_tsub_assoc_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hk'))]
        · rw [stepDown_oadd_of_ne_zero (by simp [hk]) htβ]
          conv_rhs => rw [← oadd_exponent_coefficient_tail hβ₀,
            stepDown_oadd_of_ne_zero hk' htβ]
          rw [meshingSum_of_exponent_eq hα₀ ht (by simp) (by simp [he])]
          simp [coefficient_oadd _ _ hk']
      · have hlt : Lt (exponent β) (exponent α) := by
          rcases h with (h | h | h | h)
          · exact absurd h hα₀
          · exact absurd h hβ₀
          · rwa [lastExponent_of_tail_eq_zero ht] at h
          · exact absurd (h.trans (lastExponent_of_tail_eq_zero ht)).symm he
        rw [meshingSum_of_exponent_ne hα₀ ht he, stepDown_oadd_of_ne_zero hk hβ₀]
        rcases eq_or_ne (stepDown n β) 0 with (h₀ | h₀)
        · rw [h₀, meshingSum_zero_right, ← ht, oadd_exponent_coefficient_tail hα₀]
        · have hne : exponent α ≠ exponent (stepDown n β) := by
            rcases hsd.2.exponent_le h₀ with (h' | h')
            · exact (h'.trans hlt).ne.symm
            · exact h' ▸ hlt.ne.symm
          rw [meshingSum_of_exponent_ne hα₀ ht hne]
    · rw [meshingSum_of_tail_ne_zero ht, meshingSum_of_tail_ne_zero ht,
        stepDown_oadd_of_ne_zero hk (meshingSum_ne_zero ht β),
        ih _ (tail_lt hα₀) hα.snd (h.tail ht)]

/-- If `α` meshes with `β` and `β ↘ₙ γ`, then
`α + β ↘ₙ α + γ`.
- [Fre15, Lemma 4.3] -/
lemma StepsDown.meshingSum (h : StepsDown n β γ) (hα : NF α) (hβ : NF β) (hm : Meshes α β) :
    StepsDown n (meshingSum α β) (meshingSum α γ) := by
  have : 𝚺ᴬ₁-Function₁ fun x : V ↦ OrdinalNotation.meshingSum α x := by definability
  apply h.map (F := fun x ↦ OrdinalNotation.meshingSum α x)
  rintro x ⟨i, rfl⟩ hx
  obtain ⟨hnf, hle⟩ := hβ.stepDownIterate n i
  exact stepDown_meshingSum hα hnf (hm.of_eq_or_lt hle) hx n

lemma addTerm_eq_meshingSum (γ k : V) : addTerm γ 0 k = meshingSum γ (addTerm 0 0 k) := by
  rcases eq_or_ne k 0 with (rfl | hk)
  · simp
  rw [addTerm_zero_left hk]
  induction γ using ISigma1.sigma1_order_induction
  · definability
  case ind γ ih =>
    rcases eq_or_ne γ 0 with (rfl | hγ)
    · simp [addTerm_zero_left hk]
    rcases eq_or_ne (tail γ) 0 with (ht | ht)
    · by_cases he : exponent γ = 0
      · rw [addTerm_of_exponent_eq hk hγ ht he,
          meshingSum_of_exponent_eq hγ ht (oadd_ne_zero _ _ _) (by simpa using he),
          coefficient_oadd _ _ hk, he]
        simp
      · rw [addTerm_of_exponent_ne hk hγ ht he,
          meshingSum_of_exponent_ne hγ ht (by simpa using he)]
    · rw [addTerm_of_tail_ne_zero hk ht, meshingSum_of_tail_ne_zero ht, ih _ (tail_lt hγ)]

lemma meshes_addTerm_zero_zero (α k : V) : Meshes α (addTerm 0 0 k) := by
  rcases eq_or_ne k 0 with (rfl | hk)
  · simp [Meshes]
  unfold Meshes
  rw [addTerm_zero_left hk, exponent_oadd]
  rcases eq_or_ne (lastExponent α) 0 with (h | h)
  · simp [h]
  · simp [zero_lt h]

lemma nf_addTerm_zero (hα : NF α) (k : V) : NF (addTerm α 0 k) := by
  rw [addTerm_eq_meshingSum]
  exact nf_meshingSum hα (nf_addTerm_zero_zero k) (meshes_addTerm_zero_zero α k)

lemma stepDown_addTerm_succ (hα : NF α) (j m : V) :
    stepDown m (addTerm α 0 (j + 1)) = addTerm α 0 j := by
  rw [← addTerm_add_one, stepDown, fundamentalSequence_addTerm_zero (nf_addTerm_zero hα j)
    (by simpa [addTerm_add_one] using nf_addTerm_zero hα (j + 1)) m, pi₂_pair]

lemma stepDown_oadd_addTerm_succ (hα : NF α) (hk : k ≠ 0) (j m : V) :
    stepDown m (oadd (addTerm α 0 (j + 1)) k 0) =
      oaddPred (addTerm α 0 (j + 1)) k (oadd (addTerm α 0 j) (m + 1) 0) := by
  have he : π₁ (fundamentalSequence m (addTerm α 0 (j + 1))) = 1 := by
    rw [← addTerm_add_one, fundamentalSequence_addTerm_zero (nf_addTerm_zero hα j)
      (by simpa [addTerm_add_one] using nf_addTerm_zero hα (j + 1)) m, pi₁_pair]
  rw [stepDown_oadd_of_succ hk he, stepDown_addTerm_succ hα]

lemma nf_addTerm_zero_left (he : NF e) (n : V) : NF (addTerm 0 e n) := by
  rcases eq_or_ne n 0 with (rfl | hn)
  · simp [nf_zero]
  · simp [addTerm_zero_left hn, nf_oadd_iff, he, nf_zero]

lemma meshingSum_addTerm_zero_left (P M N : V) :
    meshingSum (addTerm 0 P M) (addTerm 0 P N) = addTerm 0 P (M + N) := by
  rcases eq_or_ne M 0 with (rfl | hM)
  · simp
  rcases eq_or_ne N 0 with (rfl | hN)
  · simp
  rw [addTerm_zero_left hM, addTerm_zero_left hN,
    addTerm_zero_left (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr hM) zero_le).ne',
    meshingSum_of_exponent_eq (oadd_ne_zero _ _ _) (tail_oadd _ _ _) (oadd_ne_zero _ _ _) (by simp),
    coefficient_oadd _ _ hM, coefficient_oadd _ _ hN]
  simp

lemma meshes_addTerm_zero_left (P M N : V) : Meshes (addTerm 0 P M) (addTerm 0 P N) := by
  rcases eq_or_ne M 0 with (rfl | hM)
  · simp [Meshes]
  rcases eq_or_ne N 0 with (rfl | hN)
  · simp [Meshes]
  unfold Meshes
  rw [addTerm_zero_left hM, addTerm_zero_left hN, lastExponent_of_tail_eq_zero (tail_oadd _ _ _)]
  simp

lemma meshingSum_addTerm_zero (α β k : V) :
    meshingSum α (addTerm β 0 k) = addTerm (meshingSum α β) 0 k := by
  rw [addTerm_eq_meshingSum β, addTerm_eq_meshingSum (meshingSum α β), meshingSum_assoc]

lemma addTerm_zero_injective (hα : NF α) (hβ : NF β) (h : addTerm α 0 k = addTerm β 0 k) :
    α = β := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using h
  case succ k ih =>
    apply ih
    rw [← stepDown_addTerm_succ hα k 0, h, stepDown_addTerm_succ hβ]

lemma lt_addTerm_zero (hα : NF α) (hk : k ≠ 0) : Lt α (addTerm α 0 k) := by
  obtain ⟨k, rfl⟩ := exists_succ_of_ne_zero hk
  clear hk
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    have h := (nf_addTerm_zero hα 1).stepDown (addTerm_ne_zero one_ne_zero α 0) 0
    rw [← zero_add 1, stepDown_addTerm_succ hα, addTerm_zero_right] at h
    exact h.2
  case succ k ih =>
    have h := (nf_addTerm_zero hα (k + 1 + 1)).stepDown (addTerm_ne_zero (by simp) α 0) 0
    rw [stepDown_addTerm_succ hα] at h
    exact ih.trans h.2

/-! ## Step-down arguments -/

namespace StepDownArgument

variable {c e r s t m n k k' α β γ : V}

/-- The step-down argument `Fund(m)` from `α` to `{α}(m)`.
- [Fre15, Definition 2.1] -/
noncomputable def fund (m α : V) : V := 0 ∷ ⟪m, α⟫

/-- The composition `s ∗ t` of the step-down argument `t` followed by `s`.
- [Fre15, Definition 2.1] -/
noncomputable def composition (s t : V) : V := 1 ∷ ⟪s, t⟫

/-- The step-down argument `α + s`.
- [Fre15, Definition 2.1] -/
noncomputable def add (α s : V) : V := 2 ∷ ⟪α, s⟫

/-- The step-down argument `ω ^ s`.
- [Fre15, Definition 2.1] -/
noncomputable def omegaPow (s : V) : V := 3 ∷ s

@[simp]
lemma lt_composition_left (s t : V) : s < composition s t :=
  lt_of_le_of_lt (le_pair_left s t) (lt_adjoin' 1 _)

@[simp]
lemma lt_composition_right (s t : V) : t < composition s t :=
  lt_of_le_of_lt (le_pair_right s t) (lt_adjoin' 1 _)

@[simp]
lemma lt_add (α s : V) : s < add α s := lt_of_le_of_lt (le_pair_right α s) (lt_adjoin' 2 _)

@[simp]
lemma lt_omegaPow (s : V) : s < omegaPow s := lt_adjoin' 3 s

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentFundDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c m α. ∃ p, !pairDef p m α ∧ !adjoinDef c 0 p”

instance fund_defined : 𝚺ᴬ₁-Function₂ (fund : V → V → V) via stepDownArgumentFundDef :=
  .mk fun v ↦ by simp [stepDownArgumentFundDef, fund]

instance fund_definable : 𝚺ᴬ₁-Function₂ (fund : V → V → V) := fund_defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentCompositionDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “c s t. ∃ p, !pairDef p s t ∧ !adjoinDef c 1 p”

instance composition_defined :
    𝚺ᴬ₁-Function₂ (composition : V → V → V) via stepDownArgumentCompositionDef :=
  .mk fun v ↦ by simp [stepDownArgumentCompositionDef, composition]

instance composition_definable : 𝚺ᴬ₁-Function₂ (composition : V → V → V) :=
  composition_defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentAddDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c α s. ∃ p, !pairDef p α s ∧ !adjoinDef c 2 p”

instance add_defined : 𝚺ᴬ₁-Function₂ (add : V → V → V) via stepDownArgumentAddDef :=
  .mk fun v ↦ by simp [stepDownArgumentAddDef, add]

instance add_definable : 𝚺ᴬ₁-Function₂ (add : V → V → V) := add_defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentOmegaPowDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “c s. !adjoinDef c 3 s”

instance omegaPow_defined : 𝚺ᴬ₁-Function₁ (omegaPow : V → V) via stepDownArgumentOmegaPowDef :=
  .mk fun v ↦ by simp [stepDownArgumentOmegaPowDef, omegaPow]

instance omegaPow_definable : 𝚺ᴬ₁-Function₁ (omegaPow : V → V) := omegaPow_defined.to_definable

/-- The value of `top c`, given its values `r` at `π₂ (sndIdx c)` and `s` at `sndIdx c`. -/
noncomputable def topAux (c r s : V) : V :=
  if fstIdx c = 0 then π₂ (sndIdx c)
  else if fstIdx c = 1 then r
  else if fstIdx c = 2 then OrdinalNotation.meshingSum (π₁ (sndIdx c)) r
  else oadd s 1 0

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentTopAuxDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y c r s. ∃ i, !fstIdxDef i c ∧ ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ((i = 0 ∧ y = a₂) ∨ (i = 1 ∧ y = r) ∨ (i = 2 ∧ !meshingSumDef y a₁ r) ∨
      (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ !oaddDef y s 1 0))”

instance topAux_defined :
    𝚺ᴬ₁-Function₃ (topAux : V → V → V → V) via stepDownArgumentTopAuxDef := .mk fun v ↦ by
  simp only [stepDownArgumentTopAuxDef, topAux]
  by_cases h₀ : fstIdx (v 1) = 0
  · simp [h₀]
  by_cases h₁ : fstIdx (v 1) = 1
  · simp [h₁]
  by_cases h₂ : fstIdx (v 1) = 2 <;> simp [h₀, h₁, h₂]

def topBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ b, !sndIdxDef b c ∧ ∃ a₂, !pi₂Def a₂ b ∧ ∃ r, !znthDef r T a₂ ∧
    ∃ s, !znthDef s T b ∧ !stepDownArgumentTopAuxDef y c r s”

noncomputable def topConstruction : CourseOfValues.Construction V topBlueprint where
  val _ c T := topAux c (znth T (π₂ (sndIdx c))) (znth T (sndIdx c))
  val_defined := .mk fun w ↦ by simp [topBlueprint]

/-- The ordinal `top s` from which the step-down argument `s` starts.
- [Fre15, Definition 2.1] -/
noncomputable def top (c : V) : V := topConstruction.result ![] c

lemma top_eq (c : V) : top c = topAux c (top (π₂ (sndIdx c))) (top (sndIdx c)) := by
  let C : CourseOfValues.Construction V topBlueprint := topConstruction
  change C.result ![] c = topAux c (C.result ![] (π₂ (sndIdx c))) (C.result ![] (sndIdx c))
  rw [C.result_eq]
  change topAux c (znth (C.table ![] c) (π₂ (sndIdx c))) (znth (C.table ![] c) (sndIdx c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [topAux, fstIdx_zero]
  · rw [C.znth_table (pi₂_sndIdx_lt hc), C.znth_table (sndIdx_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentTopDef : 𝚺ᴬ₁.Semisentence 2 :=
  topBlueprint.resultDef

instance top_defined : 𝚺ᴬ₁-Function₁ (top : V → V) via stepDownArgumentTopDef := .mk fun v ↦ by
  simp [stepDownArgumentTopDef, top, topConstruction.result_defined.iff, Matrix.empty_eq]

instance top_definable : 𝚺ᴬ₁-Function₁ (top : V → V) := top_defined.to_definable

@[simp]
lemma top_fund (m α : V) : top (fund m α) = α := by
  rw [top_eq]
  simp [topAux, fund]

@[simp]
lemma top_composition (s t : V) : top (composition s t) = top t := by
  rw [top_eq]
  simp [topAux, composition]

@[simp]
lemma top_add (α s : V) : top (add α s) = OrdinalNotation.meshingSum α (top s) := by
  rw [top_eq]
  simp [topAux, add]

@[simp]
lemma top_omegaPow (s : V) : top (omegaPow s) = oadd (top s) 1 0 := by
  rw [top_eq]
  simp [topAux, omegaPow]

/-- The value of `bottom c`, given its values `r` at `π₁ (sndIdx c)`, `t` at `π₂ (sndIdx c)` and
`s` at `sndIdx c`. -/
noncomputable def bottomAux (c r t s : V) : V :=
  if fstIdx c = 0 then stepDown (π₁ (sndIdx c)) (π₂ (sndIdx c))
  else if fstIdx c = 1 then r
  else if fstIdx c = 2 then OrdinalNotation.meshingSum (π₁ (sndIdx c)) t
  else oadd s 1 0

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentBottomAuxDef : 𝚺ᴬ₁.Semisentence 5 :=
  .mkSigma
  “y c r t s. ∃ i, !fstIdxDef i c ∧ ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ((i = 0 ∧ !stepDownDef y a₁ a₂) ∨ (i = 1 ∧ y = r) ∨ (i = 2 ∧ !meshingSumDef y a₁ t) ∨
      (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ !oaddDef y s 1 0))”

instance bottomAux_defined :
    𝚺ᴬ₁-Function₄ (bottomAux : V → V → V → V → V) via stepDownArgumentBottomAuxDef :=
  .mk fun v ↦ by
    simp only [stepDownArgumentBottomAuxDef, bottomAux]
    by_cases h₀ : fstIdx (v 1) = 0
    · simp [h₀, stepDown_defined.iff]
    by_cases h₁ : fstIdx (v 1) = 1
    · simp [h₁]
    by_cases h₂ : fstIdx (v 1) = 2 <;> simp [h₀, h₁, h₂]

def bottomBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ∃ r, !znthDef r T a₁ ∧ ∃ t, !znthDef t T a₂ ∧ ∃ s, !znthDef s T b ∧
    !stepDownArgumentBottomAuxDef y c r t s”

noncomputable def bottomConstruction : CourseOfValues.Construction V bottomBlueprint where
  val _ c T := bottomAux c (znth T (π₁ (sndIdx c))) (znth T (π₂ (sndIdx c))) (znth T (sndIdx c))
  val_defined := .mk fun w ↦ by simp [bottomBlueprint]

/-- The ordinal `bottom s` at which the step-down argument `s` ends.
- [Fre15, Definition 2.1] -/
noncomputable def bottom (c : V) : V := bottomConstruction.result ![] c

lemma bottom_eq (c : V) : bottom c =
    bottomAux c (bottom (π₁ (sndIdx c))) (bottom (π₂ (sndIdx c))) (bottom (sndIdx c)) := by
  let C : CourseOfValues.Construction V bottomBlueprint := bottomConstruction
  change C.result ![] c = bottomAux c (C.result ![] (π₁ (sndIdx c)))
    (C.result ![] (π₂ (sndIdx c))) (C.result ![] (sndIdx c))
  rw [C.result_eq]
  change bottomAux c (znth (C.table ![] c) (π₁ (sndIdx c))) (znth (C.table ![] c) (π₂ (sndIdx c)))
    (znth (C.table ![] c) (sndIdx c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [bottomAux, fstIdx_zero]
  · rw [C.znth_table (pi₁_sndIdx_lt hc), C.znth_table (pi₂_sndIdx_lt hc),
      C.znth_table (sndIdx_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentBottomDef : 𝚺ᴬ₁.Semisentence 2 :=
  bottomBlueprint.resultDef

instance bottom_defined : 𝚺ᴬ₁-Function₁ (bottom : V → V) via stepDownArgumentBottomDef :=
  .mk fun v ↦ by
    simp [stepDownArgumentBottomDef, bottom, bottomConstruction.result_defined.iff,
      Matrix.empty_eq]

instance bottom_definable : 𝚺ᴬ₁-Function₁ (bottom : V → V) := bottom_defined.to_definable

@[simp]
lemma bottom_fund (m α : V) : bottom (fund m α) = stepDown m α := by
  rw [bottom_eq]
  simp [bottomAux, fund]

@[simp]
lemma bottom_composition (s t : V) : bottom (composition s t) = bottom s := by
  rw [bottom_eq]
  simp [bottomAux, composition]

@[simp]
lemma bottom_add (α s : V) : bottom (add α s) = OrdinalNotation.meshingSum α (bottom s) := by
  rw [bottom_eq]
  simp [bottomAux, add]

@[simp]
lemma bottom_omegaPow (s : V) : bottom (omegaPow s) = oadd (bottom s) 1 0 := by
  rw [bottom_eq]
  simp [bottomAux, omegaPow]

/-- The value of `base c`, given its values `r` at `π₁ (sndIdx c)`, `t` at `π₂ (sndIdx c)` and
`s` at `sndIdx c`. -/
noncomputable def baseAux (c r t s : V) : V :=
  if fstIdx c = 0 then π₁ (sndIdx c)
  else if fstIdx c = 1 then max r t
  else if fstIdx c = 2 then t
  else s

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentBaseAuxDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y c r t s. ∃ i, !fstIdxDef i c ∧ ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧
    ((i = 0 ∧ y = a₁) ∨ (i = 1 ∧ ((r ≤ t ∧ y = t) ∨ (t < r ∧ y = r))) ∨ (i = 2 ∧ y = t) ∨
      (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ y = s))”

instance baseAux_defined :
    𝚺ᴬ₁-Function₄ (baseAux : V → V → V → V → V) via stepDownArgumentBaseAuxDef :=
  .mk fun v ↦ by
    simp only [stepDownArgumentBaseAuxDef, baseAux]
    by_cases h₀ : fstIdx (v 1) = 0
    · simp [h₀]
    by_cases h₁ : fstIdx (v 1) = 1
    · rcases le_or_gt (v 2) (v 3) with (h | h)
      · simp [h₁, h, not_lt.mpr h]
      · simp [h₁, h, max_eq_left h.le, not_le.mpr h]
    by_cases h₂ : fstIdx (v 1) = 2 <;> simp [h₀, h₁, h₂]

def baseBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ∃ r, !znthDef r T a₁ ∧ ∃ t, !znthDef t T a₂ ∧ ∃ s, !znthDef s T b ∧
    !stepDownArgumentBaseAuxDef y c r t s”

noncomputable def baseConstruction : CourseOfValues.Construction V baseBlueprint where
  val _ c T := baseAux c (znth T (π₁ (sndIdx c))) (znth T (π₂ (sndIdx c))) (znth T (sndIdx c))
  val_defined := .mk fun w ↦ by simp [baseBlueprint]

/-- The base of the step-down argument `s`: the largest `m` of its subterms `Fund(m)`.
- [Fre15, Definition 2.1] -/
noncomputable def base (c : V) : V := baseConstruction.result ![] c

lemma base_eq (c : V) :
    base c = baseAux c (base (π₁ (sndIdx c))) (base (π₂ (sndIdx c))) (base (sndIdx c)) := by
  let C : CourseOfValues.Construction V baseBlueprint := baseConstruction
  change C.result ![] c = baseAux c (C.result ![] (π₁ (sndIdx c)))
    (C.result ![] (π₂ (sndIdx c))) (C.result ![] (sndIdx c))
  rw [C.result_eq]
  change baseAux c (znth (C.table ![] c) (π₁ (sndIdx c))) (znth (C.table ![] c) (π₂ (sndIdx c)))
    (znth (C.table ![] c) (sndIdx c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [baseAux, fstIdx_zero]
  · rw [C.znth_table (pi₁_sndIdx_lt hc), C.znth_table (pi₂_sndIdx_lt hc),
      C.znth_table (sndIdx_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentBaseDef : 𝚺ᴬ₁.Semisentence 2 :=
  baseBlueprint.resultDef

instance base_defined : 𝚺ᴬ₁-Function₁ (base : V → V) via stepDownArgumentBaseDef := .mk fun v ↦ by
  simp [stepDownArgumentBaseDef, base, baseConstruction.result_defined.iff, Matrix.empty_eq]

instance base_definable : 𝚺ᴬ₁-Function₁ (base : V → V) := base_defined.to_definable

@[simp]
lemma base_fund (m α : V) : base (fund m α) = m := by
  rw [base_eq]
  simp [baseAux, fund]

@[simp]
lemma base_composition (s t : V) : base (composition s t) = max (base s) (base t) := by
  rw [base_eq]
  simp [baseAux, composition]

@[simp]
lemma base_add (α s : V) : base (add α s) = base s := by
  rw [base_eq]
  simp [baseAux, add]

@[simp]
lemma base_omegaPow (s : V) : base (omegaPow s) = base s := by
  rw [base_eq]
  simp [baseAux, omegaPow]

/-- The value of `wellTypedIndicator c`, given its values `r` at `π₁ (sndIdx c)`, `t` at
`π₂ (sndIdx c)` and `s` at `sndIdx c`. -/
noncomputable def wellTypedAux (c r t s : V) : V :=
  if c = 0 then 0
  else if fstIdx c = 0 then normalFormIndicator (π₂ (sndIdx c))
  else if fstIdx c = 1 then
    if r = 1 ∧ t = 1 ∧ top (π₁ (sndIdx c)) = bottom (π₂ (sndIdx c)) then 1 else 0
  else if fstIdx c = 2 then
    if t = 1 ∧ normalFormIndicator (π₁ (sndIdx c)) = 1 ∧
      (π₁ (sndIdx c) = 0 ∨ top (π₂ (sndIdx c)) = 0 ∨
        cmp (exponent (top (π₂ (sndIdx c)))) (lastExponent (π₁ (sndIdx c))) = 0 ∨
        exponent (top (π₂ (sndIdx c))) = lastExponent (π₁ (sndIdx c))) then 1 else 0
  else if fstIdx c = 3 then s
  else 0

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentWellTypedAuxDef : 𝚺ᴬ₁.Semisentence 5 :=
  .mkSigma
  “y c r t s. ∃ i, !fstIdxDef i c ∧ ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ((c = 0 ∧ y = 0) ∨
      (c ≠ 0 ∧ i = 0 ∧ !normalFormIndicatorDef y a₂) ∨
      (c ≠ 0 ∧ i = 1 ∧ ∃ u, !stepDownArgumentTopDef u a₁ ∧ ∃ d, !stepDownArgumentBottomDef d a₂ ∧
        ((r = 1 ∧ t = 1 ∧ u = d ∧ y = 1) ∨ (¬(r = 1 ∧ t = 1 ∧ u = d) ∧ y = 0))) ∨
      (c ≠ 0 ∧ i = 2 ∧ ∃ n, !normalFormIndicatorDef n a₁ ∧ ∃ w, !stepDownArgumentTopDef w a₂ ∧
        ∃ e, !exponentDef e w ∧ ∃ l, !lastExponentDef l a₁ ∧ ∃ o, !cmpDef o e l ∧
        ((t = 1 ∧ n = 1 ∧ (a₁ = 0 ∨ w = 0 ∨ o = 0 ∨ e = l) ∧ y = 1) ∨
          (¬(t = 1 ∧ n = 1 ∧ (a₁ = 0 ∨ w = 0 ∨ o = 0 ∨ e = l)) ∧ y = 0))) ∨
      (c ≠ 0 ∧ i = 3 ∧ y = s) ∨
      (c ≠ 0 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ y = 0))”

instance wellTypedAux_defined :
    𝚺ᴬ₁-Function₄ (wellTypedAux : V → V → V → V → V) via stepDownArgumentWellTypedAuxDef :=
  .mk fun v ↦ by
    simp only [stepDownArgumentWellTypedAuxDef, wellTypedAux]
    by_cases h : v 1 = 0
    · simp [h]
    by_cases h₀ : fstIdx (v 1) = 0
    · simp [h, h₀, normalFormIndicator_defined.iff]
    by_cases h₁ : fstIdx (v 1) = 1
    · simp [h, h₁, top_defined.iff, bottom_defined.iff]
      split_ifs with hA <;> grind
    by_cases h₂ : fstIdx (v 1) = 2
    · simp [h, h₂, normalFormIndicator_defined.iff, top_defined.iff, lastExponent_defined.iff,
        cmp_defined.iff]
      split_ifs with hA <;> grind
    by_cases h₃ : fstIdx (v 1) = 3 <;> simp [h, h₀, h₁, h₂, h₃]

def wellTypedBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ∃ r, !znthDef r T a₁ ∧ ∃ t, !znthDef t T a₂ ∧ ∃ s, !znthDef s T b ∧
    !stepDownArgumentWellTypedAuxDef y c r t s”

noncomputable def wellTypedConstruction : CourseOfValues.Construction V wellTypedBlueprint where
  val _ c T :=
    wellTypedAux c (znth T (π₁ (sndIdx c))) (znth T (π₂ (sndIdx c))) (znth T (sndIdx c))
  val_defined := .mk fun w ↦ by simp [wellTypedBlueprint]

/-- `1` if `c` codes a well-typed step-down argument, `0` otherwise. -/
noncomputable def wellTypedIndicator (c : V) : V := wellTypedConstruction.result ![] c

lemma wellTypedIndicator_eq (c : V) : wellTypedIndicator c = wellTypedAux c
    (wellTypedIndicator (π₁ (sndIdx c))) (wellTypedIndicator (π₂ (sndIdx c)))
    (wellTypedIndicator (sndIdx c)) := by
  let C : CourseOfValues.Construction V wellTypedBlueprint := wellTypedConstruction
  change C.result ![] c = wellTypedAux c (C.result ![] (π₁ (sndIdx c)))
    (C.result ![] (π₂ (sndIdx c))) (C.result ![] (sndIdx c))
  rw [C.result_eq]
  change wellTypedAux c (znth (C.table ![] c) (π₁ (sndIdx c)))
    (znth (C.table ![] c) (π₂ (sndIdx c))) (znth (C.table ![] c) (sndIdx c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [wellTypedAux]
  · rw [C.znth_table (pi₁_sndIdx_lt hc), C.znth_table (pi₂_sndIdx_lt hc),
      C.znth_table (sndIdx_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentWellTypedIndicatorDef :
    𝚺ᴬ₁.Semisentence 2 := wellTypedBlueprint.resultDef

instance wellTypedIndicator_defined :
    𝚺ᴬ₁-Function₁ (wellTypedIndicator : V → V) via stepDownArgumentWellTypedIndicatorDef :=
  .mk fun v ↦ by
    simp [stepDownArgumentWellTypedIndicatorDef, wellTypedIndicator,
      wellTypedConstruction.result_defined.iff, Matrix.empty_eq]

instance wellTypedIndicator_definable : 𝚺ᴬ₁-Function₁ (wellTypedIndicator : V → V) :=
  wellTypedIndicator_defined.to_definable

/-- `c` codes a step-down argument whose subterms fit together: the composition `s ∗ t` needs
`t` to end where `s` starts, and `α + s` needs `α` to mesh with `top s`.
- [Fre15, Definition 2.1] -/
def WellTyped (c : V) : Prop := wellTypedIndicator c = 1

instance wellTyped_definable : 𝚺ᴬ₁-Predicate (WellTyped : V → Prop) := by
  unfold WellTyped
  definability

@[simp]
lemma wellTyped_fund_iff : WellTyped (fund m α) ↔ NF α := by
  unfold WellTyped
  rw [wellTypedIndicator_eq]
  simp [wellTypedAux, fund, NF]

@[simp]
lemma wellTyped_composition_iff :
    WellTyped (composition s t) ↔ WellTyped s ∧ WellTyped t ∧ top s = bottom t := by
  unfold WellTyped
  rw [wellTypedIndicator_eq]
  simp [wellTypedAux, composition]

@[simp]
lemma wellTyped_add_iff : WellTyped (add α s) ↔ WellTyped s ∧ NF α ∧ Meshes α (top s) := by
  unfold WellTyped
  rw [wellTypedIndicator_eq]
  simp only [wellTypedAux, add, NF, Meshes, Lt]
  simp
  tauto

@[simp]
lemma wellTyped_omegaPow_iff : WellTyped (omegaPow s) ↔ WellTyped s := by
  unfold WellTyped
  rw [wellTypedIndicator_eq]
  simp [wellTypedAux, omegaPow]

lemma WellTyped.cases (h : WellTyped c) :
    (∃ m α, c = fund m α) ∨ (∃ s t, c = composition s t) ∨ (∃ α s, c = add α s) ∨
      ∃ s, c = omegaPow s := by
  unfold WellTyped at h
  rw [wellTypedIndicator_eq] at h
  have hc : c ≠ 0 := by
    rintro rfl
    simp [wellTypedAux] at h
  have e : c = fstIdx c ∷ sndIdx c := by
    obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left hc
    simp
  have hi : fstIdx c = 0 ∨ fstIdx c = 1 ∨ fstIdx c = 2 ∨ fstIdx c = 3 := by
    by_contra! hi
    simp [wellTypedAux, hc, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2] at h
  rcases hi with (hi | hi | hi | hi)
  · left
    use π₁ (sndIdx c), π₂ (sndIdx c)
    rwa [fund, pair_unpair, ← hi]
  · right
    left
    use π₁ (sndIdx c), π₂ (sndIdx c)
    rwa [composition, pair_unpair, ← hi]
  · right
    right
    left
    use π₁ (sndIdx c), π₂ (sndIdx c)
    rwa [add, pair_unpair, ← hi]
  · right
    right
    right
    use sndIdx c
    rwa [omegaPow, ← hi]

/-- `Shows s α k β` is `s ⊢ α ≤ₖ β`: the well-typed step-down argument `s` leads
from `β` to `α` and has base at most `k`.
- [Fre15, Definition 2.1] -/
def Shows (s α k β : V) : Prop := WellTyped s ∧ bottom s = α ∧ base s ≤ k ∧ top s = β

instance shows_definable : 𝚺ᴬ₁-Relation₄ (Shows : V → V → V → V → Prop) := by
  unfold Shows
  definability

lemma WellTyped.nf_top (h : WellTyped s) : NF (top s) := by
  induction s using ISigma1.sigma1_order_induction
  · definability
  case ind s ih =>
    rcases h.cases with (⟨m, α, rfl⟩ | ⟨s, t, rfl⟩ | ⟨α, s, rfl⟩ | ⟨s, rfl⟩)
    · simpa using h
    · obtain ⟨-, ht, -⟩ := wellTyped_composition_iff.mp h
      simpa using ih t (by simp) ht
    · obtain ⟨hs, hα, hm⟩ := wellTyped_add_iff.mp h
      simpa using nf_meshingSum hα (ih s (by simp) hs) hm
    · simpa [nf_oadd_iff] using ih s (by simp) (wellTyped_omegaPow_iff.mp h)

/-- A well-typed step-down argument of base at most `n` gives step-downs at `n` from its top to its
bottom. -/
lemma WellTyped.stepsDown (h : WellTyped s) (hn : base s ≤ n) : StepsDown n (top s) (bottom s) := by
  induction s using ISigma1.sigma1_order_induction
  · definability
  case ind s ih =>
    rcases h.cases with (⟨m, α, rfl⟩ | ⟨s, t, rfl⟩ | ⟨α, s, rfl⟩ | ⟨s, rfl⟩)
    · simpa using stepsDown_stepDown_of_le (wellTyped_fund_iff.mp h) (by simpa using hn)
    · obtain ⟨hs, ht, hst⟩ := wellTyped_composition_iff.mp h
      rw [base_composition, max_le_iff] at hn
      have hs' := ih s (by simp) hs hn.1
      rw [hst] at hs'
      simpa using (ih t (by simp) ht hn.2).trans hs'
    · obtain ⟨hs, hα, hm⟩ := wellTyped_add_iff.mp h
      rw [base_add] at hn
      simpa using (ih s (by simp) hs hn).meshingSum hα hs.nf_top hm
    · replace h := wellTyped_omegaPow_iff.mp h
      rw [base_omegaPow] at hn
      simpa using (ih s (by simp) h hn).omega_pow

/-- A step-down argument for `α ≤ₖ β` gives `β ↘ₖ α`.
- [Fre15, Proposition 3.7] -/
lemma Shows.stepsDown (h : Shows s α k β) : StepsDown k β α := by
  obtain ⟨hs, rfl, hk, rfl⟩ := h
  exact hs.stepsDown hk

/-- [Fre15, Lemma 2.2] -/
lemma Shows.mono (h : Shows s α k β) (hk : k ≤ k') : Shows s α k' β := by
  obtain ⟨hs, hα, hb, hβ⟩ := h
  exact ⟨hs, hα, hb.trans hk, hβ⟩

lemma Shows.nf_top (h : Shows s α k β) : NF β := h.2.2.2 ▸ h.1.nf_top

/-- The bottom of a step-down argument is at most its top.
- [Fre15, Lemma 2.2] -/
lemma Shows.eq_or_lt (h : Shows s α k β) : α = β ∨ Lt α β := h.stepsDown.eq_or_lt h.nf_top

lemma Shows.fund (hα : NF α) (m : V) : Shows (fund m α) (stepDown m α) m α := by
  simp [Shows, hα]

lemma Shows.composition (hs : Shows s α k β) (ht : Shows t β k γ) :
    Shows (composition s t) α k γ := by
  obtain ⟨hs, rfl, hsk, rfl⟩ := hs
  obtain ⟨ht, htb, htk, rfl⟩ := ht
  simp [Shows, hs, ht, htb, hsk, htk]

lemma Shows.add (h : Shows s α k β) (hγ : NF γ) (hm : Meshes γ β) :
    Shows (add γ s) (meshingSum γ α) k (meshingSum γ β) := by
  obtain ⟨hs, rfl, hk, rfl⟩ := h
  simp [Shows, hs, hγ, hm, hk]

lemma Shows.omegaPow (h : Shows s α k β) : Shows (omegaPow s) (oadd α 1 0) k (oadd β 1 0) := by
  obtain ⟨hs, rfl, hk, rfl⟩ := h
  simp [Shows, hs, hk]

/-- The step-down argument `Id^α` from `α` to itself.
- [Fre15, Lemma 2.3] -/
noncomputable def identity (α : V) : V := add α (fund 0 0)

instance identity_definable : 𝚺ᴬ₁-Function₁ (identity : V → V) := by
  unfold identity
  definability

/-- [Fre15, Lemma 2.3] -/
lemma shows_identity (hα : NF α) : Shows (identity α) α 0 α := by
  simpa [identity, stepDown_zero] using (Shows.fund (nf_zero (V := V)) 0).add hα (by simp [Meshes])

lemma nf_oaddPred (hα : NF α) (h : α ≠ 0) :
    NF (oaddPred (exponent α) (coefficient α) (tail α)) := by
  have hα' := (nf_iff h).mp hα
  rcases eq_or_ne (coefficient α) 1 with (h₁ | h₁)
  · simpa [h₁, oaddPred_one] using hα'.2.1
  · rw [oaddPred_of_ne_one h₁, nf_oadd_iff]
    exact ⟨hα'.1, hα'.2.1, hα'.2.2⟩

/-- The step-down argument from `α` to `0`, given one `r` from `α` to `1`. -/
noncomputable def toZeroOf (α r : V) : V :=
  if α = 0 then fund 0 0 else composition (fund 0 (oadd 0 1 0)) r

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentToZeroOfDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y α r. (α = 0 ∧ !stepDownArgumentFundDef y 0 0) ∨
    (α ≠ 0 ∧ ∃ o, !oaddDef o 0 1 0 ∧ ∃ f, !stepDownArgumentFundDef f 0 o ∧
      !stepDownArgumentCompositionDef y f r)”

instance toZeroOf_defined : 𝚺ᴬ₁-Function₂ (toZeroOf : V → V → V) via stepDownArgumentToZeroOfDef :=
  .mk fun v ↦ by
    unfold stepDownArgumentToZeroOfDef toZeroOf
    by_cases h : v 1 = 0 <;> simp [h, fund_defined.iff, composition_defined.iff]

instance toZeroOf_definable : 𝚺ᴬ₁-Function₂ (toZeroOf : V → V → V) :=
  toZeroOf_defined.to_definable

lemma shows_toZeroOf (hα : NF α) (h : α ≠ 0 → Shows r (oadd 0 1 0) 0 α) :
    Shows (toZeroOf α r) 0 0 α := by
  unfold toZeroOf
  split_ifs with hα₀
  · subst hα₀
    simpa [stepDown_zero] using Shows.fund (nf_zero (V := V)) 0
  · simpa [stepDown_one] using (Shows.fund nf_one 0).composition (h hα₀)

/-- The value of `toOne c`, given its values `r` at `exponent c`, `t` at `oadd (exponent c) 1 0`
and `u` at `oaddPred (exponent c) (coefficient c) (tail c)`. -/
noncomputable def toOneAux (c r t u : V) : V :=
  if coefficient c = 1 ∧ tail c = 0 then
    if exponent c = 0 then identity (oadd 0 1 0)
    else composition (fund 0 (oadd (oadd 0 1 0) 1 0)) (omegaPow r)
  else composition t
    (add (oadd (exponent c) 1 0) (toZeroOf (oaddPred (exponent c) (coefficient c) (tail c)) u))

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentToOneAuxDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y c r t u. ∃ e, !exponentDef e c ∧ ∃ k, !coefficientDef k c ∧ ∃ b, !tailDef b c ∧
    ∃ o, !oaddDef o 0 1 0 ∧
    ((k = 1 ∧ b = 0 ∧ e = 0 ∧ ∃ f, !stepDownArgumentFundDef f 0 0 ∧ !stepDownArgumentAddDef y o f) ∨
      (k = 1 ∧ b = 0 ∧ e ≠ 0 ∧ ∃ w, !oaddDef w o 1 0 ∧ ∃ f, !stepDownArgumentFundDef f 0 w ∧
        ∃ p, !stepDownArgumentOmegaPowDef p r ∧ !stepDownArgumentCompositionDef y f p) ∨
      (¬(k = 1 ∧ b = 0) ∧ ∃ x, !oaddDef x e 1 0 ∧ ∃ d, !oaddPredDef d e k b ∧
        ∃ z, !stepDownArgumentToZeroOfDef z d u ∧ ∃ a, !stepDownArgumentAddDef a x z ∧
        !stepDownArgumentCompositionDef y t a))”

instance toOneAux_defined :
    𝚺ᴬ₁-Function₄ (toOneAux : V → V → V → V → V) via stepDownArgumentToOneAuxDef :=
  .mk fun v ↦ by
    unfold stepDownArgumentToOneAuxDef toOneAux identity
    by_cases h₁ : coefficient (v 1) = 1 <;> by_cases h₂ : tail (v 1) = 0 <;>
      by_cases he : exponent (v 1) = 0 <;>
      simp [h₁, h₂, he, fund_defined.iff, composition_defined.iff, add_defined.iff,
        omegaPow_defined.iff, toZeroOf_defined.iff]

def toOneBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ e, !exponentDef e c ∧ ∃ r, !znthDef r T e ∧ ∃ o, !oaddDef o e 1 0 ∧
    ∃ t, !znthDef t T o ∧ ∃ k, !coefficientDef k c ∧ ∃ b, !tailDef b c ∧
    ∃ d, !oaddPredDef d e k b ∧ ∃ u, !znthDef u T d ∧ !stepDownArgumentToOneAuxDef y c r t u”

noncomputable def toOneConstruction : CourseOfValues.Construction V toOneBlueprint where
  val _ c T := toOneAux c (znth T (exponent c)) (znth T (oadd (exponent c) 1 0))
    (znth T (oaddPred (exponent c) (coefficient c) (tail c)))
  val_defined := .mk fun w ↦ by simp [toOneBlueprint]

/-- The step-down argument `s₁^α` from `α` to `1`.
- [Fre15, Lemma 2.3] -/
noncomputable def toOne (α : V) : V := toOneConstruction.result ![] α

lemma toOne_eq (c : V) : toOne c = toOneAux c (toOne (exponent c)) (toOne (oadd (exponent c) 1 0))
    (toOne (oaddPred (exponent c) (coefficient c) (tail c))) := by
  let C : CourseOfValues.Construction V toOneBlueprint := toOneConstruction
  change C.result ![] c = toOneAux c (C.result ![] (exponent c))
    (C.result ![] (oadd (exponent c) 1 0))
    (C.result ![] (oaddPred (exponent c) (coefficient c) (tail c)))
  rw [C.result_eq]
  change toOneAux c (znth (C.table ![] c) (exponent c))
    (znth (C.table ![] c) (oadd (exponent c) 1 0))
    (znth (C.table ![] c) (oaddPred (exponent c) (coefficient c) (tail c))) = _
  by_cases h : coefficient c = 1 ∧ tail c = 0
  · simp only [toOneAux, h.1, h.2, and_self, ↓reduceIte]
    split_ifs with he
    · rfl
    · have hc : c ≠ 0 := by
        rintro rfl
        exact he exponent_zero
      rw [C.znth_table (exponent_lt hc)]
  · have hc : c ≠ 0 := by
      rintro rfl
      simp [coefficient, tail_zero, sndIdx_zero, pi₁_zero] at h
    have hk : coefficient c ≠ 0 := (coefficient_pos c).ne'
    have h' : coefficient c ≠ 1 ∨ tail c ≠ 0 := by tauto
    have hlt := oadd_one_zero_lt hk h' (exponent c)
    have hlt' := oaddPred_lt hk (exponent c) (tail c)
    rw [oadd_exponent_coefficient_tail hc] at hlt hlt'
    simp only [toOneAux, h, ↓reduceIte]
    rw [C.znth_table hlt, C.znth_table hlt']

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentToOneDef : 𝚺ᴬ₁.Semisentence 2 :=
  toOneBlueprint.resultDef

instance toOne_defined : 𝚺ᴬ₁-Function₁ (toOne : V → V) via stepDownArgumentToOneDef :=
  .mk fun v ↦ by
    simp [stepDownArgumentToOneDef, toOne, toOneConstruction.result_defined.iff, Matrix.empty_eq]

instance toOne_definable : 𝚺ᴬ₁-Function₁ (toOne : V → V) := toOne_defined.to_definable

/-- [Fre15, Lemma 2.3] -/
lemma shows_toOne (hα : NF α) (h : α ≠ 0) : Shows (toOne α) (oadd 0 1 0) 0 α := by
  induction α using ISigma1.sigma1_order_induction
  · definability
  case ind α ih =>
    have hα' := (nf_iff h).mp hα
    have hk : coefficient α ≠ 0 := (coefficient_pos α).ne'
    have hb : tail α = 0 ∨ Lt (exponent (tail α)) (exponent α) := hα'.2.2
    rw [toOne_eq]
    by_cases hkb : coefficient α = 1 ∧ tail α = 0
    · simp only [toOneAux, hkb.1, hkb.2, and_self, ↓reduceIte]
      have hαe : α = oadd (exponent α) 1 0 := by
        rw [← hkb.1, ← hkb.2, oadd_exponent_coefficient_tail h]
      split_ifs with he
      · rw [hαe, he]
        exact shows_identity nf_one
      · have := ((Shows.fund nf_omega 0).composition
          (ih _ (exponent_lt h) hα'.1 he).omegaPow)
        rw [stepDown_omega, zero_add] at this
        rwa [← hαe] at this
    · simp only [toOneAux, hkb, ↓reduceIte]
      have h' : coefficient α ≠ 1 ∨ tail α ≠ 0 := by tauto
      have hlt := oadd_one_zero_lt hk h' (exponent α)
      have hlt' := oaddPred_lt hk (exponent α) (tail α)
      rw [oadd_exponent_coefficient_tail h] at hlt hlt'
      have hω : NF (oadd (exponent α) 1 0) := by simp [nf_oadd_iff, hα'.1, nf_zero]
      have hpred := nf_oaddPred hα h
      have hz := shows_toZeroOf hpred (ih _ hlt' hpred)
      have := (ih _ hlt hω (oadd_ne_zero _ _ _)).composition
        (by simpa using hz.add hω (meshes_oadd_one_oaddPred hb _))
      rwa [meshingSum_oadd_one_oaddPred hk h' hb, oadd_exponent_coefficient_tail h] at this

/-- The step-down argument `s₀^α` from `α` to `0`.
- [Fre15, Lemma 2.3] -/
noncomputable def toZero (α : V) : V := toZeroOf α (toOne α)

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentToZeroDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y α. ∃ r, !stepDownArgumentToOneDef r α ∧ !stepDownArgumentToZeroOfDef y α r”

instance toZero_defined : 𝚺ᴬ₁-Function₁ (toZero : V → V) via stepDownArgumentToZeroDef :=
  .mk fun v ↦ by simp [stepDownArgumentToZeroDef, toZero, toOne_defined.iff, toZeroOf_defined.iff]

instance toZero_definable : 𝚺ᴬ₁-Function₁ (toZero : V → V) := toZero_defined.to_definable

/-- [Fre15, Lemma 2.3] -/
lemma shows_toZero (hα : NF α) : Shows (toZero α) 0 0 α :=
  shows_toZeroOf hα (shows_toOne hα)

/-- The step-down argument `s₂^α` from `α` to `2`.
- [Fre15, Lemma 2.3] -/
noncomputable def toTwo (α : V) : V :=
  if exponent α = 0 then add (oadd 0 1 0) (toOne (oaddPred 0 (coefficient α) 0))
  else composition (fund 1 (oadd (oadd 0 1 0) 1 0)) (composition (omegaPow (toOne (exponent α)))
    (add (oadd (exponent α) 1 0) (toZero (oaddPred (exponent α) (coefficient α) (tail α)))))

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentToTwoDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y α. ∃ e, !exponentDef e α ∧ ∃ k, !coefficientDef k α ∧ ∃ b, !tailDef b α ∧
    ∃ o, !oaddDef o 0 1 0 ∧
    ((e = 0 ∧ ∃ d, !oaddPredDef d 0 k 0 ∧ ∃ r, !stepDownArgumentToOneDef r d ∧
        !stepDownArgumentAddDef y o r) ∨
      (e ≠ 0 ∧ ∃ w, !oaddDef w o 1 0 ∧ ∃ f, !stepDownArgumentFundDef f 1 w ∧
        ∃ r, !stepDownArgumentToOneDef r e ∧ ∃ m, !stepDownArgumentOmegaPowDef m r ∧
        ∃ x, !oaddDef x e 1 0 ∧ ∃ d, !oaddPredDef d e k b ∧ ∃ z, !stepDownArgumentToZeroDef z d ∧
        ∃ a, !stepDownArgumentAddDef a x z ∧ ∃ i, !stepDownArgumentCompositionDef i m a ∧
        !stepDownArgumentCompositionDef y f i))”

instance toTwo_defined : 𝚺ᴬ₁-Function₁ (toTwo : V → V) via stepDownArgumentToTwoDef :=
  .mk fun v ↦ by
    unfold stepDownArgumentToTwoDef toTwo
    by_cases h : exponent (v 1) = 0 <;>
      simp [h, fund_defined.iff, composition_defined.iff, add_defined.iff, omegaPow_defined.iff,
        toOne_defined.iff, toZero_defined.iff]

instance toTwo_definable : 𝚺ᴬ₁-Function₁ (toTwo : V → V) := toTwo_defined.to_definable

/-- [Fre15, Lemma 2.3] -/
lemma shows_toTwo (hα : NF α) (h : Lt (oadd 0 1 0) α) : Shows (toTwo α) (oadd 0 2 0) 1 α := by
  have hα₀ := h.ne_zero
  have hα' := (nf_iff hα₀).mp hα
  have hk : coefficient α ≠ 0 := (coefficient_pos α).ne'
  have hb : tail α = 0 ∨ Lt (exponent (tail α)) (exponent α) := hα'.2.2
  have hpred := nf_oaddPred hα hα₀
  unfold toTwo
  split_ifs with he
  · have hb₀ : tail α = 0 := by simpa [he] using hb
    have hk₁ : coefficient α ≠ 1 := by
      rintro hk₁
      rw [lt_iff (oadd_ne_zero _ _ _) hα₀] at h
      simp [he, hk₁, hb₀] at h
    have hαe : α = oadd 0 (coefficient α) 0 := by
      conv_lhs => rw [← oadd_exponent_coefficient_tail hα₀]
      rw [he, hb₀]
    rw [he, hb₀] at hpred
    have := ((shows_toOne hpred (by simp [oaddPred_of_ne_one hk₁])).add nf_one
      (meshes_oadd_one_oaddPred (Or.inl rfl) _)).mono zero_le_one
    rw [meshingSum_oadd_one_oaddPred hk (Or.inl hk₁) (Or.inl rfl), ← hαe,
      meshingSum_of_exponent_eq (oadd_ne_zero _ _ _) (tail_oadd _ _ _) (oadd_ne_zero _ _ _)
        (by simp), coefficient_oadd _ _ one_ne_zero, one_add_one_eq_two, tail_oadd,
      exponent_oadd] at this
    exact this
  · have hω : NF (oadd (exponent α) 1 0) := by simp [nf_oadd_iff, hα'.1, nf_zero]
    have hz := (shows_toZero hpred).add hω (meshes_oadd_one_oaddPred hb _)
    have hsum : meshingSum (oadd (exponent α) 1 0)
        (oaddPred (exponent α) (coefficient α) (tail α)) = α := by
      by_cases hkb : coefficient α = 1 ∧ tail α = 0
      · rw [hkb.1, hkb.2, oaddPred_one, meshingSum_zero_right]
        conv_rhs => rw [← oadd_exponent_coefficient_tail hα₀]
        rw [hkb.1, hkb.2]
      · rw [meshingSum_oadd_one_oaddPred hk (by tauto) hb, oadd_exponent_coefficient_tail hα₀]
    rw [meshingSum_zero_right, hsum] at hz
    have := (Shows.fund nf_omega 1).composition
      (((shows_toOne hα'.1 he).omegaPow.mono zero_le_one).composition (hz.mono zero_le_one))
    rwa [stepDown_omega, one_add_one_eq_two] at this

end StepDownArgument

/-! ## Step-down arguments under exponentiation -/

/-- The code of `ω * p + q`. -/
noncomputable def omegaMulAdd (p q : V) : V := addTerm (addTerm 0 (oadd 0 1 0) p) 0 q

instance omegaMulAdd_definable : 𝚺ᴬ₁-Function₂ (omegaMulAdd : V → V → V) := by
  unfold omegaMulAdd
  definability

@[simp]
lemma omegaMulAdd_zero_left (q : V) : omegaMulAdd 0 q = addTerm 0 0 q := by simp [omegaMulAdd]

lemma omegaMulAdd_of_ne_zero (hp : p ≠ 0) (q : V) :
    omegaMulAdd p q = oadd (oadd 0 1 0) p (addTerm 0 0 q) := by
  unfold omegaMulAdd
  rw [addTerm_zero_left hp]
  rcases eq_or_ne q 0 with (rfl | hq)
  · simp
  · rw [addTerm_of_exponent_ne hq (oadd_ne_zero _ _ _) (tail_oadd _ _ _) (by simp),
      addTerm_zero_left hq, coefficient_oadd _ _ hp, exponent_oadd]

/-- The coefficient `p` of `ω` in a code of `ω * p + q`. -/
noncomputable def omegaCoefficient (α : V) : V := if exponent α = 0 then 0 else coefficient α

def _root_.FFL.FirstOrder.Arithmetic.omegaCoefficientDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y α. ∃ e, !exponentDef e α ∧ ((e = 0 ∧ y = 0) ∨ (e ≠ 0 ∧ !coefficientDef y α))”

instance omegaCoefficient_defined :
    𝚺ᴬ₁-Function₁ (omegaCoefficient : V → V) via omegaCoefficientDef := .mk fun v ↦ by
  unfold omegaCoefficientDef omegaCoefficient
  by_cases h : exponent (v 1) = 0 <;> simp [h]

instance omegaCoefficient_definable : 𝚺ᴬ₁-Function₁ (omegaCoefficient : V → V) :=
  omegaCoefficient_defined.to_definable

/-- The finite part `q` of a code of `ω * p + q`. -/
noncomputable def finitePart (α : V) : V :=
  if α = 0 then 0
  else if exponent α = 0 then coefficient α
  else if tail α = 0 then 0
  else coefficient (tail α)

def _root_.FFL.FirstOrder.Arithmetic.finitePartDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y α. (α = 0 ∧ y = 0) ∨ (α ≠ 0 ∧ ∃ e, !exponentDef e α ∧ ∃ t, !tailDef t α ∧
    ((e = 0 ∧ !coefficientDef y α) ∨ (e ≠ 0 ∧ t = 0 ∧ y = 0) ∨
      (e ≠ 0 ∧ t ≠ 0 ∧ !coefficientDef y t)))”

instance finitePart_defined : 𝚺ᴬ₁-Function₁ (finitePart : V → V) via finitePartDef := .mk fun v ↦ by
  unfold finitePartDef finitePart
  by_cases h : v 1 = 0
  · simp [h]
  by_cases he : exponent (v 1) = 0
  · simp [h, he]
  by_cases ht : tail (v 1) = 0 <;> simp [h, he, ht]

instance finitePart_definable : 𝚺ᴬ₁-Function₁ (finitePart : V → V) :=
  finitePart_defined.to_definable

@[simp]
lemma omegaCoefficient_omegaMulAdd (p q : V) : omegaCoefficient (omegaMulAdd p q) = p := by
  rcases eq_or_ne p 0 with (rfl | hp)
  · rcases eq_or_ne q 0 with (rfl | hq)
    · simp [omegaCoefficient, exponent_zero]
    · simp [omegaCoefficient, addTerm_zero_left hq]
  · simp [omegaCoefficient, omegaMulAdd_of_ne_zero hp, coefficient_oadd _ _ hp]

@[simp]
lemma finitePart_omegaMulAdd (p q : V) : finitePart (omegaMulAdd p q) = q := by
  rcases eq_or_ne p 0 with (rfl | hp)
  · rcases eq_or_ne q 0 with (rfl | hq)
    · simp [finitePart]
    · simp [finitePart, addTerm_zero_left hq, coefficient_oadd _ _ hq]
  · rcases eq_or_ne q 0 with (rfl | hq)
    · simp [finitePart, omegaMulAdd_of_ne_zero hp]
    · simp [finitePart, omegaMulAdd_of_ne_zero hp, addTerm_zero_left hq, coefficient_oadd _ _ hq]

lemma stepDown_omegaMulAdd_zero (p n : V) :
    stepDown n (omegaMulAdd (p + 1) 0) = omegaMulAdd p (n + 1) := by
  have h := stepDown_oadd_addTerm_succ (nf_zero (V := V)) (k := p + 1) (by simp) 0 n
  rw [zero_add, addTerm_zero_left one_ne_zero, addTerm_zero_right] at h
  rw [omegaMulAdd, addTerm_zero_right, addTerm_zero_left (by simp), h]
  rcases eq_or_ne p 0 with (rfl | hp)
  · simp [oaddPred_one, addTerm_zero_left]
  · rw [oaddPred_of_ne_one (by simpa using hp), add_tsub_cancel_right, omegaMulAdd_of_ne_zero hp,
      addTerm_zero_left (by simp)]

lemma nf_omegaMulAdd (p q : V) : NF (omegaMulAdd p q) :=
  nf_addTerm_zero (nf_addTerm_zero_left (by simp [nf_oadd_iff, nf_zero]) p) q

lemma omegaMulAdd_add_one (p q : V) : addTerm (omegaMulAdd p q) 0 1 = omegaMulAdd p (q + 1) := by
  simp [omegaMulAdd, addTerm_add_one]

lemma omegaMulAdd_zero_addTerm (p k : V) : addTerm (omegaMulAdd p 0) 0 k = omegaMulAdd p k := by
  simp [omegaMulAdd, addTerm_zero_right]

lemma omegaMulAdd_addTerm (p q k : V) : addTerm (omegaMulAdd p q) 0 k = omegaMulAdd p (q + k) := by
  simp [omegaMulAdd, addTerm_addTerm]

lemma one_lt_omegaMulAdd {p q : V} (h : p ≠ 0 ∨ 1 < q) : Lt (oadd 0 1 0) (omegaMulAdd p q) := by
  rcases eq_or_ne p 0 with (rfl | hp)
  · have h₁ : 1 < q := by simpa using h
    have hq : q ≠ 0 := by
      rintro rfl
      simp at h₁
    rw [omegaMulAdd_zero_left, addTerm_zero_left hq,
      lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _)]
    simpa [coefficient_oadd _ _ hq] using h₁
  · rw [omegaMulAdd_of_ne_zero hp, lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _)]
    simp [zero_lt (oadd_ne_zero (0 : V) 1 0)]

lemma stepDown_omegaMulAdd_succ (p q n : V) :
    stepDown n (omegaMulAdd p (q + 1)) = omegaMulAdd p q :=
  stepDown_addTerm_succ (nf_addTerm_zero_left (by simp [nf_oadd_iff, nf_zero]) p) q n

lemma stepDownIterate_omegaMulAdd_add (p q i : V) :
    stepDownIterate 0 (omegaMulAdd p (q + i)) i = omegaMulAdd p q := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ i ih =>
    rw [add_comm i 1, stepDownIterate_add, stepDownIterate_one,
      show q + (1 + i) = q + i + 1 by grind, stepDown_omegaMulAdd_succ, ih]

lemma stepDownIterate_omegaMulAdd_zero (p k : V) :
    stepDownIterate 0 (omegaMulAdd (p + k) 0) (2 * k) = omegaMulAdd p 0 := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    have h2 : stepDownIterate 0 (omegaMulAdd (p + k + 1) 0) 2 = omegaMulAdd (p + k) 0 := by
      rw [show (2 : V) = 1 + 1 by grind, stepDownIterate_add, stepDownIterate_one,
        stepDownIterate_one, stepDown_omegaMulAdd_zero, show (0 : V) + 1 = 0 + 1 from rfl,
        stepDown_omegaMulAdd_succ]
    rw [show 2 * (k + 1) = 2 + 2 * k by grind, stepDownIterate_add, ← add_assoc, h2, ih]

/-- The code of `3 ^ α` for a code `α` of `ω * p + q`, namely `ω ^ p * 3 ^ q`.
- [Fre15, Lemma 2.3] -/
noncomputable def ordinalThreePow (α : V) : V :=
  addTerm 0 (addTerm 0 0 (omegaCoefficient α)) (threePow (finitePart α))

instance ordinalThreePow_definable : 𝚺ᴬ₁-Function₁ (ordinalThreePow : V → V) := by
  unfold ordinalThreePow
  definability

@[simp]
lemma ordinalThreePow_omegaMulAdd (p q : V) :
    ordinalThreePow (omegaMulAdd p q) = addTerm 0 (addTerm 0 0 p) (threePow q) := by
  simp [ordinalThreePow]

lemma eq_zero_of_lt_one (h : Lt α (oadd 0 1 0)) : α = 0 := by
  by_contra hα
  rcases (lt_iff hα (oadd_ne_zero _ _ _)).mp h with (h | ⟨-, h | ⟨-, h⟩⟩)
  · simp [exponent_oadd] at h
  · rw [coefficient_oadd _ _ one_ne_zero] at h
    exact absurd (pos_iff_one_le.mp (coefficient_pos α)) (not_le.mpr h)
  · simp [tail_oadd] at h

lemma NF.eq_oadd_of_exponent_eq_zero (hα : NF α) (h₀ : α ≠ 0) (he : exponent α = 0) :
    α = oadd 0 (coefficient α) 0 := by
  have ht : tail α = 0 := by
    simpa [he] using ((nf_iff h₀).mp hα).2.2
  conv_lhs => rw [← oadd_exponent_coefficient_tail h₀, he, ht]

/-- A normal form below `ω ^ 2` is a code of `ω * p + q`. -/
lemma NF.eq_omegaMulAdd (hα : NF α) (h : Lt α (oadd (oadd 0 2 0) 1 0)) :
    α = omegaMulAdd (omegaCoefficient α) (finitePart α) := by
  rcases eq_or_ne α 0 with (rfl | h₀)
  · simp [omegaCoefficient, finitePart, exponent_zero]
  have hc : coefficient α ≠ 0 := (coefficient_pos α).ne'
  rcases eq_or_ne (exponent α) 0 with (he | he)
  · rw [omegaCoefficient, finitePart, ite_eq_left he, ite_eq_right h₀, ite_eq_left he,
      omegaMulAdd_zero_left, addTerm_zero_left hc]
    exact hα.eq_oadd_of_exponent_eq_zero h₀ he
  have hlt : Lt (exponent α) (oadd 0 2 0) := by
    rcases (lt_iff h₀ (oadd_ne_zero _ _ _)).mp h with (h | ⟨-, h | ⟨-, h⟩⟩)
    · simpa [exponent_oadd] using h
    · rw [coefficient_oadd _ _ one_ne_zero] at h
      exact absurd (pos_iff_one_le.mp (coefficient_pos α)) (not_le.mpr h)
    · simp [tail_oadd] at h
  have he₁ : exponent α = oadd 0 1 0 := by
    have hn := hα.fst
    rcases (lt_iff he (oadd_ne_zero _ _ _)).mp hlt with (h | ⟨h', h | ⟨-, h⟩⟩)
    · simp [exponent_oadd] at h
    · rw [exponent_oadd] at h'
      rw [coefficient_oadd _ _ two_ne_zero] at h
      have h1 : coefficient (exponent α) = 1 :=
        le_antisymm (le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using h))
          (pos_iff_one_le.mp (coefficient_pos _))
      rw [hn.eq_oadd_of_exponent_eq_zero he h', h1]
    · simp [tail_oadd] at h
  rcases eq_or_ne (tail α) 0 with (ht | ht)
  · rw [omegaCoefficient, finitePart, ite_eq_right he, ite_eq_right h₀, ite_eq_right he,
      ite_eq_left ht, omegaMulAdd_of_ne_zero hc, addTerm_zero_right]
    conv_lhs => rw [← oadd_exponent_coefficient_tail h₀, he₁, ht]
  · have het : exponent (tail α) = 0 := by
      have := ((nf_iff h₀).mp hα).2.2.resolve_left ht
      rw [he₁] at this
      exact eq_zero_of_lt_one this
    rw [omegaCoefficient, finitePart, ite_eq_right he, ite_eq_right h₀, ite_eq_right he,
      ite_eq_right ht, omegaMulAdd_of_ne_zero hc, addTerm_zero_left (coefficient_pos _).ne',
      ← hα.snd.eq_oadd_of_exponent_eq_zero ht het]
    conv_lhs => rw [← oadd_exponent_coefficient_tail h₀, he₁]

lemma one_lt_ordinalThreePow_omegaMulAdd (h : p ≠ 0 ∨ q ≠ 0) :
    Lt (oadd 0 1 0) (ordinalThreePow (omegaMulAdd p q)) := by
  rw [ordinalThreePow_omegaMulAdd, addTerm_zero_left (pos_iff_one_le.mpr (one_le_threePow q)).ne']
  rcases eq_or_ne p 0 with (rfl | hp)
  · obtain ⟨q, rfl⟩ := exists_succ_of_ne_zero (h.resolve_left (by simp))
    rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _)]
    right
    have h3 : (0 : V) < threePow (q + 1) := pos_iff_one_le.mpr (one_le_threePow _)
    simp only [exponent_oadd, addTerm_zero_right, coefficient_oadd _ _ one_ne_zero,
      coefficient_oadd _ _ h3.ne', true_and]
    left
    rw [threePow_succ]
    exact lt_of_lt_of_le (by norm_num : (1 : V) < 3)
      (le_mul_of_one_le_right zero_le (one_le_threePow q))
  · rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
      addTerm_zero_left hp]
    exact Or.inl (zero_lt (oadd_ne_zero _ _ _))

lemma meshingSum_ordinalThreePow_self (p q : V) :
    meshingSum (ordinalThreePow (omegaMulAdd p q)) (ordinalThreePow (omegaMulAdd p q)) =
      addTerm 0 (addTerm 0 0 p) (threePow q * 2) := by
  rw [ordinalThreePow_omegaMulAdd, meshingSum_addTerm_zero_left, mul_two]

namespace StepDownArgument

/-- If `s` leads from `ω * p + q` to `γ` with base at most `k`, then `γ` is some `ω * p' + q'`
with either `p' = p` and `q' ≤ q`, or `p' < p` and `q' ≤ k + 1`.
- [Fre15, Lemma 2.2] -/
lemma Shows.exists_omegaMulAdd (h : Shows s γ k (omegaMulAdd p q)) :
    ∃ p' q', γ = omegaMulAdd p' q' ∧ (p' = p ∧ q' ≤ q ∨ p' < p ∧ q' ≤ k + 1) := by
  obtain ⟨i, rfl⟩ := h.stepsDown
  clear h
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    use p, q
    simp
  case succ i ih =>
    obtain ⟨p', q', e, h⟩ := ih
    rw [stepDownIterate_succ, e]
    rcases eq_or_ne q' 0 with (rfl | hq)
    · rcases eq_or_ne p' 0 with (rfl | hp)
      · use 0, 0
        and_intros
        · simp [stepDown_zero]
        · rcases eq_or_ne p 0 with (rfl | hp)
          · simp
          · exact Or.inr ⟨pos_iff_ne_zero.mpr hp, zero_le⟩
      · obtain ⟨p'', rfl⟩ := exists_succ_of_ne_zero hp
        use p'', k + 1
        and_intros
        · exact stepDown_omegaMulAdd_zero p'' k
        · right
          use lt_of_lt_of_le (lt_add_one p'') (h.elim (·.1.le) (·.1.le))
    · obtain ⟨q'', rfl⟩ := exists_succ_of_ne_zero hq
      use p', q''
      and_intros
      · exact stepDown_addTerm_succ (nf_addTerm_zero_left nf_one p') q'' k
      · rcases h with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact Or.inl ⟨h₁, le_trans (by simp) h₂⟩
        · exact Or.inr ⟨h₁, le_trans (by simp) h₂⟩

/-- The step-down argument `ω ^ P * M + s₀^(ω ^ P * (N - M))` from `ω ^ P * N` to `ω ^ P * M`. -/
noncomputable def dropCoefficient (P N M : V) : V :=
  add (addTerm 0 P M) (toZero (addTerm 0 P (N - M)))

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentDropCoefficientDef :
    𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y P N M. ∃ a, !addTermDef a 0 P M ∧ ∃ n, !subDef n N M ∧ ∃ b, !addTermDef b 0 P n ∧
    ∃ z, !stepDownArgumentToZeroDef z b ∧ !stepDownArgumentAddDef y a z”

instance dropCoefficient_defined : 𝚺ᴬ₁-Function₃ (dropCoefficient : V → V → V → V) via
    stepDownArgumentDropCoefficientDef := .mk fun v ↦ by
  simp [stepDownArgumentDropCoefficientDef, dropCoefficient, addTerm_defined.iff,
    toZero_defined.iff, add_defined.iff]

instance dropCoefficient_definable : 𝚺ᴬ₁-Function₃ (dropCoefficient : V → V → V → V) :=
  dropCoefficient_defined.to_definable

lemma shows_dropCoefficient (hP : NF P) (h : M ≤ N) :
    Shows (dropCoefficient P N M) (addTerm 0 P M) 0 (addTerm 0 P N) := by
  have := (shows_toZero (nf_addTerm_zero_left hP (N - M))).add (nf_addTerm_zero_left hP M)
    (meshes_addTerm_zero_left P M (N - M))
  rwa [meshingSum_zero_right, meshingSum_addTerm_zero_left, add_tsub_cancel_of_le h] at this

/-- The step-down argument `s_d^α` for `d = 1, 2`. -/
noncomputable def toFinite (d α : V) : V := if d = 1 then toOne α else toTwo α

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentToFiniteDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y d α. (d = 1 ∧ !stepDownArgumentToOneDef y α) ∨ (d ≠ 1 ∧ !stepDownArgumentToTwoDef y α)”

instance toFinite_defined : 𝚺ᴬ₁-Function₂ (toFinite : V → V → V) via stepDownArgumentToFiniteDef :=
  .mk fun v ↦ by
    unfold stepDownArgumentToFiniteDef toFinite
    by_cases h : v 1 = 1 <;> simp [h, toOne_defined.iff, toTwo_defined.iff]

instance toFinite_definable : 𝚺ᴬ₁-Function₂ (toFinite : V → V → V) := toFinite_defined.to_definable

lemma shows_toFinite (hP : NF P) (hd : d = 1 ∨ d = 2) (hm : d ≤ m) :
    Shows (toFinite d (addTerm 0 P m)) (addTerm 0 0 d) 1 (addTerm 0 P m) := by
  have hm₀ : m ≠ 0 := by
    rintro rfl
    rcases hd with (rfl | rfl) <;> simp at hm
  rw [addTerm_zero_left hm₀]
  have hnf : NF (oadd P m 0) := by simp [nf_oadd_iff, hP, nf_zero]
  rcases hd with (rfl | rfl)
  · simpa [toFinite, addTerm_zero_left] using
      (shows_toOne hnf (oadd_ne_zero _ _ _)).mono zero_le_one
  · have hlt : Lt (oadd 0 1 0) (oadd P m 0) := by
      rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _)]
      rcases eq_or_ne P 0 with (rfl | hP₀)
      · simpa [coefficient_oadd _ _ hm₀] using lt_of_lt_of_le one_lt_two hm
      · simp [zero_lt hP₀]
    simpa [toFinite, addTerm_zero_left] using shows_toTwo hnf hlt

/-- The step-down argument built by `threePowLift` from the decoded ordinals
`ω * p + q` and `ω * p' + q'`. -/
noncomputable def threePowLiftAux (c d p q p' q' : V) : V :=
  if p' = p then
    composition (add (addTerm 0 (addTerm 0 0 p') (threePow q' * c))
      (toFinite d (addTerm 0 (addTerm 0 0 p') d)))
      (dropCoefficient (addTerm 0 0 p) (threePow q) (threePow q' * c + d))
  else
    composition (add (addTerm 0 (addTerm 0 0 p') (threePow q' * c))
      (toFinite d (addTerm 0 (addTerm 0 0 p') d)))
      (composition (fund (threePow q' * c + d - 1) (oadd (addTerm 0 0 (p' + 1)) 1 0))
        (composition (omegaPow (dropCoefficient 0 p (p' + 1)))
          (dropCoefficient (addTerm 0 0 p) (threePow q) 1)))

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentThreePowLiftAuxDef :
    𝚺ᴬ₁.Semisentence 7 := .mkSigma
  “y c d p q p' q'. ∃ P', !addTermDef P' 0 0 p' ∧ ∃ t, !threePowDef t q' ∧
    ∃ u, !addTermDef u 0 P' (t * c) ∧ ∃ v, !addTermDef v 0 P' d ∧
    ∃ f, !stepDownArgumentToFiniteDef f d v ∧ ∃ l, !stepDownArgumentAddDef l u f ∧
    ∃ P, !addTermDef P 0 0 p ∧ ∃ T, !threePowDef T q ∧
    ((p' = p ∧ ∃ r, !stepDownArgumentDropCoefficientDef r P T (t * c + d) ∧
        !stepDownArgumentCompositionDef y l r) ∨
      (p' ≠ p ∧ ∃ m, !subDef m (t * c + d) 1 ∧ ∃ E, !addTermDef E 0 0 (p' + 1) ∧
        ∃ w, !oaddDef w E 1 0 ∧ ∃ g, !stepDownArgumentFundDef g m w ∧
        ∃ r₁, !stepDownArgumentDropCoefficientDef r₁ 0 p (p' + 1) ∧
        ∃ o, !stepDownArgumentOmegaPowDef o r₁ ∧
        ∃ r₂, !stepDownArgumentDropCoefficientDef r₂ P T 1 ∧
        ∃ i, !stepDownArgumentCompositionDef i o r₂ ∧ ∃ j, !stepDownArgumentCompositionDef j g i ∧
        !stepDownArgumentCompositionDef y l j))”

instance threePowLiftAux_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin 6 → V ↦ threePowLiftAux (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
    stepDownArgumentThreePowLiftAuxDef := .mk fun v ↦ by
  unfold stepDownArgumentThreePowLiftAuxDef threePowLiftAux
  by_cases h : v 5 = v 3 <;>
    simp [h, addTerm_defined.iff, threePow_defined.iff, toFinite_defined.iff, add_defined.iff,
      dropCoefficient_defined.iff, composition_defined.iff, fund_defined.iff,
      omegaPow_defined.iff]

/-- From a step-down argument `s` for `ω * p' + q' + d ≤ₖ ω * p + q`, the step-down argument for
`3 ^ (ω * p' + q') * c + d ≤_(3 ^ (k + 1)) 3 ^ (ω * p + q)`; Freund's `3 ^ (s * 2 + 1)`,
`3 ^ (s + 1)` and `3 ^ (s + 2)` are the cases `(c, d) = (2, 1), (1, 1), (1, 2)`.
- [Fre15, Lemma 2.3] -/
noncomputable def threePowLift (c d s : V) : V :=
  threePowLiftAux c d (omegaCoefficient (top s)) (finitePart (top s))
    (omegaCoefficient (bottom s)) (finitePart (bottom s) - d)

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentThreePowLiftDef :
    𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y c d s. ∃ t, !stepDownArgumentTopDef t s ∧ ∃ b, !stepDownArgumentBottomDef b s ∧
    ∃ p, !omegaCoefficientDef p t ∧ ∃ q, !finitePartDef q t ∧ ∃ p', !omegaCoefficientDef p' b ∧
    ∃ f, !finitePartDef f b ∧ ∃ q', !subDef q' f d ∧
    !stepDownArgumentThreePowLiftAuxDef y c d p q p' q'”

instance threePowLift_defined :
    𝚺ᴬ₁-Function₃ (threePowLift : V → V → V → V) via stepDownArgumentThreePowLiftDef :=
  .mk fun v ↦ by
    simp [stepDownArgumentThreePowLiftDef, threePowLift, top_defined.iff, bottom_defined.iff,
      omegaCoefficient_defined.iff, finitePart_defined.iff, threePowLiftAux_defined.iff]

instance threePowLift_definable : 𝚺ᴬ₁-Function₃ (threePowLift : V → V → V → V) :=
  threePowLift_defined.to_definable

/-- [Fre15, Lemma 2.3] -/
lemma Shows.threePowLift (h : Shows s (omegaMulAdd p' (q' + d)) k (omegaMulAdd p q))
    (hd : d = 1 ∨ d = 2) (hcd : c + d ≤ 3) :
    Shows (threePowLift c d s) (addTerm (addTerm 0 (addTerm 0 0 p') (threePow q' * c)) 0 d)
      (threePow (k + 1)) (ordinalThreePow (omegaMulAdd p q)) := by
  obtain ⟨p'', q'', e, hpq⟩ := h.exists_omegaMulAdd
  obtain ⟨rfl, he⟩ : p' = p'' ∧ q' + d = q'' :=
    ⟨by simpa using congrArg omegaCoefficient e, by simpa using congrArg finitePart e⟩
  rw [← he] at hpq
  have hd₁ : 1 ≤ d := by rcases hd with (rfl | rfl) <;> simp
  have hN := threePow_mul_add_le hcd q'
  have hq : q' + 1 ≤ q' + d := add_le_add le_rfl hd₁
  unfold StepDownArgument.threePowLift
  rw [h.2.2.2, h.2.1, omegaCoefficient_omegaMulAdd, omegaCoefficient_omegaMulAdd,
    finitePart_omegaMulAdd, finitePart_omegaMulAdd, add_tsub_cancel_right,
    ordinalThreePow_omegaMulAdd]
  have hP' : NF (addTerm 0 0 p') := nf_addTerm_zero_zero p'
  have hlast := (shows_toFinite hP' hd le_rfl).add (nf_addTerm_zero_left hP' (threePow q' * c))
    (meshes_addTerm_zero_left _ _ _)
  rw [meshingSum_addTerm_zero_left, ← addTerm_eq_meshingSum] at hlast
  replace hlast := hlast.mono (one_le_threePow (k + 1))
  unfold threePowLiftAux
  split_ifs with hp
  · subst hp
    have hq' : q' + d ≤ q := by
      rcases hpq with (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (lt_irrefl _)
    exact hlast.composition ((shows_dropCoefficient hP'
      (le_trans hN (threePow_le_threePow (le_trans hq hq')))).mono zero_le)
  · obtain ⟨hp', hq'⟩ : p' < p ∧ q' + d ≤ k + 1 := by
      rcases hpq with (⟨h, -⟩ | h)
      · exact absurd h hp
      · exact h
    have hNd : 1 ≤ threePow q' * c + d := le_trans hd₁ (by simp)
    have hfund := Shows.fund (nf_addTerm_zero_left (nf_addTerm_zero_zero (p' + 1)) 1)
      (threePow q' * c + d - 1)
    rw [addTerm_zero_left one_ne_zero, stepDown_oadd_addTerm_succ nf_zero one_ne_zero,
      oaddPred_one, tsub_add_cancel_of_le hNd, ← addTerm_zero_left (pos_iff_one_le.mpr hNd).ne']
      at hfund
    have hω := (shows_dropCoefficient nf_zero (lt_iff_succ_le.mp hp')).omegaPow
    have hdrop := shows_dropCoefficient (nf_addTerm_zero_zero p) (one_le_threePow q)
    rw [addTerm_zero_left one_ne_zero] at hdrop
    have hb : threePow q' * c + d - 1 ≤ threePow (k + 1) :=
      le_trans tsub_le_self (le_trans hN (threePow_le_threePow (le_trans hq hq')))
    exact hlast.composition ((hfund.mono hb).composition
      ((hω.mono zero_le).composition (hdrop.mono zero_le)))

/-- The step-down argument built by `omegaPowLift` from the ordinal `α`. -/
noncomputable def omegaPowLiftAux (c d α s : V) : V :=
  composition (add (addTerm 0 α c) (toFinite d (addTerm 0 α (3 - c))))
    (composition (fund 2 (oadd (addTerm α 0 1) 1 0))
      (composition (omegaPow (add (addTerm α 0 1) (toZero (addTerm 0 0 (d - 1))))) (omegaPow s)))

/-- From a step-down argument `s` for `α + d ≤ₖ β`, the step-down argument for
`ω ^ α * c + d ≤ₖ ω ^ β`; Freund's `ω ^ s_(* 2 + 1)`, `ω ^ s_(+ 1)` and `ω ^ s_(+ 2)` are the
cases `(c, d) = (2, 1), (1, 1), (1, 2)`.
- [Fre15, Lemma 2.3] -/
noncomputable def omegaPowLift (c d s : V) : V :=
  omegaPowLiftAux c d (stepDownIterate 0 (bottom s) d) s

instance omegaPowLift_definable : 𝚺ᴬ₁-Function₃ (omegaPowLift : V → V → V → V) := by
  unfold omegaPowLift omegaPowLiftAux
  definability

/-- [Fre15, Lemma 2.3] -/
lemma Shows.omegaPowLift (h : Shows s (addTerm α 0 d) k β) (hα : NF α) (hk : 2 ≤ k)
    (hd : d = 1 ∨ d = 2) (hcd : c + d ≤ 3) :
    Shows (omegaPowLift c d s) (addTerm (addTerm 0 α c) 0 d) k (oadd β 1 0) := by
  have hα₁ : NF (addTerm α 0 1) := nf_addTerm_zero hα 1
  have hbottom : stepDownIterate 0 (bottom s) d = α := by
    rw [h.2.1]
    rcases hd with (rfl | rfl)
    · simpa [stepDownIterate_one] using stepDown_addTerm_succ hα 0 0
    · rw [show (2 : V) = 1 + 1 from one_add_one_eq_two.symm, stepDownIterate_succ,
        stepDownIterate_one, stepDown_addTerm_succ hα, show (1 : V) = 0 + 1 from (zero_add 1).symm,
        stepDown_addTerm_succ hα]
      simp
  have htop : addTerm (addTerm α 0 1) 0 (d - 1) = addTerm α 0 d := by
    rcases hd with (rfl | rfl)
    · simp
    · rw [show (2 : V) - 1 = 1 by simp [← one_add_one_eq_two], addTerm_add_one, one_add_one_eq_two]
  have hmid := (shows_toZero (nf_addTerm_zero_zero (d - 1))).add hα₁
    (meshes_addTerm_zero_zero _ _)
  rw [meshingSum_zero_right, ← addTerm_eq_meshingSum, htop] at hmid
  have hfund := Shows.fund (nf_addTerm_zero_left hα₁ 1) 2
  have hstep := stepDown_oadd_addTerm_succ hα one_ne_zero 0 2
  rw [zero_add, oaddPred_one, addTerm_zero_right, two_add_one_eq_three] at hstep
  rw [addTerm_zero_left one_ne_zero, hstep] at hfund
  have hlast := (shows_toFinite hα hd (le_tsub_of_add_le_left hcd)).add
    (nf_addTerm_zero_left hα c) (meshes_addTerm_zero_left _ _ _)
  rw [meshingSum_addTerm_zero_left, ← addTerm_eq_meshingSum,
    add_tsub_cancel_of_le (le_trans (by simp) hcd), addTerm_zero_left (k := (3 : V)) (by simp)]
    at hlast
  unfold StepDownArgument.omegaPowLift
  rw [hbottom]
  exact (hlast.mono (le_trans one_le_two hk)).composition ((hfund.mono hk).composition
    ((hmid.omegaPow.mono zero_le).composition h.omegaPow))

/-! ## Iterated step-down arguments -/

variable {i : V}

def fundIterateBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “s m α. ∃ f, !stepDownArgumentFundDef f 0 0 ∧ !stepDownArgumentAddDef s α f”
  succ := .mkSigma “s t i m α. ∃ γ, !stepDownIterateDef γ m α i ∧
    ∃ f, !stepDownArgumentFundDef f m γ ∧ !stepDownArgumentCompositionDef s f t”

noncomputable def fundIterateConstruction : PR.Construction V fundIterateBlueprint where
  zero v := identity (v 1)
  succ v i t := composition (fund (v 0) (stepDownIterate (v 0) (v 1) i)) t
  zero_defined := .mk fun v ↦ by
    simp only [fundIterateBlueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp [identity, fund_defined.iff, add_defined.iff]
  succ_defined := .mk fun v ↦ by
    simp only [fundIterateBlueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp [stepDownIterate_defined.iff, fund_defined.iff, composition_defined.iff]

/-- `fundIterate m α i` is `fund m` applied `i` times from `α`, the step-down argument from `α` to
`stepDownIterate m α i`. -/
noncomputable def fundIterate (m α i : V) : V := fundIterateConstruction.result ![m, α] i

@[simp]
lemma fundIterate_zero (m α : V) : fundIterate m α 0 = identity α := by
  simp [fundIterate, fundIterateConstruction]

@[simp]
lemma fundIterate_succ (m α i : V) :
    fundIterate m α (i + 1) = composition (fund m (stepDownIterate m α i)) (fundIterate m α i) := by
  simp [fundIterate, fundIterateConstruction]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentFundIterateDef : 𝚺ᴬ₁.Semisentence 4 :=
  fundIterateBlueprint.resultDef.rew (Rew.subst ![#0, #3, #1, #2])

instance fundIterate_defined :
    𝚺ᴬ₁-Function₃ (fundIterate : V → V → V → V) via stepDownArgumentFundIterateDef :=
  .mk fun v ↦ by
    simp [stepDownArgumentFundIterateDef, fundIterate,
      fundIterateConstruction.result_defined_iff, Matrix.fun_eq_vec_two]

instance fundIterate_definable : 𝚺ᴬ₁-Function₃ (fundIterate : V → V → V → V) :=
  fundIterate_defined.to_definable

lemma shows_fundIterate (hα : NF α) (m i : V) :
    Shows (fundIterate m α i) (stepDownIterate m α i) m α := by
  induction i using ISigma1.sigma1_succ_induction
  · unfold Shows WellTyped
    definability
  case zero =>
    rw [fundIterate_zero, stepDownIterate_zero]
    exact (shows_identity hα).mono (by simp)
  case succ i ih =>
    rw [fundIterate_succ, stepDownIterate_succ]
    exact (Shows.fund (hα.stepDownIterate m i).1 m).composition ih

section descend

variable {a b : V}

open Classical in
/-- The step-down argument from `β = ω · b + j` to `α + 1` for `α = ω · a + c` below `β`: `j`
step-downs to `ω · b`, then `fund 0` down to `ω · (a + 1)` and `fund c` to `ω · a + c + 1`, or
`j - c - 1` step-downs when `a = b`. -/
noncomputable def descend (α β : V) : V :=
  if omegaCoefficient α = omegaCoefficient β then
    fundIterate 0 β (finitePart β - finitePart α - 1)
  else
    composition
      (fund (finitePart α) (stepDownIterate 0 β
        (finitePart β + 2 * (omegaCoefficient β - omegaCoefficient α - 1))))
      (fundIterate 0 β (finitePart β + 2 * (omegaCoefficient β - omegaCoefficient α - 1)))

open Classical in
instance descend_definable : 𝚺ᴬ₁-Function₂ (descend : V → V → V) := by
  unfold descend
  apply definableFunction_ite (by definability) (by definability)
  definability

lemma shows_descend_of_lt (h : c < j) :
    Shows (descend (omegaMulAdd a c) (omegaMulAdd a j)) (omegaMulAdd a (c + 1)) 0
      (omegaMulAdd a j) := by
  obtain ⟨k, rfl⟩ := exists_add_of_le (lt_iff_succ_le.mp h)
  have hsub : c + 1 + k - c - 1 = k := by
    rw [add_assoc, add_tsub_cancel_left, add_tsub_cancel_left]
  simp only [descend, omegaCoefficient_omegaMulAdd, finitePart_omegaMulAdd, ite_true, hsub]
  have := shows_fundIterate (nf_omegaMulAdd a (c + 1 + k)) 0 k
  rwa [stepDownIterate_omegaMulAdd_add] at this

lemma shows_descend (h : a < b ∨ a = b ∧ c < j) :
    Shows (descend (omegaMulAdd a c) (omegaMulAdd b j)) (omegaMulAdd a (c + 1)) c
      (omegaMulAdd b j) := by
  rcases h with (hab | ⟨rfl, hcj⟩)
  · obtain ⟨k, rfl⟩ := exists_add_of_le (lt_iff_succ_le.mp hab)
    have hiter : stepDownIterate 0 (omegaMulAdd (a + 1 + k) j) (j + 2 * k) =
        omegaMulAdd (a + 1) 0 := by
      have h := stepDownIterate_omegaMulAdd_add (a + 1 + k) 0 j
      rw [zero_add] at h
      rw [stepDownIterate_add, h, stepDownIterate_omegaMulAdd_zero]
    have hne : a ≠ a + 1 + k := ne_of_lt (lt_of_lt_of_le (lt_add_one a) le_self_add)
    have hsub : a + 1 + k - a - 1 = k := by
      rw [add_assoc, add_tsub_cancel_left, add_tsub_cancel_left]
    simp only [descend, omegaCoefficient_omegaMulAdd, finitePart_omegaMulAdd, hne, ite_false, hsub]
    rw [hiter]
    have := (Shows.fund (nf_omegaMulAdd (a + 1) 0) c).composition
      (hiter ▸ (shows_fundIterate (nf_omegaMulAdd (a + 1 + k) j) 0 (j + 2 * k)).mono (by simp))
    rwa [stepDown_omegaMulAdd_zero] at this
  · exact (shows_descend_of_lt hcj).mono zero_le

end descend

end StepDownArgument

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
