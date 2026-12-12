module

public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.Order

/-!
# Step-downs of ordinal notations in models of `𝗜𝚺₁`

Iterated step-downs along fundamental sequences, and sums of meshing ordinal notations.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Step-downs -/

namespace OrdinalNotation

variable {n m e k l b c d α β γ : V}

section stepDown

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

end stepDown

section stepDownIterate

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

end stepDownIterate

section stepsDown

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

/-- Step-downs below a fixed leading term. -/
lemma StepsDown.oadd (h : StepsDown n b c) (hk : k ≠ 0) (e : V) :
    StepsDown n (oadd e k b) (oadd e k c) := by
  have hP : 𝚺ᴬ₁-Predicate fun i : V ↦ stepDownIterate n b i = c := by definability
  obtain ⟨i, hi, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hP h.choose_spec
  have key (j : V) : j ≤ i →
      stepDownIterate n (OrdinalNotation.oadd e k b) j =
        OrdinalNotation.oadd e k (stepDownIterate n b j) := by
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
      rw [stepDownIterate_succ, ih (le_trans (by simp) hj), stepDownIterate_succ,
        stepDown_oadd_of_ne_zero hk hjb]
  use i
  rw [key i le_rfl, hi]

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

end stepsDown

section measure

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

end measure

section bachmann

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

end bachmann

section lt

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
    · exact Eq.subst (motive := fun x ↦
        Lt (OrdinalNotation.stepDown n (OrdinalNotation.stepDownIterate n α i)) x) h hlt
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

end lt

/-! ## Sums of meshing ordinal notations -/

section lastExponent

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

lemma lastExponent_of_tail_ne_zero (h : tail c ≠ 0) : lastExponent c = lastExponent (tail c) := by
  simp [lastExponent_eq c, lastExponentAux, h]

end lastExponent

section meshes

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
  rw [← lastExponent_of_tail_ne_zero ht, or_iff_right ht]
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

end meshes

section meshingSum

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

end meshingSum

section stepDown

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
  have hP : 𝚺ᴬ₁-Predicate fun i : V ↦ stepDownIterate n β i = γ := by definability
  obtain ⟨i, hi, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hP h.choose_spec
  have key (j : V) : j ≤ i →
      stepDownIterate n (OrdinalNotation.meshingSum α β) j =
        OrdinalNotation.meshingSum α (stepDownIterate n β j) := by
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ j ih =>
      intro hj
      have hjβ : stepDownIterate n β j ≠ 0 := by
        intro h0
        have hzero : stepDownIterate n β i = 0 := by
          obtain ⟨l, hl⟩ := exists_add_of_le (le_trans (by simp) hj : j ≤ i)
          rw [hl, stepDownIterate_add, h0, stepDownIterate_zero_left]
        exact hmin j (lt_of_lt_of_le (by simp) hj) (by rw [h0, ← hzero, hi])
      obtain ⟨hnf, hle⟩ := hβ.stepDownIterate n j
      rw [stepDownIterate_succ, ih (le_trans (by simp) hj), stepDownIterate_succ,
        stepDown_meshingSum hα hnf (hm.of_eq_or_lt hle) hjβ]
  use i
  rw [key i le_rfl, hi]

end stepDown

section addTerm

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
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 :=
    ⟨k - 1, (tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hk))).symm⟩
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

end addTerm

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
