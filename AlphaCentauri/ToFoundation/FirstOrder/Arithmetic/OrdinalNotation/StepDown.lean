module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.Order

/-!
# Step-downs of ordinal notations in models of $\mathsf{I}\Sigma_1$

Iterating the fundamental sequences at a fixed argument inside a model of $\mathsf{I}\Sigma_1$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

variable {n m e k l b c d α β γ : V}

section stepDown

/-- `stepDown n α` is $\{\alpha\}(n)$: zero at zero, the predecessor at a successor, and the
`n`-th term of the fundamental sequence at a limit.
- [Fre15, Definition 3.6] -/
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
    fundamentalSequence n α = ⟪j, stepDown n α⟫ :=
  eq_pair_of_pi₁_eq h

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

/-- `stepDownIterate n α i` is $\mathrm{Fund}(\alpha, n, i)$, the result of `i` step-downs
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

/-- $\mathrm{Fund}(\alpha, n, i + j) = \mathrm{Fund}(\mathrm{Fund}(\alpha, n, i), n, j)$.
- [Fre15, Lemma 4.2] -/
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

/-- `StepsDown n α β` is $\alpha \searrow_n \beta$: finitely many step-downs `stepDown n` lead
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

/-- The relation $\searrow_n$ is transitive.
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

/-- The value of the Cantor normal form coded by `c` with $\omega$ replaced by $2^{n + 1}$. -/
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

/-- $\omega^e \cdot k \searrow_n \omega^e \cdot l$ for $0 < l \le k$.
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

/-- Step-downs lift to powers of $\omega$.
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

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
