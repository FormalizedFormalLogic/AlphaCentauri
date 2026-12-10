module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.StepDownArgument
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.ThreePow

/-!
# Step-down arguments under exponentiation

Step-down arguments below $\omega^2$, the exponential $3^\alpha$ there, and the lifting of
step-down arguments along $3^\alpha$ and $\omega^\alpha$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

variable {α β γ P s : V} {c d j k m n p q p' q' M N : V}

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

lemma nf_addTerm_zero_left (hP : NF P) (n : V) : NF (addTerm 0 P n) := by
  rcases eq_or_ne n 0 with (rfl | hn)
  · simp [nf_zero]
  · simp [addTerm_zero_left hn, nf_oadd_iff, hP, nf_zero]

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

end addTerm

section omegaMulAdd

/-- The code of $\omega \cdot p + q$. -/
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

/-- The coefficient `p` of $\omega$ in a code of $\omega \cdot p + q$. -/
noncomputable def omegaCoefficient (α : V) : V := if exponent α = 0 then 0 else coefficient α

def _root_.FFL.FirstOrder.Arithmetic.omegaCoefficientDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y α. ∃ e, !exponentDef e α ∧ ((e = 0 ∧ y = 0) ∨ (e ≠ 0 ∧ !coefficientDef y α))”

instance omegaCoefficient_defined :
    𝚺ᴬ₁-Function₁ (omegaCoefficient : V → V) via omegaCoefficientDef := .mk fun v ↦ by
  unfold omegaCoefficientDef omegaCoefficient
  by_cases h : exponent (v 1) = 0 <;> simp [h]

instance omegaCoefficient_definable : 𝚺ᴬ₁-Function₁ (omegaCoefficient : V → V) :=
  omegaCoefficient_defined.to_definable

/-- The finite part `q` of a code of $\omega \cdot p + q$. -/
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

lemma omegaMulAdd_injective (h : omegaMulAdd p q = omegaMulAdd p' q') : p = p' ∧ q = q' :=
  ⟨by simpa using congrArg omegaCoefficient h, by simpa using congrArg finitePart h⟩

lemma nf_omegaMulAdd (p q : V) : NF (omegaMulAdd p q) :=
  nf_addTerm_zero (nf_addTerm_zero_left StepDownArgument.nf_one p) q

lemma stepDown_omegaMulAdd_succ (p q n : V) :
    stepDown n (omegaMulAdd p (q + 1)) = omegaMulAdd p q :=
  stepDown_addTerm_succ (nf_addTerm_zero_left StepDownArgument.nf_one p) q n

lemma stepDown_omegaMulAdd_zero (p n : V) :
    stepDown n (omegaMulAdd (p + 1) 0) = omegaMulAdd p (n + 1) := by
  have h := stepDown_oadd_addTerm_succ (nf_zero (V := V)) (k := p + 1) (by simp) 0 n
  rw [zero_add, addTerm_zero_left one_ne_zero, addTerm_zero_right] at h
  rw [omegaMulAdd, addTerm_zero_right, addTerm_zero_left (by simp), h]
  rcases eq_or_ne p 0 with (rfl | hp)
  · simp [oaddPred_one, addTerm_zero_left]
  · rw [oaddPred_of_ne_one (by simpa using hp), add_tsub_cancel_right, omegaMulAdd_of_ne_zero hp,
      addTerm_zero_left (by simp)]

lemma stepsDown_omegaMulAdd (h : StepsDown k (omegaMulAdd p q) γ) :
    ∃ p' q', γ = omegaMulAdd p' q' ∧ (p' = p ∧ q' ≤ q ∨ p' < p ∧ q' ≤ k + 1) := by
  obtain ⟨i, rfl⟩ := h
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
        constructor
        · simp [stepDown_zero]
        · rcases eq_or_ne p 0 with (rfl | hp)
          · simp
          · exact Or.inr ⟨pos_iff_ne_zero.mpr hp, zero_le⟩
      · obtain ⟨p'', rfl⟩ : ∃ p'', p' = p'' + 1 :=
          ⟨p' - 1, (tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hp))).symm⟩
        use p'', k + 1
        rw [stepDown_omegaMulAdd_zero]
        refine ⟨rfl, Or.inr ⟨lt_of_lt_of_le (lt_add_one p'') ?_, le_rfl⟩⟩
        rcases h with (⟨h, -⟩ | ⟨h, -⟩)
        · exact h.le
        · exact h.le
    · obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 :=
        ⟨q' - 1, (tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hq))).symm⟩
      use p', q''
      rw [stepDown_omegaMulAdd_succ]
      refine ⟨rfl, ?_⟩
      rcases h with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact Or.inl ⟨h₁, le_trans (by simp) h₂⟩
      · exact Or.inr ⟨h₁, le_trans (by simp) h₂⟩

/-- The code of $3^\alpha$ for a code `α` of $\omega \cdot p + q$, namely $\omega^p \cdot 3^q$.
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

end omegaMulAdd

namespace StepDownArgument

/-- If `s` leads from $\omega \cdot p + q$ to `γ` with base at most `k`, then `γ` is some
$\omega \cdot p' + q'$ with either $p' = p$ and $q' \le q$, or $p' < p$ and $q' \le k + 1$.
- [Fre15, Lemma 2.2] -/
lemma Shows.exists_omegaMulAdd (h : Shows s γ k (omegaMulAdd p q)) :
    ∃ p' q', γ = omegaMulAdd p' q' ∧ (p' = p ∧ q' ≤ q ∨ p' < p ∧ q' ≤ k + 1) :=
  stepsDown_omegaMulAdd h.stepsDown

/-- The step-down argument $\omega^P \cdot M + s_0^{\omega^P \cdot (N - M)}$ from
$\omega^P \cdot N$ to $\omega^P \cdot M$. -/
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

/-- The step-down argument $s_d^\alpha$ for $d = 1, 2$. -/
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

lemma threePow_mul_add_le (hcd : c + d ≤ 3) (q : V) :
    threePow q * c + d ≤ threePow (q + 1) := calc
  threePow q * c + d ≤ threePow q * c + threePow q * d :=
    add_le_add le_rfl (le_mul_of_one_le_left zero_le (one_le_threePow q))
  _ = threePow q * (c + d) := (mul_add _ _ _).symm
  _ ≤ threePow q * 3 := mul_le_mul_of_nonneg_left hcd zero_le
  _ = threePow (q + 1) := by rw [threePow_succ, mul_comm]

/-- The step-down argument built by `threePowLift` from the decoded ordinals
$\omega \cdot p + q$ and $\omega \cdot p' + q'$. -/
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

/-- From a step-down argument `s` for $\omega \cdot p' + q' + d \le_k \omega \cdot p + q$, the
step-down argument for
$3^{\omega \cdot p' + q'} \cdot c + d \le_{3^{k + 1}} 3^{\omega \cdot p + q}$; Freund's
$3^{s \cdot 2 + 1}$, $3^{s + 1}$ and $3^{s + 2}$ are the cases $(c, d) = (2, 1), (1, 1), (1, 2)$.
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
theorem Shows.threePowLift (h : Shows s (omegaMulAdd p' (q' + d)) k (omegaMulAdd p q))
    (hd : d = 1 ∨ d = 2) (hcd : c + d ≤ 3) :
    Shows (threePowLift c d s) (addTerm (addTerm 0 (addTerm 0 0 p') (threePow q' * c)) 0 d)
      (threePow (k + 1)) (ordinalThreePow (omegaMulAdd p q)) := by
  obtain ⟨p'', q'', e, hpq⟩ := h.exists_omegaMulAdd
  obtain ⟨rfl, he⟩ := omegaMulAdd_injective e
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

/-- From a step-down argument `s` for $\alpha + d \le_k \beta$, the step-down argument for
$\omega^\alpha \cdot c + d \le_k \omega^\beta$; Freund's $\omega^s_{\cdot 2 + 1}$, $\omega^s_{+1}$
and $\omega^s_{+2}$ are the cases $(c, d) = (2, 1), (1, 1), (1, 2)$.
- [Fre15, Lemma 2.3] -/
noncomputable def omegaPowLift (c d s : V) : V :=
  omegaPowLiftAux c d (stepDownIterate 0 (bottom s) d) s

instance omegaPowLift_definable : 𝚺ᴬ₁-Function₃ (omegaPowLift : V → V → V → V) := by
  unfold omegaPowLift omegaPowLiftAux
  definability

/-- [Fre15, Lemma 2.3] -/
theorem Shows.omegaPowLift (h : Shows s (addTerm α 0 d) k β) (hα : NF α) (hk : 2 ≤ k)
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

end StepDownArgument

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
