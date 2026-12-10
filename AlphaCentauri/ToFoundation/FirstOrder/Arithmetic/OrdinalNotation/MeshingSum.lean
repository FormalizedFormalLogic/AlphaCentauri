module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.StepDown

/-!
# Sums of meshing ordinal notations in models of $\mathsf{I}\Sigma_1$

The sum $\alpha + \beta$ of codes when `α` meshes with `β`, and its step-downs.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

variable {n e k c α β γ : V}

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
- [Fre15, Definition 2.1] -/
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

/-- The code of $\alpha + \beta$ when `α` meshes with `β`: the terms of `β` follow those of `α`,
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

/-- If `α` meshes with `β` and $\beta \searrow_n \gamma$, then
$\alpha + \beta \searrow_n \alpha + \gamma$.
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

end addTerm

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
