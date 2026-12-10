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

instance lastExponent_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (lastExponent : V → V) :=
  .of_sigmaOne lastExponent_definable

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

lemma meshingSum_eq (α β : V) :
    meshingSum α β = meshingSumAux α β (meshingSum (tail α) β) := by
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

instance meshingSum_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (meshingSum : V → V → V) :=
  .of_sigmaOne meshingSum_definable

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

end meshingSum

section stepDown

lemma stepDown_oadd_eq_oaddPred (hk : k ≠ 0) (n e : V) :
    stepDown n (oadd e k 0) = oaddPred e k (stepDown n (oadd e 1 0)) := by
  rcases eq_or_ne e 0 with (rfl | he)
  · rw [stepDown_oadd_zero_zero hk, stepDown_oadd_zero_zero one_ne_zero, oaddPred_one]
  rcases pi₁_fundamentalSequence_of_ne_zero (x := n) he with (h₁ | h₂)
  · rw [stepDown_oadd_of_succ hk h₁, stepDown_oadd_of_succ one_ne_zero h₁, oaddPred_one]
  · rw [stepDown_oadd_of_limit hk h₂, stepDown_oadd_of_limit one_ne_zero h₂, oaddPred_one]

lemma exponent_ne_of_lt_oadd (hc : c ≠ 0) (h : Lt c (oadd e 1 0)) : exponent c ≠ e := by
  intro he
  rcases (lt_iff hc (oadd_ne_zero _ _ _)).mp h with (h | ⟨-, h | ⟨-, h⟩⟩)
  · exact Lt.irrefl _ (by simpa [he] using h)
  · have := coefficient_pos c
    simp_all
  · simp at h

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
        · rw [htβ, stepDown_oadd_eq_oaddPred (by simp [hk])]
          have hβ' : β = oadd (exponent α) (coefficient β) 0 := by
            rw [he, ← htβ, oadd_exponent_coefficient_tail hβ₀]
          conv_rhs => rw [hβ', stepDown_oadd_eq_oaddPred hk']
          obtain ⟨Y, hY⟩ : ∃ Y, Y = stepDown n (oadd (exponent α) 1 0) := ⟨_, rfl⟩
          rw [← hY]
          have hYα : Y = 0 ∨ exponent Y ≠ exponent α := by
            rcases eq_or_ne Y 0 with (hY₀ | hY₀)
            · exact Or.inl hY₀
            right
            apply exponent_ne_of_lt_oadd hY₀
            rw [hY]
            exact ((nf_oadd_iff.mpr ⟨hα.fst, nf_zero, Or.inl rfl⟩).stepDown (by simp) n).2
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

/-- [Fre15, Lemma 4.3] -/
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
  exact ⟨i, by rw [key i le_rfl, hi]⟩

end stepDown

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
