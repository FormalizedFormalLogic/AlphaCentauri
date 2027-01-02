module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FefermanDerivability

/-!
# Equality in coded derivations of intuitionistic arithmetic

Equal terms can be replaced in every coded formula, standard or not, and a coded closed term is
equal to the numeral of its value.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {n p s t t' u u' v v' w w' : V}

/-! ### Terms -/

@[simp, grind =]
lemma isSemiterm_qqAdd :
    IsSemiterm ℒₒᵣ n (t ^+ u) ↔ IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
  simp [qqAdd]

@[simp, grind =]
lemma isSemiterm_qqMul :
    IsSemiterm ℒₒᵣ n (t ^* u) ↔ IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
  simp [qqMul]

/-- Induction on coded terms of arithmetic. -/
@[elab_as_elim]
lemma isSemiterm_arithmetic_induction {motive : (t : V) → IsSemiterm ℒₒᵣ n t → Prop}
    (definable : 𝚺ᴬ₁-Predicate fun t ↦ ∀ h : IsSemiterm ℒₒᵣ n t, motive t h)
    (bvar : ∀ (z) (hz : z < n), motive ^#z (by simpa using hz))
    (fvar : ∀ x, motive ^&x (by simp))
    (zero : motive (numeral 0) (numeral_semiterm n 0))
    (one : motive (numeral 1) (numeral_semiterm n 1))
    (add : ∀ (t u) (ht : IsSemiterm ℒₒᵣ n t) (hu : IsSemiterm ℒₒᵣ n u),
      motive t ht → motive u hu → motive (t ^+ u) (by simp [ht, hu]))
    (mul : ∀ (t u) (ht : IsSemiterm ℒₒᵣ n t) (hu : IsSemiterm ℒₒᵣ n u),
      motive t ht → motive u hu → motive (t ^* u) (by simp [ht, hu]))
    {t : V} (ht : IsSemiterm ℒₒᵣ n t) : motive t ht := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => exact definable
  | bvar z hz => exact bvar z hz
  | fvar x => exact fvar x
  | func k f v hf hv ih =>
    rcases isFunc_iff_LOR.mp hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : v = 0 := by simpa using hv
      simpa [coe_zero_eq] using zero
    · obtain rfl : v = 0 := by simpa using hv
      simpa [coe_one_eq] using one
    all_goals
      obtain ⟨t, u, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by simpa using hv
    · exact add t u this.1 this.2 (by simpa using ih 0 (by simp)) (by simpa using ih 1 (by simp))
    · exact mul t u this.1 this.2 (by simpa using ih 0 (by simp)) (by simpa using ih 1 (by simp))

lemma termSubst_qqAdd (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termSubst ℒₒᵣ w (t ^+ u) = termSubst ℒₒᵣ w t ^+ termSubst ℒₒᵣ w u := by
  simp [qqAdd, ht, hu]

lemma termSubst_qqMul (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termSubst ℒₒᵣ w (t ^* u) = termSubst ℒₒᵣ w t ^* termSubst ℒₒᵣ w u := by
  simp [qqMul, ht, hu]

lemma termFvSubst_qqAdd (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termFvSubst ℒₒᵣ w (t ^+ u) = termFvSubst ℒₒᵣ w t ^+ termFvSubst ℒₒᵣ w u := by
  have h : termFvSubstVec ℒₒᵣ 2 w ?[t, u] = ?[termFvSubst ℒₒᵣ w t, termFvSubst ℒₒᵣ w u] :=
    termFvSubstVec_pair ht hu
  simp [qqAdd, ht, hu, h]

lemma termFvSubst_qqMul (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termFvSubst ℒₒᵣ w (t ^* u) = termFvSubst ℒₒᵣ w t ^* termFvSubst ℒₒᵣ w u := by
  have h : termFvSubstVec ℒₒᵣ 2 w ?[t, u] = ?[termFvSubst ℒₒᵣ w t, termFvSubst ℒₒᵣ w u] :=
    termFvSubstVec_pair ht hu
  simp [qqMul, ht, hu, h]

lemma mem_termFreeVariables_qqAdd {x : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    x ∈ termFreeVariables ℒₒᵣ (t ^+ u) ↔
      x ∈ termFreeVariables ℒₒᵣ t ∨ x ∈ termFreeVariables ℒₒᵣ u := by
  rw [qqAdd, mem_termFreeVariables_func_iff (by simp) (by simp [ht, hu])]
  simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, or_and_right, exists_or]

lemma mem_termFreeVariables_qqMul {x : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    x ∈ termFreeVariables ℒₒᵣ (t ^* u) ↔
      x ∈ termFreeVariables ℒₒᵣ t ∨ x ∈ termFreeVariables ℒₒᵣ u := by
  rw [qqMul, mem_termFreeVariables_func_iff (by simp) (by simp [ht, hu])]
  simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, or_and_right, exists_or]

/-! ### Atomic formulas -/

@[simp, grind =]
lemma isSemiformulaᵢ_qqEQ :
    IsSemiformulaᵢ ℒₒᵣ n (t ^= u) ↔ IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
  simp [qqEQ]

@[simp, grind =]
lemma isSemiformulaᵢ_qqLT :
    IsSemiformulaᵢ ℒₒᵣ n (t ^< u) ↔ IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
  simp [qqLT]

lemma shiftᵢ_qqEQ (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    shiftᵢ ℒₒᵣ (t ^= u) = termShift ℒₒᵣ t ^= termShift ℒₒᵣ u := by
  simp [qqEQ, ht, hu]

lemma substᵢ_qqEQ (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    substᵢ ℒₒᵣ w (t ^= u) = termSubst ℒₒᵣ w t ^= termSubst ℒₒᵣ w u := by
  simp [qqEQ, ht, hu]

lemma substᵢ_qqLT (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    substᵢ ℒₒᵣ w (t ^< u) = termSubst ℒₒᵣ w t ^< termSubst ℒₒᵣ w u := by
  simp [qqLT, ht, hu]

lemma fvSubstᵢ_qqEQ (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    fvSubstᵢ ℒₒᵣ w (t ^= u) = termFvSubst ℒₒᵣ w t ^= termFvSubst ℒₒᵣ w u := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[t, u] : V) := by simp [ht, hu]
  simp [qqEQ, fvSubstᵢ_rel, hv, termFvSubstVec_pair ht hu]

lemma fvSubstᵢ_qqLT (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    fvSubstᵢ ℒₒᵣ w (t ^< u) = termFvSubst ℒₒᵣ w t ^< termFvSubst ℒₒᵣ w u := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[t, u] : V) := by simp [ht, hu]
  simp [qqLT, fvSubstᵢ_rel, hv, termFvSubstVec_pair ht hu]

lemma mem_freeVariablesᵢ_qqEQ {x : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    x ∈ freeVariablesᵢ ℒₒᵣ (t ^= u) ↔
      x ∈ termFreeVariables ℒₒᵣ t ∨ x ∈ termFreeVariables ℒₒᵣ u := by
  rw [qqEQ, mem_freeVariablesᵢ_rel_iff (by simp) (by simp [ht, hu])]
  simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, or_and_right, exists_or]

lemma mem_freeVariablesᵢ_qqLT {x : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    x ∈ freeVariablesᵢ ℒₒᵣ (t ^< u) ↔
      x ∈ termFreeVariables ℒₒᵣ t ∨ x ∈ termFreeVariables ℒₒᵣ u := by
  rw [qqLT, mem_freeVariablesᵢ_rel_iff (by simp) (by simp [ht, hu])]
  simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, or_and_right, exists_or]

/-- An atomic formula of arithmetic is an equation or an inequality. -/
lemma isSemiformulaᵢ_rel_cases {k R : V} (h : IsSemiformulaᵢ ℒₒᵣ n (^rel k R v)) :
    ∃ t u, IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u ∧
      (^rel k R v = t ^= u ∨ ^rel k R v = t ^< u) := by
  obtain ⟨hR, hv⟩ : (ℒₒᵣ).IsRel k R ∧ IsSemitermVec ℒₒᵣ k n v := by simpa using h
  rcases isRel_iff_LOR.mp hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    obtain ⟨t, u, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
    have : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by simpa using hv
    use t, u, this.1, this.2
  · exact .inl rfl
  · exact .inr rfl

section

private lemma quote_eq :
    (⌜(“x y. x = y” : ArithmeticSemisentence 2)ⁱ⌝ : V) = ^#0 ^= ^#1 := by
  rw [Semiformula.Operator.eq_def, Semiformula.toIntuitionistic_rel, Sentenceᵢ.quote_rel]
  simp [qqEQ, Matrix.vecHead, Matrix.vecTail]
  rfl

private lemma quote_lt :
    (⌜(“x y. x < y” : ArithmeticSemisentence 2)ⁱ⌝ : V) = ^#0 ^< ^#1 := by
  rw [Semiformula.Operator.lt_def, Semiformula.toIntuitionistic_rel, Sentenceᵢ.quote_rel]
  simp [qqLT, Matrix.vecHead, Matrix.vecTail]
  rfl

variable {P : V → Prop}

lemma provableAtTermsᵢ_eq_iff :
    ProvableAtTermsᵢ P (“x y. x = y” : ArithmeticSemisentence 2)ⁱ ![t, u] ↔
      P (t ^= u) := by
  rw [ProvableAtTermsᵢ, quote_eq, substᵢ_qqEQ (by simp) (by simp)]
  simp [Matrix.vecHead, Matrix.vecTail]

lemma provableAtTermsᵢ_lt_iff :
    ProvableAtTermsᵢ P (“x y. x < y” : ArithmeticSemisentence 2)ⁱ ![t, u] ↔
      P (t ^< u) := by
  rw [ProvableAtTermsᵢ, quote_lt, substᵢ_qqLT (by simp) (by simp)]
  simp [Matrix.vecHead, Matrix.vecTail]

private lemma quote_add :
    (⌜(“z x y. z = x + y” : ArithmeticSemisentence 3)ⁱ⌝ : V) = ^#0 ^= (^#1 ^+ ^#2) := by
  rw [Semiformula.Operator.eq_def, Semiformula.toIntuitionistic_rel, Sentenceᵢ.quote_rel]
  simp [qqEQ, Matrix.vecHead, Matrix.vecTail]
  rfl

private lemma quote_mul :
    (⌜(“z x y. z = x * y” : ArithmeticSemisentence 3)ⁱ⌝ : V) = ^#0 ^= (^#1 ^* ^#2) := by
  rw [Semiformula.Operator.eq_def, Semiformula.toIntuitionistic_rel, Sentenceᵢ.quote_rel]
  simp [qqEQ, Matrix.vecHead, Matrix.vecTail]
  rfl

lemma provableAtTermsᵢ_add_iff :
    ProvableAtTermsᵢ P (“z x y. z = x + y” : ArithmeticSemisentence 3)ⁱ ![v, t, u] ↔
      P (v ^= t ^+ u) := by
  rw [ProvableAtTermsᵢ, quote_add, substᵢ_qqEQ (by simp) (by simp [qqAdd]), qqAdd,
    termSubst_func (by simp) (by simp)]
  simp [qqAdd, Matrix.vecHead, Matrix.vecTail]

lemma provableAtTermsᵢ_mul_iff :
    ProvableAtTermsᵢ P (“z x y. z = x * y” : ArithmeticSemisentence 3)ⁱ ![v, t, u] ↔
      P (v ^= t ^* u) := by
  rw [ProvableAtTermsᵢ, quote_mul, substᵢ_qqEQ (by simp) (by simp [qqMul]), qqMul,
    termSubst_func (by simp) (by simp)]
  simp [qqMul, Matrix.vecHead, Matrix.vecTail]

end

/-! ### Equality -/

namespace IsHeytingTheoryᵢ

variable {P : V → Prop} (H : IsHeytingTheoryᵢ P)

include H

lemma eq_refl (ht : IsTerm ℒₒᵣ t) : P (t ^= t) := by
  apply provableAtTermsᵢ_eq_iff.mp
  exact H.of_models₀ (t := ![t]) ![0, 0] (by simp [ht]) (by simp) fun M _ _ v ↦ by simp

lemma eq_symm (h : P (t ^= u)) : P (u ^= t) := by
  have ht : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ u := by simpa using H.isFormulaᵢ h
  apply provableAtTermsᵢ_eq_iff.mp
  exact H.of_models₁ (t := ![t, u]) ![0, 1] ![1, 0] (by simp [Fin.forall_fin_succ, ht])
    (by simp) (fun M _ _ v ↦ by simpa using Eq.symm) (provableAtTermsᵢ_eq_iff.mpr h)

lemma eq_trans (h₁ : P (t ^= u)) (h₂ : P (u ^= v)) : P (t ^= v) := by
  have h₁' : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ u := by simpa using H.isFormulaᵢ h₁
  have h₂' : IsTerm ℒₒᵣ u ∧ IsTerm ℒₒᵣ v := by simpa using H.isFormulaᵢ h₂
  apply provableAtTermsᵢ_eq_iff.mp
  exact H.of_models₂ (t := ![t, u, v]) ![0, 1] ![1, 2] ![0, 2]
    (by simp [Fin.forall_fin_succ, h₁', h₂']) (by simp) (fun M _ _ v ↦ by simpa using Eq.trans)
    (provableAtTermsᵢ_eq_iff.mpr h₁) (provableAtTermsᵢ_eq_iff.mpr h₂)

lemma lt_congr (h₁ : P (t ^= t')) (h₂ : P (u ^= u')) (h : P (t ^< u)) : P (t' ^< u') := by
  have h₁' : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ t' := by simpa using H.isFormulaᵢ h₁
  have h₂' : IsTerm ℒₒᵣ u ∧ IsTerm ℒₒᵣ u' := by simpa using H.isFormulaᵢ h₂
  apply provableAtTermsᵢ_lt_iff.mp
  exact H.of_models₃ (t := ![t, t', u, u']) ![0, 1] ![2, 3] ![1, 3] ![0, 2]
    (by simp [Fin.forall_fin_succ, h₁', h₂']) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h' ▸ id) (provableAtTermsᵢ_eq_iff.mpr h₁)
    (provableAtTermsᵢ_eq_iff.mpr h₂) (provableAtTermsᵢ_lt_iff.mpr h)

lemma add_congr (h₁ : P (t ^= t')) (h₂ : P (u ^= u')) : P (t ^+ u ^= t' ^+ u') := by
  have h₁' : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ t' := by simpa using H.isFormulaᵢ h₁
  have h₂' : IsTerm ℒₒᵣ u ∧ IsTerm ℒₒᵣ u' := by simpa using H.isFormulaᵢ h₂
  have hz : IsTerm ℒₒᵣ (t ^+ u) := by simp [qqAdd, h₁', h₂']
  apply provableAtTermsᵢ_add_iff.mp
  exact H.of_models₃ (t := ![t ^+ u, t, t', u, u'])
    ![1, 2] ![3, 4] ![0, 2, 4] ![0, 1, 3] (by simp [Fin.forall_fin_succ, h₁', h₂', hz]) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h' ▸ id) (provableAtTermsᵢ_eq_iff.mpr h₁)
    (provableAtTermsᵢ_eq_iff.mpr h₂) (provableAtTermsᵢ_add_iff.mpr (H.eq_refl hz))

lemma mul_congr (h₁ : P (t ^= t')) (h₂ : P (u ^= u')) : P (t ^* u ^= t' ^* u') := by
  have h₁' : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ t' := by simpa using H.isFormulaᵢ h₁
  have h₂' : IsTerm ℒₒᵣ u ∧ IsTerm ℒₒᵣ u' := by simpa using H.isFormulaᵢ h₂
  have hz : IsTerm ℒₒᵣ (t ^* u) := by simp [qqMul, h₁', h₂']
  apply provableAtTermsᵢ_mul_iff.mp
  exact H.of_models₃ (t := ![t ^* u, t, t', u, u'])
    ![1, 2] ![3, 4] ![0, 2, 4] ![0, 1, 3] (by simp [Fin.forall_fin_succ, h₁', h₂', hz]) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h' ▸ id) (provableAtTermsᵢ_eq_iff.mpr h₁)
    (provableAtTermsᵢ_eq_iff.mpr h₂) (provableAtTermsᵢ_mul_iff.mpr (H.eq_refl hz))

lemma termSubst_congr (hw : IsSemitermVec ℒₒᵣ n 0 w) (hw' : IsSemitermVec ℒₒᵣ n 0 w')
    (h : ∀ i < n, P (w.[i] ^= w'.[i])) (ht : IsSemiterm ℒₒᵣ n t) :
    P (termSubst ℒₒᵣ w t ^= termSubst ℒₒᵣ w' t) := by
  have : 𝚺ᴬ_[0 + 1]-Predicate P := H.definable
  induction ht using isSemiterm_arithmetic_induction with
  | definable => definability
  | bvar z hz => simpa using h z hz
  | fvar x => simpa using H.eq_refl (by simp)
  | zero | one =>
    rw [numeral_substs hw, numeral_substs hw']
    exact H.eq_refl (by simp)
  | add t u ht hu iht ihu =>
    simpa [termSubst_qqAdd, ht.isUTerm, hu.isUTerm] using H.add_congr iht ihu
  | mul t u ht hu iht ihu =>
    simpa [termSubst_qqMul, ht.isUTerm, hu.isUTerm] using H.mul_congr iht ihu

end IsHeytingTheoryᵢ

lemma FefermanDerivableᵢ.eq_refl {τ : 𝚺ᴬ₁.Semisentence 1}
    (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
    (hs : IsFormulaSetᵢ ℒₒᵣ s) (ht : IsTerm ℒₒᵣ t) : FefermanDerivableᵢ τ.val s (t ^= t) :=
  (isHeytingTheoryᵢ H hs).eq_refl ht

/-! ### Replacement in coded formulas -/

namespace IsDerivabilityᵢ

variable {m : V} {D : V → V → Prop} (hD : IsDerivabilityᵢ m D)
  (H : ∀ {s}, IsFormulaSetᵢ ℒₒᵣ s → (∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ m) → IsHeytingTheoryᵢ (D s))

/-- A bound on the vectors used for the subformulas in `substᵢ_congr_aux`. -/
private noncomputable def congrBound (w w' : V) : V :=
  w + w' + (^&0 ∷ termShiftVec ℒₒᵣ (len w) w) + (^&0 ∷ termShiftVec ℒₒᵣ (len w') w')

private lemma le_congrBound (w w' : V) :
    w ≤ congrBound w w' ∧ w' ≤ congrBound w w' ∧
      (^&0 ∷ termShiftVec ℒₒᵣ (len w) w) ≤ congrBound w w' ∧
      (^&0 ∷ termShiftVec ℒₒᵣ (len w') w') ≤ congrBound w w' :=
  ⟨le_trans le_self_add <| le_trans le_self_add le_self_add,
    le_trans le_add_self <| le_trans le_self_add le_self_add,
    le_trans le_add_self le_self_add, le_add_self⟩

private lemma eq_shift (hw : IsSemitermVec ℒₒᵣ n 0 w) (hw' : IsSemitermVec ℒₒᵣ n 0 w')
    (h : ∀ i < n, w.[i] ^= w'.[i] ∈ s) :
    ∀ i < n + 1, (^&0 ∷ termShiftVec ℒₒᵣ n w).[i] ^= (^&0 ∷ termShiftVec ℒₒᵣ n w').[i] ∈
      insert (^&0 ^= ^&0) (setShiftᵢ ℒₒᵣ s) := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp
  · have hi : i < n := by simpa using hi
    rw [nth_adjoin_succ, nth_adjoin_succ, nth_termShiftVec hw.isUTerm hi,
      nth_termShiftVec hw'.isUTerm hi, ← shiftᵢ_qqEQ (hw.nth hi).isUTerm (hw'.nth hi).isUTerm]
    exact mem_bitInsert_iff.mpr <| .inr <| mem_setShiftᵢ_iff.mpr ⟨_, h i hi, rfl⟩

@[simp]
private lemma depthᵢ_qqEQ (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    depthᵢ ℒₒᵣ (t ^= u) = 0 := by simp [qqEQ, ht, hu]

include hD H

/-- The step under a quantifier in `substᵢ_congr_aux`, from the induction hypothesis for the shifted
vectors. -/
private lemma substᵢ_congr_free (hw : IsSemitermVec ℒₒᵣ n 0 w) (hw' : IsSemitermVec ℒₒᵣ n 0 w')
    (hs : IsFormulaSetᵢ ℒₒᵣ s) (hsm : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ m)
    (hp : IsSemiformulaᵢ ℒₒᵣ (n + 1) p) (hpm : depthᵢ ℒₒᵣ p ≤ m) (hpc : shiftᵢ ℒₒᵣ p = p)
    (d : D (insert (substᵢ ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ n w) p)
      (insert (^&0 ^= ^&0) (setShiftᵢ ℒₒᵣ s))) (substᵢ ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ n w') p)) :
    D (insert (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) p)) (setShiftᵢ ℒₒᵣ s))
      (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w') p)) := by
  rw [freeᵢ_substᵢ_qVec hp hw, freeᵢ_substᵢ_qVec hp hw', hpc]
  have hW := hw.termShiftVec.adjoin (t := ^&0) (by simp)
  have hW' := hw'.termShiftVec.adjoin (t := ^&0) (by simp)
  have hs' : IsFormulaSetᵢ ℒₒᵣ (insert (substᵢ ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ n w) p)
    (setShiftᵢ ℒₒᵣ s)) := by simp [hp.subst hW, hs]
  have hsm' : ∀ x ∈ insert (substᵢ ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ n w) p) (setShiftᵢ ℒₒᵣ s),
      depthᵢ ℒₒᵣ x ≤ m := by
    simpa [depthᵢ_substᵢ hp hW, hpm] using depthᵢ_setShiftᵢ_le hsm
  have hpm' : depthᵢ ℒₒᵣ (substᵢ ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ n w') p) ≤ m := by
    rwa [depthᵢ_substᵢ hp hW']
  apply hD.cut hsm' hpm' ((H hs' hsm').eq_refl (t := ^&0) (by simp))
  apply hD.weakening (by simpa using hs') (by simpa using hsm') hpm' _ d
  intro x
  simp only [mem_bitInsert_iff]
  tauto

private lemma substᵢ_congr_rel {k R v : V} (hp : IsSemiformulaᵢ ℒₒᵣ n (^rel k R v))
    (hw : IsSemitermVec ℒₒᵣ n 0 w) (hw' : IsSemitermVec ℒₒᵣ n 0 w') (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hsm : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ m) (hpm : depthᵢ ℒₒᵣ (substᵢ ℒₒᵣ w (^rel k R v)) ≤ m)
    (h : ∀ i < n, w.[i] ^= w'.[i] ∈ s) :
    D (insert (substᵢ ℒₒᵣ w (^rel k R v)) s) (substᵢ ℒₒᵣ w' (^rel k R v)) := by
  obtain ⟨t, u, ht, hu, e⟩ := isSemiformulaᵢ_rel_cases hp
  have hC : IsFormulaSetᵢ ℒₒᵣ (insert (substᵢ ℒₒᵣ w (^rel k R v)) s) := by simp [hp.subst hw, hs]
  have hCm : ∀ x ∈ insert (substᵢ ℒₒᵣ w (^rel k R v)) s, depthᵢ ℒₒᵣ x ≤ m := by
    simpa [hpm] using hsm
  have HC := H hC hCm
  have heq (i : V) (hi : i < n) := hD.initial hC hCm (r := w.[i] ^= w'.[i]) <|
    mem_bitInsert_iff.mpr <| .inr <| h i hi
  have et := HC.termSubst_congr hw hw' heq ht
  have eu := HC.termSubst_congr hw hw' heq hu
  have d := hD.initial hC hCm (mem_bitInsert_iff.mpr <| .inl rfl)
  rcases e with e | e
  · rw [e, substᵢ_qqEQ ht.isUTerm hu.isUTerm] at HC d et eu ⊢
    rw [substᵢ_qqEQ ht.isUTerm hu.isUTerm]
    exact HC.eq_trans (HC.eq_symm et) <| HC.eq_trans d eu
  · rw [e, substᵢ_qqLT ht.isUTerm hu.isUTerm] at HC d et eu ⊢
    rw [substᵢ_qqLT ht.isUTerm hu.isUTerm]
    exact HC.lt_congr et eu d

private lemma substᵢ_congr_aux (p w w' s : V) :
    IsSemiformulaᵢ ℒₒᵣ (len w) p → depthᵢ ℒₒᵣ p ≤ m → shiftᵢ ℒₒᵣ p = p → len w = len w' →
    IsSemitermVec ℒₒᵣ (len w) 0 w → IsSemitermVec ℒₒᵣ (len w) 0 w' → IsFormulaSetᵢ ℒₒᵣ s →
    (∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ m) → (∀ i < len w, w.[i] ^= w'.[i] ∈ s) →
    (∀ i < len w, w'.[i] ^= w.[i] ∈ s) → D (insert (substᵢ ℒₒᵣ w p) s) (substᵢ ℒₒᵣ w' p) := by
  have : 𝚺ᴬ_[0 + 1]-Relation D := hD.definable
  induction p, w, w', s using bounded_all_sigma1_order_induction₃' (V := V)
      (fy := fun _ w w' _ ↦ congrBound w w') (fz := fun _ w w' _ ↦ congrBound w w')
      (fw := fun _ _ _ s ↦ s + insert (^&0 ^= ^&0) (setShiftᵢ ℒₒᵣ s)) with
  | hfy => unfold congrBound; definability
  | hfz => unfold congrBound; definability
  | hfw => definability
  | definable => definability
  | ind p w w' s ih =>
    intro hp hpm hpc hl hw hw' hs hsm h h'
    obtain ⟨b, b', B, B'⟩ := le_congrBound w w'
    have hpw := hp.subst hw
    have hpwm : depthᵢ ℒₒᵣ (substᵢ ℒₒᵣ w p) ≤ m := by rwa [depthᵢ_substᵢ hp hw]
    have hpwm' : depthᵢ ℒₒᵣ (substᵢ ℒₒᵣ w' p) ≤ m := by rwa [depthᵢ_substᵢ hp hw']
    have same (q : V) (hq : IsSemiformulaᵢ ℒₒᵣ (len w) q) (hqm : depthᵢ ℒₒᵣ q ≤ m)
        (hqc : shiftᵢ ℒₒᵣ q = q) (hlt : q < p) :
        D (insert (substᵢ ℒₒᵣ w q) s) (substᵢ ℒₒᵣ w' q) :=
      ih q hlt w b w' b' s le_self_add hq hqm hqc hl hw hw' hs hsm h h'
    have swap (q : V) (hq : IsSemiformulaᵢ ℒₒᵣ (len w) q) (hqm : depthᵢ ℒₒᵣ q ≤ m)
        (hqc : shiftᵢ ℒₒᵣ q = q) (hlt : q < p) :
        D (insert (substᵢ ℒₒᵣ w' q) s) (substᵢ ℒₒᵣ w q) :=
      ih q hlt w' b' w b s le_self_add (hl ▸ hq) hqm hqc hl.symm (hl ▸ hw') (hl ▸ hw) hs hsm
        (hl ▸ h') (hl ▸ h)
    have under (q : V) (hq : IsSemiformulaᵢ ℒₒᵣ (len w + 1) q) (hqm : depthᵢ ℒₒᵣ q + 1 ≤ m)
        (hqc : shiftᵢ ℒₒᵣ q = q) (hlt : q < p) :
        D (insert (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) q)) (setShiftᵢ ℒₒᵣ s))
          (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w') q)) := by
      have hqm := le_trans le_self_add hqm
      rw [← hl] at B'
      have e : len (^&0 ∷ termShiftVec ℒₒᵣ (len w) w) = len w + 1 := by simp [hw.isUTerm]
      have e' : len (^&0 ∷ termShiftVec ℒₒᵣ (len w) w') = len w + 1 := by simp [hw'.isUTerm]
      exact hD.substᵢ_congr_free H hw hw' hs hsm hq hqm hqc <|
        ih q hlt _ B _ B' (insert (^&0 ^= ^&0) (setShiftᵢ ℒₒᵣ s)) le_add_self
          (by rwa [e]) hqm hqc (e.trans e'.symm) (e ▸ hw.termShiftVec.adjoin (by simp))
          (e ▸ hw'.termShiftVec.adjoin (by simp)) (by simp [hs])
          (by simpa using depthᵢ_setShiftᵢ_le hsm) (e ▸ eq_shift hw hw' h)
          (e ▸ eq_shift hw' hw h')
    rcases IsSemiformulaᵢ.case_iff.mp hp with
      (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩ |
        ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact hD.substᵢ_congr_rel H hp hw hw' hs hsm hpwm h
    · exact hD.initial (by simp [hs]) (by simpa using hsm) (by simp)
    · obtain ⟨hqc, hrc⟩ : shiftᵢ ℒₒᵣ q = q ∧ shiftᵢ ℒₒᵣ r = r := by
        simpa [hq.isUFormulaᵢ, hr.isUFormulaᵢ] using hpc
      obtain ⟨hqm, hrm⟩ : depthᵢ ℒₒᵣ q ≤ m ∧ depthᵢ ℒₒᵣ r ≤ m := by
        simpa [hq.isUFormulaᵢ, hr.isUFormulaᵢ] using hpm
      rw [substᵢ_and hq.isUFormulaᵢ hr.isUFormulaᵢ] at hpwm hpwm' ⊢
      rw [substᵢ_and hq.isUFormulaᵢ hr.isUFormulaᵢ]
      exact hD.and_congr hsm hpwm hpwm' (same q hq hqm hqc (by simp)) (same r hr hrm hrc (by simp))
    · obtain ⟨hqc, hrc⟩ : shiftᵢ ℒₒᵣ q = q ∧ shiftᵢ ℒₒᵣ r = r := by
        simpa [hq.isUFormulaᵢ, hr.isUFormulaᵢ] using hpc
      obtain ⟨hqm, hrm⟩ : depthᵢ ℒₒᵣ q ≤ m ∧ depthᵢ ℒₒᵣ r ≤ m := by
        simpa [hq.isUFormulaᵢ, hr.isUFormulaᵢ] using hpm
      rw [substᵢ_or hq.isUFormulaᵢ hr.isUFormulaᵢ] at hpwm hpwm' ⊢
      rw [substᵢ_or hq.isUFormulaᵢ hr.isUFormulaᵢ]
      exact hD.or_congr hsm hpwm hpwm' (same q hq hqm hqc (by simp)) (same r hr hrm hrc (by simp))
    · obtain ⟨hqc, hrc⟩ : shiftᵢ ℒₒᵣ q = q ∧ shiftᵢ ℒₒᵣ r = r := by
        simpa [hq.isUFormulaᵢ, hr.isUFormulaᵢ] using hpc
      obtain ⟨hqm, hrm⟩ : depthᵢ ℒₒᵣ q ≤ m ∧ depthᵢ ℒₒᵣ r ≤ m := by
        rw [depthᵢ_imp hq.isUFormulaᵢ hr.isUFormulaᵢ] at hpm
        exact max_le_iff.mp <| le_trans le_self_add hpm
      rw [substᵢ_imp hq.isUFormulaᵢ hr.isUFormulaᵢ] at hpwm hpwm' ⊢
      rw [substᵢ_imp hq.isUFormulaᵢ hr.isUFormulaᵢ]
      exact hD.imp_congr hsm hpwm hpwm' (swap q hq hqm hqc (by simp)) (same r hr hrm hrc (by simp))
    · rw [depthᵢ_all hq.isUFormulaᵢ] at hpm
      rw [substᵢ_all hq.isUFormulaᵢ] at hpwm hpwm' ⊢
      rw [substᵢ_all hq.isUFormulaᵢ]
      exact hD.all_congr (by simpa using hq.subst hw.qVec) (by simpa using hq.subst hw'.qVec) hsm
        (under q hq hpm (by simpa [hq.isUFormulaᵢ] using hpc) (by simp)) hpwm hpwm'
    · rw [depthᵢ_exs hq.isUFormulaᵢ] at hpm
      rw [substᵢ_exs hq.isUFormulaᵢ] at hpwm hpwm' ⊢
      rw [substᵢ_exs hq.isUFormulaᵢ]
      exact hD.exs_congr (by simpa using hq.subst hw.qVec) (by simpa using hq.subst hw'.qVec) hsm
        (under q hq hpm (by simpa [hq.isUFormulaᵢ] using hpc) (by simp)) hpwm hpwm'

omit hD H in
private lemma exists_eqSet (n w w' : V) :
    ∃ t : V, ∀ x, x ∈ t ↔ ∃ i < n, x = w.[i] ^= w'.[i] ∨ x = w'.[i] ^= w.[i] := by
  obtain ⟨t, ht, -⟩ := sigma₁_replacement (f := fun i ↦ w.[i] ^= w'.[i]) (by definability) (under n)
  obtain ⟨t', ht', -⟩ := sigma₁_replacement (f := fun i ↦ w'.[i] ^= w.[i]) (by definability)
    (under n)
  use t ∪ t'
  intro x
  simp only [mem_cup_iff, ht, ht', mem_under_iff]
  grind

/-- Replacing equal terms in a coded formula without free variables. -/
theorem substᵢ_congr (hsm : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ m) (hpm : depthᵢ ℒₒᵣ p ≤ m)
    (hw : IsSemitermVec ℒₒᵣ n 0 w) (hw' : IsSemitermVec ℒₒᵣ n 0 w')
    (h : ∀ i < n, D s (w.[i] ^= w'.[i])) (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hpc : shiftᵢ ℒₒᵣ p = p) (d : D s (substᵢ ℒₒᵣ w p)) : D s (substᵢ ℒₒᵣ w' p) := by
  obtain ⟨t, ht⟩ := exists_eqSet n w w'
  have hs := hD.isFormulaSetᵢ d
  have hts : ∀ x ∈ t, D s x := by
    intro x hx
    obtain ⟨i, hi, rfl | rfl⟩ := (ht x).mp hx
    · exact h i hi
    · exact (H hs hsm).eq_symm (h i hi)
  have htm : ∀ x ∈ t, depthᵢ ℒₒᵣ x ≤ m := by
    intro x hx
    obtain ⟨i, hi, rfl | rfl⟩ := (ht x).mp hx <;>
      simp [(hw.nth hi).isUTerm, (hw'.nth hi).isUTerm]
  have hpwm : depthᵢ ℒₒᵣ (substᵢ ℒₒᵣ w p) ≤ m := by rwa [depthᵢ_substᵢ hp hw]
  have hpwm' : depthᵢ ℒₒᵣ (substᵢ ℒₒᵣ w' p) ≤ m := by rwa [depthᵢ_substᵢ hp hw']
  have d' : D (insert (substᵢ ℒₒᵣ w p) t) (substᵢ ℒₒᵣ w' p) := by
    have hi : ∀ i < n, w.[i] ^= w'.[i] ∈ t ∧ w'.[i] ^= w.[i] ∈ t := fun i hi ↦
      ⟨(ht _).mpr ⟨i, hi, .inl rfl⟩, (ht _).mpr ⟨i, hi, .inr rfl⟩⟩
    obtain rfl := hw.lh
    exact substᵢ_congr_aux hD H p w w' t hp hpm hpc hw'.lh.symm hw hw'
      (fun x hx ↦ hD.isFormulaᵢ (hts x hx)) htm (fun i h ↦ (hi i h).1) fun i h ↦ (hi i h).2
  apply hD.cut_set hs hsm (by simpa [hpwm] using htm) hpwm' _ d'
  intro x hx
  rcases mem_bitInsert_iff.mp hx with rfl | hx
  · exact d
  · exact hts x hx

end IsDerivabilityᵢ

/-- Replacing equal terms in a coded formula without free variables. -/
theorem FefermanDerivableᵢ.substᵢ_congr {τ : 𝚺ᴬ₁.Semisentence 1}
    (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
    (hw : IsSemitermVec ℒₒᵣ n 0 w) (hw' : IsSemitermVec ℒₒᵣ n 0 w')
    (h : ∀ i < n, FefermanDerivableᵢ τ.val s (w.[i] ^= w'.[i])) (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hpc : shiftᵢ ℒₒᵣ p = p) (d : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ w p)) :
    FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ w' p) :=
  (isDerivabilityᵢ τ (s + p)).substᵢ_congr (fun hs _ ↦ isHeytingTheoryᵢ H hs)
    (fun x hx ↦ (depthᵢ_le_self x).trans <| (lt_of_mem hx).le.trans le_self_add)
    ((depthᵢ_le_self p).trans le_add_self) hw hw' h hp hpc d

end FFL.FirstOrder.Arithmetic.Bootstrapping
