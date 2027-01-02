module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FefermanDerivability

/-!
# Equality in coded derivations of intuitionistic arithmetic

Equal terms can be replaced in every coded formula without free variables, standard or not.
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

lemma fefermanDerivableAtᵢ_eq_iff {τ : ArithmeticSemisentence 1} :
    FefermanDerivableAtᵢ τ s (“x y. x = y” : ArithmeticSemisentence 2)ⁱ ![t, u] ↔
      FefermanDerivableᵢ τ s (t ^= u) := by
  rw [FefermanDerivableAtᵢ, quote_eq, substᵢ_qqEQ (by simp) (by simp)]
  simp [Matrix.vecHead, Matrix.vecTail]

lemma fefermanDerivableAtᵢ_lt_iff {τ : ArithmeticSemisentence 1} :
    FefermanDerivableAtᵢ τ s (“x y. x < y” : ArithmeticSemisentence 2)ⁱ ![t, u] ↔
      FefermanDerivableᵢ τ s (t ^< u) := by
  rw [FefermanDerivableAtᵢ, quote_lt, substᵢ_qqLT (by simp) (by simp)]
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

variable {τ : ArithmeticSemisentence 1}

lemma fefermanDerivableAtᵢ_add_iff :
    FefermanDerivableAtᵢ τ s (“z x y. z = x + y” : ArithmeticSemisentence 3)ⁱ ![v, t, u] ↔
      FefermanDerivableᵢ τ s (v ^= t ^+ u) := by
  rw [FefermanDerivableAtᵢ, quote_add, substᵢ_qqEQ (by simp) (by simp [qqAdd]), qqAdd,
    termSubst_func (by simp) (by simp)]
  simp [qqAdd, Matrix.vecHead, Matrix.vecTail]

lemma fefermanDerivableAtᵢ_mul_iff :
    FefermanDerivableAtᵢ τ s (“z x y. z = x * y” : ArithmeticSemisentence 3)ⁱ ![v, t, u] ↔
      FefermanDerivableᵢ τ s (v ^= t ^* u) := by
  rw [FefermanDerivableAtᵢ, quote_mul, substᵢ_qqEQ (by simp) (by simp [qqMul]), qqMul,
    termSubst_func (by simp) (by simp)]
  simp [qqMul, Matrix.vecHead, Matrix.vecTail]

end

/-! ### Equality -/

namespace FefermanDerivableᵢ

variable {τ : 𝚺ᴬ₁.Semisentence 1}
  (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

lemma eq_refl (hs : IsFormulaSetᵢ ℒₒᵣ s) (ht : IsTerm ℒₒᵣ t) :
    FefermanDerivableᵢ τ.val s (t ^= t) := by
  apply fefermanDerivableAtᵢ_eq_iff.mp
  exact FefermanDerivableAtᵢ.of_models₀ H (t := ![t]) ![0, 0] hs (by simp [ht]) (by simp)
    fun M _ _ v ↦ by simp

lemma eq_symm (h : FefermanDerivableᵢ τ.val s (t ^= u)) : FefermanDerivableᵢ τ.val s (u ^= t) := by
  have ht : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ u := by simpa using h.isFormulaᵢ
  apply fefermanDerivableAtᵢ_eq_iff.mp
  exact FefermanDerivableAtᵢ.of_models₁ H (t := ![t, u]) ![0, 1] ![1, 0]
    (by simp [Fin.forall_fin_succ, ht]) (by simp) (fun M _ _ v ↦ by simpa using Eq.symm)
    (fefermanDerivableAtᵢ_eq_iff.mpr h)

lemma eq_trans (h₁ : FefermanDerivableᵢ τ.val s (t ^= u))
    (h₂ : FefermanDerivableᵢ τ.val s (u ^= v)) : FefermanDerivableᵢ τ.val s (t ^= v) := by
  have h₁' : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ u := by simpa using h₁.isFormulaᵢ
  have h₂' : IsTerm ℒₒᵣ u ∧ IsTerm ℒₒᵣ v := by simpa using h₂.isFormulaᵢ
  apply fefermanDerivableAtᵢ_eq_iff.mp
  exact FefermanDerivableAtᵢ.of_models₂ H (t := ![t, u, v]) ![0, 1] ![1, 2] ![0, 2]
    (by simp [Fin.forall_fin_succ, h₁', h₂']) (by simp)
    (fun M _ _ v ↦ by simpa using Eq.trans)
    (fefermanDerivableAtᵢ_eq_iff.mpr h₁) (fefermanDerivableAtᵢ_eq_iff.mpr h₂)

lemma lt_congr (h₁ : FefermanDerivableᵢ τ.val s (t ^= t'))
    (h₂ : FefermanDerivableᵢ τ.val s (u ^= u'))
    (h : FefermanDerivableᵢ τ.val s (t ^< u)) : FefermanDerivableᵢ τ.val s (t' ^< u') := by
  have h₁' : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ t' := by simpa using h₁.isFormulaᵢ
  have h₂' : IsTerm ℒₒᵣ u ∧ IsTerm ℒₒᵣ u' := by simpa using h₂.isFormulaᵢ
  apply fefermanDerivableAtᵢ_lt_iff.mp
  have h₃ := FefermanDerivableAtᵢ.of_models₂ H (t := ![t, t', u]) ![0, 1] ![0, 2] ![1, 2]
    (ψ := “x y. x < y”) (by simp [Fin.forall_fin_succ, h₁', h₂']) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h')
    (fefermanDerivableAtᵢ_eq_iff.mpr h₁) (fefermanDerivableAtᵢ_lt_iff.mpr h)
  exact FefermanDerivableAtᵢ.of_models₂ H (t := ![t', u, u']) ![1, 2] ![0, 1] ![0, 2]
    (by simp [Fin.forall_fin_succ, h₁', h₂']) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h') (fefermanDerivableAtᵢ_eq_iff.mpr h₂) h₃

lemma add_congr (h₁ : FefermanDerivableᵢ τ.val s (t ^= t'))
    (h₂ : FefermanDerivableᵢ τ.val s (u ^= u')) :
    FefermanDerivableᵢ τ.val s (t ^+ u ^= t' ^+ u') := by
  have h₁' : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ t' := by simpa using h₁.isFormulaᵢ
  have h₂' : IsTerm ℒₒᵣ u ∧ IsTerm ℒₒᵣ u' := by simpa using h₂.isFormulaᵢ
  have hz : IsTerm ℒₒᵣ (t ^+ u) := by simp [qqAdd, h₁', h₂']
  have h := fefermanDerivableAtᵢ_add_iff.mpr (eq_refl H h₁.isFormulaSetᵢ hz)
  apply fefermanDerivableAtᵢ_add_iff.mp
  have h₃ := FefermanDerivableAtᵢ.of_models₂ H (t := ![t ^+ u, t, t', u]) ![1, 2] ![0, 1, 3]
    ![0, 2, 3] (ψ := “z x y. z = x + y”) (by simp [Fin.forall_fin_succ, h₁', h₂', hz]) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h') (fefermanDerivableAtᵢ_eq_iff.mpr h₁) h
  exact FefermanDerivableAtᵢ.of_models₂ H (t := ![t ^+ u, t', u, u']) ![2, 3] ![0, 1, 2]
    ![0, 1, 3] (by simp [Fin.forall_fin_succ, h₁', h₂', hz]) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h') (fefermanDerivableAtᵢ_eq_iff.mpr h₂) h₃

lemma mul_congr (h₁ : FefermanDerivableᵢ τ.val s (t ^= t'))
    (h₂ : FefermanDerivableᵢ τ.val s (u ^= u')) :
    FefermanDerivableᵢ τ.val s (t ^* u ^= t' ^* u') := by
  have h₁' : IsTerm ℒₒᵣ t ∧ IsTerm ℒₒᵣ t' := by simpa using h₁.isFormulaᵢ
  have h₂' : IsTerm ℒₒᵣ u ∧ IsTerm ℒₒᵣ u' := by simpa using h₂.isFormulaᵢ
  have hz : IsTerm ℒₒᵣ (t ^* u) := by simp [qqMul, h₁', h₂']
  have h := fefermanDerivableAtᵢ_mul_iff.mpr (eq_refl H h₁.isFormulaSetᵢ hz)
  apply fefermanDerivableAtᵢ_mul_iff.mp
  have h₃ := FefermanDerivableAtᵢ.of_models₂ H (t := ![t ^* u, t, t', u]) ![1, 2] ![0, 1, 3]
    ![0, 2, 3] (ψ := “z x y. z = x * y”) (by simp [Fin.forall_fin_succ, h₁', h₂', hz]) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h') (fefermanDerivableAtᵢ_eq_iff.mpr h₁) h
  exact FefermanDerivableAtᵢ.of_models₂ H (t := ![t ^* u, t', u, u']) ![2, 3] ![0, 1, 2]
    ![0, 1, 3] (by simp [Fin.forall_fin_succ, h₁', h₂', hz]) (by simp)
    (fun M _ _ v ↦ by simpa using fun h h' ↦ h ▸ h') (fefermanDerivableAtᵢ_eq_iff.mpr h₂) h₃

lemma termSubst_congr (hs : IsFormulaSetᵢ ℒₒᵣ s) (hw : IsSemitermVec ℒₒᵣ n 0 w)
    (hw' : IsSemitermVec ℒₒᵣ n 0 w') (h : ∀ i < n, FefermanDerivableᵢ τ.val s (w.[i] ^= w'.[i]))
    (ht : IsSemiterm ℒₒᵣ n t) :
    FefermanDerivableᵢ τ.val s (termSubst ℒₒᵣ w t ^= termSubst ℒₒᵣ w' t) := by
  induction ht using isSemiterm_arithmetic_induction with
  | definable => definability
  | bvar z hz => simpa using h z hz
  | fvar x => simpa using eq_refl H hs (by simp)
  | zero | one =>
    rw [numeral_substs hw, numeral_substs hw']
    exact eq_refl H hs (by simp)
  | add t u ht hu iht ihu =>
    simpa [termSubst_qqAdd, ht.isUTerm, hu.isUTerm] using add_congr H iht ihu
  | mul t u ht hu iht ihu =>
    simpa [termSubst_qqMul, ht.isUTerm, hu.isUTerm] using mul_congr H iht ihu

/-! ### Replacement in coded formulas -/

/-- A bound on the vectors used for the subformulas in `substᵢ_congr_aux`. -/
private noncomputable def congrBound (w w' : V) : V :=
  w + w' + (^&0 ∷ termShiftVec ℒₒᵣ (len w) w) + (^&0 ∷ termShiftVec ℒₒᵣ (len w') w')

omit H in
private lemma le_congrBound (w w' : V) :
    w ≤ congrBound w w' ∧ w' ≤ congrBound w w' ∧
      (^&0 ∷ termShiftVec ℒₒᵣ (len w) w) ≤ congrBound w w' ∧
      (^&0 ∷ termShiftVec ℒₒᵣ (len w') w') ≤ congrBound w w' :=
  ⟨le_trans le_self_add <| le_trans le_self_add le_self_add,
    le_trans le_add_self <| le_trans le_self_add le_self_add,
    le_trans le_add_self le_self_add, le_add_self⟩

omit H in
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

private lemma substᵢ_rel_congr {k R : V} (hs : IsFormulaSetᵢ ℒₒᵣ s) (hw : IsSemitermVec ℒₒᵣ n 0 w)
    (hw' : IsSemitermVec ℒₒᵣ n 0 w') (h : ∀ i < n, FefermanDerivableᵢ τ.val s (w.[i] ^= w'.[i]))
    (hp : IsSemiformulaᵢ ℒₒᵣ n (^rel k R v)) :
    FefermanDerivableᵢ τ.val (insert (substᵢ ℒₒᵣ w (^rel k R v)) s)
      (substᵢ ℒₒᵣ w' (^rel k R v)) := by
  obtain ⟨t, u, ht, hu, e⟩ := isSemiformulaᵢ_rel_cases hp
  have hst := hw.termSubst ht
  have hsu := hw.termSubst hu
  have et := termSubst_congr H hs hw hw' h ht
  have eu := termSubst_congr H hs hw hw' h hu
  rcases e with e | e
  · rw [e, substᵢ_qqEQ ht.isUTerm hu.isUTerm, substᵢ_qqEQ ht.isUTerm hu.isUTerm]
    have hf : IsFormulaᵢ ℒₒᵣ (termSubst ℒₒᵣ w t ^= termSubst ℒₒᵣ w u) := by simp [hst, hsu]
    exact eq_trans H (eq_symm H <| et.weakening_insert hf) <|
      eq_trans H (.initial (by simp [hst, hsu, hs]) (by simp)) (eu.weakening_insert hf)
  · rw [e, substᵢ_qqLT ht.isUTerm hu.isUTerm, substᵢ_qqLT ht.isUTerm hu.isUTerm]
    have hf : IsFormulaᵢ ℒₒᵣ (termSubst ℒₒᵣ w t ^< termSubst ℒₒᵣ w u) := by simp [hst, hsu]
    exact lt_congr H (et.weakening_insert hf) (eu.weakening_insert hf)
      (.initial (by simp [hst, hsu, hs]) (by simp))

private lemma substᵢ_congr_aux (p w w' s : V) :
    IsSemiformulaᵢ ℒₒᵣ (len w) p → shiftᵢ ℒₒᵣ p = p → len w = len w' →
    IsSemitermVec ℒₒᵣ (len w) 0 w → IsSemitermVec ℒₒᵣ (len w) 0 w' → IsFormulaSetᵢ ℒₒᵣ s →
    (∀ i < len w, w.[i] ^= w'.[i] ∈ s) → (∀ i < len w, w'.[i] ^= w.[i] ∈ s) →
    FefermanDerivableᵢ τ.val (insert (substᵢ ℒₒᵣ w p) s) (substᵢ ℒₒᵣ w' p) := by
  induction p, w, w', s using bounded_all_sigma1_order_induction₃' (V := V)
      (fy := fun _ w w' _ ↦ congrBound w w') (fz := fun _ w w' _ ↦ congrBound w w')
      (fw := fun _ _ _ s ↦ s + insert (^&0 ^= ^&0) (setShiftᵢ ℒₒᵣ s)) with
  | hfy => unfold congrBound; definability
  | hfz => unfold congrBound; definability
  | hfw => definability
  | definable => definability
  | ind p w w' s ih =>
    intro hp hpc hl hw hw' hs h h'
    obtain ⟨b, b', B, B'⟩ := le_congrBound w w'
    have same (q : V) (hq : IsSemiformulaᵢ ℒₒᵣ (len w) q) (hqc : shiftᵢ ℒₒᵣ q = q) (hlt : q < p) :
        FefermanDerivableᵢ τ.val (insert (substᵢ ℒₒᵣ w q) s) (substᵢ ℒₒᵣ w' q) :=
      ih q hlt w b w' b' s le_self_add hq hqc hl hw hw' hs h h'
    have swap (q : V) (hq : IsSemiformulaᵢ ℒₒᵣ (len w) q) (hqc : shiftᵢ ℒₒᵣ q = q) (hlt : q < p) :
        FefermanDerivableᵢ τ.val (insert (substᵢ ℒₒᵣ w' q) s) (substᵢ ℒₒᵣ w q) :=
      ih q hlt w' b' w b s le_self_add (hl ▸ hq) hqc hl.symm (hl ▸ hw') (hl ▸ hw) hs
        (hl ▸ h') (hl ▸ h)
    have under (q : V) (hq : IsSemiformulaᵢ ℒₒᵣ (len w + 1) q) (hqc : shiftᵢ ℒₒᵣ q = q)
        (hlt : q < p) {t : V} (ht : setShiftᵢ ℒₒᵣ s ⊆ t) (d : FefermanDerivableᵢ τ.val t
          (substᵢ ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ (len w) w) q)) :
        FefermanDerivableᵢ τ.val t (substᵢ ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ (len w) w') q) := by
      rw [← hl] at B'
      have e : len (^&0 ∷ termShiftVec ℒₒᵣ (len w) w) = len w + 1 := by simp [hw.isUTerm]
      have e' : len (^&0 ∷ termShiftVec ℒₒᵣ (len w) w') = len w + 1 := by simp [hw'.isUTerm]
      have d₁ := ih q hlt _ B _ B' (insert (^&0 ^= ^&0) (setShiftᵢ ℒₒᵣ s)) le_add_self
        (by rwa [e]) hqc (e.trans e'.symm)
        (by rw [e]; exact hw.termShiftVec.adjoin (by simp))
        (by rw [e]; exact hw'.termShiftVec.adjoin (by simp)) (by simp [hs])
        (by rw [e]; exact eq_shift hw hw' h) (by rw [e]; exact eq_shift hw' hw h')
      have hs' : IsFormulaSetᵢ ℒₒᵣ t := d.isFormulaSetᵢ
      apply (eq_refl H hs' (t := ^&0) (by simp)).cut
      apply d₁.cut_of_subset
      · intro x hx
        rcases mem_bitInsert_iff.mp hx with rfl | hx
        · simp
        · simp [ht hx]
      · exact d.weakening_insert (by simp)
    rcases IsSemiformulaᵢ.case_iff.mp hp with
      (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩ |
        ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact substᵢ_rel_congr H hs hw hw' (fun i hi ↦ .initial hs (h i hi)) hp
    · simpa using .initial (by simp [hs]) (by simp)
    · obtain ⟨hqc, hrc⟩ : shiftᵢ ℒₒᵣ q = q ∧ shiftᵢ ℒₒᵣ r = r := by
        simpa [hq.isUFormulaᵢ, hr.isUFormulaᵢ] using hpc
      rw [substᵢ_and hq.isUFormulaᵢ hr.isUFormulaᵢ, substᵢ_and hq.isUFormulaᵢ hr.isUFormulaᵢ]
      have d : FefermanDerivableᵢ τ.val
          (insert (substᵢ ℒₒᵣ w q ^⋏ substᵢ ℒₒᵣ w r) s) (substᵢ ℒₒᵣ w q ^⋏ substᵢ ℒₒᵣ w r) :=
        .initial (by simp [hq.subst hw, hr.subst hw, hs]) (by simp)
      exact .andRight ((same q hq hqc (by simp)).cut_of_subset (fun x hx ↦ by simp [hx]) d.and_left)
        ((same r hr hrc (by simp)).cut_of_subset (fun x hx ↦ by simp [hx]) d.and_right)
    · obtain ⟨hqc, hrc⟩ : shiftᵢ ℒₒᵣ q = q ∧ shiftᵢ ℒₒᵣ r = r := by
        simpa [hq.isUFormulaᵢ, hr.isUFormulaᵢ] using hpc
      rw [substᵢ_or hq.isUFormulaᵢ hr.isUFormulaᵢ, substᵢ_or hq.isUFormulaᵢ hr.isUFormulaᵢ]
      exact .orLeft ((same q hq hqc (by simp)).orRight₁ (hr.subst hw'))
        ((same r hr hrc (by simp)).orRight₂ (hq.subst hw'))
    · obtain ⟨hqc, hrc⟩ : shiftᵢ ℒₒᵣ q = q ∧ shiftᵢ ℒₒᵣ r = r := by
        simpa [hq.isUFormulaᵢ, hr.isUFormulaᵢ] using hpc
      rw [substᵢ_imp hq.isUFormulaᵢ hr.isUFormulaᵢ, substᵢ_imp hq.isUFormulaᵢ hr.isUFormulaᵢ]
      have hf : IsFormulaSetᵢ ℒₒᵣ
          (insert (substᵢ ℒₒᵣ w' q) (insert (substᵢ ℒₒᵣ w q ^🡒 substᵢ ℒₒᵣ w r) s)) := by
        simp [hq.subst hw, hr.subst hw, hq.subst hw', hs]
      apply impRight
      apply (same r hr hrc (by simp)).cut_of_subset (fun x hx ↦ by simp [hx])
      apply mp (p := substᵢ ℒₒᵣ w q) (.initial hf (by simp))
      exact (swap q hq hqc (by simp)).cut_of_subset (fun x hx ↦ by simp [hx])
        (.initial hf (by simp))
    · have hqc : shiftᵢ ℒₒᵣ q = q := by simpa [hq.isUFormulaᵢ] using hpc
      have hwq := hq.subst hw.qVec
      have hwq' := hq.subst hw'.qVec
      rw [zero_add] at hwq hwq'
      rw [substᵢ_all hq.isUFormulaᵢ, substᵢ_all hq.isUFormulaᵢ]
      apply allRight hwq'
      rw [freeᵢ_substᵢ_qVec hq hw', hqc, setShiftᵢ_insert, shiftᵢ_all hwq.isUFormulaᵢ]
      apply under q hq hqc (by simp) (fun x hx ↦ by simp [hx])
      have d : FefermanDerivableᵢ τ.val (insert (^∀ shiftᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) q))
          (setShiftᵢ ℒₒᵣ s)) (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) q)) :=
        specialize (.initial (by simp [hwq, hs]) (by simp)) (by simp)
      rwa [freeᵢ_substᵢ_qVec hq hw, hqc] at d
    · have hqc : shiftᵢ ℒₒᵣ q = q := by simpa [hq.isUFormulaᵢ] using hpc
      have hwq := hq.subst hw.qVec
      have hwq' := hq.subst hw'.qVec
      rw [zero_add] at hwq hwq'
      rw [substᵢ_exs hq.isUFormulaᵢ, substᵢ_exs hq.isUFormulaᵢ]
      apply exsLeft hwq
      rw [shiftᵢ_exs hwq'.isUFormulaᵢ]
      apply exsRight hwq'.shift (u := ^&0) (by simp)
      change FefermanDerivableᵢ τ.val _ (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w') q))
      have hf : IsFormulaᵢ ℒₒᵣ (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) q)) := hwq.free
      rw [freeᵢ_substᵢ_qVec hq hw, hqc] at hf ⊢
      rw [freeᵢ_substᵢ_qVec hq hw', hqc]
      exact under q hq hqc (by simp) (fun x hx ↦ by simp [hx])
        (.initial (by simp [hf, hs]) (by simp))

omit H in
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
theorem substᵢ_congr (hw : IsSemitermVec ℒₒᵣ n 0 w) (hw' : IsSemitermVec ℒₒᵣ n 0 w')
    (h : ∀ i < n, FefermanDerivableᵢ τ.val s (w.[i] ^= w'.[i])) (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hpc : shiftᵢ ℒₒᵣ p = p) (d : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ w p)) :
    FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ w' p) := by
  obtain ⟨t, ht⟩ := exists_eqSet n w w'
  have hs := d.isFormulaSetᵢ
  have hts : ∀ x ∈ t, FefermanDerivableᵢ τ.val s x := by
    intro x hx
    obtain ⟨i, hi, rfl | rfl⟩ := (ht x).mp hx
    · exact h i hi
    · exact eq_symm H (h i hi)
  have hl : len w = n := hw.lh
  have hl' : len w' = n := hw'.lh
  have d' : FefermanDerivableᵢ τ.val (insert (substᵢ ℒₒᵣ w p) t) (substᵢ ℒₒᵣ w' p) := by
    have hi : ∀ i < n, w.[i] ^= w'.[i] ∈ t ∧ w'.[i] ^= w.[i] ∈ t := fun i hi ↦
      ⟨(ht _).mpr ⟨i, hi, .inl rfl⟩, (ht _).mpr ⟨i, hi, .inr rfl⟩⟩
    subst hl
    exact substᵢ_congr_aux H p w w' t hp hpc hl'.symm hw hw' (fun x hx ↦ (hts x hx).isFormulaᵢ)
      (fun i h ↦ (hi i h).1) (fun i h ↦ (hi i h).2)
  apply cut_set hs _ d'
  intro x hx
  rcases mem_bitInsert_iff.mp hx with rfl | hx
  · exact d
  · exact hts x hx

end FefermanDerivableᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
