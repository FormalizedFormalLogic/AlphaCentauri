module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint
public import Foundation.FirstOrder.Incompleteness.Definability
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Coding
public import AlphaCentauri.ToFoundation.FirstOrder.Syntax
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-!
# $\Delta_1$ definability of `ssnums`

The code of `ssnums` is $\Delta_1$-definable.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.FirstOrder.Theory Bootstrapping Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


/-- `ssnumsConjunct i` is the code of the `i`-th conjunct of `ssnums`. -/
noncomputable def ssnumsConjunct (i : V) : V :=
  ^∃ (subst ℒₒᵣ ?[^#0, ^#1, numeral i] ⌜nthDef.val⌝ ^⋏
    subst ℒₒᵣ ?[^#0, ^#(i + 4)] ⌜numeralGraph.val⌝)

noncomputable def ssnumsConjunctGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y i.
    ∃ z₀, !qqBvarDef z₀ 0 ∧ ∃ z₁, !qqBvarDef z₁ 1 ∧ ∃ m, !numeralGraph m i ∧
    ∃ v₂, !adjoinDef v₂ m 0 ∧ ∃ v₁, !adjoinDef v₁ z₁ v₂ ∧ ∃ v₀, !adjoinDef v₀ z₀ v₁ ∧
    ∃ a, !(substsGraph ℒₒᵣ) a v₀ ↑(⌜nthDef.val⌝ : ℕ) ∧
    ∃ z₄, !qqBvarDef z₄ (i + 4) ∧ ∃ w₁, !adjoinDef w₁ z₄ 0 ∧ ∃ w₀, !adjoinDef w₀ z₀ w₁ ∧
    ∃ b, !(substsGraph ℒₒᵣ) b w₀ ↑(⌜numeralGraph.val⌝ : ℕ) ∧
    ∃ c, !qqAndDef c a b ∧ !qqExsDef y c”

instance ssnumsConjunct.defined :
    𝚺ᴬ₁-Function₁ (ssnumsConjunct : V → V) via ssnumsConjunctGraph := .mk fun v ↦ by
  simp [ssnumsConjunctGraph, ssnumsConjunct]

noncomputable def ssnumsConjuncts.blueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 0”
  succ := .mkSigma “y ih n. ∃ c, !ssnumsConjunctGraph c n ∧ !concatDef y ih c”

noncomputable def ssnumsConjuncts.construction : PR.Construction V ssnumsConjuncts.blueprint where
  zero := fun _ ↦ 0
  succ := fun _ n ih ↦ concat ih (ssnumsConjunct n)
  zero_defined := .mk fun v ↦ by simp [ssnumsConjuncts.blueprint]
  succ_defined := .mk fun v ↦ by simp [ssnumsConjuncts.blueprint]

/-- `ssnumsConjuncts k = ⟨ssnumsConjunct 0, …, ssnumsConjunct (k - 1)⟩`. -/
noncomputable def ssnumsConjuncts (k : V) : V := ssnumsConjuncts.construction.result ![] k

@[simp]
lemma ssnumsConjuncts_zero : ssnumsConjuncts (0 : V) = 0 := by
  simp [ssnumsConjuncts, ssnumsConjuncts.construction]

@[simp]
lemma ssnumsConjuncts_succ (k : V) :
    ssnumsConjuncts (k + 1) = concat (ssnumsConjuncts k) (ssnumsConjunct k) := by
  simp [ssnumsConjuncts, ssnumsConjuncts.construction]

noncomputable def ssnumsConjunctsGraph : 𝚺ᴬ₁.Semisentence 2 := ssnumsConjuncts.blueprint.resultDef

instance ssnumsConjuncts.defined :
    𝚺ᴬ₁-Function₁ (ssnumsConjuncts : V → V) via ssnumsConjunctsGraph := .mk fun v ↦ by
  simp [ssnumsConjuncts.construction.result_defined_iff, ssnumsConjunctsGraph]; rfl

instance ssnumsConjuncts.definable : 𝚺ᴬ₁-Function₁ (ssnumsConjuncts : V → V) :=
  ssnumsConjuncts.defined.to_definable

@[simp]
lemma len_ssnumsConjuncts (k : V) : len (ssnumsConjuncts k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [ih]

lemma nth_ssnumsConjuncts (k : V) : ∀ i < k, (ssnumsConjuncts k).[i] = ssnumsConjunct i := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with hlt | rfl
    · rw [ssnumsConjuncts_succ, concat_nth_lt _ _ (by simpa using hlt)]; exact ih i hlt
    · rw [ssnumsConjuncts_succ, concat_nth_len' _ _ (by simp)]

/-- `ssnumsCode k` is the code of `ssnums` with `k` parameters. -/
noncomputable def ssnumsCode (k : V) : V :=
  ^∃ (subst ℒₒᵣ ?[numeral k, ^#0] ⌜lenDef.val⌝ ^⋏
    ((^⋀ ssnumsConjuncts k) ^⋏ subst ℒₒᵣ ?[^#1, ^#0, ^#2] ⌜(substsGraph ℒₒᵣ).val⌝))

noncomputable def ssnumsCodeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y k.
    ∃ z₀, !qqBvarDef z₀ 0 ∧ ∃ z₁, !qqBvarDef z₁ 1 ∧ ∃ z₂, !qqBvarDef z₂ 2 ∧
    ∃ m, !numeralGraph m k ∧ ∃ v₁, !adjoinDef v₁ z₀ 0 ∧ ∃ v₀, !adjoinDef v₀ m v₁ ∧
    ∃ a, !(substsGraph ℒₒᵣ) a v₀ ↑(⌜lenDef.val⌝ : ℕ) ∧
    ∃ w₂, !adjoinDef w₂ z₂ 0 ∧ ∃ w₁, !adjoinDef w₁ z₀ w₂ ∧ ∃ w₀, !adjoinDef w₀ z₁ w₁ ∧
    ∃ b, !(substsGraph ℒₒᵣ) b w₀ ↑(⌜(substsGraph ℒₒᵣ).val⌝ : ℕ) ∧
    ∃ cs, !ssnumsConjunctsGraph cs k ∧ ∃ c, !qqConjGraph c cs ∧
    ∃ d, !qqAndDef d c b ∧ ∃ e, !qqAndDef e a d ∧ !qqExsDef y e”

instance ssnumsCode.defined : 𝚺ᴬ₁-Function₁ (ssnumsCode : V → V) via ssnumsCodeGraph :=
  .mk fun v ↦ by simp [ssnumsCodeGraph, ssnumsCode]

lemma isSemisentence_ssnumsConjunct {k i : V} (hi : i < k) :
    (ℒₒᵣ).IsSemisentence (k + 3) (ssnumsConjunct i) := by
  have h₃ : ((3 : ℕ) : V) = 2 + 1 := by norm_num
  rw [ssnumsConjunct, Language.IsSemisentence.exs_iff, Language.IsSemisentence.and_iff]
  constructor
  · apply (Language.IsSemisentence.quote (V := V) nthDef.val).subst
    · rw [h₃, IsSemitermVec.cons_iff]; simp
    · rw [h₃, termShiftVec_cons (by simp) (by simp)]; simp
  · apply (Language.IsSemisentence.quote (V := V) numeralGraph.val).subst
    · simpa [show k + 3 + 1 = k + 4 by rw [add_assoc]; norm_num] using add_lt_add_right hi 4
    · simp

lemma isSemisentence_ssnumsCode (k : V) : (ℒₒᵣ).IsSemisentence (k + 2) (ssnumsCode k) := by
  have h₃ : ((3 : ℕ) : V) = 2 + 1 := by norm_num
  rw [ssnumsCode, Language.IsSemisentence.exs_iff, Language.IsSemisentence.and_iff,
    Language.IsSemisentence.and_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply (Language.IsSemisentence.quote (V := V) lenDef.val).subst
    · simp
    · simp
  · apply Language.IsSemisentence.qqConj
    intro i hi
    rw [len_ssnumsConjuncts] at hi
    rw [nth_ssnumsConjuncts k i hi, show k + 2 + 1 = k + 3 by rw [add_assoc]; norm_num]
    exact isSemisentence_ssnumsConjunct hi
  · apply (Language.IsSemisentence.quote (V := V) (substsGraph ℒₒᵣ).val).subst
    · rw [h₃, IsSemitermVec.cons_iff]
      simpa using lt_add_of_le_of_pos (le_add_self : (2 : V) ≤ k + 2) one_pos
    · rw [h₃, termShiftVec_cons (by simp) (by simp)]; simp

lemma ssnumsCode_quote (k : ℕ) : ssnumsCode (k : V) = ⌜(ssnums (k := k)).val⌝ := by
  unfold ssnums
  rw [Bounding.HierarchySymbol.Semiformula.val_mkSigma, Sentence.quote_ex, Sentence.quote_and,
    Sentence.quote_and, Semisentence.quote_substs, Semisentence.quote_substs,
    Semisentence.quote_conj]
  have hc : (matrixToVec fun i : Fin k ↦ (⌜(∃¹ ((nthDef.val : ArithmeticSemisentence 3) ⇜
      ![#0, #1, ↑(i : ℕ)] ⋏ (numeralGraph.val : ArithmeticSemisentence 2) ⇜
        ![#0, #i.succ.succ.succ.succ]) : ArithmeticSemisentence (k + 2 + 1))⌝ : V)) =
      ssnumsConjuncts (k : V) := by
    symm
    rw [eq_matrixToVec_iff]
    constructor
    · simp
    · intro i
      rw [nth_ssnumsConjuncts _ _ (by simp), Sentence.quote_ex, Sentence.quote_and,
        Semisentence.quote_substs, Semisentence.quote_substs]
      simp only [matrixToVec_succ, matrixToVec_nil, Matrix.vecHead, Matrix.vecTail,
        Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_succ, Semiterm.empty_quote_bvar,
        Semiterm.empty_quote_numeral, Fin.val_succ, ssnumsConjunct]
      have h : ((i : ℕ) : V) + 1 + 1 + 1 + 1 = (i : ℕ) + 4 := by
        grind
      simp [h]
  rw [hc]
  simp only [matrixToVec_succ, matrixToVec_nil, Matrix.vecHead, Matrix.vecTail, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Semiterm.empty_quote_bvar,
    Semiterm.empty_quote_numeral, ssnumsCode]
  simp [Nat.mod_eq_of_lt (show 2 < k + 2 + 1 by omega)]


end FFL.FirstOrder.Arithmetic
