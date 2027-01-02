module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DerivabilityCondition.EquationalTheory
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.NumeralInstance

/-!
# Provability of numeral instances

Inside a model of `𝗜𝚺₁`, the derivability conditions for the provability of the numeral instance of
a coded formula, and the formula which expresses this provability.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Values of terms -/

section

variable {n m t u x y z : V}

private lemma numeralInstanceTerm_eq_of_le (ht : IsUTerm ℒₒᵣ t) (hn : termBV ℒₒᵣ t ≤ n)
    (hm : t ≤ m) : numeralInstanceTerm y z t = termSubst ℒₒᵣ (numeralVec n y)
      (termFvSubst ℒₒᵣ (numeralVec m z) t) :=
  numeralInstanceTerm_eq ⟨ht, hn⟩ fun x hx ↦ lt_of_lt_of_le (lt_of_mem_termFreeVariables ht x hx) hm

private lemma isUTerm_termFvSubst_numeralVec (ht : IsUTerm ℒₒᵣ t) :
    IsUTerm ℒₒᵣ (termFvSubst ℒₒᵣ (numeralVec m z) t) :=
  (ht.isSemiterm.termFvSubst (by simp)).isUTerm

private lemma exists_bounds (x t u : V) : ∃ n m : V,
    (termBV ℒₒᵣ x ≤ n ∧ termBV ℒₒᵣ t ≤ n ∧ termBV ℒₒᵣ u ≤ n) ∧ x ≤ m ∧ t ≤ m ∧ u ≤ m :=
  ⟨termBV ℒₒᵣ x + termBV ℒₒᵣ t + termBV ℒₒᵣ u, x + t + u,
    ⟨le_trans le_self_add le_self_add, le_trans le_add_self le_self_add, le_add_self⟩,
    le_trans le_self_add le_self_add, le_trans le_add_self le_self_add, le_add_self⟩

variable (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u)

include ht hu

@[simp]
lemma numeralInstanceTerm_qqAdd :
    numeralInstanceTerm y z (t ^+ u) = numeralInstanceTerm y z t ^+ numeralInstanceTerm y z u := by
  obtain ⟨n, m, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := exists_bounds (t ^+ u) t u
  rw [numeralInstanceTerm_eq_of_le (by simp [qqAdd, ht, hu]) h₁ h₄,
    numeralInstanceTerm_eq_of_le ht h₂ h₅, numeralInstanceTerm_eq_of_le hu h₃ h₆,
    termFvSubst_qqAdd ht hu, termSubst_qqAdd (isUTerm_termFvSubst_numeralVec ht)
      (isUTerm_termFvSubst_numeralVec hu)]

@[simp]
lemma numeralInstanceTerm_qqMul :
    numeralInstanceTerm y z (t ^* u) = numeralInstanceTerm y z t ^* numeralInstanceTerm y z u := by
  obtain ⟨n, m, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := exists_bounds (t ^* u) t u
  rw [numeralInstanceTerm_eq_of_le (by simp [qqMul, ht, hu]) h₁ h₄,
    numeralInstanceTerm_eq_of_le ht h₂ h₅, numeralInstanceTerm_eq_of_le hu h₃ h₆,
    termFvSubst_qqMul ht hu, termSubst_qqMul (isUTerm_termFvSubst_numeralVec ht)
      (isUTerm_termFvSubst_numeralVec hu)]

@[simp]
lemma termValueAt_qqAdd :
    termValueAt y z (t ^+ u) = termValueAt y z t + termValueAt y z u := by
  simp [termValueAt, ht, hu, termVal_add (isTerm_numeralInstanceTerm ht).isUTerm
    (isTerm_numeralInstanceTerm hu).isUTerm]

@[simp]
lemma termValueAt_qqMul :
    termValueAt y z (t ^* u) = termValueAt y z t * termValueAt y z u := by
  simp [termValueAt, ht, hu, termVal_mul (isTerm_numeralInstanceTerm ht).isUTerm
    (isTerm_numeralInstanceTerm hu).isUTerm]

end

/-! ### Instances of formulas -/

section

variable {n m p q s t u w y y' z : V} {τ : 𝚺ᴬ₁.Semisentence 1}
  (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

private lemma exists_boundsᵢ (p t u : V) : ∃ n m : V,
    (bvᵢ ℒₒᵣ p ≤ n ∧ termBV ℒₒᵣ t ≤ n ∧ termBV ℒₒᵣ u ≤ n) ∧ p ≤ m ∧ t ≤ m ∧ u ≤ m :=
  ⟨bvᵢ ℒₒᵣ p + termBV ℒₒᵣ t + termBV ℒₒᵣ u, p + t + u,
    ⟨le_trans le_self_add le_self_add, le_trans le_add_self le_self_add, le_add_self⟩,
    le_trans le_self_add le_self_add, le_trans le_add_self le_self_add, le_add_self⟩

private lemma numeralInstanceᵢ_eq_of_le (hp : IsUFormulaᵢ ℒₒᵣ p) (hn : bvᵢ ℒₒᵣ p ≤ n)
    (hm : p ≤ m) : numeralInstanceᵢ y z p = substᵢ ℒₒᵣ (numeralVec n y)
      (fvSubstᵢ ℒₒᵣ (numeralVec m z) p) :=
  numeralInstanceᵢ_eq ⟨hp, hn⟩ fun x hx ↦ lt_of_lt_of_le (lt_of_mem_freeVariablesᵢ hp x hx) hm

@[simp]
lemma numeralInstanceᵢ_qqEQ (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    numeralInstanceᵢ y z (t ^= u) = numeralInstanceTerm y z t ^= numeralInstanceTerm y z u := by
  obtain ⟨n, m, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := exists_boundsᵢ (t ^= u) t u
  rw [numeralInstanceᵢ_eq_of_le (by simp [qqEQ, ht, hu]) h₁ h₄,
    numeralInstanceTerm_eq_of_le ht h₂ h₅, numeralInstanceTerm_eq_of_le hu h₃ h₆,
    fvSubstᵢ_qqEQ ht hu, substᵢ_qqEQ (isUTerm_termFvSubst_numeralVec ht)
      (isUTerm_termFvSubst_numeralVec hu)]

@[simp]
lemma numeralInstanceᵢ_qqLT (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    numeralInstanceᵢ y z (t ^< u) = numeralInstanceTerm y z t ^< numeralInstanceTerm y z u := by
  obtain ⟨n, m, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := exists_boundsᵢ (t ^< u) t u
  rw [numeralInstanceᵢ_eq_of_le (by simp [qqLT, ht, hu]) h₁ h₄,
    numeralInstanceTerm_eq_of_le ht h₂ h₅, numeralInstanceTerm_eq_of_le hu h₃ h₆,
    fvSubstᵢ_qqLT ht hu, substᵢ_qqLT (isUTerm_termFvSubst_numeralVec ht)
      (isUTerm_termFvSubst_numeralVec hu)]

include H

/-- The instance of a term is provably equal to the numeral of its value. -/
lemma numeralInstanceTerm_eq_termValueAt (ht : IsUTerm ℒₒᵣ t) :
    FefermanDerivableᵢ τ.val ∅
      (numeralInstanceTerm y z t ^= Arithmetic.numeral (termValueAt y z t)) := by
  have hs : IsFormulaSetᵢ ℒₒᵣ (∅ : V) := by simp
  replace ht := ht.isSemiterm
  generalize termBV ℒₒᵣ t = n at ht
  induction ht using isSemiterm_arithmetic_induction with
  | definable => simp only [numeralInstanceTerm]; definability
  | bvar i hi => simpa using FefermanDerivableᵢ.eq_refl H hs (by simp)
  | fvar x => simpa using FefermanDerivableᵢ.eq_refl H hs (by simp)
  | zero =>
    rw [numeralInstanceTerm_numeral, termValueAt_numeral]
    exact FefermanDerivableᵢ.eq_refl H hs (by simp)
  | one =>
    rw [numeralInstanceTerm_numeral, termValueAt_numeral]
    exact FefermanDerivableᵢ.eq_refl H hs (by simp)
  | add t u ht hu iht ihu =>
    rw [numeralInstanceTerm_qqAdd ht.isUTerm hu.isUTerm, termValueAt_qqAdd ht.isUTerm hu.isUTerm]
    apply FefermanDerivableᵢ.eq_trans H (FefermanDerivableᵢ.add_congr H iht ihu)
    apply FefermanDerivableᵢ.eq_symm H
    apply fefermanDerivableAtᵢ_add_iff.mp
    exact FefermanDerivableAtᵢ.of_models_sigma1 H hs (φ := “z x y. z = x + y”) (by simp)
      (v := ![termValueAt y z t + termValueAt y z u, termValueAt y z t, termValueAt y z u])
      (by simp)
  | mul t u ht hu iht ihu =>
    rw [numeralInstanceTerm_qqMul ht.isUTerm hu.isUTerm, termValueAt_qqMul ht.isUTerm hu.isUTerm]
    apply FefermanDerivableᵢ.eq_trans H (FefermanDerivableᵢ.mul_congr H iht ihu)
    apply FefermanDerivableᵢ.eq_symm H
    apply fefermanDerivableAtᵢ_mul_iff.mp
    exact FefermanDerivableAtᵢ.of_models_sigma1 H hs (φ := “z x y. z = x * y”) (by simp)
      (v := ![termValueAt y z t * termValueAt y z u, termValueAt y z t, termValueAt y z u])
      (by simp)

namespace FefermanProvableᵢ

omit H in
/-- The provability of numeral instances is closed under derivability. -/
lemma numeralInstanceᵢ_of_derivable (h : FefermanDerivableᵢ τ.val s p)
    (hs : ∀ q ∈ s, FefermanProvableᵢ τ.val (numeralInstanceᵢ y z q)) :
    FefermanProvableᵢ τ.val (numeralInstanceᵢ y z p) := by
  have hm {q : V} (hq : IsFormulaᵢ ℒₒᵣ q) (hqm : q ≤ s + p) :
      numeralInstanceᵢ y z q = fvSubstᵢ ℒₒᵣ (numeralVec (s + p) z) q :=
    numeralInstanceᵢ_eq_fvSubstᵢ hq fun x hx ↦
      lt_of_lt_of_le (lt_of_mem_freeVariablesᵢ hq.isUFormulaᵢ x hx) hqm
  rw [hm h.isFormulaᵢ le_add_self]
  apply fefermanDerivableᵢ_empty_iff.mp
  apply FefermanDerivableᵢ.cut_set (by simp) _ (h.fvSubst (by simp))
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_fvSubstImageᵢ_iff.mp hx
  apply fefermanDerivableᵢ_empty_iff.mpr
  rw [← hm (h.isFormulaSetᵢ q hq) (le_trans (lt_of_mem hq).le le_self_add)]
  exact hs q hq

lemma numeralInstanceᵢ_qqEQ (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u)
    (h : termValueAt y z t = termValueAt y z u) :
    FefermanProvableᵢ τ.val (numeralInstanceᵢ y z (t ^= u)) := by
  rw [Bootstrapping.numeralInstanceᵢ_qqEQ ht hu]
  apply fefermanDerivableᵢ_empty_iff.mp
  apply FefermanDerivableᵢ.eq_trans H (numeralInstanceTerm_eq_termValueAt H ht)
  rw [h]
  exact FefermanDerivableᵢ.eq_symm H (numeralInstanceTerm_eq_termValueAt H hu)

lemma numeralInstanceᵢ_qqLT (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u)
    (h : termValueAt y z t < termValueAt y z u) :
    FefermanProvableᵢ τ.val (numeralInstanceᵢ y z (t ^< u)) := by
  rw [Bootstrapping.numeralInstanceᵢ_qqLT ht hu]
  apply fefermanDerivableᵢ_empty_iff.mp
  apply FefermanDerivableᵢ.lt_congr H
    (FefermanDerivableᵢ.eq_symm H (numeralInstanceTerm_eq_termValueAt H ht))
    (FefermanDerivableᵢ.eq_symm H (numeralInstanceTerm_eq_termValueAt H hu))
  apply fefermanDerivableAtᵢ_lt_iff.mp
  exact FefermanDerivableAtᵢ.of_models_sigma1 H (by simp) (φ := “x y. x < y”) (by simp)
    (v := ![termValueAt y z t, termValueAt y z u]) (by simpa using h)

/-- Substituting terms agrees with changing the values of the bound variables. -/
lemma numeralInstanceᵢ_substᵢ_iff (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hw : IsSemitermVec ℒₒᵣ n m w)
    (h : ∀ i < n, polyNth y' i = termValueAt y z w.[i]) :
    FefermanProvableᵢ τ.val (numeralInstanceᵢ y z (substᵢ ℒₒᵣ w p)) ↔
      FefermanProvableᵢ τ.val (numeralInstanceᵢ y' z p) := by
  obtain ⟨w', p', hw', e, hp', hc, e₁, e₂⟩ := numeralInstanceᵢ_substᵢ (y := y) (z := z) hp hw
  have heq : ∀ i < n, FefermanDerivableᵢ τ.val ∅ (w'.[i] ^= (numeralVec n y').[i]) := by
    intro i hi
    rw [e i hi, nth_numeralVec _ hi, h i hi]
    exact numeralInstanceTerm_eq_termValueAt H (hw.nth hi).isUTerm
  have hn := isSemitermVec_numeralVec n y' 0
  rw [e₁, e₂, ← fefermanDerivableᵢ_empty_iff, ← fefermanDerivableᵢ_empty_iff]
  constructor
  · exact FefermanDerivableᵢ.substᵢ_congr H hw' hn heq hp' hc
  · exact FefermanDerivableᵢ.substᵢ_congr H hn hw'
      (fun i hi ↦ FefermanDerivableᵢ.eq_symm H (heq i hi)) hp' hc

end FefermanProvableᵢ

end

/-! ### The formula -/

section

variable {j : ℕ}

/-- The formula with the variables `y`, `z`, `p` followed by parameters, saying that the numeral
instance of `p` at `y` and `z` satisfies `τ`. -/
noncomputable def atNumeralsᵢ (τ : ArithmeticSemisentence (j + 1)) :
    ArithmeticSemisentence (j + 3) :=
  ∃¹ (numeralInstanceᵢDef.val ⇜ ![#0, #1, #2, #3] ⋏
    τ ⇜ (#0 :> fun i : Fin j ↦ #i.succ.succ.succ.succ))

lemma models_atNumeralsᵢ_iff {τ : ArithmeticSemisentence (j + 1)} {v : Fin (j + 3) → V} :
    V ⊧/v (atNumeralsᵢ τ) ↔
      V ⊧/(numeralInstanceᵢ (v 0) (v 1) (v 2) :> fun i ↦ v i.succ.succ.succ) τ := by
  simp [atNumeralsᵢ, Semiformula.eval_substs, Function.comp_def, Matrix.comp_vecCons']

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
