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

variable {n m p q s t u w y y' z : V}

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

/-- `p` is an atomic formula that is true if the values of the variables are the entries of `y` and
`z`. -/
def IsTrueAtomᵢ (y z p : V) : Prop :=
  ∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧
    (p = t ^= u ∧ termValueAt y z t = termValueAt y z u ∨
      p = t ^< u ∧ termValueAt y z t < termValueAt y z u)

noncomputable def isTrueAtomᵢ : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y z p. ∃ t u, !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u ∧
    ∃ a b, !termValueAtDef a y z t ∧ !termValueAtDef b y z u ∧
      ((!qqEQDef p t u ∧ a = b) ∨ (!qqLTDef p t u ∧ a < b))”

instance IsTrueAtomᵢ.defined : 𝚺ᴬ₁-Relation₃[V] IsTrueAtomᵢ via isTrueAtomᵢ := .mk fun v ↦ by
  simp [isTrueAtomᵢ, IsTrueAtomᵢ, termValueAt.defined.iff]

/-- `q` is obtained from `p` by substituting terms for the bound variables, and the values of these
terms are the entries of `y'` if the values of the variables are the entries of `y` and `z`. -/
def IsSubstAtᵢ (y z y' p q : V) : Prop :=
  ∃ n m w, IsSemiformulaᵢ ℒₒᵣ n p ∧ IsSemitermVec ℒₒᵣ n m w ∧ q = substᵢ ℒₒᵣ w p ∧
    ∀ i < n, polyNth y' i = termValueAt y z w.[i]

noncomputable def isSubstAtᵢ : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y z y' p q. ∃ n m w, !(isSemiformulaᵢ ℒₒᵣ).sigma n p ∧ !(isSemitermVec ℒₒᵣ).sigma n m w ∧
    !(substᵢGraph ℒₒᵣ) q w p ∧ ∀ i < n, ∃ t, !nthDef t w i ∧ ∃ x, !polyNthDef x y' i ∧
      !termValueAtDef x y z t”

lemma models_isSubstAtᵢ_iff {v : Fin 5 → V} :
    V ⊧/v isSubstAtᵢ.val ↔ IsSubstAtᵢ (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [isSubstAtᵢ, IsSubstAtᵢ, termValueAt.defined.iff, polyNth.defined.iff]

end

namespace IsHeytingTheoryᵢ

variable {t u y z : V} {P : V → Prop} (H : IsHeytingTheoryᵢ P)

include H

/-- The instance of a term is provably equal to the numeral of its value. -/
lemma numeralInstanceTerm_eq_termValueAt (ht : IsUTerm ℒₒᵣ t) :
    P (numeralInstanceTerm y z t ^= Arithmetic.numeral (termValueAt y z t)) := by
  have : 𝚺ᴬ_[0 + 1]-Predicate P := H.definable
  replace ht := ht.isSemiterm
  generalize termBV ℒₒᵣ t = n at ht
  induction ht using isSemiterm_arithmetic_induction with
  | definable => simp only [numeralInstanceTerm]; definability
  | bvar i hi => simpa using H.eq_refl (by simp)
  | fvar x => simpa using H.eq_refl (by simp)
  | zero | one =>
    rw [numeralInstanceTerm_numeral, termValueAt_numeral]
    exact H.eq_refl (by simp)
  | add t u ht hu iht ihu =>
    rw [numeralInstanceTerm_qqAdd ht.isUTerm hu.isUTerm, termValueAt_qqAdd ht.isUTerm hu.isUTerm]
    apply H.eq_trans (H.add_congr iht ihu)
    apply H.eq_symm
    apply provableAtTermsᵢ_add_iff.mp
    exact H.of_models_sigma1 (φ := “z x y. z = x + y”) (by simp)
      (v := ![termValueAt y z t + termValueAt y z u, termValueAt y z t, termValueAt y z u])
      (by simp)
  | mul t u ht hu iht ihu =>
    rw [numeralInstanceTerm_qqMul ht.isUTerm hu.isUTerm, termValueAt_qqMul ht.isUTerm hu.isUTerm]
    apply H.eq_trans (H.mul_congr iht ihu)
    apply H.eq_symm
    apply provableAtTermsᵢ_mul_iff.mp
    exact H.of_models_sigma1 (φ := “z x y. z = x * y”) (by simp)
      (v := ![termValueAt y z t * termValueAt y z u, termValueAt y z t, termValueAt y z u])
      (by simp)

lemma numeralInstanceᵢ_of_isTrueAtomᵢ {p : V} (h : IsTrueAtomᵢ y z p) :
    P (numeralInstanceᵢ y z p) := by
  obtain ⟨t, u, ht, hu, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  · rw [numeralInstanceᵢ_qqEQ ht hu]
    apply H.eq_trans (H.numeralInstanceTerm_eq_termValueAt ht)
    rw [h]
    exact H.eq_symm (H.numeralInstanceTerm_eq_termValueAt hu)
  · rw [numeralInstanceᵢ_qqLT ht hu]
    apply H.lt_congr (H.eq_symm (H.numeralInstanceTerm_eq_termValueAt ht))
      (H.eq_symm (H.numeralInstanceTerm_eq_termValueAt hu))
    apply provableAtTermsᵢ_lt_iff.mp
    exact H.of_models_sigma1 (φ := “x y. x < y”) (by simp)
      (v := ![termValueAt y z t, termValueAt y z u]) (by simpa using h)

end IsHeytingTheoryᵢ

namespace IsDerivabilityᵢ

variable {k p q s t y y' z : V} {D : V → V → Prop} (hD : IsDerivabilityᵢ k D)

include hD

/-- The derivability of numeral instances is closed under derivability. -/
lemma numeralInstanceᵢ_of_derivable (hs : IsFormulaSetᵢ ℒₒᵣ s) (hsk : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ k)
    (htk : ∀ x ∈ t, depthᵢ ℒₒᵣ x ≤ k) (hpk : depthᵢ ℒₒᵣ p ≤ k) (h : D t p)
    (hts : ∀ q ∈ t, D s (numeralInstanceᵢ y z q)) : D s (numeralInstanceᵢ y z p) := by
  have ht := hD.isFormulaSetᵢ h
  have hp := hD.isFormulaᵢ h
  have hv : IsSemitermVec ℒₒᵣ (len (numeralVec (t + p) z)) 0 (numeralVec (t + p) z) := by simp
  have hm {q : V} (hq : IsFormulaᵢ ℒₒᵣ q) (hqm : q ≤ t + p) :
      numeralInstanceᵢ y z q = fvSubstᵢ ℒₒᵣ (numeralVec (t + p) z) q :=
    numeralInstanceᵢ_eq_fvSubstᵢ hq fun x hx ↦
      lt_of_lt_of_le (lt_of_mem_freeVariablesᵢ hq.isUFormulaᵢ x hx) hqm
  rw [hm hp le_add_self]
  apply hD.cut_set hs hsk _ (by rwa [depthᵢ_fvSubstᵢ hv hp]) _ (hD.fvSubst hv h)
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_fvSubstImageᵢ_iff.mp hx
    rw [depthᵢ_fvSubstᵢ hv (ht q hq)]
    exact htk q hq
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_fvSubstImageᵢ_iff.mp hx
    rw [← hm (ht q hq) (le_trans (lt_of_mem hq).le le_self_add)]
    exact hts q hq

/-- Substituting terms agrees with changing the values of the bound variables. -/
lemma numeralInstanceᵢ_iff_of_isSubstAtᵢ
    (H : ∀ {s}, IsFormulaSetᵢ ℒₒᵣ s → (∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ k) → IsHeytingTheoryᵢ (D s))
    (hs : IsFormulaSetᵢ ℒₒᵣ s) (hsk : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ k) (hpk : depthᵢ ℒₒᵣ p ≤ k)
    (h : IsSubstAtᵢ y z y' p q) :
    D s (numeralInstanceᵢ y z q) ↔ D s (numeralInstanceᵢ y' z p) := by
  obtain ⟨n, m, w, hp, hw, rfl, h⟩ := h
  obtain ⟨w', p', hw', e, hp', hc, e₁, e₂⟩ := numeralInstanceᵢ_substᵢ (y := y) (z := z) hp hw
  have heq : ∀ i < n, D s (w'.[i] ^= (numeralVec n y').[i]) := by
    intro i hi
    rw [e i hi, nth_numeralVec _ hi, h i hi]
    exact (H hs hsk).numeralInstanceTerm_eq_termValueAt (hw.nth hi).isUTerm
  have hn := isSemitermVec_numeralVec n y' 0
  have hpk' : depthᵢ ℒₒᵣ p' ≤ k := by
    rwa [← depthᵢ_substᵢ hp' hn, ← e₂, depthᵢ_numeralInstanceᵢ hp.isUFormulaᵢ]
  rw [e₁, e₂]
  constructor
  · exact hD.substᵢ_congr H hsk hpk' hw' hn heq hp' hc
  · exact hD.substᵢ_congr H hsk hpk' hn hw' (fun i hi ↦ (H hs hsk).eq_symm (heq i hi)) hp' hc

end IsDerivabilityᵢ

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
