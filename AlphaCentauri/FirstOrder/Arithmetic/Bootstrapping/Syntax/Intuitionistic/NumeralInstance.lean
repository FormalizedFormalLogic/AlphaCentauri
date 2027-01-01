module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FvSubst

/-!
# Numeral instances of coded formulas

Inside a model of `𝗜𝚺₁`, the sentence obtained from a coded formula by substituting numerals for its
bound and free variables. The values of the variables are given by two numbers that code lists by
a polynomial pairing, so that the code of a list of values of terms is the value of a term.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Lists coded by a polynomial -/

section

/-- The code of the list with head `x` and tail `y`; `0` is the empty list. -/
def polyCons (x y : V) : V := (x + y) * (x + y) + x + 1

noncomputable def polyHead (y : V) : V := (y - 1) - √(y - 1) * √(y - 1)

noncomputable def polyTail (y : V) : V := √(y - 1) - polyHead y

noncomputable def polyHeadDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “h y. ∃ n, !subDef n y 1 ∧ ∃ r, !sqrtDef r n ∧ !subDef h n (r * r)”

noncomputable def polyTailDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “t y. ∃ n, !subDef n y 1 ∧ ∃ r, !sqrtDef r n ∧ ∃ h, !polyHeadDef h y ∧ !subDef t r h”

instance polyHead.defined : 𝚺ᴬ₁-Function₁[V] polyHead via polyHeadDef := .mk fun v ↦ by
  simp [polyHeadDef, polyHead]

instance polyTail.defined : 𝚺ᴬ₁-Function₁[V] polyTail via polyTailDef := .mk fun v ↦ by
  simp [polyTailDef, polyTail, polyHead.defined.iff]

variable (x y : V)

private lemma sqrt_polyCons : √((x + y) * (x + y) + x) = x + y :=
  sqrt_eq_of_le_of_le le_self_add <| by
    rw [two_mul, add_assoc x]
    exact add_le_add le_rfl le_self_add

@[simp, grind =]
lemma polyHead_polyCons : polyHead (polyCons x y) = x := by
  simp [polyHead, polyCons, sqrt_polyCons]

@[simp, grind =]
lemma polyTail_polyCons : polyTail (polyCons x y) = y := by
  simp [polyTail, polyCons, polyHead, sqrt_polyCons]

@[simp]
lemma polyHead_zero : polyHead (0 : V) = 0 := by simp [polyHead]

@[simp]
lemma polyTail_zero : polyTail (0 : V) = 0 := by simp [polyTail]

end

/-! #### Entries -/

namespace PolyDrop

noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y x. y = x”
  succ := .mkSigma “y ih n x. !polyTailDef y ih”

noncomputable def construction : PR.Construction V blueprint where
  zero := fun v ↦ v 0
  succ := fun _ _ ih ↦ polyTail ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, polyTail.defined.iff]

end PolyDrop

/-- The list `y` without its first `i` entries. -/
noncomputable def polyDrop (y i : V) : V := PolyDrop.construction.result ![y] i

/-- The `i`-th entry of the list `y`, and `0` if there is none. -/
noncomputable def polyNth (y i : V) : V := polyHead (polyDrop y i)

noncomputable def polyDropDef : 𝚺ᴬ₁.Semisentence 3 :=
  PolyDrop.blueprint.resultDef.rew (Rew.subst ![#0, #2, #1])

noncomputable def polyNthDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “x y i. ∃ z, !polyDropDef z y i ∧ !polyHeadDef x z”

instance polyDrop.defined : 𝚺ᴬ₁-Function₂[V] polyDrop via polyDropDef := .mk fun v ↦ by
  simp [PolyDrop.construction.result_defined_iff, polyDropDef]; rfl

instance polyDrop.definable : 𝚺ᴬ₁-Function₂[V] polyDrop := polyDrop.defined.to_definable

instance polyNth.defined : 𝚺ᴬ₁-Function₂[V] polyNth via polyNthDef := .mk fun v ↦ by
  simp [polyNthDef, polyNth, polyHead.defined.iff, polyDrop.defined.iff]

instance polyNth.definable : 𝚺ᴬ₁-Function₂[V] polyNth := polyNth.defined.to_definable

instance polyNth.definable' (Γ m) : Γᴬ_[m + 1]-Function₂[V] polyNth :=
  polyNth.definable.of_sigmaOne

@[simp]
lemma polyDrop_zero (y : V) : polyDrop y 0 = y := by simp [polyDrop, PolyDrop.construction]

@[simp]
lemma polyDrop_succ (y i : V) : polyDrop y (i + 1) = polyTail (polyDrop y i) := by
  simp [polyDrop, PolyDrop.construction]

lemma polyDrop_polyCons_succ (x y i : V) : polyDrop (polyCons x y) (i + 1) = polyDrop y i := by
  induction i using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => rw [polyDrop_succ, polyDrop_zero, polyTail_polyCons, polyDrop_zero]
  | succ i ih => rw [polyDrop_succ, ih, polyDrop_succ]

@[simp, grind =]
lemma polyNth_polyCons_zero (x y : V) : polyNth (polyCons x y) 0 = x := by simp [polyNth]

@[simp, grind =]
lemma polyNth_polyCons_succ (x y i : V) : polyNth (polyCons x y) (i + 1) = polyNth y i := by
  rw [polyNth, polyDrop_polyCons_succ, polyNth]

/-! ### Vectors of numerals -/

namespace NumeralVec

noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “w y. w = 0”
  succ := .mkSigma “w ih i y. ∃ x, !polyNthDef x y i ∧ ∃ n, !numeralGraph n x ∧ !concatDef w ih n”

noncomputable def construction : PR.Construction V blueprint where
  zero := fun _ ↦ 0
  succ := fun v i ih ↦ concat ih (numeral (polyNth (v 0) i))
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, polyNth.defined.iff]

end NumeralVec

/-- The vector of the numerals of the first `k` entries of the list `y`. -/
noncomputable def numeralVec (k y : V) : V := NumeralVec.construction.result ![y] k

noncomputable def numeralVecDef : 𝚺ᴬ₁.Semisentence 3 :=
  NumeralVec.blueprint.resultDef

instance numeralVec.defined : 𝚺ᴬ₁-Function₂[V] numeralVec via numeralVecDef := .mk fun v ↦ by
  simp [NumeralVec.construction.result_defined_iff, numeralVecDef]; rfl

instance numeralVec.definable : 𝚺ᴬ₁-Function₂[V] numeralVec := numeralVec.defined.to_definable

@[simp]
lemma numeralVec_zero (y : V) : numeralVec 0 y = 0 := by
  simp [numeralVec, NumeralVec.construction]

lemma numeralVec_succ (k y : V) :
    numeralVec (k + 1) y = concat (numeralVec k y) (numeral (polyNth y k)) := by
  simp [numeralVec, NumeralVec.construction]

@[simp, grind =]
lemma len_numeralVec (k y : V) : len (numeralVec k y) = k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [numeralVec_succ, ih]

@[simp, grind =>]
lemma nth_numeralVec {k i : V} (y : V) (hi : i < k) :
    (numeralVec k y).[i] = numeral (polyNth y i) := by
  induction k using ISigma1.sigma1_succ_induction generalizing i with
  | hP => definability
  | zero => simp at hi
  | succ k ih =>
    rw [numeralVec_succ]
    rcases eq_or_lt_of_le (lt_succ_iff_le.mp hi) with rfl | hi
    · simpa using concat_nth_len (numeralVec i y) (numeral (polyNth y i))
    · rw [concat_nth_lt _ _ (by simpa using hi), ih hi]

@[simp, grind .]
lemma isSemitermVec_numeralVec (k y m : V) : IsSemitermVec ℒₒᵣ k m (numeralVec k y) :=
  IsSemitermVec.iff.mpr ⟨by simp, fun i hi ↦ by simp [hi]⟩

/-! ### Instances of terms -/

section

/-- The closed term obtained from `t` by substituting the numerals of the entries of `y` for the
bound variables and those of `z` for the free variables. -/
noncomputable def numeralInstanceTerm (y z t : V) : V :=
  termSubst ℒₒᵣ (numeralVec (termBV ℒₒᵣ t + t) y)
    (termFvSubst ℒₒᵣ (numeralVec (termBV ℒₒᵣ t + t) z) t)

/-- The value of `t` if the values of the variables are the entries of `y` and `z`. -/
noncomputable def termValueAt (y z t : V) : V := termVal 0 (numeralInstanceTerm y z t)

noncomputable def termValueAtDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “a y z t. ∃ n, !(termBVGraph ℒₒᵣ) n t ∧ ∃ u, !numeralVecDef u (n + t) y ∧
    ∃ v, !numeralVecDef v (n + t) z ∧ ∃ t', !(termFvSubstGraph ℒₒᵣ) t' v t ∧
    ∃ s, !(termSubstGraph ℒₒᵣ) s u t' ∧ !termValGraph a 0 s”

instance termValueAt.defined : 𝚺ᴬ₁-Function₃[V] termValueAt via termValueAtDef :=
  .mk fun v ↦ by simp [termValueAtDef, termValueAt, numeralInstanceTerm, numeralVec.defined.iff]

instance termValueAt.definable : 𝚺ᴬ₁-Function₃[V] termValueAt := termValueAt.defined.to_definable

variable {n m t y z : V}

lemma numeralInstanceTerm_eq (ht : IsSemiterm ℒₒᵣ n t) (hm : ∀ x ∈ termFreeVariables ℒₒᵣ t, x < m) :
    numeralInstanceTerm y z t = termSubst ℒₒᵣ (numeralVec n y)
      (termFvSubst ℒₒᵣ (numeralVec m z) t) := by
  have h : termFvSubst ℒₒᵣ (numeralVec (termBV ℒₒᵣ t + t) z) t =
      termFvSubst ℒₒᵣ (numeralVec m z) t := by
    apply termFvSubst_congr ht.isUTerm
    intro x hx
    have hx' : x < termBV ℒₒᵣ t + t :=
      lt_of_lt_of_le (lt_of_mem_termFreeVariables ht.isUTerm x hx) le_add_self
    simp [termFvSubst_fvar, hm x hx, hx']
  rw [numeralInstanceTerm, h]
  apply termSubst_congr (ht.isUTerm.isSemiterm.termFvSubst (by simp))
  intro i hi
  rw [nth_numeralVec _ (lt_of_lt_of_le hi le_self_add),
    nth_numeralVec _ (lt_of_lt_of_le hi ht.bv)]

@[simp]
lemma numeralInstanceTerm_bvar (y z i : V) :
    numeralInstanceTerm y z ^#i = numeral (polyNth y i) := by
  have h : IsSemiterm ℒₒᵣ (i + 1) (^#i : V) := by simp
  rw [numeralInstanceTerm_eq (m := 0) h (by simp)]
  simp

@[simp]
lemma numeralInstanceTerm_fvar (y z x : V) :
    numeralInstanceTerm y z ^&x = numeral (polyNth z x) := by
  have h : IsSemiterm ℒₒᵣ 0 (^&x : V) := by simp
  rw [numeralInstanceTerm_eq (m := x + 1) h (by simp)]
  simp [termFvSubst_fvar]

@[simp]
lemma numeralInstanceTerm_numeral (y z x : V) :
    numeralInstanceTerm y z (numeral x) = numeral x := by
  simp [numeralInstanceTerm, numeral_substs (isSemitermVec_numeralVec _ y 0)]

@[simp, grind .]
lemma isTerm_numeralInstanceTerm (ht : IsUTerm ℒₒᵣ t) :
    IsTerm ℒₒᵣ (numeralInstanceTerm y z t) := by
  rw [numeralInstanceTerm_eq ht.isSemiterm (lt_of_mem_termFreeVariables ht)]
  exact (isSemitermVec_numeralVec _ y 0).termSubst <| ht.isSemiterm.termFvSubst (by simp)

@[simp]
lemma termValueAt_bvar (y z i : V) : termValueAt y z ^#i = polyNth y i := by simp [termValueAt]

@[simp]
lemma termValueAt_fvar (y z x : V) : termValueAt y z ^&x = polyNth z x := by simp [termValueAt]

@[simp]
lemma termValueAt_numeral (y z x : V) : termValueAt y z (numeral x) = x := by simp [termValueAt]

end

/-! ### Instances of formulas -/

/-- The sentence obtained from `p` by substituting the numerals of the entries of `y` for the bound
variables and those of `z` for the free variables. -/
noncomputable def numeralInstanceᵢ (y z p : V) : V :=
  substᵢ ℒₒᵣ (numeralVec (bvᵢ ℒₒᵣ p + p) y) (fvSubstᵢ ℒₒᵣ (numeralVec (bvᵢ ℒₒᵣ p + p) z) p)

noncomputable def numeralInstanceᵢDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “q y z p. ∃ n, !(bvᵢGraph ℒₒᵣ) n p ∧ ∃ u, !numeralVecDef u (n + p) y ∧
    ∃ v, !numeralVecDef v (n + p) z ∧ ∃ p', !(fvSubstᵢGraph ℒₒᵣ) p' v p ∧
    !(substᵢGraph ℒₒᵣ) q u p'”

instance numeralInstanceᵢ.defined : 𝚺ᴬ₁-Function₃[V] numeralInstanceᵢ via numeralInstanceᵢDef :=
  .mk fun v ↦ by simp [numeralInstanceᵢDef, numeralInstanceᵢ, numeralVec.defined.iff]

section

variable {n m p y y' z z' : V}

lemma numeralInstanceᵢ_eq (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hm : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) :
    numeralInstanceᵢ y z p = substᵢ ℒₒᵣ (numeralVec n y) (fvSubstᵢ ℒₒᵣ (numeralVec m z) p) := by
  have h : fvSubstᵢ ℒₒᵣ (numeralVec (bvᵢ ℒₒᵣ p + p) z) p = fvSubstᵢ ℒₒᵣ (numeralVec m z) p := by
    apply fvSubstᵢ_congr hp.isUFormulaᵢ
    intro x hx
    have hx' : x < bvᵢ ℒₒᵣ p + p :=
      lt_of_lt_of_le (lt_of_mem_freeVariablesᵢ hp.isUFormulaᵢ x hx) le_add_self
    simp [termFvSubst_fvar, hm x hx, hx']
  rw [numeralInstanceᵢ, h]
  apply substᵢ_congr (hp.isUFormulaᵢ.isSemiformulaᵢ.fvSubst (by simp))
    (isSemitermVec_numeralVec _ _ 0) (isSemitermVec_numeralVec _ _ 0) le_self_add hp.bv_le
  intro i hi
  rw [nth_numeralVec _ (lt_of_lt_of_le hi le_self_add),
    nth_numeralVec _ (lt_of_lt_of_le hi hp.bv_le)]

lemma numeralInstanceᵢ_congr (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hy : ∀ i < n, polyNth y i = polyNth y' i)
    (hz : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, polyNth z x = polyNth z' x) :
    numeralInstanceᵢ y z p = numeralInstanceᵢ y' z' p := by
  have h := lt_of_mem_freeVariablesᵢ hp.isUFormulaᵢ
  rw [numeralInstanceᵢ_eq hp h, numeralInstanceᵢ_eq hp h,
    fvSubstᵢ_congr (w' := numeralVec p z') hp.isUFormulaᵢ fun x hx ↦ by
      simp [termFvSubst_fvar, h x hx, hz x hx]]
  exact substᵢ_congr (hp.fvSubst (by simp)) (isSemitermVec_numeralVec _ _ 0)
    (isSemitermVec_numeralVec _ _ 0) le_rfl le_rfl fun i hi ↦ by simp [hi, hy i hi]

lemma numeralInstanceᵢ_eq_fvSubstᵢ (hp : IsFormulaᵢ ℒₒᵣ p)
    (hm : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) :
    numeralInstanceᵢ y z p = fvSubstᵢ ℒₒᵣ (numeralVec m z) p := by
  rw [numeralInstanceᵢ_eq hp hm, numeralVec_zero]
  exact substᵢ_eq_self (hp.fvSubst (by simp)) (by simp) (by simp)

lemma numeralInstanceᵢ_eq_self (hp : IsSentenceᵢ ℒₒᵣ p) : numeralInstanceᵢ y z p = p := by
  rw [numeralInstanceᵢ_eq_fvSubstᵢ (m := 0) hp.isFormulaᵢ (by simp [hp.freeVariablesᵢ_eq]),
    hp.fvSubstᵢ_eq_self]

lemma numeralInstanceᵢ_isSentenceᵢ (hp : IsUFormulaᵢ ℒₒᵣ p) :
    IsSentenceᵢ ℒₒᵣ (numeralInstanceᵢ y z p) := by
  have hp := hp.isSemiformulaᵢ
  have hfv := lt_of_mem_freeVariablesᵢ hp.isUFormulaᵢ
  rw [numeralInstanceᵢ_eq hp hfv]
  have hp' := hp.fvSubst (w := numeralVec p z) (by simp)
  have hf := hp'.subst (isSemitermVec_numeralVec (bvᵢ ℒₒᵣ p) y 0)
  apply isSentenceᵢ_iff.mpr ⟨hf, _⟩
  apply (shiftᵢ_eq_self_iff hf.isUFormulaᵢ).mp
  rw [shiftᵢ_substᵢ hp' (isSemitermVec_numeralVec _ _ 0),
    shiftᵢ_fvSubstᵢ_eq_self (by simp)
      (fun i hi ↦ by rw [nth_numeralVec _ (by simpa using hi)]; simp) hp (by simpa using hfv)]
  congr 1
  apply nth_ext' (bvᵢ ℒₒᵣ p) (by simp [(isSemitermVec_numeralVec _ y 0).isUTerm]) (by simp)
  intro i hi
  rw [nth_termShiftVec (isSemitermVec_numeralVec _ _ 0).isUTerm hi]
  simp [hi]

@[simp, grind =]
lemma depthᵢ_numeralInstanceᵢ (hp : IsUFormulaᵢ ℒₒᵣ p) :
    depthᵢ ℒₒᵣ (numeralInstanceᵢ y z p) = depthᵢ ℒₒᵣ p := by
  have hp := hp.isSemiformulaᵢ
  rw [numeralInstanceᵢ_eq hp (lt_of_mem_freeVariablesᵢ hp.isUFormulaᵢ),
    depthᵢ_substᵢ (hp.fvSubst (by simp)) (isSemitermVec_numeralVec _ y 0),
    depthᵢ_fvSubstᵢ (by simp) hp]

lemma numeralInstanceᵢ_shiftᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hz : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, polyNth z' (x + 1) = polyNth z x) :
    numeralInstanceᵢ y z' (shiftᵢ ℒₒᵣ p) = numeralInstanceᵢ y z p := by
  have h := lt_of_mem_freeVariablesᵢ hp.isUFormulaᵢ
  have h' := lt_of_mem_freeVariablesᵢ hp.shift.isUFormulaᵢ
  rw [numeralInstanceᵢ_eq (m := shiftᵢ ℒₒᵣ p + (p + 1)) hp.shift
      fun x hx ↦ lt_of_lt_of_le (h' x hx) le_self_add, numeralInstanceᵢ_eq hp h]
  congr 1
  apply fvSubstᵢ_shiftᵢ hp.isUFormulaᵢ
  intro x hx
  have : x + 1 < shiftᵢ ℒₒᵣ p + (p + 1) := lt_of_lt_of_le (by simpa using h x hx) le_add_self
  simp [termFvSubst_fvar, h x hx, hz x hx, this]

lemma numeralInstanceᵢ_fvSubstᵢ {h : V} (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hh : IsSemitermVec ℒₒᵣ (len h) 0 h) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len h)
    (hv : ∀ x < len h, (∃ i, h.[x] = ^&i) ∨ ∃ a, h.[x] = numeral a)
    (hz : ∀ x < len h, polyNth z' x = termValueAt y z h.[x]) :
    numeralInstanceᵢ y z (fvSubstᵢ ℒₒᵣ h p) = numeralInstanceᵢ y z' p := by
  have h₁ := lt_of_mem_freeVariablesᵢ (hp.fvSubst hh).isUFormulaᵢ
  rw [numeralInstanceᵢ_eq (m := fvSubstᵢ ℒₒᵣ h p + h) (hp.fvSubst hh)
    fun x hx ↦ lt_of_lt_of_le (h₁ x hx) le_self_add, numeralInstanceᵢ_eq hp hf]
  congr 1
  apply fvSubstᵢ_fvSubstᵢ hh hp.isUFormulaᵢ
  intro x hx
  have hx := hf x hx
  have hlt := nth_lt_self hx
  rw [termFvSubst_fvar, termFvSubst_fvar, ite_eq_left hx, len_numeralVec, ite_eq_left hx,
    nth_numeralVec _ hx, hz x hx]
  rcases hv x hx with ⟨i, e⟩ | ⟨a, e⟩
  · have hi : i < fvSubstᵢ ℒₒᵣ h p + h :=
      lt_of_lt_of_le (lt_trans (by simp [e]) hlt) le_add_self
    rw [e, termFvSubst_fvar, len_numeralVec, ite_eq_left hi, nth_numeralVec _ hi, termValueAt_fvar]
  · rw [e, termFvSubst_numeral, termValueAt_numeral]

lemma numeralInstanceᵢ_substᵢ {w : V} (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    ∃ w' p', IsSemitermVec ℒₒᵣ n 0 w' ∧ (∀ i < n, w'.[i] = numeralInstanceTerm y z w.[i]) ∧
      IsSemiformulaᵢ ℒₒᵣ n p' ∧ shiftᵢ ℒₒᵣ p' = p' ∧
      numeralInstanceᵢ y z (substᵢ ℒₒᵣ w p) = substᵢ ℒₒᵣ w' p' ∧
      ∀ y', numeralInstanceᵢ y' z p = substᵢ ℒₒᵣ (numeralVec n y') p' := by
  let k := p + w + substᵢ ℒₒᵣ w p
  have hpk : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < k := fun x hx ↦
    lt_of_lt_of_le (lt_of_mem_freeVariablesᵢ hp.isUFormulaᵢ x hx) <|
      le_trans le_self_add le_self_add
  have hsk : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (substᵢ ℒₒᵣ w p), x < k := fun x hx ↦
    lt_of_lt_of_le (lt_of_mem_freeVariablesᵢ (hp.subst hw).isUFormulaᵢ x hx) le_add_self
  have hwk : ∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < k := fun i hi x hx ↦
    lt_of_lt_of_le (lt_of_mem_termFreeVariables (hw.nth hi).isUTerm x hx) <|
      le_trans (nth_le w i) <| le_trans le_add_self le_self_add
  have hz : IsSemitermVec ℒₒᵣ (len (numeralVec k z)) 0 (numeralVec k z) := by simp
  have hwz : IsSemitermVec ℒₒᵣ n m (termFvSubstVec ℒₒᵣ n (numeralVec k z) w) :=
    (hz.weaken (zero_le (a := m))).termFvSubstVec hw
  use termSubstVec ℒₒᵣ n (numeralVec m y) (termFvSubstVec ℒₒᵣ n (numeralVec k z) w),
    fvSubstᵢ ℒₒᵣ (numeralVec k z) p
  and_intros
  · exact (isSemitermVec_numeralVec m y 0).termSubstVec hwz
  · intro i hi
    rw [nth_termSubstVec hwz.isUTerm hi, nth_termFvSubstVec hw.isUTerm hi,
      numeralInstanceTerm_eq (hw.nth hi) (hwk i hi)]
  · exact hp.fvSubst hz
  · exact shiftᵢ_fvSubstᵢ_eq_self hz
      (fun i hi ↦ by rw [nth_numeralVec _ (by simpa using hi)]; simp) hp (by simpa using hpk)
  · rw [numeralInstanceᵢ_eq (hp.subst hw) hsk, fvSubstᵢ_substᵢ hz hp hw,
      substᵢ_substᵢ (hp.fvSubst hz) (isSemitermVec_numeralVec m y 0) hwz]
  · intro y'
    exact numeralInstanceᵢ_eq hp hpk

lemma numeralInstanceᵢ_quote {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) :
    numeralInstanceᵢ y z ⌜φ⌝ = substNumeralsᵢ ⌜φ⌝ fun i : Fin k ↦ polyNth y i := by
  rw [numeralInstanceᵢ_eq (m := 0) (Sentenceᵢ.quote_isSemiformulaᵢ φ) (by simp),
    numeralVec_zero, fvSubstᵢ_nil (Sentenceᵢ.quote_isUFormulaᵢ φ), substNumeralsᵢ]
  congr 1
  apply nth_ext' (k : V) (by simp) (by simp)
  intro i hi
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  simp

@[simp, grind .]
lemma isSentenceᵢ_substNumeralsᵢ {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) (v : Fin k → V) :
    IsSentenceᵢ ℒₒᵣ (substNumeralsᵢ ⌜φ⌝ v) := by
  have hφ := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
  have hv : IsSemitermVec ℒₒᵣ (k : V) 0 (matrixToVec fun i ↦ numeral (v i)) :=
    .matrixToVec fun i ↦ by simp
  apply isSentenceᵢ_iff.mpr
  use hφ.subst hv
  apply mem_ext
  intro x
  suffices x ∉ freeVariablesᵢ ℒₒᵣ (substNumeralsᵢ ⌜φ⌝ v) by simpa
  intro hx
  obtain ⟨i, hi, hx⟩ := (mem_freeVariablesᵢ_substᵢ hφ hv x hx).resolve_left (by simp)
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  rw [matrixToVec_nth, (Language.IsClosedSemiterm.numeral 0 _).termFreeVariables_eq] at hx
  simp at hx

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
