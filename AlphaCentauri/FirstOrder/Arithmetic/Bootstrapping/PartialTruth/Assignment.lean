module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.FvSubst
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Coding
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions
/-!
# Numeral assignments to free variables

Substituting numerals for the free variables of internal formulas.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
variable {Γ : SigmaPiDelta} {m : ℕ}

open Arithmetic (numeral numeralGraph numeral_uterm numeral_semiterm numeral_substs qqNLT qqLT)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Terms -/

namespace TermFvAssign

def blueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z f. !qqBvarDef y z”
  fvar := .mkSigma “y x f. ∃ a, !nthDef a f x ∧ !numeralGraph y a”
  func := .mkSigma “y k g v v' f. !qqFuncDef y k g v'”

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z) := ^#z
  fvar (param x) := numeral (param 0).[x]
  func (_ k g _ v') := ^func k g v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by simp [blueprint, Arithmetic.numeral_defined.df]
  func_defined := .mk fun v ↦ by simp [blueprint]

end TermFvAssign

open TermFvAssign

/-- `termFvAssign f t` is the coded term `t` with each free variable `^&i` replaced by the
numeral of `f.[i]`. -/
noncomputable def termFvAssign (f t : V) : V := construction.result ℒₒᵣ ![f] t

/-- `termFvAssignVec k f v` applies `termFvAssign f` to each entry of the coded `k`-vector `v`. -/
noncomputable def termFvAssignVec (k f v : V) : V := construction.resultVec ℒₒᵣ ![f] k v

noncomputable def termFvAssignGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (blueprint.result ℒₒᵣ).rew <| Rew.subst ![#0, #2, #1]

noncomputable def termFvAssignVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (blueprint.resultVec ℒₒᵣ).rew <| Rew.subst ![#0, #1, #3, #2]

instance termFvAssign.defined :
    𝚺ᴬ₁-Function₂ (termFvAssign : V → V → V) via termFvAssignGraph := .mk fun v ↦ by
  simpa [termFvAssignGraph, termFvAssign, Matrix.constant_eq_singleton, Matrix.comp_vecCons']
    using construction.result_defined.defined ![v 0, v 2, v 1]

instance termFvAssign.definable : 𝚺ᴬ₁-Function₂ (termFvAssign : V → V → V) :=
  termFvAssign.defined.to_definable

instance termFvAssign.definable' : Γᴬ_[m + 1]-Function₂ (termFvAssign : V → V → V) :=
  termFvAssign.definable.of_sigmaOne

instance termFvAssignVec.defined :
    𝚺ᴬ₁-Function₃ (termFvAssignVec : V → V → V → V) via termFvAssignVecGraph := .mk fun v ↦ by
  simpa [termFvAssignVecGraph, termFvAssignVec, Matrix.constant_eq_singleton,
    Matrix.comp_vecCons'] using construction.resultVec_defined.defined ![v 0, v 1, v 3, v 2]

instance termFvAssignVec.definable : 𝚺ᴬ₁-Function₃ (termFvAssignVec : V → V → V → V) :=
  termFvAssignVec.defined.to_definable

instance termFvAssignVec.definable' : Γᴬ_[m + 1]-Function₃ (termFvAssignVec : V → V → V → V) :=
  termFvAssignVec.definable.of_sigmaOne

section

variable {f : V}

@[simp]
lemma termFvAssign_bvar (z : V) : termFvAssign f ^#z = ^#z := by
  simp [termFvAssign, construction]

@[simp]
lemma termFvAssign_fvar (x : V) : termFvAssign f ^&x = numeral f.[x] := by
  simp [termFvAssign, construction]

@[simp]
lemma termFvAssign_func {k g v : V} (hg : (ℒₒᵣ).IsFunc k g) (hv : IsUTermVec ℒₒᵣ k v) :
    termFvAssign f (^func k g v) = ^func k g (termFvAssignVec k f v) := by
  simp [termFvAssign, construction, hg, hv]
  rfl

@[simp]
lemma len_termFvAssignVec {k v : V} (hv : IsUTermVec ℒₒᵣ k v) : len (termFvAssignVec k f v) = k :=
  construction.resultVec_lh ℒₒᵣ _ hv

@[simp]
lemma nth_termFvAssignVec {k v i : V} (hv : IsUTermVec ℒₒᵣ k v) (hi : i < k) :
    (termFvAssignVec k f v).[i] = termFvAssign f v.[i] :=
  construction.nth_resultVec ℒₒᵣ _ hv hi

@[simp]
lemma termFvAssignVec_nil : termFvAssignVec 0 f (0 : V) = 0 :=
  construction.resultVec_nil ℒₒᵣ _

lemma termFvAssignVec_cons {k t v : V} (ht : IsUTerm ℒₒᵣ t) (hv : IsUTermVec ℒₒᵣ k v) :
    termFvAssignVec (k + 1) f (t ∷ v) = termFvAssign f t ∷ termFvAssignVec k f v :=
  construction.resultVec_cons ℒₒᵣ ![f] hv ht

@[simp]
lemma termFvAssignVec_cons₁ {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvAssignVec 1 f ?[t] = ?[termFvAssign f t] := by
  simpa using termFvAssignVec_cons (f := f) ht IsUTermVec.empty

@[simp]
lemma termFvAssignVec_cons₂ {t₁ t₂ : V} (ht₁ : IsUTerm ℒₒᵣ t₁) (ht₂ : IsUTerm ℒₒᵣ t₂) :
    termFvAssignVec 2 f ?[t₁, t₂] = ?[termFvAssign f t₁, termFvAssign f t₂] := by
  rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two], termFvAssignVec_cons] <;>
    simp [*]

@[simp]
lemma IsSemiterm.termFvAssign {n t : V} (ht : IsSemiterm ℒₒᵣ n t) :
    IsSemiterm ℒₒᵣ n (termFvAssign f t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z hz
    simp [hz]
  · intro x
    simp
  · intro k g v hg hv ih
    simp only [termFvAssign_func hg hv.isUTerm, IsSemiterm.func, hg, true_and]
    apply IsSemitermVec.iff.mpr
    constructor
    · simp [hv.isUTerm]
    · intro i hi
      rw [nth_termFvAssignVec hv.isUTerm hi]
      exact ih i hi

@[simp]
lemma IsSemitermVec.termFvAssignVec {k n v : V} (hv : IsSemitermVec ℒₒᵣ k n v) :
    IsSemitermVec ℒₒᵣ k n (termFvAssignVec k f v) := by
  apply IsSemitermVec.iff.mpr
  constructor
  · simp [hv.isUTerm]
  · intro i hi
    rw [nth_termFvAssignVec hv.isUTerm hi]
    exact (hv.nth hi).termFvAssign

lemma IsUTermVec.termFvAssignVec {k v : V} (hv : IsUTermVec ℒₒᵣ k v) :
    IsUTermVec ℒₒᵣ k (termFvAssignVec k f v) :=
  hv.isSemitermVec.termFvAssignVec.isUTerm

@[simp]
lemma termFvAssign_numeral (x : V) : termFvAssign f (numeral x) = numeral x := by
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [Arithmetic.zero, Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc]
  case succ x ih =>
    rcases zero_or_succ x with rfl | ⟨x, rfl⟩
    · simp [Arithmetic.one, Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc]
    · simp only [Arithmetic.numeral_add_two, Arithmetic.qqAdd]
      rw [termFvAssign_func (by simp)
        (by simp [Arithmetic.one, Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc])]
      simp [ih, Arithmetic.one, Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc]

lemma termFvAssign_termShift {b t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvAssign (b ∷ f) (termShift ℒₒᵣ t) = termFvAssign f t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z
    simp
  · intro x
    simp
  · intro k g v hg hv ih
    rw [termShift_func hg hv, termFvAssign_func hg hv.termShiftVec, termFvAssign_func hg hv]
    apply qqFunc_inj.mpr
    use rfl, rfl
    apply nth_ext' k (by simp [hv.termShiftVec]) (by simp [hv])
    intro i hi
    rw [nth_termFvAssignVec hv.termShiftVec hi, nth_termShiftVec hv hi,
      nth_termFvAssignVec hv hi, ih i hi]

lemma termFvAssign_termBShift {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvAssign f (termBShift ℒₒᵣ t) = termBShift ℒₒᵣ (termFvAssign f t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z
    simp
  · intro x
    simp [termBShift_zero (numeral_semiterm 0 f.[x])]
  · intro k g v hg hv ih
    rw [termBShift_func hg hv, termFvAssign_func hg hv.termBShiftVec, termFvAssign_func hg hv,
      termBShift_func hg hv.termFvAssignVec]
    apply qqFunc_inj.mpr
    use rfl, rfl
    apply nth_ext' k (by simp [hv.termBShiftVec]) (by simp [hv.termFvAssignVec])
    intro i hi
    rw [nth_termFvAssignVec hv.termBShiftVec hi, nth_termBShiftVec hv hi,
      nth_termBShiftVec hv.termFvAssignVec hi, nth_termFvAssignVec hv hi, ih i hi]

lemma termFvAssign_termSubst {n m w t : V} (hw : IsSemitermVec ℒₒᵣ n m w)
    (ht : IsSemiterm ℒₒᵣ n t) :
    termFvAssign f (termSubst ℒₒᵣ w t) =
      termSubst ℒₒᵣ (termFvAssignVec n f w) (termFvAssign f t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z hz
    simp [nth_termFvAssignVec hw.isUTerm hz]
  · intro x
    simp [numeral_substs hw.termFvAssignVec]
  · intro k g v hg hv ih
    rw [termSubst_func hg hv.isUTerm, termFvAssign_func hg (hw.termSubstVec hv).isUTerm,
      termFvAssign_func hg hv.isUTerm, termSubst_func hg hv.termFvAssignVec.isUTerm]
    apply qqFunc_inj.mpr
    use rfl, rfl
    apply nth_ext' k (by simp [(hw.termSubstVec hv).isUTerm])
      (by simp [hv.termFvAssignVec.isUTerm])
    intro i hi
    rw [nth_termFvAssignVec (hw.termSubstVec hv).isUTerm hi, nth_termSubstVec hv.isUTerm hi,
      nth_termSubstVec hv.termFvAssignVec.isUTerm hi, nth_termFvAssignVec hv.isUTerm hi, ih i hi]

lemma termFvAssignVec_qVec {n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w) :
    termFvAssignVec (n + 1) f (qVec ℒₒᵣ w) = qVec ℒₒᵣ (termFvAssignVec n f w) := by
  apply nth_ext' (n + 1) (len_termFvAssignVec hw.qVec.isUTerm)
    (len_qVec hw.termFvAssignVec.isUTerm)
  intro i hi
  rw [nth_termFvAssignVec hw.qVec.isUTerm hi]
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · simp [qVec]
  · have hj : j < n := by simpa using hi
    have h₁ : (qVec ℒₒᵣ w).[j + 1] = termBShift ℒₒᵣ w.[j] := by
      rw [qVec, hw.lh]
      simp [nth_termBShiftVec hw.isUTerm hj]
    have h₂ : (qVec ℒₒᵣ (termFvAssignVec n f w)).[j + 1] =
        termBShift ℒₒᵣ (termFvAssign f w.[j]) := by
      rw [qVec, len_termFvAssignVec hw.isUTerm]
      simp [nth_termBShiftVec hw.termFvAssignVec.isUTerm hj, hw.isUTerm, hj]
    rw [h₁, h₂, termFvAssign_termBShift (hw.isUTerm.nth hj)]

lemma termFvAssignVec_termShiftVec {k b v : V} (hv : IsUTermVec ℒₒᵣ k v) :
    termFvAssignVec k (b ∷ f) (termShiftVec ℒₒᵣ k v) = termFvAssignVec k f v := by
  apply nth_ext' k (by simp [hv.termShiftVec]) (by simp [hv])
  intro i hi
  rw [nth_termFvAssignVec hv.termShiftVec hi, nth_termShiftVec hv hi, nth_termFvAssignVec hv hi,
    termFvAssign_termShift (hv.nth hi)]

lemma termFvAssignVec_termSubstVec {k n m w v : V} (hw : IsSemitermVec ℒₒᵣ n m w)
    (hv : IsSemitermVec ℒₒᵣ k n v) :
    termFvAssignVec k f (termSubstVec ℒₒᵣ k w v) =
      termSubstVec ℒₒᵣ k (termFvAssignVec n f w) (termFvAssignVec k f v) := by
  apply nth_ext' k (by simp [(hw.termSubstVec hv).isUTerm])
    (by simp [hv.termFvAssignVec.isUTerm])
  intro i hi
  rw [nth_termFvAssignVec (hw.termSubstVec hv).isUTerm hi, nth_termSubstVec hv.isUTerm hi,
    nth_termSubstVec hv.termFvAssignVec.isUTerm hi, nth_termFvAssignVec hv.isUTerm hi,
    termFvAssign_termSubst hw (hv.nth hi)]

end

/-! ## Formulas -/

namespace FvAssign

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y f k R v. ∃ v', !termFvAssignVecGraph v' k f v ∧ !qqRelDef y k R v'”
  nrel := .mkSigma “y f k R v. ∃ v', !termFvAssignVecGraph v' k f v ∧ !qqNRelDef y k R v'”
  verum := .mkSigma “y f. !qqVerumDef y”
  falsum := .mkSigma “y f. !qqFalsumDef y”
  and := .mkSigma “y f p q p' q'. !qqAndDef y p' q'”
  or := .mkSigma “y f p q p' q'. !qqOrDef y p' q'”
  all := .mkSigma “y f p ys. ∃ p', !nthDef p' ys 0 ∧ !qqAllDef y p'”
  exs := .mkSigma “y f p ys. ∃ p', !nthDef p' ys 0 ∧ !qqExsDef y p'”

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel f k R v := ^rel k R (termFvAssignVec k f v)
  nrel f k R v := ^nrel k R (termFvAssignVec k f v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ p q := p ^⋏ q
  or _ _ _ p q := p ^⋎ q
  all _ _ ys := ^∀ ys.[0]
  exs _ _ ys := ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end FvAssign

/-- `fvAssign f p` is the coded formula `p` with each free variable `^&i` replaced by the numeral
of `f.[i]`. -/
noncomputable def fvAssign (f p : V) : V := FvAssign.construction.result ℒₒᵣ f p

noncomputable def fvAssignGraph : 𝚺ᴬ₁.Semisentence 3 := FvAssign.blueprint.result ℒₒᵣ

instance fvAssign.defined : 𝚺ᴬ₁-Function₂ (fvAssign : V → V → V) via fvAssignGraph :=
  FvAssign.construction.result_defined

instance fvAssign.definable : 𝚺ᴬ₁-Function₂ (fvAssign : V → V → V) :=
  fvAssign.defined.to_definable

instance fvAssign.definable' : Γᴬ_[m + 1]-Function₂ (fvAssign : V → V → V) :=
  fvAssign.definable.of_sigmaOne

section

variable {f : V}

@[simp]
lemma fvAssign_rel {k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    fvAssign f (^rel k R v) = ^rel k R (termFvAssignVec k f v) := by
  simp [fvAssign, hR, hv, FvAssign.construction]

@[simp]
lemma fvAssign_nrel {k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    fvAssign f (^nrel k R v) = ^nrel k R (termFvAssignVec k f v) := by
  simp [fvAssign, hR, hv, FvAssign.construction]

@[simp]
lemma fvAssign_verum : fvAssign f (^⊤ : V) = ^⊤ := by
  simp [fvAssign, FvAssign.construction]

@[simp]
lemma fvAssign_falsum : fvAssign f (^⊥ : V) = ^⊥ := by
  simp [fvAssign, FvAssign.construction]

@[simp]
lemma fvAssign_and {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    fvAssign f (p ^⋏ q) = fvAssign f p ^⋏ fvAssign f q := by
  simp [fvAssign, hp, hq, FvAssign.construction]

@[simp]
lemma fvAssign_or {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    fvAssign f (p ^⋎ q) = fvAssign f p ^⋎ fvAssign f q := by
  simp [fvAssign, hp, hq, FvAssign.construction]

@[simp]
lemma fvAssign_all {p : V} (hp : IsUFormula ℒₒᵣ p) : fvAssign f (^∀ p) = ^∀ (fvAssign f p) := by
  simp [fvAssign, hp, FvAssign.construction]

@[simp]
lemma fvAssign_exs {p : V} (hp : IsUFormula ℒₒᵣ p) : fvAssign f (^∃ p) = ^∃ (fvAssign f p) := by
  simp [fvAssign, hp, FvAssign.construction]

lemma fvAssign_not_uformula {p : V} (hp : ¬IsUFormula ℒₒᵣ p) : fvAssign f p = 0 :=
  FvAssign.construction.result_prop_not _ hp

@[simp]
lemma IsSemiformula.fvAssign {n p : V} (hp : IsSemiformula ℒₒᵣ n p) :
    IsSemiformula ℒₒᵣ n (fvAssign f p) := by
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hR hv
    simp [hR, hv.isUTerm, hv.termFvAssignVec]
  · intro n k R v hR hv
    simp [hR, hv.isUTerm, hv.termFvAssignVec]
  · simp
  · simp
  · intro n p q hp hq ihp ihq
    simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  · intro n p q hp hq ihp ihq
    simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  · intro n p hp ihp
    simp [hp.isUFormula, ihp]
  · intro n p hp ihp
    simp [hp.isUFormula, ihp]

lemma IsUFormula.fvAssign {p : V} (hp : IsUFormula ℒₒᵣ p) : IsUFormula ℒₒᵣ (fvAssign f p) :=
  hp.isSemiformula.fvAssign.isUFormula

lemma fvAssign_neg {p : V} (hp : IsUFormula ℒₒᵣ p) :
    fvAssign f (neg ℒₒᵣ p) = neg ℒₒᵣ (fvAssign f p) := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv
    rw [neg_rel hR hv, fvAssign_nrel hR hv, fvAssign_rel hR hv, neg_rel hR hv.termFvAssignVec]
  · intro k R v hR hv
    rw [neg_nrel hR hv, fvAssign_rel hR hv, fvAssign_nrel hR hv, neg_nrel hR hv.termFvAssignVec]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [neg_and hp hq, fvAssign_or hp.neg hq.neg, fvAssign_and hp hq,
      neg_and hp.fvAssign hq.fvAssign, ihp, ihq]
  · intro p q hp hq ihp ihq
    rw [neg_or hp hq, fvAssign_and hp.neg hq.neg, fvAssign_or hp hq,
      neg_or hp.fvAssign hq.fvAssign, ihp, ihq]
  · intro p hp ih
    rw [neg_all hp, fvAssign_exs hp.neg, fvAssign_all hp, neg_all hp.fvAssign, ih]
  · intro p hp ih
    rw [neg_ex hp, fvAssign_all hp.neg, fvAssign_exs hp, neg_ex hp.fvAssign, ih]

@[simp]
lemma formulaComplexity_fvAssign {p : V} :
    IsUFormula ℒₒᵣ p → formulaComplexity ℒₒᵣ (fvAssign f p) = formulaComplexity ℒₒᵣ p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r v hr hv; simp [hr, hv, hv.termFvAssignVec]
  · intro k r v hr hv; simp [hr, hv, hv.termFvAssignVec]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.fvAssign, hq.fvAssign, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.fvAssign, hq.fvAssign, ihp, ihq]
  · intro p hp ihp; simp [hp, hp.fvAssign, ihp]
  · intro p hp ihp; simp [hp, hp.fvAssign, ihp]

lemma fvAssign_shift {b p : V} (hp : IsUFormula ℒₒᵣ p) :
    fvAssign (b ∷ f) (shift ℒₒᵣ p) = fvAssign f p := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv
    rw [shift_rel hR hv, fvAssign_rel hR hv.termShiftVec, fvAssign_rel hR hv,
      termFvAssignVec_termShiftVec hv]
  · intro k R v hR hv
    rw [shift_nrel hR hv, fvAssign_nrel hR hv.termShiftVec, fvAssign_nrel hR hv,
      termFvAssignVec_termShiftVec hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [shift_and hp hq, fvAssign_and hp.shift hq.shift, fvAssign_and hp hq, ihp, ihq]
  · intro p q hp hq ihp ihq
    rw [shift_or hp hq, fvAssign_or hp.shift hq.shift, fvAssign_or hp hq, ihp, ihq]
  · intro p hp ih
    rw [shift_all hp, fvAssign_all hp.shift, fvAssign_all hp, ih]
  · intro p hp ih
    rw [shift_exs hp, fvAssign_exs hp.shift, fvAssign_exs hp, ih]

lemma fvAssign_subst {n m w p : V} (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n p) :
    fvAssign f (subst ℒₒᵣ w p) = subst ℒₒᵣ (termFvAssignVec n f w) (fvAssign f p) := by
  revert m w
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hR hv m w hw
    rw [substs_rel hR hv.isUTerm, fvAssign_rel hR (hw.termSubstVec hv).isUTerm,
      fvAssign_rel hR hv.isUTerm, substs_rel hR hv.termFvAssignVec.isUTerm,
      termFvAssignVec_termSubstVec hw hv]
  · intro n k R v hR hv m w hw
    rw [substs_nrel hR hv.isUTerm, fvAssign_nrel hR (hw.termSubstVec hv).isUTerm,
      fvAssign_nrel hR hv.isUTerm, substs_nrel hR hv.termFvAssignVec.isUTerm,
      termFvAssignVec_termSubstVec hw hv]
  · intros
    simp
  · intros
    simp
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_and hp.isUFormula hq.isUFormula,
      fvAssign_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      fvAssign_and hp.isUFormula hq.isUFormula,
      substs_and hp.fvAssign.isUFormula hq.fvAssign.isUFormula, ihp hw, ihq hw]
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_or hp.isUFormula hq.isUFormula,
      fvAssign_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      fvAssign_or hp.isUFormula hq.isUFormula,
      substs_or hp.fvAssign.isUFormula hq.fvAssign.isUFormula, ihp hw, ihq hw]
  · intro n p hp ih m w hw
    rw [substs_all hp.isUFormula, fvAssign_all (hp.subst hw.qVec).isUFormula,
      fvAssign_all hp.isUFormula, substs_all hp.fvAssign.isUFormula, ih hw.qVec,
      termFvAssignVec_qVec hw]
  · intro n p hp ih m w hw
    rw [substs_ex hp.isUFormula, fvAssign_exs (hp.subst hw.qVec).isUFormula,
      fvAssign_exs hp.isUFormula, substs_ex hp.fvAssign.isUFormula, ih hw.qVec,
      termFvAssignVec_qVec hw]

lemma fvAssign_substs1 {m t p : V} (ht : IsSemiterm ℒₒᵣ m t) (hp : IsSemiformula ℒₒᵣ 1 p) :
    fvAssign f (substs1 ℒₒᵣ t p) = substs1 ℒₒᵣ (termFvAssign f t) (fvAssign f p) := by
  have hw : IsSemitermVec ℒₒᵣ 1 m (?[t] : V) := by simp [ht]
  rw [substs1, fvAssign_subst hw hp, substs1, termFvAssignVec_cons₁ ht.isUTerm]

lemma fvAssign_free {b p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    fvAssign (b ∷ f) (free ℒₒᵣ p) = substs1 ℒₒᵣ (numeral b) (fvAssign f p) := by
  rw [free, fvAssign_substs1 (m := 0) (by simp) hp.shift, fvAssign_shift hp.isUFormula]
  simp

lemma fvAssign_qqBall {t q : V} (ht : IsUTerm ℒₒᵣ t) (hq : IsUFormula ℒₒᵣ q) :
    fvAssign f (qqBall (termBShift ℒₒᵣ t) q) =
      qqBall (termBShift ℒₒᵣ (termFvAssign f t)) (fvAssign f q) := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[^#0, termBShift ℒₒᵣ t] : V) := by simp [ht.termBShift]
  have hn : IsUFormula ℒₒᵣ (qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by
    simp [qqNLT, ht.termBShift]
  rw [qqBall, fvAssign_all (by simp [hn, hq]), fvAssign_or hn hq, qqNLT,
    fvAssign_nrel (by simp) hv]
  simp [qqBall, qqNLT, ht.termBShift, termFvAssign_termBShift ht]

lemma fvAssign_qqBex {t q : V} (ht : IsUTerm ℒₒᵣ t) (hq : IsUFormula ℒₒᵣ q) :
    fvAssign f (qqBex (termBShift ℒₒᵣ t) q) =
      qqBex (termBShift ℒₒᵣ (termFvAssign f t)) (fvAssign f q) := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[^#0, termBShift ℒₒᵣ t] : V) := by simp [ht.termBShift]
  have hn : IsUFormula ℒₒᵣ (qqLT (^#0 : V) (termBShift ℒₒᵣ t)) := by
    simp [qqLT, ht.termBShift]
  rw [qqBex, fvAssign_exs (by simp [hn, hq]), fvAssign_and hn hq, qqLT,
    fvAssign_rel (by simp) hv]
  simp [qqBex, qqLT, ht.termBShift, termFvAssign_termBShift ht]

lemma fvAssign_qqToPrenex {Γ : Polarity} {s : ℕ} {θ : V} (hθ : IsUFormula ℒₒᵣ θ) :
    fvAssign f (qqToPrenex Γ s θ) = qqToPrenex Γ s (fvAssign f θ) := by
  induction s generalizing Γ with
  | zero => simp
  | succ s ih => cases Γ <;> simp [isUFormula_qqToPrenex.mpr hθ, ih]

lemma IsBounded.fvAssign {p : V} (hp : IsUFormula ℒₒᵣ p) (h : IsBounded p) :
    IsBounded (fvAssign f p) := by
  suffices ∀ p : V, IsBounded p → IsUFormula ℒₒᵣ p → IsBounded (Bootstrapping.fvAssign f p) from
    this p h hp
  apply IsBounded.induction 𝚷
    (P := fun p ↦ IsUFormula ℒₒᵣ p → IsBounded (Bootstrapping.fvAssign f p)) (by definability)
  · simp
  · simp
  · intro k r v h
    obtain ⟨hr, hv⟩ := IsUFormula.rel.mp h
    simp [hr, hv]
  · intro k r v h
    obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp h
    simp [hr, hv]
  · intro p q _ _ ihp ihq h
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  · intro p q _ _ ihp ihq h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  · intro t q ht _ ih h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    rw [fvAssign_qqBall ht hq]
    exact IsBounded.ball ht.isSemiterm.termFvAssign.isUTerm (ih hq)
  · intro t q ht _ ih h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBex]
    rw [fvAssign_qqBex ht hq]
    exact IsBounded.bex ht.isSemiterm.termFvAssign.isUTerm (ih hq)

lemma IsPrenexHierarchy.fvAssign {Γ : Polarity} {s : ℕ} {p : V} (hp : IsUFormula ℒₒᵣ p)
    (h : IsPrenexHierarchy Γ s p) : IsPrenexHierarchy Γ s (fvAssign f p) := by
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp hp
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr
    ⟨_, fvAssign_qqToPrenex hθ', hθ.fvAssign hθ'⟩

end

/-! ## Formulas without free variables and agreeing assignments -/

section fixed

variable {f g : V}

lemma termFvAssign_eq_self {n t : V} (h : (ℒₒᵣ).IsClosedSemiterm n t) : termFvAssign f t = t := by
  have ht := h.isSemiterm.isUTerm
  replace h := h.termShift_eq
  revert h
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _
    simp
  · intro x h
    simp at h
  · intro k g v hg hv ih h
    rw [termShift_func hg hv, qqFunc_inj] at h
    rw [termFvAssign_func hg hv, qqFunc_inj]
    use rfl, rfl
    apply nth_ext' k (by simp [hv]) hv.lh.symm
    intro i hi
    rw [nth_termFvAssignVec hv hi]
    exact ih i hi (by rw [← nth_termShiftVec hv hi, h.2.2])

lemma termFvAssignVec_eq_self {k v : V} (hv : IsUTermVec ℒₒᵣ k v)
    (h : termShiftVec ℒₒᵣ k v = v) : termFvAssignVec k f v = v := by
  apply nth_ext' k (by simp [hv]) hv.lh.symm
  intro i hi
  rw [nth_termFvAssignVec hv hi]
  exact termFvAssign_eq_self <|
    .of_termShift_eq (hv.nth hi).isSemiterm (by rw [← nth_termShiftVec hv hi, h])

lemma fvAssign_eq_self {n p : V} (h : (ℒₒᵣ).IsSemisentence n p) : fvAssign f p = p := by
  have hp := h.isSemiformula.isUFormula
  replace h := h.shift_eq
  revert h
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv h
    rw [shift_rel hR hv, qqRel_inj] at h
    rw [fvAssign_rel hR hv, termFvAssignVec_eq_self hv h.2.2]
  · intro k R v hR hv h
    rw [shift_nrel hR hv, qqNRel_inj] at h
    rw [fvAssign_nrel hR hv, termFvAssignVec_eq_self hv h.2.2]
  · simp
  · simp
  · intro p q hp hq ihp ihq h
    rw [shift_and hp hq, qqAnd_inj] at h
    rw [fvAssign_and hp hq, ihp h.1, ihq h.2]
  · intro p q hp hq ihp ihq h
    rw [shift_or hp hq, qqOr_inj] at h
    rw [fvAssign_or hp hq, ihp h.1, ihq h.2]
  · intro p hp ih h
    rw [shift_all hp, qqAll_inj] at h
    rw [fvAssign_all hp, ih h]
  · intro p hp ih h
    rw [shift_exs hp, qqExs_inj] at h
    rw [fvAssign_exs hp, ih h]

@[simp]
lemma fvAssign_quote {n : ℕ} (σ : ArithmeticSemisentence n) : fvAssign f (⌜σ⌝ : V) = ⌜σ⌝ :=
  fvAssign_eq_self (.quote σ)

lemma fvAssign_qqExss {f p : V} (hp : IsUFormula ℒₒᵣ p) (k : V) :
    fvAssign f (qqExss p k) = qqExss (fvAssign f p) k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => rw [qqExss_succ, fvAssign_exs (by simpa using hp), ih, qqExss_succ]


lemma termFvAssign_congr (h : ∀ i, f.[i] = g.[i]) {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvAssign f t = termFvAssign g t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z
    simp
  · intro x
    simp [h x]
  · intro k g' v hg hv ih
    rw [termFvAssign_func hg hv, termFvAssign_func hg hv]
    apply qqFunc_inj.mpr
    use rfl, rfl
    apply nth_ext' k (by simp [hv]) (by simp [hv])
    intro i hi
    rw [nth_termFvAssignVec hv hi, nth_termFvAssignVec hv hi, ih i hi]

lemma termFvAssignVec_congr (h : ∀ i, f.[i] = g.[i]) {k v : V} (hv : IsUTermVec ℒₒᵣ k v) :
    termFvAssignVec k f v = termFvAssignVec k g v := by
  apply nth_ext' k (by simp [hv]) (by simp [hv])
  intro i hi
  rw [nth_termFvAssignVec hv hi, nth_termFvAssignVec hv hi, termFvAssign_congr h (hv.nth hi)]

lemma fvAssign_congr (h : ∀ i, f.[i] = g.[i]) (p : V) : fvAssign f p = fvAssign g p := by
  by_cases hp : IsUFormula ℒₒᵣ p
  · apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
    · definability
    · intro k R v hR hv
      rw [fvAssign_rel hR hv, fvAssign_rel hR hv, termFvAssignVec_congr h hv]
    · intro k R v hR hv
      rw [fvAssign_nrel hR hv, fvAssign_nrel hR hv, termFvAssignVec_congr h hv]
    · simp
    · simp
    · intro p q hp hq ihp ihq
      rw [fvAssign_and hp hq, fvAssign_and hp hq, ihp, ihq]
    · intro p q hp hq ihp ihq
      rw [fvAssign_or hp hq, fvAssign_or hp hq, ihp, ihq]
    · intro p hp ih
      rw [fvAssign_all hp, fvAssign_all hp, ih]
    · intro p hp ih
      rw [fvAssign_exs hp, fvAssign_exs hp, ih]
  · rw [fvAssign_not_uformula hp, fvAssign_not_uformula hp]

end fixed

/-! ## Free-variable substitution by closed terms -/

section fvSubst

variable {w : V}

lemma fvSubst_qqToPrenex {Γ : Polarity} {s : ℕ} {θ : V} (hθ : IsUFormula ℒₒᵣ θ) :
    fvSubst ℒₒᵣ w (qqToPrenex Γ s θ) = qqToPrenex Γ s (fvSubst ℒₒᵣ w θ) := by
  induction s generalizing Γ with
  | zero => simp
  | succ s ih => cases Γ <;> simp [isUFormula_qqToPrenex.mpr hθ, ih]

section

variable (hw : IsSemitermVec ℒₒᵣ (len w) 0 w) {t : V} (ht : IsUTerm ℒₒᵣ t)
include hw ht

private lemma termFvSubstVec_two :
    termFvSubstVec ℒₒᵣ 2 w (?[^#0, termBShift ℒₒᵣ t] : V) =
      ?[^#0, termBShift ℒₒᵣ (termFvSubst ℒₒᵣ w t)] := by
  have hts : IsSemiterm ℒₒᵣ (termBV ℒₒᵣ t) t := IsSemiterm.def.mpr ⟨ht, le_rfl⟩
  rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two],
    termFvSubstVec_cons (by simp) (by simp [ht.termBShift]), termFvSubstVec_cons ht.termBShift
      (by simp), termFvSubstVec_nil, termFvSubst_termBShift_closed hw hts]
  simp

variable {q : V} (hq : IsUFormula ℒₒᵣ q)
include hq

lemma fvSubst_qqBall :
    fvSubst ℒₒᵣ w (qqBall (termBShift ℒₒᵣ t) q) =
      qqBall (termBShift ℒₒᵣ (termFvSubst ℒₒᵣ w t)) (fvSubst ℒₒᵣ w q) := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[^#0, termBShift ℒₒᵣ t] : V) := by simp [ht.termBShift]
  have hn : IsUFormula ℒₒᵣ (qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by
    simp [qqNLT, ht.termBShift]
  rw [qqBall, fvSubst_all (by simp [hn, hq]), fvSubst_or hn hq, qqNLT, fvSubst_nrel (by simp) hv,
    termFvSubstVec_two hw ht, qqBall, qqNLT]

lemma fvSubst_qqBex :
    fvSubst ℒₒᵣ w (qqBex (termBShift ℒₒᵣ t) q) =
      qqBex (termBShift ℒₒᵣ (termFvSubst ℒₒᵣ w t)) (fvSubst ℒₒᵣ w q) := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[^#0, termBShift ℒₒᵣ t] : V) := by simp [ht.termBShift]
  have hn : IsUFormula ℒₒᵣ (qqLT (^#0 : V) (termBShift ℒₒᵣ t)) := by
    simp [qqLT, ht.termBShift]
  rw [qqBex, fvSubst_exs (by simp [hn, hq]), fvSubst_and hn hq, qqLT, fvSubst_rel (by simp) hv,
    termFvSubstVec_two hw ht, qqBex, qqLT]

end

lemma IsBounded.fvSubst (hw : IsSemitermVec ℒₒᵣ (len w) 0 w) {p : V} (hp : IsUFormula ℒₒᵣ p)
    (h : IsBounded p) : IsBounded (fvSubst ℒₒᵣ w p) := by
  suffices ∀ p : V, IsBounded p → IsUFormula ℒₒᵣ p →
      IsBounded (Bootstrapping.fvSubst ℒₒᵣ w p) from this p h hp
  apply IsBounded.induction 𝚷
    (P := fun p ↦ IsUFormula ℒₒᵣ p → IsBounded (Bootstrapping.fvSubst ℒₒᵣ w p))
    (by definability)
  · simp
  · simp
  · intro k r v h
    obtain ⟨hr, hv⟩ := IsUFormula.rel.mp h
    simp [hr, hv]
  · intro k r v h
    obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp h
    simp [hr, hv]
  · intro p q _ _ ihp ihq h
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  · intro p q _ _ ihp ihq h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  · intro t q ht _ ih h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    have hts : IsSemiterm ℒₒᵣ (termBV ℒₒᵣ t) t := IsSemiterm.def.mpr ⟨ht, le_rfl⟩
    rw [fvSubst_qqBall hw ht hq]
    exact IsBounded.ball (hts.termFvSubst (hw.weaken (by simp))).isUTerm (ih hq)
  · intro t q ht _ ih h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBex]
    have hts : IsSemiterm ℒₒᵣ (termBV ℒₒᵣ t) t := IsSemiterm.def.mpr ⟨ht, le_rfl⟩
    rw [fvSubst_qqBex hw ht hq]
    exact IsBounded.bex (hts.termFvSubst (hw.weaken (by simp))).isUTerm (ih hq)

private lemma eq_bvar_zero_and_exists_termBShift_of_termFvSubstVec_eq {n a c u : V}
    (hw : IsSemitermVec ℒₒᵣ (len w) 0 w) (ha : IsSemiterm ℒₒᵣ (n + 1) a)
    (hc : IsSemiterm ℒₒᵣ (n + 1) c) (hu : IsUTerm ℒₒᵣ u)
    (h : termFvSubstVec ℒₒᵣ 2 w (?[a, c] : V) = ?[^#0, termBShift ℒₒᵣ u]) :
    a = ^#0 ∧ ∃ t, IsUTerm ℒₒᵣ t ∧ c = termBShift ℒₒᵣ t := by
  rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two],
    termFvSubstVec_cons ha.isUTerm (by simpa using hc.isUTerm),
    termFvSubstVec_cons hc.isUTerm (by simp), termFvSubstVec_nil] at h
  obtain ⟨h₁, h₂⟩ := (adjoin_inj _ _ _ _).mp h
  refine ⟨?_, exists_eq_termBShift_of_termFvSubst_eq hc hu ((adjoin_inj _ _ _ _).mp h₂).1⟩
  rcases ha.isUTerm.case with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩)
  · simpa using h₁
  · rw [termFvSubst_fvar] at h₁
    split_ifs at h₁ with hx
    · have := hw.nth hx
      rw [h₁] at this
      simp at this
    · simp [qqFvar, qqBvar] at h₁
  · rw [termFvSubst_func hf hv] at h₁
    simp [qqFunc, qqBvar] at h₁

lemma IsBounded.of_fvSubst (hw : IsSemitermVec ℒₒᵣ (len w) 0 w) {n p : V}
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsBounded (Bootstrapping.fvSubst ℒₒᵣ w p)) :
    IsBounded p := by
  apply IsSemiformula.pi1_structural_induction
    (P := fun n p ↦ IsBounded (Bootstrapping.fvSubst ℒₒᵣ w p) → IsBounded p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp h
  · definability
  · simp
  · simp
  · simp
  · simp
  · intro n p q hp hq ihp ihq h
    rw [fvSubst_and hp.isUFormula hq.isUFormula, IsBounded.and_iff] at h
    exact IsBounded.and_iff.mpr ⟨ihp h.1, ihq h.2⟩
  · intro n p q hp hq ihp ihq h
    rw [fvSubst_or hp.isUFormula hq.isUFormula, IsBounded.or_iff] at h
    exact IsBounded.or_iff.mpr ⟨ihp h.1, ihq h.2⟩
  · intro n p hp ih h
    rw [fvSubst_all hp.isUFormula] at h
    obtain ⟨_, q, ⟨u, hu, rfl⟩, hq, he⟩ := IsBounded.of_all h
    have hb := ih (by simp [he, hq, Arithmetic.qqNLT])
    obtain ⟨p₁, p₂, rfl, h₁, -⟩ := exists_eq_or_of_fvSubst_eq hp.isUFormula he
    obtain ⟨hp₁, -⟩ := IsSemiformula.or.mp hp
    obtain ⟨v, hv, rfl, hvv⟩ := exists_eq_nrel_of_fvSubst_eq hp₁.isUFormula h₁
    obtain ⟨a, c, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha, hc⟩ : IsSemiterm ℒₒᵣ (n + 1) a ∧ IsSemiterm ℒₒᵣ (n + 1) c := by
      simpa using hp₁
    obtain ⟨rfl, t, ht, rfl⟩ :=
      eq_bvar_zero_and_exists_termBShift_of_termFvSubstVec_eq hw ha hc hu hvv
    exact IsBounded.ball ht (IsBounded.or_iff.mp hb).2
  · intro n p hp ih h
    rw [fvSubst_exs hp.isUFormula] at h
    obtain ⟨_, q, ⟨u, hu, rfl⟩, hq, he⟩ := IsBounded.of_ex h
    have hb := ih (by simp [he, hq, Arithmetic.qqLT])
    obtain ⟨p₁, p₂, rfl, h₁, -⟩ := exists_eq_and_of_fvSubst_eq hp.isUFormula he
    obtain ⟨hp₁, -⟩ := IsSemiformula.and.mp hp
    obtain ⟨v, hv, rfl, hvv⟩ := exists_eq_rel_of_fvSubst_eq hp₁.isUFormula h₁
    obtain ⟨a, c, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha, hc⟩ : IsSemiterm ℒₒᵣ (n + 1) a ∧ IsSemiterm ℒₒᵣ (n + 1) c := by
      simpa using hp₁
    obtain ⟨rfl, t, ht, rfl⟩ :=
      eq_bvar_zero_and_exists_termBShift_of_termFvSubstVec_eq hw ha hc hu hvv
    exact IsBounded.bex ht (IsBounded.and_iff.mp hb).2

lemma IsPrenexHierarchy.fvSubst {Γ : Polarity} {s : ℕ} (hw : IsSemitermVec ℒₒᵣ (len w) 0 w)
    {p : V} (hp : IsUFormula ℒₒᵣ p) (h : IsPrenexHierarchy Γ s p) :
    IsPrenexHierarchy Γ s (fvSubst ℒₒᵣ w p) := by
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp hp
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr
    ⟨_, fvSubst_qqToPrenex hθ', hθ.fvSubst hw hθ'⟩

end fvSubst

/-! ## Unshifting free variables -/

namespace TermFvUnshift

def blueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma “y z. !qqBvarDef y z”
  fvar := .mkSigma “y x. ∃ x', !subDef x' x 1 ∧ !qqFvarDef y x'”
  func := .mkSigma “y k g v v'. !qqFuncDef y k g v'”

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z) := ^#z
  fvar (_ x) := ^&(x - 1)
  func (_ k g _ v') := ^func k g v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by simp [blueprint]
  func_defined := .mk fun v ↦ by simp [blueprint]

end TermFvUnshift

/-- `termFvUnshift t` is the coded term `t` with each free variable `^&x` replaced by
`^&(x - 1)`. -/
noncomputable def termFvUnshift (t : V) : V := TermFvUnshift.construction.result ℒₒᵣ ![] t

noncomputable def termFvUnshiftVec (k v : V) : V :=
  TermFvUnshift.construction.resultVec ℒₒᵣ ![] k v

noncomputable def termFvUnshiftGraph : 𝚺ᴬ₁.Semisentence 2 :=
  TermFvUnshift.blueprint.result ℒₒᵣ

noncomputable def termFvUnshiftVecGraph : 𝚺ᴬ₁.Semisentence 3 :=
  TermFvUnshift.blueprint.resultVec ℒₒᵣ

instance termFvUnshift.defined :
    𝚺ᴬ₁-Function₁ (termFvUnshift : V → V) via termFvUnshiftGraph := .mk fun v ↦ by
  simpa [termFvUnshiftGraph, termFvUnshift] using!
    TermFvUnshift.construction.result_defined.defined v

instance termFvUnshiftVec.defined :
    𝚺ᴬ₁-Function₂ (termFvUnshiftVec : V → V → V) via termFvUnshiftVecGraph := .mk fun v ↦ by
  simpa [termFvUnshiftVecGraph, termFvUnshiftVec] using!
    TermFvUnshift.construction.resultVec_defined.defined v

instance termFvUnshift.definable : 𝚺ᴬ₁-Function₁ (termFvUnshift : V → V) :=
  termFvUnshift.defined.to_definable

instance termFvUnshiftVec.definable : 𝚺ᴬ₁-Function₂ (termFvUnshiftVec : V → V → V) :=
  termFvUnshiftVec.defined.to_definable

@[simp]
lemma termFvUnshift_bvar (z : V) : termFvUnshift ^#z = ^#z := by
  simp [termFvUnshift, TermFvUnshift.construction]

@[simp]
lemma termFvUnshift_fvar (x : V) : termFvUnshift ^&x = ^&(x - 1) := by
  simp [termFvUnshift, TermFvUnshift.construction]

@[simp]
lemma termFvUnshift_func {k g v : V} (hg : (ℒₒᵣ).IsFunc k g) (hv : IsUTermVec ℒₒᵣ k v) :
    termFvUnshift (^func k g v) = ^func k g (termFvUnshiftVec k v) := by
  simp [termFvUnshift, TermFvUnshift.construction, hg, hv]
  rfl

@[simp]
lemma len_termFvUnshiftVec {k v : V} (hv : IsUTermVec ℒₒᵣ k v) : len (termFvUnshiftVec k v) = k :=
  TermFvUnshift.construction.resultVec_lh ℒₒᵣ _ hv

@[simp]
lemma nth_termFvUnshiftVec {k v i : V} (hv : IsUTermVec ℒₒᵣ k v) (hi : i < k) :
    (termFvUnshiftVec k v).[i] = termFvUnshift v.[i] :=
  TermFvUnshift.construction.nth_resultVec ℒₒᵣ _ hv hi

lemma termFvUnshiftVec_cons {k t v : V} (ht : IsUTerm ℒₒᵣ t) (hv : IsUTermVec ℒₒᵣ k v) :
    termFvUnshiftVec (k + 1) (t ∷ v) = termFvUnshift t ∷ termFvUnshiftVec k v :=
  TermFvUnshift.construction.resultVec_cons ℒₒᵣ ![] hv ht

@[simp]
lemma termFvUnshiftVec_nil : termFvUnshiftVec 0 (0 : V) = 0 :=
  TermFvUnshift.construction.resultVec_nil ℒₒᵣ _

@[simp]
lemma termFvUnshiftVec_cons₁ {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvUnshiftVec 1 (?[t] : V) = ?[termFvUnshift t] := by
  simpa using termFvUnshiftVec_cons ht IsUTermVec.empty

@[simp]
lemma termFvUnshiftVec_cons₂ {t₁ t₂ : V} (ht₁ : IsUTerm ℒₒᵣ t₁) (ht₂ : IsUTerm ℒₒᵣ t₂) :
    termFvUnshiftVec 2 (?[t₁, t₂] : V) = ?[termFvUnshift t₁, termFvUnshift t₂] := by
  rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two], termFvUnshiftVec_cons] <;> simp [*]

lemma IsUTerm.termFvUnshift {t : V} (ht : IsUTerm ℒₒᵣ t) : IsUTerm ℒₒᵣ (termFvUnshift t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z
    simp
  · intro x
    simp
  · intro k g v hg hv ih
    rw [termFvUnshift_func hg hv]
    apply IsUTerm.func hg
    constructor
    · simp [hv]
    · intro i hi
      rw [nth_termFvUnshiftVec hv hi]
      exact ih i hi

lemma IsUTermVec.termFvUnshiftVec {k v : V} (hv : IsUTermVec ℒₒᵣ k v) :
    IsUTermVec ℒₒᵣ k (termFvUnshiftVec k v) := by
  constructor
  · simp [hv]
  · intro i hi
    rw [nth_termFvUnshiftVec hv hi]
    exact (hv.nth hi).termFvUnshift

lemma termFvUnshift_termShift {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvUnshift (termShift ℒₒᵣ t) = t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z
    simp
  · intro x
    simp
  · intro k g v hg hv ih
    rw [termShift_func hg hv, termFvUnshift_func hg hv.termShiftVec]
    apply qqFunc_inj.mpr
    use rfl, rfl
    apply nth_ext' k (by simp [hv.termShiftVec]) hv.lh.symm
    intro i hi
    rw [nth_termFvUnshiftVec hv.termShiftVec hi, nth_termShiftVec hv hi, ih i hi]

lemma termFvUnshift_termBShift {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvUnshift (termBShift ℒₒᵣ t) = termBShift ℒₒᵣ (termFvUnshift t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z
    simp
  · intro x
    simp
  · intro k g v hg hv ih
    rw [termBShift_func hg hv, termFvUnshift_func hg hv.termBShiftVec,
      termFvUnshift_func hg hv, termBShift_func hg hv.termFvUnshiftVec]
    apply qqFunc_inj.mpr
    use rfl, rfl
    apply nth_ext' k (by simp [hv.termBShiftVec]) (by simp [hv.termFvUnshiftVec])
    intro i hi
    rw [nth_termFvUnshiftVec hv.termBShiftVec hi, nth_termBShiftVec hv hi,
      nth_termBShiftVec hv.termFvUnshiftVec hi, nth_termFvUnshiftVec hv hi, ih i hi]

lemma termFvUnshiftVec_termShiftVec {k v : V} (hv : IsUTermVec ℒₒᵣ k v) :
    termFvUnshiftVec k (termShiftVec ℒₒᵣ k v) = v := by
  apply nth_ext' k (by simp [hv.termShiftVec]) hv.lh.symm
  intro i hi
  rw [nth_termFvUnshiftVec hv.termShiftVec hi, nth_termShiftVec hv hi,
    termFvUnshift_termShift (hv.nth hi)]

namespace FvUnshift

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y param k R v. ∃ v', !termFvUnshiftVecGraph v' k v ∧ !qqRelDef y k R v'”
  nrel := .mkSigma “y param k R v. ∃ v', !termFvUnshiftVecGraph v' k v ∧ !qqNRelDef y k R v'”
  verum := .mkSigma “y param. !qqVerumDef y”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p q p' q'. !qqAndDef y p' q'”
  or := .mkSigma “y param p q p' q'. !qqOrDef y p' q'”
  all := .mkSigma “y param p ys. ∃ p', !nthDef p' ys 0 ∧ !qqAllDef y p'”
  exs := .mkSigma “y param p ys. ∃ p', !nthDef p' ys 0 ∧ !qqExsDef y p'”

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel _ k R v := ^rel k R (termFvUnshiftVec k v)
  nrel _ k R v := ^nrel k R (termFvUnshiftVec k v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ p q := p ^⋏ q
  or _ _ _ p q := p ^⋎ q
  all _ _ ys := ^∀ ys.[0]
  exs _ _ ys := ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end FvUnshift

/-- `fvUnshift p` is the coded formula `p` with each free variable `^&x` replaced by `^&(x - 1)`;
it undoes `shift`. -/
noncomputable def fvUnshift (p : V) : V := FvUnshift.construction.result ℒₒᵣ 0 p

@[simp]
lemma fvUnshift_rel {k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    fvUnshift (^rel k R v) = ^rel k R (termFvUnshiftVec k v) := by
  simp [fvUnshift, hR, hv, FvUnshift.construction]

@[simp]
lemma fvUnshift_nrel {k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    fvUnshift (^nrel k R v) = ^nrel k R (termFvUnshiftVec k v) := by
  simp [fvUnshift, hR, hv, FvUnshift.construction]

@[simp]
lemma fvUnshift_verum : fvUnshift (^⊤ : V) = ^⊤ := by
  simp [fvUnshift, FvUnshift.construction]

@[simp]
lemma fvUnshift_falsum : fvUnshift (^⊥ : V) = ^⊥ := by
  simp [fvUnshift, FvUnshift.construction]

@[simp]
lemma fvUnshift_and {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    fvUnshift (p ^⋏ q) = fvUnshift p ^⋏ fvUnshift q := by
  simp [fvUnshift, hp, hq, FvUnshift.construction]

@[simp]
lemma fvUnshift_or {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    fvUnshift (p ^⋎ q) = fvUnshift p ^⋎ fvUnshift q := by
  simp [fvUnshift, hp, hq, FvUnshift.construction]

@[simp]
lemma fvUnshift_all {p : V} (hp : IsUFormula ℒₒᵣ p) : fvUnshift (^∀ p) = ^∀ (fvUnshift p) := by
  simp [fvUnshift, hp, FvUnshift.construction]

@[simp]
lemma fvUnshift_exs {p : V} (hp : IsUFormula ℒₒᵣ p) : fvUnshift (^∃ p) = ^∃ (fvUnshift p) := by
  simp [fvUnshift, hp, FvUnshift.construction]

lemma fvUnshift_shift {p : V} (hp : IsUFormula ℒₒᵣ p) : fvUnshift (shift ℒₒᵣ p) = p := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv
    rw [shift_rel hR hv, fvUnshift_rel hR hv.termShiftVec, termFvUnshiftVec_termShiftVec hv]
  · intro k R v hR hv
    rw [shift_nrel hR hv, fvUnshift_nrel hR hv.termShiftVec, termFvUnshiftVec_termShiftVec hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [shift_and hp hq, fvUnshift_and hp.shift hq.shift, ihp, ihq]
  · intro p q hp hq ihp ihq
    rw [shift_or hp hq, fvUnshift_or hp.shift hq.shift, ihp, ihq]
  · intro p hp ih
    rw [shift_all hp, fvUnshift_all hp.shift, ih]
  · intro p hp ih
    rw [shift_exs hp, fvUnshift_exs hp.shift, ih]

lemma IsUFormula.fvUnshift {p : V} (hp : IsUFormula ℒₒᵣ p) : IsUFormula ℒₒᵣ (fvUnshift p) := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv
    simp [hR, hv, hv.termFvUnshiftVec]
  · intro k R v hR hv
    simp [hR, hv, hv.termFvUnshiftVec]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    simp [hp, hq, ihp, ihq]
  · intro p q hp hq ihp ihq
    simp [hp, hq, ihp, ihq]
  · intro p hp ih
    simp [hp, ih]
  · intro p hp ih
    simp [hp, ih]

lemma fvUnshift_qqToPrenex {Γ : Polarity} {s : ℕ} {θ : V} (hθ : IsUFormula ℒₒᵣ θ) :
    fvUnshift (qqToPrenex Γ s θ) = qqToPrenex Γ s (fvUnshift θ) := by
  induction s generalizing Γ with
  | zero => simp
  | succ s ih => cases Γ <;> simp [isUFormula_qqToPrenex.mpr hθ, ih]

section

variable {t q : V} (ht : IsUTerm ℒₒᵣ t) (hq : IsUFormula ℒₒᵣ q)
include ht hq

lemma fvUnshift_qqBall :
    fvUnshift (qqBall (termBShift ℒₒᵣ t) q) =
      qqBall (termBShift ℒₒᵣ (termFvUnshift t)) (fvUnshift q) := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[^#0, termBShift ℒₒᵣ t] : V) := by simp [ht.termBShift]
  have hn : IsUFormula ℒₒᵣ (qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by
    simp [qqNLT, ht.termBShift]
  rw [qqBall, fvUnshift_all (by simp [hn, hq]), fvUnshift_or hn hq, qqNLT,
    fvUnshift_nrel (by simp) hv]
  simp [qqBall, qqNLT, ht.termBShift, termFvUnshift_termBShift ht]

lemma fvUnshift_qqBex :
    fvUnshift (qqBex (termBShift ℒₒᵣ t) q) =
      qqBex (termBShift ℒₒᵣ (termFvUnshift t)) (fvUnshift q) := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[^#0, termBShift ℒₒᵣ t] : V) := by simp [ht.termBShift]
  have hn : IsUFormula ℒₒᵣ (qqLT (^#0 : V) (termBShift ℒₒᵣ t)) := by
    simp [qqLT, ht.termBShift]
  rw [qqBex, fvUnshift_exs (by simp [hn, hq]), fvUnshift_and hn hq, qqLT,
    fvUnshift_rel (by simp) hv]
  simp [qqBex, qqLT, ht.termBShift, termFvUnshift_termBShift ht]

end

lemma IsBounded.fvUnshift {p : V} (hp : IsUFormula ℒₒᵣ p) (h : IsBounded p) :
    IsBounded (fvUnshift p) := by
  suffices ∀ p : V, IsBounded p → IsUFormula ℒₒᵣ p → IsBounded (Bootstrapping.fvUnshift p) from
    this p h hp
  apply IsBounded.induction 𝚷
    (P := fun p ↦ IsUFormula ℒₒᵣ p → IsBounded (Bootstrapping.fvUnshift p)) (by definability)
  · simp
  · simp
  · intro k r v h
    obtain ⟨hr, hv⟩ := IsUFormula.rel.mp h
    simp [hr, hv]
  · intro k r v h
    obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp h
    simp [hr, hv]
  · intro p q _ _ ihp ihq h
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  · intro p q _ _ ihp ihq h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  · intro t q ht _ ih h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    rw [fvUnshift_qqBall ht hq]
    exact IsBounded.ball ht.termFvUnshift (ih hq)
  · intro t q ht _ ih h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBex]
    rw [fvUnshift_qqBex ht hq]
    exact IsBounded.bex ht.termFvUnshift (ih hq)

lemma IsPrenexHierarchy.fvUnshift {Γ : Polarity} {s : ℕ} {p : V} (hp : IsUFormula ℒₒᵣ p)
    (h : IsPrenexHierarchy Γ s p) : IsPrenexHierarchy Γ s (fvUnshift p) := by
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp hp
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr
    ⟨_, fvUnshift_qqToPrenex hθ', hθ.fvUnshift hθ'⟩

end Bootstrapping
end FFL.FirstOrder.Arithmetic
