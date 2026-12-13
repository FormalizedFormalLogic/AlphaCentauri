module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Substitution

/-!
# Numeral assignments and truth by complexity

## References

- [HP98, Theorem I.1.75]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section FvAssignment

variable {Γ : SigmaPiDelta} {m : ℕ}

open Arithmetic (numeral numeralGraph numeral_uterm numeral_semiterm numeral_substs qqNLT qqLT)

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
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz =>
    simp [hz]
  | fvar x =>
    simp
  | func k g v hg hv ih =>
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
  induction ht using IsUTerm.induction' 𝚺 with
  | definable => definability
  | bvar z =>
    simp
  | fvar x =>
    simp
  | func k g v hg hv ih =>
    rw [termShift_func hg hv, termFvAssign_func hg hv.termShiftVec, termFvAssign_func hg hv]
    apply qqFunc_inj.mpr
    use rfl, rfl
    apply nth_ext' k (by simp [hv.termShiftVec]) (by simp [hv])
    intro i hi
    rw [nth_termFvAssignVec hv.termShiftVec hi, nth_termShiftVec hv hi,
      nth_termFvAssignVec hv hi, ih i hi]

lemma termFvAssign_termBShift {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvAssign f (termBShift ℒₒᵣ t) = termBShift ℒₒᵣ (termFvAssign f t) := by
  induction ht using IsUTerm.induction' 𝚺 with
  | definable => definability
  | bvar z =>
    simp
  | fvar x =>
    simp [termBShift_zero (numeral_semiterm 0 f.[x])]
  | func k g v hg hv ih =>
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
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz =>
    simp [nth_termFvAssignVec hw.isUTerm hz]
  | fvar x =>
    simp [numeral_substs hw.termFvAssignVec]
  | func k g v hg hv ih =>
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
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R v hR hv =>
    simp [hR, hv.isUTerm, hv.termFvAssignVec]
  | nrel n k R v hR hv =>
    simp [hR, hv.isUTerm, hv.termFvAssignVec]
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  | or n p q hp hq ihp ihq =>
    simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  | all n p hp ihp =>
    simp [hp.isUFormula, ihp]
  | exs n p hp ihp =>
    simp [hp.isUFormula, ihp]

lemma IsUFormula.fvAssign {p : V} (hp : IsUFormula ℒₒᵣ p) : IsUFormula ℒₒᵣ (fvAssign f p) :=
  hp.isSemiformula.fvAssign.isUFormula

lemma fvAssign_neg {p : V} (hp : IsUFormula ℒₒᵣ p) :
    fvAssign f (neg ℒₒᵣ p) = neg ℒₒᵣ (fvAssign f p) := by
  induction hp using IsUFormula.induction1' 𝚺 with
  | definable => definability
  | rel k R v hR hv =>
    rw [neg_rel hR hv, fvAssign_nrel hR hv, fvAssign_rel hR hv, neg_rel hR hv.termFvAssignVec]
  | nrel k R v hR hv =>
    rw [neg_nrel hR hv, fvAssign_rel hR hv, fvAssign_nrel hR hv, neg_nrel hR hv.termFvAssignVec]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq =>
    rw [neg_and hp hq, fvAssign_or hp.neg hq.neg, fvAssign_and hp hq,
      neg_and hp.fvAssign hq.fvAssign, ihp, ihq]
  | or p q hp hq ihp ihq =>
    rw [neg_or hp hq, fvAssign_and hp.neg hq.neg, fvAssign_or hp hq,
      neg_or hp.fvAssign hq.fvAssign, ihp, ihq]
  | all p hp ih =>
    rw [neg_all hp, fvAssign_exs hp.neg, fvAssign_all hp, neg_all hp.fvAssign, ih]
  | exs p hp ih =>
    rw [neg_ex hp, fvAssign_all hp.neg, fvAssign_exs hp, neg_ex hp.fvAssign, ih]

@[simp]
lemma formulaComplexity_fvAssign {p : V} :
    IsUFormula ℒₒᵣ p → formulaComplexity ℒₒᵣ (fvAssign f p) = formulaComplexity ℒₒᵣ p := by
  intro hp
  induction hp using IsUFormula.ISigma1.sigma1_succ_induction' with
  | definable => definability
  | rel k r v hr hv => simp [hr, hv, hv.termFvAssignVec]
  | nrel k r v hr hv => simp [hr, hv, hv.termFvAssignVec]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq => simp [hp, hq, hp.fvAssign, hq.fvAssign, ihp, ihq]
  | or p q hp hq ihp ihq => simp [hp, hq, hp.fvAssign, hq.fvAssign, ihp, ihq]
  | all p hp ihp => simp [hp, hp.fvAssign, ihp]
  | exs p hp ihp => simp [hp, hp.fvAssign, ihp]

lemma fvAssign_shift {b p : V} (hp : IsUFormula ℒₒᵣ p) :
    fvAssign (b ∷ f) (shift ℒₒᵣ p) = fvAssign f p := by
  induction hp using IsUFormula.induction1' 𝚺 with
  | definable => definability
  | rel k R v hR hv =>
    rw [shift_rel hR hv, fvAssign_rel hR hv.termShiftVec, fvAssign_rel hR hv,
      termFvAssignVec_termShiftVec hv]
  | nrel k R v hR hv =>
    rw [shift_nrel hR hv, fvAssign_nrel hR hv.termShiftVec, fvAssign_nrel hR hv,
      termFvAssignVec_termShiftVec hv]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq =>
    rw [shift_and hp hq, fvAssign_and hp.shift hq.shift, fvAssign_and hp hq, ihp, ihq]
  | or p q hp hq ihp ihq =>
    rw [shift_or hp hq, fvAssign_or hp.shift hq.shift, fvAssign_or hp hq, ihp, ihq]
  | all p hp ih =>
    rw [shift_all hp, fvAssign_all hp.shift, fvAssign_all hp, ih]
  | exs p hp ih =>
    rw [shift_exs hp, fvAssign_exs hp.shift, fvAssign_exs hp, ih]

lemma fvAssign_subst {n m w p : V} (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n p) :
    fvAssign f (subst ℒₒᵣ w p) = subst ℒₒᵣ (termFvAssignVec n f w) (fvAssign f p) := by
  revert m w
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R v hR hv =>
    intro m w hw
    rw [substs_rel hR hv.isUTerm, fvAssign_rel hR (hw.termSubstVec hv).isUTerm,
      fvAssign_rel hR hv.isUTerm, substs_rel hR hv.termFvAssignVec.isUTerm,
      termFvAssignVec_termSubstVec hw hv]
  | nrel n k R v hR hv =>
    intro m w hw
    rw [substs_nrel hR hv.isUTerm, fvAssign_nrel hR (hw.termSubstVec hv).isUTerm,
      fvAssign_nrel hR hv.isUTerm, substs_nrel hR hv.termFvAssignVec.isUTerm,
      termFvAssignVec_termSubstVec hw hv]
  | verum =>
    intros
    simp
  | falsum =>
    intros
    simp
  | and n p q hp hq ihp ihq =>
    intro m w hw
    rw [substs_and hp.isUFormula hq.isUFormula,
      fvAssign_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      fvAssign_and hp.isUFormula hq.isUFormula,
      substs_and hp.fvAssign.isUFormula hq.fvAssign.isUFormula, ihp hw, ihq hw]
  | or n p q hp hq ihp ihq =>
    intro m w hw
    rw [substs_or hp.isUFormula hq.isUFormula,
      fvAssign_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      fvAssign_or hp.isUFormula hq.isUFormula,
      substs_or hp.fvAssign.isUFormula hq.fvAssign.isUFormula, ihp hw, ihq hw]
  | all n p hp ih =>
    intro m w hw
    rw [substs_all hp.isUFormula, fvAssign_all (hp.subst hw.qVec).isUFormula,
      fvAssign_all hp.isUFormula, substs_all hp.fvAssign.isUFormula, ih hw.qVec,
      termFvAssignVec_qVec hw]
  | exs n p hp ih =>
    intro m w hw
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
  intro p hp
  induction hp using IsBounded.induction' 𝚷 with
  | definable => definability
  | verum => simp
  | falsum => simp
  | rel k r v =>
    intro h
    obtain ⟨hr, hv⟩ := IsUFormula.rel.mp h
    simp [hr, hv]
  | nrel k r v =>
    intro h
    obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp h
    simp [hr, hv]
  | and p q _ _ ihp ihq =>
    intro h
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  | or p q _ _ ihp ihq =>
    intro h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  | ball t q ht _ ih =>
    intro h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    rw [fvAssign_qqBall ht hq]
    exact IsBounded.ball ht.isSemiterm.termFvAssign.isUTerm (ih hq)
  | bex t q ht _ ih =>
    intro h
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
  induction ht using IsUTerm.induction' 𝚺 with
  | definable => definability
  | bvar z =>
    intro _
    simp
  | fvar x =>
    intro h
    simp at h
  | func k g v hg hv ih =>
    intro h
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
  induction hp using IsUFormula.induction1' 𝚺 with
  | definable => definability
  | rel k R v hR hv =>
    intro h
    rw [shift_rel hR hv, qqRel_inj] at h
    rw [fvAssign_rel hR hv, termFvAssignVec_eq_self hv h.2.2]
  | nrel k R v hR hv =>
    intro h
    rw [shift_nrel hR hv, qqNRel_inj] at h
    rw [fvAssign_nrel hR hv, termFvAssignVec_eq_self hv h.2.2]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq =>
    intro h
    rw [shift_and hp hq, qqAnd_inj] at h
    rw [fvAssign_and hp hq, ihp h.1, ihq h.2]
  | or p q hp hq ihp ihq =>
    intro h
    rw [shift_or hp hq, qqOr_inj] at h
    rw [fvAssign_or hp hq, ihp h.1, ihq h.2]
  | all p hp ih =>
    intro h
    rw [shift_all hp, qqAll_inj] at h
    rw [fvAssign_all hp, ih h]
  | exs p hp ih =>
    intro h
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
  induction ht using IsUTerm.induction' 𝚺 with
  | definable => definability
  | bvar z =>
    simp
  | fvar x =>
    simp [h x]
  | func k g' v hg hv ih =>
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
  · induction hp using IsUFormula.induction1' 𝚺 with
    | definable => definability
    | rel k R v hR hv =>
      rw [fvAssign_rel hR hv, fvAssign_rel hR hv, termFvAssignVec_congr h hv]
    | nrel k R v hR hv =>
      rw [fvAssign_nrel hR hv, fvAssign_nrel hR hv, termFvAssignVec_congr h hv]
    | verum => simp
    | falsum => simp
    | and p q hp hq ihp ihq =>
      rw [fvAssign_and hp hq, fvAssign_and hp hq, ihp, ihq]
    | or p q hp hq ihp ihq =>
      rw [fvAssign_or hp hq, fvAssign_or hp hq, ihp, ihq]
    | all p hp ih =>
      rw [fvAssign_all hp, fvAssign_all hp, ih]
    | exs p hp ih =>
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
  intro p hp
  induction hp using IsBounded.induction' 𝚷 with
  | definable => definability
  | verum => simp
  | falsum => simp
  | rel k r v =>
    intro h
    obtain ⟨hr, hv⟩ := IsUFormula.rel.mp h
    simp [hr, hv]
  | nrel k r v =>
    intro h
    obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp h
    simp [hr, hv]
  | and p q _ _ ihp ihq =>
    intro h
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  | or p q _ _ ihp ihq =>
    intro h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  | ball t q ht _ ih =>
    intro h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    have hts : IsSemiterm ℒₒᵣ (termBV ℒₒᵣ t) t := IsSemiterm.def.mpr ⟨ht, le_rfl⟩
    rw [fvSubst_qqBall hw ht hq]
    exact IsBounded.ball (hts.termFvSubst (hw.weaken (by simp))).isUTerm (ih hq)
  | bex t q ht _ ih =>
    intro h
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
  induction ht using IsUTerm.induction' 𝚺 with
  | definable => definability
  | bvar z =>
    simp
  | fvar x =>
    simp
  | func k g v hg hv ih =>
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
  induction ht using IsUTerm.induction' 𝚺 with
  | definable => definability
  | bvar z =>
    simp
  | fvar x =>
    simp
  | func k g v hg hv ih =>
    rw [termShift_func hg hv, termFvUnshift_func hg hv.termShiftVec]
    apply qqFunc_inj.mpr
    use rfl, rfl
    apply nth_ext' k (by simp [hv.termShiftVec]) hv.lh.symm
    intro i hi
    rw [nth_termFvUnshiftVec hv.termShiftVec hi, nth_termShiftVec hv hi, ih i hi]

lemma termFvUnshift_termBShift {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFvUnshift (termBShift ℒₒᵣ t) = termBShift ℒₒᵣ (termFvUnshift t) := by
  induction ht using IsUTerm.induction' 𝚺 with
  | definable => definability
  | bvar z =>
    simp
  | fvar x =>
    simp
  | func k g v hg hv ih =>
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
  induction hp using IsUFormula.induction1' 𝚺 with
  | definable => definability
  | rel k R v hR hv =>
    rw [shift_rel hR hv, fvUnshift_rel hR hv.termShiftVec, termFvUnshiftVec_termShiftVec hv]
  | nrel k R v hR hv =>
    rw [shift_nrel hR hv, fvUnshift_nrel hR hv.termShiftVec, termFvUnshiftVec_termShiftVec hv]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq =>
    rw [shift_and hp hq, fvUnshift_and hp.shift hq.shift, ihp, ihq]
  | or p q hp hq ihp ihq =>
    rw [shift_or hp hq, fvUnshift_or hp.shift hq.shift, ihp, ihq]
  | all p hp ih =>
    rw [shift_all hp, fvUnshift_all hp.shift, ih]
  | exs p hp ih =>
    rw [shift_exs hp, fvUnshift_exs hp.shift, ih]

lemma IsUFormula.fvUnshift {p : V} (hp : IsUFormula ℒₒᵣ p) : IsUFormula ℒₒᵣ (fvUnshift p) := by
  induction hp using IsUFormula.induction1' 𝚺 with
  | definable => definability
  | rel k R v hR hv => simp [hR, hv, hv.termFvUnshiftVec]
  | nrel k R v hR hv => simp [hR, hv, hv.termFvUnshiftVec]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq => simp [hp, hq, ihp, ihq]
  | or p q hp hq ihp ihq => simp [hp, hq, ihp, ihq]
  | all p hp ih => simp [hp, ih]
  | exs p hp ih => simp [hp, ih]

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
  intro p hp
  induction hp using IsBounded.induction' 𝚷 with
  | definable => definability
  | verum => simp
  | falsum => simp
  | rel k r v =>
    intro h
    obtain ⟨hr, hv⟩ := IsUFormula.rel.mp h
    simp [hr, hv]
  | nrel k r v =>
    intro h
    obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp h
    simp [hr, hv]
  | and p q _ _ ihp ihq =>
    intro h
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  | or p q _ _ ihp ihq =>
    intro h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    simpa [hp, hq] using ⟨ihp hp, ihq hq⟩
  | ball t q ht _ ih =>
    intro h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    rw [fvUnshift_qqBall ht hq]
    exact IsBounded.ball ht.termFvUnshift (ih hq)
  | bex t q ht _ ih =>
    intro h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBex]
    rw [fvUnshift_qqBex ht hq]
    exact IsBounded.bex ht.termFvUnshift (ih hq)

lemma IsPrenexHierarchy.fvUnshift {Γ : Polarity} {s : ℕ} {p : V} (hp : IsUFormula ℒₒᵣ p)
    (h : IsPrenexHierarchy Γ s p) : IsPrenexHierarchy Γ s (fvUnshift p) := by
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp hp
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr
    ⟨_, fvUnshift_qqToPrenex hθ', hθ.fvUnshift hθ'⟩

end FvAssignment

section Combination

open Arithmetic (numeral)

/-! ## The class -/

section isReadable

variable (k : ℕ)

/-- The prenex classes read directly: at most `k` quantifiers of either polarity, or `k + 1`
quantifiers beginning with a universal one. -/
def IsAtomLevel (Γ : Polarity) (s : ℕ) : Prop := s ≤ k ∨ Γ = 𝚷 ∧ s = k + 1

/-- `p` is a prenex formula with a `𝚫ᴬ₀` matrix and at most `k` quantifiers. -/
def IsPrenexAtMost (p : V) : Prop := ∃ Γ, ∃ s ≤ k, IsPrenexHierarchy Γ s p

/-- `p` is a prenex formula with a `𝚫ᴬ₀` matrix whose class is read directly. -/
def IsPrenexAtom (p : V) : Prop := ∃ Γ s, IsAtomLevel k Γ s ∧ IsPrenexHierarchy Γ s p

/-- `p` is built from formulas of `IsPrenexAtMost k` by `^⋏` and `^⋎`, nested at most `D` deep. -/
def IsCombination : ℕ → V → Prop
  | 0 => IsPrenexAtMost k
  | D + 1 => fun p ↦ IsCombination D p ∨
      (∃ p₁ < p, ∃ p₂ < p, p = p₁ ^⋏ p₂ ∧ IsCombination D p₁ ∧ IsCombination D p₂) ∨
      (∃ p₁ < p, ∃ p₂ < p, p = p₁ ^⋎ p₂ ∧ IsCombination D p₁ ∧ IsCombination D p₂)

/-- The class of formulas read by `ReadableSatisfaction k D`. -/
def IsReadable (D : ℕ) (p : V) : Prop :=
  IsCombination k D p ∨ (∃ q < p, p = ^∀ q ∧ IsCombination k D q) ∨
    IsPrenexHierarchy 𝚷 (k + 1) p

end isReadable

section Structure

variable {k D : ℕ} {Γ : Polarity} {s : ℕ} {p q θ : V}

lemma IsAtomLevel.of_le (h : s ≤ k) : IsAtomLevel k Γ s := Or.inl h

lemma IsPrenexAtMost.isPrenexAtom (h : IsPrenexAtMost k p) : IsPrenexAtom k p := by
  obtain ⟨Γ, s, hs, h⟩ := h
  exact ⟨Γ, s, .of_le hs, h⟩

lemma IsPrenexAtMost.of_isBounded (h : IsBounded p) : IsPrenexAtMost k p := ⟨𝚺, 0, by simp, h⟩

lemma isPrenexAtom_iff :
    IsPrenexAtom k p ↔ IsPrenexAtMost k p ∨ IsPrenexHierarchy 𝚷 (k + 1) p := by
  constructor
  · rintro ⟨Γ, s, hs | ⟨rfl, rfl⟩, h⟩
    · exact Or.inl ⟨Γ, s, hs, h⟩
    · exact Or.inr h
  · rintro (h | h)
    · exact h.isPrenexAtom
    · exact ⟨𝚷, k + 1, Or.inr ⟨rfl, rfl⟩, h⟩

lemma IsPrenexAtom.exists_qqToPrenex (h : IsPrenexAtom k p) :
    ∃ Γ s θ, IsAtomLevel k Γ s ∧ p = qqToPrenex Γ s θ ∧ IsBounded θ := by
  obtain ⟨Γ, s, hs, h⟩ := h
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  exact ⟨Γ, s, θ, hs, rfl, hθ⟩

lemma IsPrenexAtom.of_qqToPrenex (hs : IsAtomLevel k Γ s) (hθ : IsBounded θ) :
    IsPrenexAtom k (qqToPrenex Γ s θ) :=
  ⟨Γ, s, hs, isPrenexHierarchy_iff_exists_qqToPrenex.mpr ⟨θ, rfl, hθ⟩⟩

lemma IsPrenexAtMost.of_qqToPrenex (hs : s ≤ k) (hθ : IsBounded θ) :
    IsPrenexAtMost k (qqToPrenex Γ s θ) :=
  ⟨Γ, s, hs, isPrenexHierarchy_iff_exists_qqToPrenex.mpr ⟨θ, rfl, hθ⟩⟩

lemma IsPrenexAtom.isBounded_of_and (h : IsPrenexAtom k (p ^⋏ q)) : IsBounded (p ^⋏ q) := by
  obtain ⟨Γ, s, θ, -, he, hθ⟩ := h.exists_qqToPrenex
  obtain rfl := qqToPrenex_eq_and he.symm
  simpa [he] using hθ

lemma IsPrenexAtom.isBounded_of_or (h : IsPrenexAtom k (p ^⋎ q)) : IsBounded (p ^⋎ q) := by
  obtain ⟨Γ, s, θ, -, he, hθ⟩ := h.exists_qqToPrenex
  obtain rfl := qqToPrenex_eq_or he.symm
  simpa [he] using hθ

/-- A prenex atom beginning with `^∀` is the universal quantification of a prenex formula with at
most `k` quantifiers. -/
lemma IsPrenexAtom.exists_of_all (h : IsPrenexAtom k (^∀ p)) :
    ∃ s θ, s ≤ k ∧ p = qqToPrenex 𝚺 s θ ∧ IsBounded θ := by
  obtain ⟨Γ, s, θ, hs, he, hθ⟩ := h.exists_qqToPrenex
  rcases s with _ | s
  · have hb : IsBounded (^∀ p) := by
      rw [he]
      simpa using hθ
    obtain ⟨_, q, -, hq, rfl⟩ := IsBounded.of_all hb
    exact ⟨0, _, by simp, rfl, IsBounded.or_iff.mpr ⟨by simp [Arithmetic.qqNLT], hq⟩⟩
  · cases Γ
    · simp [qqExs, qqAll] at he
    · change ^∀ p = ^∀ (qqToPrenex 𝚺 s θ) at he
      exact ⟨s, θ, by rcases hs with hs | ⟨-, hs⟩ <;> omega, (qqAll_inj _ _).mp he, hθ⟩

lemma IsPrenexAtom.exists_of_exs (h : IsPrenexAtom k (^∃ p)) :
    ∃ s θ, s ≤ k ∧ p = qqToPrenex 𝚷 s θ ∧ IsBounded θ := by
  obtain ⟨Γ, s, θ, hs, he, hθ⟩ := h.exists_qqToPrenex
  rcases s with _ | s
  · have hb : IsBounded (^∃ p) := by
      rw [he]
      simpa using hθ
    obtain ⟨_, q, -, hq, rfl⟩ := IsBounded.of_ex hb
    exact ⟨0, _, by simp, rfl, IsBounded.and_iff.mpr ⟨by simp [Arithmetic.qqLT], hq⟩⟩
  · rcases Γ
    · change ^∃ p = ^∃ (qqToPrenex 𝚷 s θ) at he
      exact ⟨s, θ, by rcases hs with hs | ⟨h, -⟩ <;> simp_all; omega, (qqExs_inj _ _).mp he, hθ⟩
    · simp [qqExs, qqAll] at he

lemma IsPrenexAtMost.of_all (h : IsPrenexAtom k (^∀ p)) : IsPrenexAtMost k p := by
  obtain ⟨s, θ, hs, rfl, hθ⟩ := h.exists_of_all
  exact .of_qqToPrenex hs hθ

lemma IsPrenexAtMost.of_exs (h : IsPrenexAtom k (^∃ p)) : IsPrenexAtMost k p := by
  obtain ⟨s, θ, hs, rfl, hθ⟩ := h.exists_of_exs
  exact .of_qqToPrenex hs hθ

lemma IsPrenexAtMost.of_and (h : IsPrenexAtom k (p ^⋏ q)) :
    IsPrenexAtMost k p ∧ IsPrenexAtMost k q :=
  have h' := IsBounded.and_iff.mp h.isBounded_of_and
  ⟨.of_isBounded h'.1, .of_isBounded h'.2⟩

lemma IsPrenexAtMost.of_or (h : IsPrenexAtom k (p ^⋎ q)) :
    IsPrenexAtMost k p ∧ IsPrenexAtMost k q :=
  have h' := IsBounded.or_iff.mp h.isBounded_of_or
  ⟨.of_isBounded h'.1, .of_isBounded h'.2⟩

lemma IsCombination.succ (h : IsCombination k D p) : IsCombination k (D + 1) p := Or.inl h

lemma IsCombination.mono {D' : ℕ} (h : IsCombination k D p) (hD : D ≤ D') :
    IsCombination k D' p := by
  induction hD with
  | refl => exact h
  | step _ ih => exact ih.succ

lemma IsCombination.of_isPrenexAtMost (h : IsPrenexAtMost k p) : IsCombination k D p :=
  IsCombination.mono (D := 0) h (Nat.zero_le D)

lemma IsCombination.and (hp : IsCombination k D p) (hq : IsCombination k D q) :
    IsCombination k (D + 1) (p ^⋏ q) :=
  Or.inr <| Or.inl ⟨p, by simp, q, by simp, rfl, hp, hq⟩

lemma IsCombination.or (hp : IsCombination k D p) (hq : IsCombination k D q) :
    IsCombination k (D + 1) (p ^⋎ q) :=
  Or.inr <| Or.inr ⟨p, by simp, q, by simp, rfl, hp, hq⟩

/-- A combination is a prenex formula with at most `k` quantifiers, or a conjunction or a
disjunction of combinations of smaller depth. -/
lemma IsCombination.cases (h : IsCombination k D p) :
    IsPrenexAtMost k p ∨ ∃ D', D = D' + 1 ∧
      ((∃ p₁ p₂, p = p₁ ^⋏ p₂ ∧ IsCombination k D' p₁ ∧ IsCombination k D' p₂) ∨
        (∃ p₁ p₂, p = p₁ ^⋎ p₂ ∧ IsCombination k D' p₁ ∧ IsCombination k D' p₂)) := by
  induction D generalizing p with
  | zero => exact Or.inl h
  | succ D ih =>
    rcases h with h | ⟨p₁, -, p₂, -, rfl, h₁, h₂⟩ | ⟨p₁, -, p₂, -, rfl, h₁, h₂⟩
    · rcases ih h with h | ⟨D', rfl, ⟨p₁, p₂, rfl, h₁, h₂⟩ | ⟨p₁, p₂, rfl, h₁, h₂⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨D' + 1, rfl, Or.inl ⟨p₁, p₂, rfl, h₁.succ, h₂.succ⟩⟩
      · exact Or.inr ⟨D' + 1, rfl, Or.inr ⟨p₁, p₂, rfl, h₁.succ, h₂.succ⟩⟩
    · exact Or.inr ⟨D, rfl, Or.inl ⟨p₁, p₂, rfl, h₁, h₂⟩⟩
    · exact Or.inr ⟨D, rfl, Or.inr ⟨p₁, p₂, rfl, h₁, h₂⟩⟩

lemma IsCombination.of_and (h : IsCombination k D (p ^⋏ q)) :
    IsCombination k D p ∧ IsCombination k D q := by
  rcases h.cases with h | ⟨D, rfl, ⟨p₁, p₂, he, h₁, h₂⟩ | ⟨p₁, p₂, he, -, -⟩⟩
  · exact ⟨.of_isPrenexAtMost (IsPrenexAtMost.of_and h.isPrenexAtom).1,
      .of_isPrenexAtMost (IsPrenexAtMost.of_and h.isPrenexAtom).2⟩
  · obtain ⟨rfl, rfl⟩ := (qqAnd_inj _ _ _ _).mp he
    exact ⟨h₁.succ, h₂.succ⟩
  · simp [qqAnd, qqOr] at he

lemma IsCombination.of_or (h : IsCombination k D (p ^⋎ q)) :
    IsCombination k D p ∧ IsCombination k D q := by
  rcases h.cases with h | ⟨D, rfl, ⟨p₁, p₂, he, -, -⟩ | ⟨p₁, p₂, he, h₁, h₂⟩⟩
  · exact ⟨.of_isPrenexAtMost (IsPrenexAtMost.of_or h.isPrenexAtom).1,
      .of_isPrenexAtMost (IsPrenexAtMost.of_or h.isPrenexAtom).2⟩
  · simp [qqAnd, qqOr] at he
  · obtain ⟨rfl, rfl⟩ := (qqOr_inj _ _ _ _).mp he
    exact ⟨h₁.succ, h₂.succ⟩

lemma IsCombination.isPrenexAtMost_of_all (h : IsCombination k D (^∀ p)) :
    IsPrenexAtMost k (^∀ p) := by
  rcases h.cases with h | ⟨D, rfl, ⟨p₁, p₂, he, -, -⟩ | ⟨p₁, p₂, he, -, -⟩⟩
  · exact h
  · simp [qqAll, qqAnd] at he
  · simp [qqAll, qqOr] at he

lemma IsCombination.isPrenexAtMost_of_exs (h : IsCombination k D (^∃ p)) :
    IsPrenexAtMost k (^∃ p) := by
  rcases h.cases with h | ⟨D, rfl, ⟨p₁, p₂, he, -, -⟩ | ⟨p₁, p₂, he, -, -⟩⟩
  · exact h
  · simp [qqExs, qqAnd] at he
  · simp [qqExs, qqOr] at he

/-- Combinations are closed under an operation that preserves prenex formulas with at most `k`
quantifiers and sends conjunctions and disjunctions to conjunctions or disjunctions of the images
of their components. -/
lemma IsCombination.map {P : V → Prop} {F : V → V}
    (hatom : ∀ p, P p → IsPrenexAtMost k p → IsPrenexAtMost k (F p))
    (hand : ∀ p q, P (p ^⋏ q) → P p ∧ P q ∧
      (F (p ^⋏ q) = F p ^⋏ F q ∨ F (p ^⋏ q) = F p ^⋎ F q))
    (hor : ∀ p q, P (p ^⋎ q) → P p ∧ P q ∧
      (F (p ^⋎ q) = F p ^⋏ F q ∨ F (p ^⋎ q) = F p ^⋎ F q))
    (hp : P p) (h : IsCombination k D p) : IsCombination k D (F p) := by
  induction D generalizing p with
  | zero => exact hatom p hp h
  | succ D ih =>
    rcases h with h | ⟨p₁, -, p₂, -, rfl, h₁, h₂⟩ | ⟨p₁, -, p₂, -, rfl, h₁, h₂⟩
    · exact (ih hp h).succ
    · obtain ⟨hp₁, hp₂, he | he⟩ := hand p₁ p₂ hp <;> rw [he]
      · exact (ih hp₁ h₁).and (ih hp₂ h₂)
      · exact (ih hp₁ h₁).or (ih hp₂ h₂)
    · obtain ⟨hp₁, hp₂, he | he⟩ := hor p₁ p₂ hp <;> rw [he]
      · exact (ih hp₁ h₁).and (ih hp₂ h₂)
      · exact (ih hp₁ h₁).or (ih hp₂ h₂)

lemma IsReadable.of_isCombination (h : IsCombination k D p) : IsReadable k D p := Or.inl h

lemma IsReadable.of_isPrenexAtom (h : IsPrenexAtom k p) : IsReadable k D p :=
  (isPrenexAtom_iff.mp h).elim (fun h ↦ .of_isCombination (.of_isPrenexAtMost h))
    fun h ↦ Or.inr (Or.inr h)

lemma IsReadable.all (h : IsCombination k D p) : IsReadable k D (^∀ p) :=
  Or.inr <| Or.inl ⟨p, by simp, rfl, h⟩

@[simp]
lemma IsReadable.verum : IsReadable k D (^⊤ : V) :=
  .of_isCombination <| .of_isPrenexAtMost <| .of_isBounded <| by simp

lemma IsReadable.isCombination_of_and (h : IsReadable k D (p ^⋏ q)) :
    IsCombination k D (p ^⋏ q) := by
  rcases h with h | ⟨_, _, he, _⟩ | h
  · exact h
  · simp [qqAll, qqAnd] at he
  · obtain ⟨θ, he, -⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
    exact absurd (qqToPrenex_eq_and he.symm) (by simp)

lemma IsReadable.isCombination_of_or (h : IsReadable k D (p ^⋎ q)) :
    IsCombination k D (p ^⋎ q) := by
  rcases h with h | ⟨_, _, he, _⟩ | h
  · exact h
  · simp [qqAll, qqOr] at he
  · obtain ⟨θ, he, -⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
    exact absurd (qqToPrenex_eq_or he.symm) (by simp)

lemma IsReadable.of_and (h : IsReadable k D (p ^⋏ q)) : IsReadable k D p ∧ IsReadable k D q :=
  have h' := h.isCombination_of_and.of_and
  ⟨.of_isCombination h'.1, .of_isCombination h'.2⟩

lemma IsReadable.of_or (h : IsReadable k D (p ^⋎ q)) : IsReadable k D p ∧ IsReadable k D q :=
  have h' := h.isCombination_of_or.of_or
  ⟨.of_isCombination h'.1, .of_isCombination h'.2⟩

lemma IsReadable.isCombination_of_all (h : IsReadable k D (^∀ p)) : IsCombination k D p := by
  rcases h with h | ⟨q, -, he, hq⟩ | h
  · exact .of_isPrenexAtMost (.of_all h.isPrenexAtMost_of_all.isPrenexAtom)
  · obtain rfl := (qqAll_inj _ _).mp he
    exact hq
  · exact .of_isPrenexAtMost (.of_all (isPrenexAtom_iff.mpr (Or.inr h)))

lemma IsReadable.isPrenexAtom_of_exs (h : IsReadable k D (^∃ p)) : IsPrenexAtom k (^∃ p) := by
  rcases h with h | ⟨_, _, he, _⟩ | h
  · exact h.isPrenexAtMost_of_exs.isPrenexAtom
  · simp [qqAll, qqExs] at he
  · obtain ⟨θ, he, -⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
    change ^∃ p = ^∀ (qqToPrenex 𝚺 k θ) at he
    simp [qqAll, qqExs] at he

end Structure

/-! ### Closure under syntactic operations -/

section closure

variable {k D : ℕ} {p : V}

/-- `IsReadable k D` is closed under an operation that preserves the prenex classes and commutes
with `^⋏`, `^⋎` and `^∀`. -/
lemma IsReadable.map {P : V → Prop} {F : V → V}
    (hprenex : ∀ Γ s p, P p → IsPrenexHierarchy Γ s p → IsPrenexHierarchy Γ s (F p))
    (hand : ∀ p q, P (p ^⋏ q) → P p ∧ P q ∧ F (p ^⋏ q) = F p ^⋏ F q)
    (hor : ∀ p q, P (p ^⋎ q) → P p ∧ P q ∧ F (p ^⋎ q) = F p ^⋎ F q)
    (hall : ∀ p, P (^∀ p) → P p ∧ F (^∀ p) = ^∀ (F p))
    (hp : P p) (h : IsReadable k D p) : IsReadable k D (F p) := by
  have hatom : ∀ p, P p → IsPrenexAtMost k p → IsPrenexAtMost k (F p) := by
    rintro p hp ⟨Γ, s, hs, h⟩
    exact ⟨Γ, s, hs, hprenex Γ s p hp h⟩
  have hand' : ∀ p q, P (p ^⋏ q) → P p ∧ P q ∧
      (F (p ^⋏ q) = F p ^⋏ F q ∨ F (p ^⋏ q) = F p ^⋎ F q) := by
    intro p q h
    obtain ⟨hp, hq, he⟩ := hand p q h
    exact ⟨hp, hq, Or.inl he⟩
  have hor' : ∀ p q, P (p ^⋎ q) → P p ∧ P q ∧
      (F (p ^⋎ q) = F p ^⋏ F q ∨ F (p ^⋎ q) = F p ^⋎ F q) := by
    intro p q h
    obtain ⟨hp, hq, he⟩ := hor p q h
    exact ⟨hp, hq, Or.inr he⟩
  rcases h with h | ⟨q, -, rfl, hq⟩ | h
  · exact .of_isCombination (IsCombination.map hatom hand' hor' hp h)
  · obtain ⟨hq', he⟩ := hall q hp
    rw [he]
    exact .all (IsCombination.map hatom hand' hor' hq' hq)
  · exact Or.inr <| Or.inr <| hprenex 𝚷 (k + 1) p hp h

lemma IsCombination.neg (hp : IsUFormula ℒₒᵣ p) (h : IsCombination k D p) :
    IsCombination k D (neg ℒₒᵣ p) := by
  apply IsCombination.map (P := IsUFormula ℒₒᵣ) (hp := hp) (h := h)
  · rintro p hp ⟨Γ, s, hs, h⟩
    exact ⟨Γ.alt, s, hs, h.neg hp⟩
  · intro p q h
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    exact ⟨hp, hq, Or.inr (neg_and hp hq)⟩
  · intro p q h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    exact ⟨hp, hq, Or.inl (neg_or hp hq)⟩

lemma IsCombination.subst {n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsCombination k D p) :
    IsCombination k D (subst ℒₒᵣ w p) := by
  apply IsCombination.map (P := IsSemiformula ℒₒᵣ n) (hp := hp) (h := h)
  · rintro p hp ⟨Γ, s, hs, h⟩
    exact ⟨Γ, s, hs, h.subst hw hp⟩
  · intro p q h
    obtain ⟨hp, hq⟩ := IsSemiformula.and.mp h
    exact ⟨hp, hq, Or.inl (substs_and hp.isUFormula hq.isUFormula)⟩
  · intro p q h
    obtain ⟨hp, hq⟩ := IsSemiformula.or.mp h
    exact ⟨hp, hq, Or.inr (substs_or hp.isUFormula hq.isUFormula)⟩

/-- `IsReadable k D` is closed under an operation on formulas that preserves the prenex classes
and commutes with the connectives and quantifiers. -/
lemma IsReadable.map_uformula {F : V → V}
    (hprenex : ∀ Γ s p, IsUFormula ℒₒᵣ p → IsPrenexHierarchy Γ s p → IsPrenexHierarchy Γ s (F p))
    (hand : ∀ p q, IsUFormula ℒₒᵣ p → IsUFormula ℒₒᵣ q → F (p ^⋏ q) = F p ^⋏ F q)
    (hor : ∀ p q, IsUFormula ℒₒᵣ p → IsUFormula ℒₒᵣ q → F (p ^⋎ q) = F p ^⋎ F q)
    (hall : ∀ p, IsUFormula ℒₒᵣ p → F (^∀ p) = ^∀ (F p))
    (hp : IsUFormula ℒₒᵣ p) (h : IsReadable k D p) : IsReadable k D (F p) := by
  apply IsReadable.map (P := IsUFormula ℒₒᵣ) hprenex (hp := hp) (h := h)
  · intro p q h
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    exact ⟨hp, hq, hand p q hp hq⟩
  · intro p q h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    exact ⟨hp, hq, hor p q hp hq⟩
  · intro p h
    have hp : IsUFormula ℒₒᵣ p := IsUFormula.all.mp h
    exact ⟨hp, hall p hp⟩

lemma IsReadable.shift (hp : IsUFormula ℒₒᵣ p) (h : IsReadable k D p) :
    IsReadable k D (shift ℒₒᵣ p) :=
  IsReadable.map_uformula (fun _ _ _ hp h ↦ h.shift hp) (fun _ _ ↦ shift_and)
    (fun _ _ ↦ shift_or) (fun _ ↦ shift_all) hp h

lemma IsReadable.fvUnshift (hp : IsUFormula ℒₒᵣ p) (h : IsReadable k D p) :
    IsReadable k D (fvUnshift p) :=
  IsReadable.map_uformula (fun _ _ _ hp h ↦ h.fvUnshift hp) (fun _ _ ↦ fvUnshift_and)
    (fun _ _ ↦ fvUnshift_or) (fun _ ↦ fvUnshift_all) hp h

@[simp]
lemma IsReadable.shift_iff (hp : IsUFormula ℒₒᵣ p) :
    IsReadable k D (Bootstrapping.shift ℒₒᵣ p) ↔ IsReadable k D p := by
  constructor
  · intro h
    simpa [fvUnshift_shift hp] using h.fvUnshift hp.shift
  · exact IsReadable.shift hp

lemma IsReadable.fvAssign {f : V} (hp : IsUFormula ℒₒᵣ p) (h : IsReadable k D p) :
    IsReadable k D (fvAssign f p) :=
  IsReadable.map_uformula (fun _ _ _ hp h ↦ h.fvAssign hp) (fun _ _ ↦ fvAssign_and)
    (fun _ _ ↦ fvAssign_or) (fun _ ↦ fvAssign_all) hp h

lemma IsReadable.fvSubst {w : V} (hw : IsSemitermVec ℒₒᵣ (len w) 0 w)
    (hp : IsUFormula ℒₒᵣ p) (h : IsReadable k D p) : IsReadable k D (fvSubst ℒₒᵣ w p) :=
  IsReadable.map_uformula (fun _ _ _ hp h ↦ h.fvSubst hw hp) (fun _ _ ↦ fvSubst_and)
    (fun _ _ ↦ fvSubst_or) (fun _ ↦ fvSubst_all) hp h

lemma IsReadable.subst {n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsReadable k D p) : IsReadable k D (subst ℒₒᵣ w p) := by
  rcases h with h | ⟨q, -, rfl, hq⟩ | h
  · exact .of_isCombination (h.subst hw hp)
  · have hq' : IsSemiformula ℒₒᵣ (n + 1) q := by simpa using hp
    rw [substs_all hq'.isUFormula]
    exact .all (hq.subst hw.qVec hq')
  · exact Or.inr <| Or.inr <| h.subst hw hp

lemma IsReadable.substs1_of_all {m t : V} (ht : IsSemiterm ℒₒᵣ m t)
    (hp : IsSemiformula ℒₒᵣ 1 p) (h : IsReadable k D (^∀ p)) :
    IsReadable k D (substs1 ℒₒᵣ t p) :=
  .of_isCombination <| h.isCombination_of_all.subst (m := m) (by simp [ht]) hp

lemma IsReadable.substs1_of_exs {m t : V} (ht : IsSemiterm ℒₒᵣ m t)
    (hp : IsSemiformula ℒₒᵣ 1 p) (h : IsReadable k D (^∃ p)) :
    IsReadable k D (substs1 ℒₒᵣ t p) :=
  .of_isCombination <| (IsCombination.of_isPrenexAtMost (.of_exs h.isPrenexAtom_of_exs)).subst
    (m := m) (by simp [ht]) hp

lemma IsReadable.free (hp : IsSemiformula ℒₒᵣ 1 p) (h : IsReadable k D (^∀ p)) :
    IsReadable k D (free ℒₒᵣ p) := by
  have hs : IsReadable k D (^∀ (Bootstrapping.shift ℒₒᵣ p)) := by
    simpa [shift_all hp.isUFormula] using h.shift (by simpa using hp.isUFormula)
  exact hs.substs1_of_all (m := 0) (by simp) hp.shift

end closure

/-! ### Definability of the class -/

section definability

open FFL.FirstOrder.Bounding.HierarchySymbol

variable {k : ℕ}

private lemma exists_polarity_iff {P : Polarity → Prop} : (∃ Γ, P Γ) ↔ P 𝚺 ∨ P 𝚷 := by
  constructor
  · rintro ⟨Γ, h⟩
    rcases Γ <;> simp_all
  · rintro (h | h)
    · exact ⟨𝚺, h⟩
    · exact ⟨𝚷, h⟩

instance IsPrenexAtMost.definable : 𝚫ᴬ₁-Predicate (IsPrenexAtMost k : V → Prop) := by
  have h (Γ : Polarity) :
      𝚫ᴬ₁-Predicate fun p : V ↦ ∃ s : Fin (k + 1), IsPrenexHierarchy Γ s p :=
    Definable.fintype_exs fun s ↦ IsPrenexHierarchy.definable Γ s
  have e (Γ : Polarity) (p : V) :
      (∃ s ≤ k, IsPrenexHierarchy Γ s p) ↔ ∃ s : Fin (k + 1), IsPrenexHierarchy Γ s p := by
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨⟨s, by omega⟩, h⟩
    · rintro ⟨s, h⟩
      exact ⟨s, by omega, h⟩
  apply ((h 𝚺).or (h 𝚷)).of_iff
  intro v
  simp only [IsPrenexAtMost, exists_polarity_iff, e]

instance IsPrenexAtMost.definable' (Γ : SigmaPiDelta) (m : ℕ) :
    Γᴬ_[m + 1]-Predicate (IsPrenexAtMost k : V → Prop) :=
  IsPrenexAtMost.definable.of_deltaOne

instance IsPrenexAtom.definable : 𝚫ᴬ₁-Predicate (IsPrenexAtom k : V → Prop) :=
  (IsPrenexAtMost.definable.or (IsPrenexHierarchy.definable 𝚷 (k + 1))).of_iff
    fun _ ↦ isPrenexAtom_iff

instance IsPrenexAtom.definable' (Γ : SigmaPiDelta) (m : ℕ) :
    Γᴬ_[m + 1]-Predicate (IsPrenexAtom k : V → Prop) :=
  IsPrenexAtom.definable.of_deltaOne

instance IsCombination.definable : (D : ℕ) → 𝚫ᴬ₁-Predicate (IsCombination k D : V → Prop)
  | 0 => IsPrenexAtMost.definable
  | D + 1 => by
    have := IsCombination.definable D
    have : 𝚫ᴬ₁-Predicate fun p : V ↦ IsCombination k D p ∨
        (∃ p₁ < p, ∃ p₂ < p, p = p₁ ^⋏ p₂ ∧ IsCombination k D p₁ ∧ IsCombination k D p₂) ∨
        (∃ p₁ < p, ∃ p₂ < p, p = p₁ ^⋎ p₂ ∧ IsCombination k D p₁ ∧ IsCombination k D p₂) := by
      definability
    exact this.of_iff fun _ ↦ Iff.rfl

instance IsCombination.definable' (D : ℕ) (Γ : SigmaPiDelta) (m : ℕ) :
    Γᴬ_[m + 1]-Predicate (IsCombination k D : V → Prop) :=
  (IsCombination.definable D).of_deltaOne

instance IsReadable.definable (D : ℕ) : 𝚫ᴬ₁-Predicate (IsReadable k D : V → Prop) := by
  have : 𝚫ᴬ₁-Predicate fun p : V ↦ IsCombination k D p ∨
      (∃ q < p, p = ^∀ q ∧ IsCombination k D q) ∨ IsPrenexHierarchy 𝚷 (k + 1) p := by
    definability
  exact this.of_iff fun _ ↦ Iff.rfl

instance IsReadable.definable' (D : ℕ) (Γ : SigmaPiDelta) (m : ℕ) :
    Γᴬ_[m + 1]-Predicate (IsReadable k D : V → Prop) :=
  (IsReadable.definable D).of_deltaOne

end definability

/-! ## Truth -/

section truth

variable (k : ℕ)

/-- `q` is true when read as `qqToPrenex Γ s θ` with a `𝚫ᴬ₀` matrix `θ`. -/
def PrenexReading (Γ : Polarity) (s : ℕ) (q : V) : Prop :=
  ∀ θ ≤ q, q = qqToPrenex Γ s θ → IsBounded θ → PrenexSatisfied Γ s 0 θ

/-- `q` is true when read as a prenex formula of any class read directly. -/
def AtomReading (q : V) : Prop := ∀ Γ s, IsAtomLevel k Γ s → PrenexReading Γ s q

/-- The truth of a combination of depth at most `D`, computed by its truth table from the
prenex formulas it is built from. -/
def CombinationReading : ℕ → V → Prop
  | 0 => AtomReading k
  | D + 1 => fun q ↦ (IsPrenexAtom k q → AtomReading k q) ∧
      (¬IsPrenexAtom k q → ∀ q₁ < q, ∀ q₂ < q, q = q₁ ^⋏ q₂ →
        CombinationReading D q₁ ∧ CombinationReading D q₂) ∧
      (¬IsPrenexAtom k q → ∀ q₁ < q, ∀ q₂ < q, q = q₁ ^⋎ q₂ →
        CombinationReading D q₁ ∨ CombinationReading D q₂)

/-- `q` belongs to `IsReadable k D` and is true, its free variables being read as `0`. -/
def ReadableTruth (D : ℕ) (q : V) : Prop :=
  IsReadable k D q ∧ CombinationReading k D q ∧
    (¬IsPrenexAtom k q → ∀ χ < q, q = ^∀ χ →
      ∀ x, CombinationReading k D (substs1 ℒₒᵣ (numeral x) χ))

/-- `p`, with its free variables `^&i` valued by `f.[i]`, belongs to `IsReadable k D` and is
true. -/
def ReadableSatisfaction (D : ℕ) (p f : V) : Prop := ReadableTruth k D (fvAssign f p)

end truth

section reading

variable {k D : ℕ} {Γ : Polarity} {s : ℕ} {q θ : V}

lemma PrenexReading.iff (heq : q = qqToPrenex Γ s θ) (hθ : IsBounded θ) :
    PrenexReading Γ s q ↔ PrenexSatisfied Γ s 0 θ := by
  subst heq
  constructor
  · intro h
    exact h θ le_qqToPrenex rfl hθ
  · intro h θ' _ he _
    obtain rfl := qqToPrenex_inj.mp he.symm
    exact h

lemma AtomReading.of_not_isPrenexAtom (ha : ¬IsPrenexAtom k q) : AtomReading k q := by
  intro Γ s hs θ _ he hθ
  exact absurd (he ▸ IsPrenexAtom.of_qqToPrenex hs hθ) ha

lemma AtomReading.iff (ha : IsPrenexAtom k q) (heq : q = qqToPrenex Γ s θ) (hθ : IsBounded θ)
    (hq : IsUFormula ℒₒᵣ q) : AtomReading k q ↔ PrenexSatisfied Γ s 0 θ := by
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp (heq ▸ hq)
  obtain ⟨Γ', s', θ', hs', heq', hθ''⟩ := ha.exists_qqToPrenex
  constructor
  · intro h
    exact (PrenexSatisfied.iff_of_qqToPrenex_eq (heq'.symm.trans heq) hθ'' hθ
      (isUFormula_qqToPrenex.mp (heq' ▸ hq))).mp ((PrenexReading.iff heq' hθ'').mp (h Γ' s' hs'))
  · intro h Γ'' s'' _ θ'' _ he hb
    exact (PrenexSatisfied.iff_of_qqToPrenex_eq (heq.symm.trans he) hθ hb hθ').mp h

lemma AtomReading.neg (ha : IsPrenexAtom k q) (hna : IsPrenexAtom k (neg ℒₒᵣ q))
    (hq : IsUFormula ℒₒᵣ q) : AtomReading k (neg ℒₒᵣ q) ↔ ¬AtomReading k q := by
  obtain ⟨Γ, s, θ, -, rfl, hθ⟩ := ha.exists_qqToPrenex
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp hq
  rw [AtomReading.iff ha rfl hθ hq, AtomReading.iff hna (neg_qqToPrenex hθ') (hθ.neg hθ') hq.neg,
    PrenexSatisfied.neg_iff hθ hθ']

/-- An instance of a prenex formula with at most `k` quantifiers by a closed term is read with the
value of the term. -/
lemma AtomReading.substs1_iff {t : V} (hs : s ≤ k) (hθ : IsBounded θ)
    (hχ : IsSemiformula ℒₒᵣ 1 (qqToPrenex Γ s θ)) (ht : IsSemiterm ℒₒᵣ 0 t) :
    IsPrenexAtom k (substs1 ℒₒᵣ t (qqToPrenex Γ s θ)) ∧
      (AtomReading k (substs1 ℒₒᵣ t (qqToPrenex Γ s θ)) ↔
        PrenexSatisfied Γ s (termVal 0 t ∷ 0) θ) := by
  have hθs : IsSemiformula ℒₒᵣ (1 + s : V) θ := isSemiformula_qqToPrenex.mp hχ
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[t] : V) := by simp [ht]
  have he : substs1 ℒₒᵣ t (qqToPrenex Γ s θ) =
      qqToPrenex Γ s (subst ℒₒᵣ ((qVec ℒₒᵣ)^[s] ?[t]) θ) :=
    subst_qqToPrenex hθs.isUFormula
  have hb : IsBounded (subst ℒₒᵣ ((qVec ℒₒᵣ)^[s] ?[t]) θ) := hθ.subst (hw.iterate_qVec s) hθs
  have ha : IsPrenexAtom k (substs1 ℒₒᵣ t (qqToPrenex Γ s θ)) :=
    he ▸ IsPrenexAtom.of_qqToPrenex (.of_le hs) hb
  use ha
  rw [AtomReading.iff ha he hb (hχ.substs1 ht).isUFormula, PrenexSatisfied.subst hw hθs hθ,
    termValVec_cons₁ ht.isUTerm]

lemma CombinationReading.iff_atomReading (ha : IsPrenexAtom k q) :
    CombinationReading k D q ↔ AtomReading k q := by
  cases D with
  | zero => rfl
  | succ D => simp [CombinationReading, ha]

lemma CombinationReading.of_not_isPrenexAtom_all {χ : V} (ha : ¬IsPrenexAtom k (^∀ χ)) :
    CombinationReading k D (^∀ χ) := by
  cases D with
  | zero => exact AtomReading.of_not_isPrenexAtom ha
  | succ D =>
    and_intros
    · intro h
      exact absurd h ha
    all_goals
      intro _ q₁ _ q₂ _ he
      simp [qqAll, qqAnd, qqOr] at he

lemma CombinationReading.and_iff {q₁ q₂ : V} (hq₁ : IsUFormula ℒₒᵣ q₁) (hq₂ : IsUFormula ℒₒᵣ q₂) :
    CombinationReading k (D + 1) (q₁ ^⋏ q₂) ↔
      CombinationReading k D q₁ ∧ CombinationReading k D q₂ := by
  by_cases ha : IsPrenexAtom k (q₁ ^⋏ q₂)
  · have hb := ha.isBounded_of_and
    obtain ⟨hb₁, hb₂⟩ := IsBounded.and_iff.mp hb
    rw [iff_atomReading ha, iff_atomReading (IsPrenexAtMost.of_isBounded hb₁).isPrenexAtom,
      iff_atomReading (IsPrenexAtMost.of_isBounded hb₂).isPrenexAtom,
      AtomReading.iff (Γ := 𝚺) (s := 0) (θ := q₁ ^⋏ q₂) ha rfl hb (by simp [hq₁, hq₂]),
      AtomReading.iff (Γ := 𝚺) (s := 0) (θ := q₁) (IsPrenexAtMost.of_isBounded hb₁).isPrenexAtom
        rfl hb₁ hq₁,
      AtomReading.iff (Γ := 𝚺) (s := 0) (θ := q₂) (IsPrenexAtMost.of_isBounded hb₂).isPrenexAtom
        rfl hb₂ hq₂]
    simp only [PrenexSatisfied.zero_iff, BoundedSatisfied.and_iff]
  · constructor
    · rintro ⟨-, h, -⟩
      exact h ha q₁ (by simp) q₂ (by simp) rfl
    · intro h
      and_intros
      · intro h'
        exact absurd h' ha
      · rintro - q₁' - q₂' - he
        obtain ⟨rfl, rfl⟩ := (qqAnd_inj _ _ _ _).mp he
        exact h
      · rintro - q₁' - q₂' - he
        simp [qqAnd, qqOr] at he

lemma CombinationReading.or_iff {q₁ q₂ : V} (hq₁ : IsUFormula ℒₒᵣ q₁) (hq₂ : IsUFormula ℒₒᵣ q₂) :
    CombinationReading k (D + 1) (q₁ ^⋎ q₂) ↔
      CombinationReading k D q₁ ∨ CombinationReading k D q₂ := by
  by_cases ha : IsPrenexAtom k (q₁ ^⋎ q₂)
  · have hb := ha.isBounded_of_or
    obtain ⟨hb₁, hb₂⟩ := IsBounded.or_iff.mp hb
    rw [iff_atomReading ha, iff_atomReading (IsPrenexAtMost.of_isBounded hb₁).isPrenexAtom,
      iff_atomReading (IsPrenexAtMost.of_isBounded hb₂).isPrenexAtom,
      AtomReading.iff (Γ := 𝚺) (s := 0) (θ := q₁ ^⋎ q₂) ha rfl hb (by simp [hq₁, hq₂]),
      AtomReading.iff (Γ := 𝚺) (s := 0) (θ := q₁) (IsPrenexAtMost.of_isBounded hb₁).isPrenexAtom
        rfl hb₁ hq₁,
      AtomReading.iff (Γ := 𝚺) (s := 0) (θ := q₂) (IsPrenexAtMost.of_isBounded hb₂).isPrenexAtom
        rfl hb₂ hq₂]
    simp only [PrenexSatisfied.zero_iff, BoundedSatisfied.or_iff hb₁ hq₁ hb₂ hq₂]
  · constructor
    · rintro ⟨-, -, h⟩
      exact h ha q₁ (by simp) q₂ (by simp) rfl
    · intro h
      and_intros
      · intro h'
        exact absurd h' ha
      · rintro - q₁' - q₂' - he
        simp [qqAnd, qqOr] at he
      · rintro - q₁' - q₂' - he
        obtain ⟨rfl, rfl⟩ := (qqOr_inj _ _ _ _).mp he
        exact h

lemma CombinationReading.succ_iff (h : IsCombination k D q) (hq : IsUFormula ℒₒᵣ q) :
    CombinationReading k (D + 1) q ↔ CombinationReading k D q := by
  induction D generalizing q with
  | zero => exact iff_atomReading (IsPrenexAtMost.isPrenexAtom h)
  | succ D ih =>
    rcases h.cases with h | ⟨D', hD, ⟨q₁, q₂, rfl, h₁, h₂⟩ | ⟨q₁, q₂, rfl, h₁, h₂⟩⟩
    · exact (iff_atomReading h.isPrenexAtom).trans (iff_atomReading h.isPrenexAtom).symm
    · obtain rfl : D' = D := by omega
      obtain ⟨hq₁, hq₂⟩ := IsUFormula.and.mp hq
      exact (and_iff hq₁ hq₂).trans
        ((and_congr (ih h₁ hq₁) (ih h₂ hq₂)).trans (and_iff hq₁ hq₂).symm)
    · obtain rfl : D' = D := by omega
      obtain ⟨hq₁, hq₂⟩ := IsUFormula.or.mp hq
      exact (or_iff hq₁ hq₂).trans
        ((or_congr (ih h₁ hq₁) (ih h₂ hq₂)).trans (or_iff hq₁ hq₂).symm)

lemma CombinationReading.le_iff {D' : ℕ} (h : IsCombination k D q) (hq : IsUFormula ℒₒᵣ q)
    (hD : D ≤ D') : CombinationReading k D' q ↔ CombinationReading k D q := by
  induction hD with
  | refl => rfl
  | step hD ih => exact (succ_iff (h.mono hD) hq).trans ih

lemma CombinationReading.neg (h : IsCombination k D q) (hq : IsUFormula ℒₒᵣ q) :
    CombinationReading k D (neg ℒₒᵣ q) ↔ ¬CombinationReading k D q := by
  induction D generalizing q with
  | zero =>
    have ha : IsPrenexAtMost k q := h
    rw [iff_atomReading ha.isPrenexAtom,
      iff_atomReading (h.neg hq : IsPrenexAtMost k (neg ℒₒᵣ q)).isPrenexAtom,
      AtomReading.neg ha.isPrenexAtom (h.neg hq : IsPrenexAtMost k (neg ℒₒᵣ q)).isPrenexAtom hq]
  | succ D ih =>
    rcases h.cases with ha | ⟨D', hD, ⟨q₁, q₂, rfl, h₁, h₂⟩ | ⟨q₁, q₂, rfl, h₁, h₂⟩⟩
    · have hna : IsPrenexAtMost k (neg ℒₒᵣ q) :=
        IsCombination.neg (D := 0) hq ha
      rw [iff_atomReading ha.isPrenexAtom, iff_atomReading hna.isPrenexAtom,
        AtomReading.neg ha.isPrenexAtom hna.isPrenexAtom hq]
    · obtain rfl : D' = D := by omega
      obtain ⟨hq₁, hq₂⟩ := IsUFormula.and.mp hq
      rw [neg_and hq₁ hq₂, or_iff hq₁.neg hq₂.neg, and_iff hq₁ hq₂, ih h₁ hq₁, ih h₂ hq₂]
      tauto
    · obtain rfl : D' = D := by omega
      obtain ⟨hq₁, hq₂⟩ := IsUFormula.or.mp hq
      rw [neg_or hq₁ hq₂, and_iff hq₁.neg hq₂.neg, or_iff hq₁ hq₂, ih h₁ hq₁, ih h₂ hq₂]
      tauto

end reading

/-! ### The Tarski conditions for closed formulas -/

section readableTruth

variable {k D : ℕ} {q χ : V}

lemma ReadableTruth.iff_atomReading (ha : IsPrenexAtom k q) :
    ReadableTruth k D q ↔ AtomReading k q := by
  simp [ReadableTruth, IsReadable.of_isPrenexAtom ha, CombinationReading.iff_atomReading ha, ha]

lemma ReadableTruth.iff_combinationReading (h : IsCombination k D q) :
    ReadableTruth k D q ↔ CombinationReading k D q := by
  constructor
  · intro h'
    exact h'.2.1
  · intro h'
    use .of_isCombination h, h'
    rintro ha χ - rfl
    exact absurd h.isPrenexAtMost_of_all.isPrenexAtom ha

@[simp]
lemma ReadableTruth.verum : ReadableTruth k D (^⊤ : V) := by
  have ha : IsPrenexAtom k (^⊤ : V) := (IsPrenexAtMost.of_isBounded (by simp)).isPrenexAtom
  rw [iff_atomReading ha, AtomReading.iff (Γ := 𝚺) (s := 0) (θ := ^⊤) ha rfl (by simp) (by simp)]
  simp

lemma ReadableTruth.and_iff {q₁ q₂ : V} (h : IsReadable k D (q₁ ^⋏ q₂))
    (hq₁ : IsUFormula ℒₒᵣ q₁) (hq₂ : IsUFormula ℒₒᵣ q₂) :
    ReadableTruth k D (q₁ ^⋏ q₂) ↔ ReadableTruth k D q₁ ∧ ReadableTruth k D q₂ := by
  have hc := h.isCombination_of_and
  rcases hc.cases with ha | ⟨D, rfl, ⟨p₁, p₂, he, h₁, h₂⟩ | ⟨p₁, p₂, he, -, -⟩⟩
  · obtain ⟨ha₁, ha₂⟩ := IsPrenexAtMost.of_and ha.isPrenexAtom
    rw [iff_atomReading ha.isPrenexAtom, iff_atomReading ha₁.isPrenexAtom,
      iff_atomReading ha₂.isPrenexAtom,
      ← CombinationReading.iff_atomReading (D := 1) ha.isPrenexAtom,
      CombinationReading.and_iff hq₁ hq₂]
    rfl
  · obtain ⟨rfl, rfl⟩ := (qqAnd_inj _ _ _ _).mp he
    rw [iff_combinationReading hc, iff_combinationReading h₁.succ, iff_combinationReading h₂.succ,
      CombinationReading.and_iff hq₁ hq₂, CombinationReading.succ_iff h₁ hq₁,
      CombinationReading.succ_iff h₂ hq₂]
  · simp [qqAnd, qqOr] at he

lemma ReadableTruth.or_iff {q₁ q₂ : V} (h : IsReadable k D (q₁ ^⋎ q₂))
    (hq₁ : IsUFormula ℒₒᵣ q₁) (hq₂ : IsUFormula ℒₒᵣ q₂) :
    ReadableTruth k D (q₁ ^⋎ q₂) ↔ ReadableTruth k D q₁ ∨ ReadableTruth k D q₂ := by
  have hc := h.isCombination_of_or
  rcases hc.cases with ha | ⟨D, rfl, ⟨p₁, p₂, he, -, -⟩ | ⟨p₁, p₂, he, h₁, h₂⟩⟩
  · obtain ⟨ha₁, ha₂⟩ := IsPrenexAtMost.of_or ha.isPrenexAtom
    rw [iff_atomReading ha.isPrenexAtom, iff_atomReading ha₁.isPrenexAtom,
      iff_atomReading ha₂.isPrenexAtom,
      ← CombinationReading.iff_atomReading (D := 1) ha.isPrenexAtom,
      CombinationReading.or_iff hq₁ hq₂]
    rfl
  · simp [qqAnd, qqOr] at he
  · obtain ⟨rfl, rfl⟩ := (qqOr_inj _ _ _ _).mp he
    rw [iff_combinationReading hc, iff_combinationReading h₁.succ, iff_combinationReading h₂.succ,
      CombinationReading.or_iff hq₁ hq₂, CombinationReading.succ_iff h₁ hq₁,
      CombinationReading.succ_iff h₂ hq₂]

lemma ReadableTruth.all_iff (h : IsReadable k D (^∀ χ)) (hχ : IsSemiformula ℒₒᵣ 1 χ) :
    ReadableTruth k D (^∀ χ) ↔ ∀ x, ReadableTruth k D (substs1 ℒₒᵣ (numeral x) χ) := by
  by_cases ha : IsPrenexAtom k (^∀ χ)
  · obtain ⟨s, θ, hs, rfl, hθ⟩ := ha.exists_of_all
    rw [iff_atomReading ha,
      AtomReading.iff (Γ := 𝚷) (s := s + 1) ha rfl hθ (by simpa using hχ.isUFormula)]
    apply forall_congr'
    intro x
    obtain ⟨ha', hr⟩ := AtomReading.substs1_iff hs hθ hχ (Arithmetic.numeral_semiterm 0 x)
    rw [iff_atomReading ha', hr, termVal_numeral]
  · have hc := h.isCombination_of_all
    have hc' (x : V) : IsCombination k D (substs1 ℒₒᵣ (numeral x) χ) :=
      hc.subst (m := 0) (by simp) hχ
    have e : ReadableTruth k D (^∀ χ) ↔
        ∀ x, CombinationReading k D (substs1 ℒₒᵣ (numeral x) χ) := by
      constructor
      · intro h' x
        exact h'.2.2 ha χ (by simp) rfl x
      · intro h'
        use h, CombinationReading.of_not_isPrenexAtom_all ha
        rintro - χ' - he
        obtain rfl := (qqAll_inj _ _).mp he
        exact h'
    rw [e]
    apply forall_congr'
    intro x
    exact (iff_combinationReading (hc' x)).symm

lemma ReadableTruth.exs_iff (h : IsReadable k D (^∃ χ)) (hχ : IsSemiformula ℒₒᵣ 1 χ) :
    ReadableTruth k D (^∃ χ) ↔ ∃ x, ReadableTruth k D (substs1 ℒₒᵣ (numeral x) χ) := by
  have ha := h.isPrenexAtom_of_exs
  obtain ⟨s, θ, hs, rfl, hθ⟩ := ha.exists_of_exs
  rw [iff_atomReading ha,
    AtomReading.iff (Γ := 𝚺) (s := s + 1) ha rfl hθ (by simpa using hχ.isUFormula)]
  apply exists_congr
  intro x
  obtain ⟨ha', hr⟩ := AtomReading.substs1_iff hs hθ hχ (Arithmetic.numeral_semiterm 0 x)
  rw [iff_atomReading ha', hr, termVal_numeral]

lemma ReadableTruth.substs1_iff {t : V} (h : IsReadable k D (^∃ χ)) (hχ : IsSemiformula ℒₒᵣ 1 χ)
    (ht : IsSemiterm ℒₒᵣ 0 t) :
    ReadableTruth k D (substs1 ℒₒᵣ t χ) ↔
      ReadableTruth k D (substs1 ℒₒᵣ (numeral (termVal 0 t)) χ) := by
  obtain ⟨s, θ, hs, rfl, hθ⟩ := h.isPrenexAtom_of_exs.exists_of_exs
  obtain ⟨ha, hr⟩ := AtomReading.substs1_iff hs hθ hχ ht
  obtain ⟨ha', hr'⟩ :=
    AtomReading.substs1_iff hs hθ hχ (Arithmetic.numeral_semiterm 0 (termVal 0 t))
  rw [iff_atomReading ha, iff_atomReading ha', hr, hr', termVal_numeral]

lemma ReadableTruth.exs_of_substs1 {t : V} (h : IsReadable k D (^∃ χ))
    (hχ : IsSemiformula ℒₒᵣ 1 χ) (ht : IsSemiterm ℒₒᵣ 0 t)
    (ht' : ReadableTruth k D (substs1 ℒₒᵣ t χ)) : ReadableTruth k D (^∃ χ) :=
  (exs_iff h hχ).mpr ⟨termVal 0 t, (substs1_iff h hχ ht).mp ht'⟩

/-- A prenex atom whose negation is readable has a negation that is a prenex atom. -/
lemma IsReadable.isPrenexAtom_neg (ha : IsPrenexAtom k q) (hn : IsReadable k D (neg ℒₒᵣ q))
    (hq : IsUFormula ℒₒᵣ q) : IsPrenexAtom k (neg ℒₒᵣ q) := by
  obtain ⟨Γ, s, θ, hs, rfl, hθ⟩ := ha.exists_qqToPrenex
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp hq
  rw [neg_qqToPrenex hθ'] at hn ⊢
  rcases hs with hs | ⟨rfl, rfl⟩
  · exact IsPrenexAtom.of_qqToPrenex (.of_le hs) (hθ.neg hθ')
  · exact hn.isPrenexAtom_of_exs

lemma ReadableTruth.neg_iff (h : IsReadable k D q) (hn : IsReadable k D (neg ℒₒᵣ q))
    (hq : IsUFormula ℒₒᵣ q) : ReadableTruth k D (neg ℒₒᵣ q) ↔ ¬ReadableTruth k D q := by
  by_cases ha : IsPrenexAtom k q
  · have hna := hn.isPrenexAtom_neg ha hq
    rw [iff_atomReading ha, iff_atomReading hna, AtomReading.neg ha hna hq]
  · by_cases hna : IsPrenexAtom k (neg ℒₒᵣ q)
    · have h' : IsReadable k D (neg ℒₒᵣ (neg ℒₒᵣ q)) := by rwa [IsUFormula.neg_neg hq]
      have := IsReadable.isPrenexAtom_neg hna h' hq.neg
      rw [IsUFormula.neg_neg hq] at this
      exact absurd this ha
    · have hc : IsCombination k D q := by
        rcases h with h | ⟨χ, -, rfl, -⟩ | h
        · exact h
        · have hχ : IsUFormula ℒₒᵣ χ := IsUFormula.all.mp hq
          rw [neg_all hχ] at hn hna
          exact absurd hn.isPrenexAtom_of_exs hna
        · exact absurd (isPrenexAtom_iff.mpr (Or.inr h)) ha
      rw [iff_combinationReading hc, iff_combinationReading (hc.neg hq),
        CombinationReading.neg hc hq]

lemma ReadableTruth.and_or_neg_iff {α β γ δ : V} (hα : IsUFormula ℒₒᵣ α) (hβ : IsUFormula ℒₒᵣ β)
    (hγ : IsUFormula ℒₒᵣ γ) (hδ : IsUFormula ℒₒᵣ δ) (hβr : IsReadable k D β)
    (hδr : IsReadable k D δ) (h : IsReadable k D (α ^⋏ ((neg ℒₒᵣ β ^⋎ γ) ^⋏ neg ℒₒᵣ δ))) :
    ReadableTruth k D (α ^⋏ ((neg ℒₒᵣ β ^⋎ γ) ^⋏ neg ℒₒᵣ δ)) ↔
      ReadableTruth k D α ∧ (¬ReadableTruth k D β ∨ ReadableTruth k D γ) ∧
        ¬ReadableTruth k D δ := by
  obtain ⟨-, hX⟩ := h.of_and
  obtain ⟨hY, hδ'⟩ := hX.of_and
  obtain ⟨hβ', -⟩ := hY.of_or
  have hu : IsUFormula ℒₒᵣ (neg ℒₒᵣ β ^⋎ γ) := IsUFormula.or.mpr ⟨hβ.neg, hγ⟩
  rw [and_iff h hα (IsUFormula.and.mpr ⟨hu, hδ.neg⟩), and_iff hX hu hδ.neg, or_iff hY hβ.neg hγ,
    neg_iff hβr hβ' hβ, neg_iff hδr hδ' hδ]

end readableTruth

/-! ### Definability of truth -/

section truthDefinability

open FFL.FirstOrder.Bounding.HierarchySymbol

variable {k : ℕ} {Γ : Polarity} {s : ℕ}

lemma PrenexSatisfied.definable_of_isAtomLevel (hs : IsAtomLevel k Γ s) :
    𝚷ᴬ_[k + 1]-Relation (PrenexSatisfied Γ s : V → V → Prop) := by
  rcases s with _ | s
  · have : 𝚫ᴬ₁-Relation (PrenexSatisfied Γ 0 : V → V → Prop) := by
      apply BoundedSatisfied.definable.of_iff
      intro v
      simp
    exact this.of_deltaOne
  · rcases Γ with _ | _
    · have hs : s + 1 ≤ k := by rcases hs with hs | ⟨h, -⟩ <;> simp_all
      exact (PrenexSatisfied.sigma_definable (s + 1)).of_lt (by simp; omega)
    · rcases hs with hs | ⟨-, hs⟩
      · exact (PrenexSatisfied.pi_definable (s + 1)).of_lt (by simp; omega)
      · obtain rfl : s = k := by omega
        exact PrenexSatisfied.pi_definable (s + 1)

lemma PrenexReading.definable (hs : IsAtomLevel k Γ s) :
    𝚷ᴬ_[k + 1]-Predicate (PrenexReading Γ s : V → Prop) := by
  have := PrenexSatisfied.definable_of_isAtomLevel (V := V) hs
  have : 𝚺ᴬ_[k + 1]-Predicate (IsBounded : V → Prop) := IsBounded.definable.of_deltaOne
  have : 𝚺ᴬ_[k + 1]-Function₁ (qqToPrenex Γ s : V → V) :=
    Definable.of_zero (qqToPrenex_defined Γ s).to_definable
  have : 𝚷ᴬ_[k + 1]-Predicate fun q : V ↦ ∀ θ ≤ q, q = qqToPrenex Γ s θ → IsBounded θ →
      PrenexSatisfied Γ s 0 θ := by
    definability
  exact this.of_iff fun _ ↦ Iff.rfl

instance AtomReading.definable : 𝚷ᴬ_[k + 1]-Predicate (AtomReading k : V → Prop) := by
  have h (Γ : Polarity) (s : Fin (k + 2)) :
      𝚷ᴬ_[k + 1]-Predicate fun q : V ↦ IsAtomLevel k Γ s → PrenexReading Γ s q := by
    by_cases hs : IsAtomLevel k Γ s
    · apply (PrenexReading.definable hs).of_iff
      simp [hs]
    · apply (Definable.const (P := True)).of_iff
      simp [hs]
  have : 𝚷ᴬ_[k + 1]-Predicate fun q : V ↦ ∀ s : Fin (k + 2),
      (IsAtomLevel k 𝚺 s → PrenexReading 𝚺 s q) ∧ (IsAtomLevel k 𝚷 s → PrenexReading 𝚷 s q) :=
    Definable.fintype_all fun s ↦ (h 𝚺 s).and (h 𝚷 s)
  apply this.of_iff
  intro v
  constructor
  · intro H s
    exact ⟨H 𝚺 s, H 𝚷 s⟩
  · intro H Γ s hs
    have hs' : s < k + 2 := by rcases hs with hs | ⟨-, hs⟩ <;> omega
    rcases Γ with _ | _
    · exact (H ⟨s, hs'⟩).1 hs
    · exact (H ⟨s, hs'⟩).2 hs

instance CombinationReading.definable :
    (D : ℕ) → 𝚷ᴬ_[k + 1]-Predicate (CombinationReading k D : V → Prop)
  | 0 => AtomReading.definable
  | D + 1 => by
    have := CombinationReading.definable D
    have : 𝚷ᴬ_[k + 1]-Predicate fun q : V ↦ (IsPrenexAtom k q → AtomReading k q) ∧
        (¬IsPrenexAtom k q → ∀ q₁ < q, ∀ q₂ < q, q = q₁ ^⋏ q₂ →
          CombinationReading k D q₁ ∧ CombinationReading k D q₂) ∧
        (¬IsPrenexAtom k q → ∀ q₁ < q, ∀ q₂ < q, q = q₁ ^⋎ q₂ →
          CombinationReading k D q₁ ∨ CombinationReading k D q₂) := by
      definability
    exact this.of_iff fun _ ↦ Iff.rfl

instance ReadableTruth.definable (D : ℕ) :
    𝚷ᴬ_[k + 1]-Predicate (ReadableTruth k D : V → Prop) := by
  have : 𝚷ᴬ_[k + 1]-Predicate fun q : V ↦ IsReadable k D q ∧ CombinationReading k D q ∧
      (¬IsPrenexAtom k q → ∀ χ < q, q = ^∀ χ →
        ∀ x, CombinationReading k D (substs1 ℒₒᵣ (numeral x) χ)) := by
    definability
  exact this.of_iff fun _ ↦ Iff.rfl

instance ReadableSatisfaction.definable (D : ℕ) :
    𝚷ᴬ_[k + 1]-Relation (ReadableSatisfaction k D : V → V → Prop) := by
  have : 𝚷ᴬ_[k + 1]-Relation fun p f : V ↦ ReadableTruth k D (fvAssign f p) := by
    definability
  exact this.of_iff fun _ ↦ Iff.rfl

end truthDefinability

/-! ### The Tarski conditions -/

section readableSatisfaction

variable {k D : ℕ} {p q f : V}

lemma ReadableSatisfaction.isReadable (h : ReadableSatisfaction k D p f) :
    IsReadable k D (fvAssign f p) := h.1

@[simp]
lemma ReadableSatisfaction.verum : ReadableSatisfaction k D (^⊤ : V) f := by
  simp [ReadableSatisfaction]

lemma ReadableSatisfaction.and_iff (h : IsReadable k D (p ^⋏ q)) (hp : IsUFormula ℒₒᵣ p)
    (hq : IsUFormula ℒₒᵣ q) :
    ReadableSatisfaction k D (p ^⋏ q) f ↔
      ReadableSatisfaction k D p f ∧ ReadableSatisfaction k D q f := by
  have h' := h.fvAssign (f := f) (by simp [hp, hq])
  rw [fvAssign_and hp hq] at h'
  rw [ReadableSatisfaction, fvAssign_and hp hq]
  exact ReadableTruth.and_iff h' hp.fvAssign hq.fvAssign

lemma ReadableSatisfaction.or_iff (h : IsReadable k D (p ^⋎ q)) (hp : IsUFormula ℒₒᵣ p)
    (hq : IsUFormula ℒₒᵣ q) :
    ReadableSatisfaction k D (p ^⋎ q) f ↔
      ReadableSatisfaction k D p f ∨ ReadableSatisfaction k D q f := by
  have h' := h.fvAssign (f := f) (by simp [hp, hq])
  rw [fvAssign_or hp hq] at h'
  rw [ReadableSatisfaction, fvAssign_or hp hq]
  exact ReadableTruth.or_iff h' hp.fvAssign hq.fvAssign

lemma ReadableSatisfaction.all_iff (h : IsReadable k D (^∀ p)) (hp : IsSemiformula ℒₒᵣ 1 p) :
    ReadableSatisfaction k D (^∀ p) f ↔ ∀ x, ReadableSatisfaction k D (free ℒₒᵣ p) (x ∷ f) := by
  have h' := h.fvAssign (f := f) (by simpa using hp.isUFormula)
  rw [fvAssign_all hp.isUFormula] at h'
  simp only [ReadableSatisfaction, fvAssign_all hp.isUFormula, fvAssign_free hp]
  exact ReadableTruth.all_iff h' hp.fvAssign

lemma ReadableSatisfaction.exs_iff (h : IsReadable k D (^∃ p)) (hp : IsSemiformula ℒₒᵣ 1 p) :
    ReadableSatisfaction k D (^∃ p) f ↔ ∃ x, ReadableSatisfaction k D (free ℒₒᵣ p) (x ∷ f) := by
  have h' := h.fvAssign (f := f) (by simpa using hp.isUFormula)
  rw [fvAssign_exs hp.isUFormula] at h'
  simp only [ReadableSatisfaction, fvAssign_exs hp.isUFormula, fvAssign_free hp]
  exact ReadableTruth.exs_iff h' hp.fvAssign

lemma ReadableSatisfaction.exs_of_substs1 {t : V} (h : IsReadable k D (^∃ p))
    (hp : IsSemiformula ℒₒᵣ 1 p) (ht : IsSemiterm ℒₒᵣ 0 t)
    (ht' : ReadableSatisfaction k D (substs1 ℒₒᵣ t p) f) : ReadableSatisfaction k D (^∃ p) f := by
  have h' := h.fvAssign (f := f) (by simpa using hp.isUFormula)
  rw [fvAssign_exs hp.isUFormula] at h'
  rw [ReadableSatisfaction, fvAssign_substs1 ht hp] at ht'
  rw [ReadableSatisfaction, fvAssign_exs hp.isUFormula]
  exact ReadableTruth.exs_of_substs1 h' hp.fvAssign ht.termFvAssign ht'

@[simp]
lemma ReadableSatisfaction.shift_iff {b : V} :
    ReadableSatisfaction k D (shift ℒₒᵣ p) (b ∷ f) ↔ ReadableSatisfaction k D p f := by
  by_cases hp : IsUFormula ℒₒᵣ p
  · rw [ReadableSatisfaction, fvAssign_shift hp, ReadableSatisfaction]
  · rw [ReadableSatisfaction, shift_not_uformula hp, ReadableSatisfaction,
      fvAssign_not_uformula hp, fvAssign_not_uformula (by simp)]

lemma ReadableSatisfaction.congr {g : V} (h : ∀ i, f.[i] = g.[i]) :
    ReadableSatisfaction k D p f ↔ ReadableSatisfaction k D p g := by
  rw [ReadableSatisfaction, ReadableSatisfaction, fvAssign_congr h]

lemma ReadableSatisfaction.neg_iff (h : IsReadable k D p) (hn : IsReadable k D (neg ℒₒᵣ p))
    (hp : IsUFormula ℒₒᵣ p) :
    ReadableSatisfaction k D (neg ℒₒᵣ p) f ↔ ¬ReadableSatisfaction k D p f := by
  have hn' := hn.fvAssign (f := f) hp.neg
  rw [fvAssign_neg hp] at hn'
  rw [ReadableSatisfaction, ReadableSatisfaction, fvAssign_neg hp]
  exact ReadableTruth.neg_iff (h.fvAssign hp) hn' hp.fvAssign

end readableSatisfaction

/-! ### Formulas of the meta level -/

section quote

variable {k D : ℕ} {Γ : Polarity} {s n : ℕ}

/-- An instance of a prenex formula `qqToPrenex Γ s θ` with a `𝚫ᴬ₀` matrix, read directly, by
closed terms is true exactly when the matrix is satisfied by the values of the terms.
- [HP98, Theorem I.1.75] -/
theorem ReadableTruth.subst_qqToPrenex_iff {n θ u : V} (hs : IsAtomLevel k Γ s)
    (hθ : IsSemiformula ℒₒᵣ (n + s) θ) (hb : IsBounded θ) (hu : IsSemitermVec ℒₒᵣ n 0 u) :
    ReadableTruth k D (subst ℒₒᵣ u (qqToPrenex Γ s θ)) ↔
      PrenexSatisfied Γ s (termValVec 0 n u) θ := by
  have he : subst ℒₒᵣ u (qqToPrenex Γ s θ) =
      qqToPrenex Γ s (subst ℒₒᵣ ((qVec ℒₒᵣ)^[s] u) θ) := subst_qqToPrenex hθ.isUFormula
  have hb' := hb.subst (hu.iterate_qVec s) hθ
  have hφ : IsSemiformula ℒₒᵣ n (qqToPrenex Γ s θ) := isSemiformula_qqToPrenex.mpr hθ
  have ha : IsPrenexAtom k (subst ℒₒᵣ u (qqToPrenex Γ s θ)) :=
    he ▸ IsPrenexAtom.of_qqToPrenex hs hb'
  rw [iff_atomReading ha, AtomReading.iff ha he hb' (hφ.subst hu).isUFormula,
    PrenexSatisfied.subst hu hθ hb]

/-- An instance of a standard prenex formula by closed terms is true exactly when the formula
holds of the values of the terms.
- [HP98, Theorem I.1.75] -/
theorem ReadableTruth.subst_quote_iff (hs : IsAtomLevel k Γ s)
    (φ : ℬ[<, ℒₒᵣ].Prenex Γ s Empty n) {w : V} (hw : IsSemitermVec ℒₒᵣ (n : V) 0 w) :
    ReadableTruth k D (subst ℒₒᵣ w ⌜φ.val⌝) ↔ V ⊧/(fun i ↦ termVal 0 w.[i]) φ.val := by
  have hb : IsBounded (⌜φ.matrix.val⌝ : V) := (isBounded_quote_iff _).mpr φ.matrix.bounded
  have hf : IsSemiformula ℒₒᵣ (n + s : V) ⌜φ.matrix.val⌝ := by
    simpa using Sentence.quote_isSemiformula (V := V) φ.matrix.val
  have hφ : IsSemiformula ℒₒᵣ (n : V) ⌜φ.val⌝ := by simp
  have he : subst ℒₒᵣ w ⌜φ.val⌝ =
      qqToPrenex Γ s (subst ℒₒᵣ ((qVec ℒₒᵣ)^[s] w) ⌜φ.matrix.val⌝) := by
    rw [Bounding.Prenex.val, quote_toPrenex, subst_qqToPrenex hf.isUFormula]
  have hb' := hb.subst (hw.iterate_qVec s) hf
  have ha : IsPrenexAtom k (subst ℒₒᵣ w ⌜φ.val⌝) := by
    rw [he]
    exact IsPrenexAtom.of_qqToPrenex hs hb'
  rw [iff_atomReading ha, AtomReading.iff ha he hb' (hφ.subst hw).isUFormula,
    PrenexSatisfied.subst hw hf hb, termValVec_eq_matrixToVec hw, prenexSatisfied_quote_iff]

/-- An instance of a standard prenex formula by terms is true under an assignment exactly when the
formula holds of the values of the terms.
- [HP98, Theorem I.1.75] -/
theorem ReadableSatisfaction.subst_quote_iff (hs : IsAtomLevel k Γ s)
    (φ : ℬ[<, ℒₒᵣ].Prenex Γ s Empty n) {w : V} (hw : IsSemitermVec ℒₒᵣ (n : V) 0 w) (f : V) :
    ReadableSatisfaction k D (subst ℒₒᵣ w ⌜φ.val⌝) f ↔
      V ⊧/(fun i ↦ termVal 0 (termFvAssign f w.[i])) φ.val := by
  have hf : IsSemiformula ℒₒᵣ (n : V) ⌜φ.val⌝ := by simp
  rw [ReadableSatisfaction, fvAssign_subst hw hf, fvAssign_quote,
    ReadableTruth.subst_quote_iff hs φ hw.termFvAssignVec]
  have e : (fun i : Fin n ↦ termVal 0 (termFvAssignVec (n : V) f w).[((i : ℕ) : V)]) =
      fun i : Fin n ↦ termVal 0 (termFvAssign f w.[((i : ℕ) : V)]) := by
    funext i
    rw [nth_termFvAssignVec hw.isUTerm (by exact_mod_cast i.isLt)]
  rw [e]

end quote

end Combination

section Complexity

/-- `ComplexitySatisfied N e p`: the formula code `p`, of complexity at most `N`, is satisfied when
its bound variables take the values listed in `e` and its free variables the value `0`. -/
def ComplexitySatisfied : ℕ → V → V → Prop
  | 0 => fun e p ↦ formulaComplexity ℒₒᵣ p = 0 ∧ BoundedSatisfied e p
  | N + 1 => fun e p ↦
    (formulaComplexity ℒₒᵣ p = 0 → BoundedSatisfied e p) ∧
    (∀ q < p, ∀ r < p, p = q ^⋏ r → ComplexitySatisfied N e q ∧ ComplexitySatisfied N e r) ∧
    (∀ q < p, ∀ r < p, p = q ^⋎ r → ComplexitySatisfied N e q ∨ ComplexitySatisfied N e r) ∧
    (∀ q < p, p = ^∀ q → ∀ x, ComplexitySatisfied N (x ∷ e) q) ∧
    (∀ q < p, p = ^∃ q → ∃ x, ComplexitySatisfied N (x ∷ e) q)

instance ComplexitySatisfied.definable :
    (N : ℕ) → 𝚫ᴬ_[N + 1]-Relation (ComplexitySatisfied N : V → V → Prop)
  | 0 => by
    have : 𝚫ᴬ₁-Relation fun e p : V ↦ formulaComplexity ℒₒᵣ p = 0 ∧ BoundedSatisfied e p := by
      definability
    exact this.of_iff fun _ ↦ Iff.rfl
  | N + 1 => by
    have := ComplexitySatisfied.definable N
    have : 𝚫ᴬ_[N + 1]-Relation (BoundedSatisfied : V → V → Prop) :=
      BoundedSatisfied.definable.of_deltaOne
    have hc : 𝚫ᴬ_[N + 1]-Relation fun e p : V ↦
        (formulaComplexity ℒₒᵣ p = 0 → BoundedSatisfied e p) ∧
        (∀ q < p, ∀ r < p, p = q ^⋏ r → ComplexitySatisfied N e q ∧ ComplexitySatisfied N e r) ∧
        (∀ q < p, ∀ r < p, p = q ^⋎ r → ComplexitySatisfied N e q ∨ ComplexitySatisfied N e r) := by
      definability
    have hall : 𝚷ᴬ_[N + 1]-Relation fun e p : V ↦
        ∀ q < p, p = ^∀ q → ∀ x, ComplexitySatisfied N (x ∷ e) q := by
      definability
    have hex : 𝚺ᴬ_[N + 1]-Relation fun e p : V ↦
        ∀ q < p, p = ^∃ q → ∃ x, ComplexitySatisfied N (x ∷ e) q := by
      definability
    exact (((hc.of_lt (by simp)).and (hall.of_lt (by simp))).and (hex.of_lt (by simp))).of_iff
      fun _ ↦ by simp [ComplexitySatisfied, and_assoc]

instance ComplexitySatisfied.definable' (Γ : SigmaPiDelta) (N : ℕ) :
    Γᴬ_[N + 1]-Relation (ComplexitySatisfied N : V → V → Prop) :=
  (ComplexitySatisfied.definable N).of_delta

variable {N : ℕ} {e p q r : V}

namespace ComplexitySatisfied

lemma iff_boundedSatisfied (h : formulaComplexity ℒₒᵣ p = 0) :
    ComplexitySatisfied N e p ↔ BoundedSatisfied e p := by
  cases N with
  | zero => simp [ComplexitySatisfied, h]
  | succ N =>
    constructor
    · rintro ⟨h₁, -⟩
      exact h₁ h
    · intro hb
      obtain ⟨-, hu⟩ := hb.dom
      and_intros
      · exact fun _ ↦ hb
      · rintro q - r - rfl
        obtain ⟨hq, hr⟩ := IsUFormula.and.mp hu
        simp [hq, hr] at h
      · rintro q - r - rfl
        obtain ⟨hq, hr⟩ := IsUFormula.or.mp hu
        simp [hq, hr] at h
      · rintro q - rfl
        simp [IsUFormula.all.mp hu] at h
      · rintro q - rfl
        simp [IsUFormula.ex.mp hu] at h

/-- Proves every clause of `ComplexitySatisfied (N + 1)` for a compound formula from the clause for
its head symbol. -/
local macro "succ_intro" : tactic =>
  `(tactic| (and_intros <;> first
    | (intro _; simp_all; done)
    | (rintro q' - r' - he; simp_all [qqAnd, qqOr, qqAll, qqExs]; done)
    | (rintro q' - he; simp_all [qqAnd, qqOr, qqAll, qqExs]; done)))

private lemma succ_and (hq : IsUFormula ℒₒᵣ q) (hr : IsUFormula ℒₒᵣ r) :
    ComplexitySatisfied (N + 1) e (q ^⋏ r) ↔
      ComplexitySatisfied N e q ∧ ComplexitySatisfied N e r := by
  constructor
  · intro h
    exact h.2.1 q (by simp) r (by simp) rfl
  · intro h
    succ_intro

private lemma succ_or (hq : IsUFormula ℒₒᵣ q) (hr : IsUFormula ℒₒᵣ r) :
    ComplexitySatisfied (N + 1) e (q ^⋎ r) ↔
      ComplexitySatisfied N e q ∨ ComplexitySatisfied N e r := by
  constructor
  · intro h
    exact h.2.2.1 q (by simp) r (by simp) rfl
  · intro h
    succ_intro

private lemma succ_all (hq : IsUFormula ℒₒᵣ q) :
    ComplexitySatisfied (N + 1) e (^∀ q) ↔ ∀ x, ComplexitySatisfied N (x ∷ e) q := by
  constructor
  · intro h
    exact h.2.2.2.1 q (by simp) rfl
  · intro h
    succ_intro

private lemma succ_exs (hq : IsUFormula ℒₒᵣ q) :
    ComplexitySatisfied (N + 1) e (^∃ q) ↔ ∃ x, ComplexitySatisfied N (x ∷ e) q := by
  constructor
  · intro h
    exact h.2.2.2.2 q (by simp) rfl
  · intro h
    succ_intro

lemma succ_iff (hp : IsUFormula ℒₒᵣ p) (h : formulaComplexity ℒₒᵣ p ≤ N) :
    ComplexitySatisfied (N + 1) e p ↔ ComplexitySatisfied N e p := by
  induction N generalizing e p with
  | zero =>
    have hc : formulaComplexity ℒₒᵣ p = 0 := by simpa using h
    exact (iff_boundedSatisfied hc).trans (iff_boundedSatisfied hc).symm
  | succ N ih =>
    by_cases hc : formulaComplexity ℒₒᵣ p = 0
    · exact (iff_boundedSatisfied hc).trans (iff_boundedSatisfied hc).symm
    rcases hp.cases_of_formulaComplexity_ne_zero hc with
      ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (succ_and hq hr).trans
        ((and_congr (ih hq (by simp_all)) (ih hr (by simp_all))).trans (succ_and hq hr).symm)
    · exact (succ_or hq hr).trans
        ((or_congr (ih hq (by simp_all)) (ih hr (by simp_all))).trans (succ_or hq hr).symm)
    · exact (succ_all hq).trans
        ((forall_congr' fun x ↦ ih hq (by simpa [hq] using h)).trans (succ_all hq).symm)
    · exact (succ_exs hq).trans
        ((exists_congr fun x ↦ ih hq (by simpa [hq] using h)).trans (succ_exs hq).symm)

lemma and_iff (hq : IsUFormula ℒₒᵣ q) (hr : IsUFormula ℒₒᵣ r)
    (h : formulaComplexity ℒₒᵣ (q ^⋏ r) ≤ N) :
    ComplexitySatisfied N e (q ^⋏ r) ↔
      ComplexitySatisfied N e q ∧ ComplexitySatisfied N e r := by
  cases N with
  | zero => simp [hq, hr] at h
  | succ N =>
    exact (succ_and hq hr).trans
      (and_congr (succ_iff hq (by simp_all)).symm (succ_iff hr (by simp_all)).symm)

lemma or_iff (hq : IsUFormula ℒₒᵣ q) (hr : IsUFormula ℒₒᵣ r)
    (h : formulaComplexity ℒₒᵣ (q ^⋎ r) ≤ N) :
    ComplexitySatisfied N e (q ^⋎ r) ↔
      ComplexitySatisfied N e q ∨ ComplexitySatisfied N e r := by
  cases N with
  | zero => simp [hq, hr] at h
  | succ N =>
    exact (succ_or hq hr).trans
      (or_congr (succ_iff hq (by simp_all)).symm (succ_iff hr (by simp_all)).symm)

lemma all_iff (hq : IsUFormula ℒₒᵣ q) (h : formulaComplexity ℒₒᵣ (^∀ q) ≤ N) :
    ComplexitySatisfied N e (^∀ q) ↔ ∀ x, ComplexitySatisfied N (x ∷ e) q := by
  cases N with
  | zero => simp [hq] at h
  | succ N =>
    exact (succ_all hq).trans (forall_congr' fun x ↦ (succ_iff hq (by simpa [hq] using h)).symm)

lemma exs_iff (hq : IsUFormula ℒₒᵣ q) (h : formulaComplexity ℒₒᵣ (^∃ q) ≤ N) :
    ComplexitySatisfied N e (^∃ q) ↔ ∃ x, ComplexitySatisfied N (x ∷ e) q := by
  cases N with
  | zero => simp [hq] at h
  | succ N =>
    exact (succ_exs hq).trans (exists_congr fun x ↦ (succ_iff hq (by simpa [hq] using h)).symm)

@[simp]
lemma verum : ComplexitySatisfied N e (^⊤ : V) := by
  rw [iff_boundedSatisfied (by simp)]
  simp

@[simp]
lemma not_falsum : ¬ComplexitySatisfied N e (^⊥ : V) := by
  rw [iff_boundedSatisfied (by simp)]
  simp

lemma subst {n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n p) :
    ComplexitySatisfied N e (Bootstrapping.subst ℒₒᵣ w p) ↔
      ComplexitySatisfied N (termValVec e n w) p := by
  induction N generalizing n m w e p with
  | zero =>
    change (_ = 0 ∧ _) ↔ (_ = 0 ∧ _)
    rw [fomulaComplexity_substs hp hw]
    apply and_congr_right
    intro hc
    exact BoundedSatisfied.subst hw hp (hp.isUFormula.isBounded_of_formulaComplexity_eq_zero hc)
  | succ N ih =>
    by_cases hc : formulaComplexity ℒₒᵣ p = 0
    · rw [iff_boundedSatisfied (by rwa [fomulaComplexity_substs hp hw]), iff_boundedSatisfied hc]
      exact BoundedSatisfied.subst hw hp (hp.isUFormula.isBounded_of_formulaComplexity_eq_zero hc)
    rcases hp.isUFormula.cases_of_formulaComplexity_ne_zero hc with
      ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨hq', hr'⟩ := IsSemiformula.and.mp hp
      rw [substs_and hq hr]
      exact (succ_and (hq'.subst hw).isUFormula (hr'.subst hw).isUFormula).trans
        ((and_congr (ih hw hq') (ih hw hr')).trans (succ_and hq hr).symm)
    · obtain ⟨hq', hr'⟩ := IsSemiformula.or.mp hp
      rw [substs_or hq hr]
      exact (succ_or (hq'.subst hw).isUFormula (hr'.subst hw).isUFormula).trans
        ((or_congr (ih hw hq') (ih hw hr')).trans (succ_or hq hr).symm)
    · have hq' := IsSemiformula.all.mp hp
      rw [substs_all hq, succ_all (hq'.subst hw.qVec).isUFormula, succ_all hq]
      exact forall_congr' fun x ↦ by rw [ih hw.qVec hq', termValVec_qVec hw]
    · have hq' := IsSemiformula.exs.mp hp
      rw [substs_ex hq, succ_exs (hq'.subst hw.qVec).isUFormula, succ_exs hq]
      exact exists_congr fun x ↦ by rw [ih hw.qVec hq', termValVec_qVec hw]

lemma neg_iff (hp : IsUFormula ℒₒᵣ p) (h : formulaComplexity ℒₒᵣ p ≤ N) :
    ComplexitySatisfied N e (neg ℒₒᵣ p) ↔ ¬ComplexitySatisfied N e p := by
  induction N generalizing e p with
  | zero =>
    have hc : formulaComplexity ℒₒᵣ p = 0 := by simpa using h
    rw [iff_boundedSatisfied (by simpa [hp] using hc), iff_boundedSatisfied hc]
    exact BoundedSatisfied.neg_iff (hp.isBounded_of_formulaComplexity_eq_zero hc) hp
  | succ N ih =>
    by_cases hc : formulaComplexity ℒₒᵣ p = 0
    · rw [iff_boundedSatisfied (by simpa [hp] using hc), iff_boundedSatisfied hc]
      exact BoundedSatisfied.neg_iff (hp.isBounded_of_formulaComplexity_eq_zero hc) hp
    rcases hp.cases_of_formulaComplexity_ne_zero hc with
      ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [neg_and hq hr, succ_or hq.neg hr.neg, succ_and hq hr, ih hq (by simp_all),
        ih hr (by simp_all), not_and_or]
    · rw [neg_or hq hr, succ_and hq.neg hr.neg, succ_or hq hr, ih hq (by simp_all),
        ih hr (by simp_all), not_or]
    · rw [neg_all hq, succ_exs hq.neg, succ_all hq, not_forall]
      exact exists_congr fun x ↦ ih hq (by simpa [hq] using h)
    · rw [neg_ex hq, succ_all hq.neg, succ_exs hq, not_exists]
      exact forall_congr' fun x ↦ ih hq (by simpa [hq] using h)

private lemma quote_formulaComplexity_le {n : ℕ} {φ : ArithmeticSemisentence n}
    (h : φ.complexity ≤ N) : formulaComplexity ℒₒᵣ (⌜φ⌝ : V) ≤ N := by
  rw [Semisentence.formulaComplexity_quote]
  exact_mod_cast h

lemma quote_iff {n : ℕ} (φ : ArithmeticSemisentence n) (h : φ.complexity ≤ N)
    (v : Fin n → V) : ComplexitySatisfied N (matrixToVec v) ⌜φ⌝ ↔ V ⊧/v φ := by
  induction φ using Semiformula.rec' generalizing N with
  | hrel R w | hnrel R w | hverum | hfalsum =>
    rw [iff_boundedSatisfied (by simp)]
    exact boundedSatisfied_quote_iff (by simp) v
  | hand φ ψ ihφ ihψ =>
    have hV := quote_formulaComplexity_le (V := V) h
    change max φ.complexity ψ.complexity + 1 ≤ N at h
    rw [Sentence.quote_and] at hV ⊢
    rw [and_iff (Sentence.quote_isUFormula φ) (Sentence.quote_isUFormula ψ) hV,
      ihφ (by omega), ihψ (by omega)]
    simp
  | hor φ ψ ihφ ihψ =>
    have hV := quote_formulaComplexity_le (V := V) h
    change max φ.complexity ψ.complexity + 1 ≤ N at h
    rw [Sentence.quote_or] at hV ⊢
    rw [or_iff (Sentence.quote_isUFormula φ) (Sentence.quote_isUFormula ψ) hV,
      ihφ (by omega), ihψ (by omega)]
    simp
  | hall φ ih =>
    have hV := quote_formulaComplexity_le (V := V) h
    change φ.complexity + 1 ≤ N at h
    rw [Sentence.quote_all] at hV ⊢
    rw [all_iff (Sentence.quote_isUFormula φ) hV, FirstOrder.Semiformula.eval_all]
    exact forall_congr' fun x ↦ by
      rw [show x ∷ matrixToVec v = matrixToVec (x :> v) by simp]
      exact ih (by omega) _
  | hexs φ ih =>
    have hV := quote_formulaComplexity_le (V := V) h
    change φ.complexity + 1 ≤ N at h
    rw [Sentence.quote_ex] at hV ⊢
    rw [exs_iff (Sentence.quote_isUFormula φ) hV, FirstOrder.Semiformula.eval_ex]
    exact exists_congr fun x ↦ by
      rw [show x ∷ matrixToVec v = matrixToVec (x :> v) by simp]
      exact ih (by omega) _

lemma quote_sentence_iff {σ : ArithmeticSentence} (h : σ.complexity ≤ N) :
    ComplexitySatisfied N 0 (⌜σ⌝ : V) ↔ V↓[ℒₒᵣ] ⊧ σ := by
  simpa [matrixToVec_nil, models_iff] using quote_iff (V := V) σ h ![]

end ComplexitySatisfied

end Complexity

end FFL.FirstOrder.Arithmetic.Bootstrapping
