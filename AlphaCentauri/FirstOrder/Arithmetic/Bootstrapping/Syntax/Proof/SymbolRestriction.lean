module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-!
# Restriction of internal derivations to the symbols of another language

The symbols that a language lacks are eliminated from internal terms, formulas and derivations.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  (L₁ : Language) [L₁.Encodable] [L₁.LORDefinable]
  {L₂ : Language} [L₂.Encodable] [L₂.LORDefinable] (c : L₂.Func 0)

section term

namespace TermRestrict

/-- The blueprint of `termRestrict`. -/
noncomputable def blueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma “y z. !qqBvarDef y z”
  fvar := .mkSigma “y x. !qqFvarDef y x”
  func := .mkSigma “y k f v v'. (!L₂.isFunc k f ∧ !qqFuncDef y k f v') ∨
    (¬!L₂.isFunc k f ∧ !qqFuncDef y 0 ↑(Encodable.encode c) 0)”

open Classical in
/-- The recursion defining `termRestrict`. -/
noncomputable def construction : Language.TermRec.Construction V (blueprint c) where
  bvar _ z := ^#z
  fvar _ x := ^&x
  func _ k f _ v' := if L₂.IsFunc k f then ^func k f v' else ^func 0 ⌜c⌝ 0
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by simp [blueprint]
  func_defined := .mk fun v ↦ by
    by_cases h : L₂.IsFunc (v 1) (v 2) <;> simp [blueprint, h, quote_func_def, numeral_eq_natCast]

end TermRestrict

open TermRestrict

/-- The term `t` of `L₁` with every subterm whose function symbol is not in `L₂` replaced by the
constant `c`. -/
noncomputable def termRestrict (t : V) : V := (construction c).result L₁ ![] t

/-- `termRestrict` applied to the entries of a vector of length `k`. -/
noncomputable def termRestrictVec (k v : V) : V := (construction c).resultVec L₁ ![] k v

/-- The graph of `termRestrict`. -/
noncomputable def termRestrictGraph : 𝚺ᴬ₁.Semisentence 2 := (blueprint c).result L₁

/-- The graph of `termRestrictVec`. -/
noncomputable def termRestrictVecGraph : 𝚺ᴬ₁.Semisentence 3 := (blueprint c).resultVec L₁

variable {L₁} {n k f v t : V}

@[simp]
lemma termRestrict_bvar (z : V) : termRestrict L₁ c ^#z = ^#z := by
  simp [termRestrict, construction]

@[simp]
lemma termRestrict_fvar (x : V) : termRestrict L₁ c ^&x = ^&x := by
  simp [termRestrict, construction]

lemma termRestrict_func (hf : L₁.IsFunc k f) (hv : IsUTermVec L₁ k v) (hf' : L₂.IsFunc k f) :
    termRestrict L₁ c (^func k f v) = ^func k f (termRestrictVec L₁ c k v) := by
  simp [termRestrict, construction, hf, hv, hf']
  rfl

lemma termRestrict_func_of_not_isFunc (hf : L₁.IsFunc k f) (hv : IsUTermVec L₁ k v)
    (hf' : ¬L₂.IsFunc k f) : termRestrict L₁ c (^func k f v) = ^func 0 ⌜c⌝ 0 := by
  simp [termRestrict, construction, hf, hv, hf']

instance termRestrict.defined :
    𝚺ᴬ₁-Function₁[V] termRestrict L₁ c via termRestrictGraph L₁ c := .mk fun v ↦ by
  simpa [termRestrictGraph] using! (construction c).result_defined.defined v

instance termRestrict.definable : 𝚺ᴬ₁-Function₁[V] termRestrict L₁ c :=
  (termRestrict.defined c).to_definable

instance termRestrict.definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Function₁[V] termRestrict L₁ c := (termRestrict.definable c).of_sigmaOne

instance termRestrictVec.defined :
    𝚺ᴬ₁-Function₂[V] termRestrictVec L₁ c via termRestrictVecGraph L₁ c := .mk fun v ↦ by
  simpa [termRestrictVecGraph] using! (construction c).resultVec_defined.defined v

instance termRestrictVec.definable : 𝚺ᴬ₁-Function₂[V] termRestrictVec L₁ c :=
  (termRestrictVec.defined c).to_definable

instance termRestrictVec.definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Function₂[V] termRestrictVec L₁ c := (termRestrictVec.definable c).of_sigmaOne

@[simp]
lemma len_termRestrictVec (hv : IsUTermVec L₁ k v) : len (termRestrictVec L₁ c k v) = k :=
  (construction c).resultVec_lh L₁ _ hv

@[simp]
lemma nth_termRestrictVec {i : V} (hv : IsUTermVec L₁ k v) (hi : i < k) :
    (termRestrictVec L₁ c k v).[i] = termRestrict L₁ c v.[i] :=
  (construction c).nth_resultVec L₁ _ hv hi

private lemma isFunc_const : L₂.IsFunc (0 : V) ⌜c⌝ := by
  simpa using codeIn_func_quote (V := V) c

lemma isSemiterm_const : IsSemiterm L₂ n (^func 0 ⌜c⌝ 0) := by
  simpa using isFunc_const (V := V) c

lemma IsSemiterm.termRestrict (ht : IsSemiterm L₁ n t) : IsSemiterm L₂ n (termRestrict L₁ c t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => simpa using hz
  | fvar x => simp
  | func k f v hf hv ih =>
    by_cases hf' : L₂.IsFunc k f
    · rw [termRestrict_func c hf hv.isUTerm hf', IsSemiterm.func]
      refine ⟨hf', IsSemitermVec.iff.mpr ⟨by simp [hv.isUTerm], ?_⟩⟩
      intro i hi
      rw [nth_termRestrictVec c hv.isUTerm hi]
      exact ih i hi
    · rw [termRestrict_func_of_not_isFunc c hf hv.isUTerm hf']
      exact isSemiterm_const c

lemma IsSemitermVec.termRestrictVec (hv : IsSemitermVec L₁ k n v) :
    IsSemitermVec L₂ k n (termRestrictVec L₁ c k v) :=
  IsSemitermVec.iff.mpr ⟨by simp [hv.isUTerm], fun i hi ↦ by
    rw [nth_termRestrictVec c hv.isUTerm hi]
    exact (hv.nth hi).termRestrict c⟩

/-- Restriction commutes with every operation on terms that commutes with function symbols. -/
private lemma termRestrictVec_comm {m : V} {F₁ F₂ : V → V} {G₁ G₂ : V → V → V}
    (hv : IsSemitermVec L₁ k n v) (h₁ : IsSemitermVec L₁ k m (G₁ k v))
    (h₂ : ∀ i < k, (G₁ k v).[i] = F₁ v.[i])
    (h₃ : len (G₂ k (termRestrictVec L₁ c k v)) = k)
    (h₄ : ∀ i < k, (G₂ k (termRestrictVec L₁ c k v)).[i] = F₂ (termRestrictVec L₁ c k v).[i])
    (ih : ∀ i < k, termRestrict L₁ c (F₁ v.[i]) = F₂ (termRestrict L₁ c v.[i])) :
    termRestrictVec L₁ c k (G₁ k v) = G₂ k (termRestrictVec L₁ c k v) := by
  apply nth_ext' k (by simp [h₁.isUTerm]) h₃
  intro i hi
  rw [nth_termRestrictVec c h₁.isUTerm hi, h₂ i hi, ih i hi, h₄ i hi,
    nth_termRestrictVec c hv.isUTerm hi]

lemma termRestrict_termShift (ht : IsSemiterm L₁ n t) :
    termRestrict L₁ c (termShift L₁ t) = termShift L₂ (termRestrict L₁ c t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => simp
  | fvar x => simp
  | func k f v hf hv ih =>
    by_cases hf' : L₂.IsFunc k f
    · have h := (hv.termRestrictVec c).isUTerm
      rw [termShift_func hf hv.isUTerm, termRestrict_func c hf hv.termShiftVec.isUTerm hf',
        termRestrict_func c hf hv.isUTerm hf', termShift_func hf' h]
      congr 1
      exact termRestrictVec_comm c hv hv.termShiftVec (fun i hi ↦ nth_termShiftVec hv.isUTerm hi)
        (by simp [h]) (fun i hi ↦ nth_termShiftVec h hi) ih
    · rw [termShift_func hf hv.isUTerm,
        termRestrict_func_of_not_isFunc c hf hv.termShiftVec.isUTerm hf',
        termRestrict_func_of_not_isFunc c hf hv.isUTerm hf']
      simp [isFunc_const c]

lemma termRestrict_termBShift (ht : IsSemiterm L₁ n t) :
    termRestrict L₁ c (termBShift L₁ t) = termBShift L₂ (termRestrict L₁ c t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => simp
  | fvar x => simp
  | func k f v hf hv ih =>
    by_cases hf' : L₂.IsFunc k f
    · have h := (hv.termRestrictVec c).isUTerm
      rw [termBShift_func hf hv.isUTerm, termRestrict_func c hf hv.termBShiftVec.isUTerm hf',
        termRestrict_func c hf hv.isUTerm hf', termBShift_func hf' h]
      congr 1
      exact termRestrictVec_comm c hv hv.termBShiftVec (fun i hi ↦ nth_termBShiftVec hv.isUTerm hi)
        (by simp [h]) (fun i hi ↦ nth_termBShiftVec h hi) ih
    · rw [termBShift_func hf hv.isUTerm,
        termRestrict_func_of_not_isFunc c hf hv.termBShiftVec.isUTerm hf',
        termRestrict_func_of_not_isFunc c hf hv.isUTerm hf']
      simp [isFunc_const c]

lemma termRestrict_termSubst {m w : V} (hw : IsSemitermVec L₁ n m w) (ht : IsSemiterm L₁ n t) :
    termRestrict L₁ c (termSubst L₁ w t) =
      termSubst L₂ (termRestrictVec L₁ c n w) (termRestrict L₁ c t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => simp [hw.isUTerm, hz]
  | fvar x => simp
  | func k f v hf hv ih =>
    by_cases hf' : L₂.IsFunc k f
    · have h := (hv.termRestrictVec c).isUTerm
      rw [termSubst_func hf hv.isUTerm, termRestrict_func c hf (hw.termSubstVec hv).isUTerm hf',
        termRestrict_func c hf hv.isUTerm hf', termSubst_func hf' h]
      congr 1
      exact termRestrictVec_comm c (G₁ := fun k v ↦ termSubstVec L₁ k w v)
        (G₂ := fun k v ↦ termSubstVec L₂ k (termRestrictVec L₁ c n w) v)
        hv (hw.termSubstVec hv) (fun i hi ↦ nth_termSubstVec hv.isUTerm hi)
        (by simp [h]) (fun i hi ↦ nth_termSubstVec h hi) ih
    · rw [termSubst_func hf hv.isUTerm,
        termRestrict_func_of_not_isFunc c hf (hw.termSubstVec hv).isUTerm hf',
        termRestrict_func_of_not_isFunc c hf hv.isUTerm hf']
      simp [isFunc_const c]

lemma termRestrictVec_cons (ht : IsUTerm L₁ t) (hv : IsUTermVec L₁ k v) :
    termRestrictVec L₁ c (k + 1) (t ∷ v) = termRestrict L₁ c t ∷ termRestrictVec L₁ c k v :=
  (construction c).resultVec_cons L₁ ![] hv ht

@[simp]
lemma termRestrictVec_nil : termRestrictVec L₁ c 0 (0 : V) = 0 :=
  (construction c).resultVec_nil L₁ ![]

lemma termRestrictVec_qVec {m w : V} (hw : IsSemitermVec L₁ n m w) :
    termRestrictVec L₁ c (n + 1) (qVec L₁ w) = qVec L₂ (termRestrictVec L₁ c n w) := by
  have h := (hw.termRestrictVec c).isUTerm
  rw [qVec, qVec, hw.lh, (hw.termRestrictVec c).lh,
    termRestrictVec_cons c (by simp) hw.termBShiftVec.isUTerm, termRestrict_bvar]
  congr 1
  exact termRestrictVec_comm c hw hw.termBShiftVec (fun i hi ↦ nth_termBShiftVec hw.isUTerm hi)
    (by simp [h]) (fun i hi ↦ nth_termBShiftVec h hi)
    fun i hi ↦ termRestrict_termBShift c (hw.nth hi)

end term

section formula

namespace Restrict

/-- The blueprint of `restrict`. -/
noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y param k R v. (!L₂.isRel k R ∧ ∃ v', !(termRestrictVecGraph L₁ c) v' k v ∧
    !qqRelDef y k R v') ∨ (¬!L₂.isRel k R ∧ !qqFalsumDef y)”
  nrel := .mkSigma “y param k R v. (!L₂.isRel k R ∧ ∃ v', !(termRestrictVecGraph L₁ c) v' k v ∧
    !qqNRelDef y k R v') ∨ (¬!L₂.isRel k R ∧ !qqVerumDef y)”
  verum := .mkSigma “y param. !qqVerumDef y”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”

open Classical in
/-- The recursion defining `restrict`. -/
noncomputable def construction : UformulaRec1.Construction V (blueprint L₁ c) where
  rel _ k R v := if L₂.IsRel k R then ^rel k R (termRestrictVec L₁ c k v) else ^⊥
  nrel _ k R v := if L₂.IsRel k R then ^nrel k R (termRestrictVec L₁ c k v) else ^⊤
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ y₁ y₂ := y₁ ^⋏ y₂
  or _ _ _ y₁ y₂ := y₁ ^⋎ y₂
  all _ _ ys := ^∀ ys.[0]
  exs _ _ ys := ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by by_cases h : L₂.IsRel (v 2) (v 3) <;> simp [blueprint, h]
  nrel_defined := .mk fun v ↦ by by_cases h : L₂.IsRel (v 2) (v 3) <;> simp [blueprint, h]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Restrict

open Restrict

/-- The formula `p` of `L₁` with its terms restricted by `termRestrict`, and with every atomic
formula whose relation symbol is not in `L₂` replaced by `⊥`. -/
noncomputable def restrict (p : V) : V := (construction L₁ c).result L₁ 0 p

/-- The graph of `restrict`. -/
noncomputable def restrictGraph : 𝚺ᴬ₁.Semisentence 2 :=
  ((blueprint L₁ c).result L₁).rew (Rew.subst ![#0, ‘0’, #1])

variable {L₁} {n k R v p q : V}

instance restrict.defined : 𝚺ᴬ₁-Function₁[V] restrict L₁ c via restrictGraph L₁ c := .mk fun v ↦ by
  simpa [restrictGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    using! (construction L₁ c).result_defined.defined ![v 0, 0, v 1]

instance restrict.definable : 𝚺ᴬ₁-Function₁[V] restrict L₁ c := (restrict.defined c).to_definable

instance restrict.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Function₁[V] restrict L₁ c :=
  (restrict.definable c).of_sigmaOne

lemma restrict_rel (hR : L₁.IsRel k R) (hv : IsUTermVec L₁ k v) (hR' : L₂.IsRel k R) :
    restrict L₁ c (^rel k R v) = ^rel k R (termRestrictVec L₁ c k v) := by
  simp [restrict, construction, hR, hv, hR']

lemma restrict_rel_of_not_isRel (hR : L₁.IsRel k R) (hv : IsUTermVec L₁ k v)
    (hR' : ¬L₂.IsRel k R) : restrict L₁ c (^rel k R v) = ^⊥ := by
  simp [restrict, construction, hR, hv, hR']

lemma restrict_nrel (hR : L₁.IsRel k R) (hv : IsUTermVec L₁ k v) (hR' : L₂.IsRel k R) :
    restrict L₁ c (^nrel k R v) = ^nrel k R (termRestrictVec L₁ c k v) := by
  simp [restrict, construction, hR, hv, hR']

lemma restrict_nrel_of_not_isRel (hR : L₁.IsRel k R) (hv : IsUTermVec L₁ k v)
    (hR' : ¬L₂.IsRel k R) : restrict L₁ c (^nrel k R v) = ^⊤ := by
  simp [restrict, construction, hR, hv, hR']

@[simp]
lemma restrict_verum : restrict L₁ c (^⊤ : V) = ^⊤ := by simp [restrict, construction]

@[simp]
lemma restrict_falsum : restrict L₁ c (^⊥ : V) = ^⊥ := by simp [restrict, construction]

@[simp]
lemma restrict_and (hp : IsUFormula L₁ p) (hq : IsUFormula L₁ q) :
    restrict L₁ c (p ^⋏ q) = restrict L₁ c p ^⋏ restrict L₁ c q := by
  simp [restrict, construction, hp, hq]

@[simp]
lemma restrict_or (hp : IsUFormula L₁ p) (hq : IsUFormula L₁ q) :
    restrict L₁ c (p ^⋎ q) = restrict L₁ c p ^⋎ restrict L₁ c q := by
  simp [restrict, construction, hp, hq]

@[simp]
lemma restrict_all (hp : IsUFormula L₁ p) : restrict L₁ c (^∀ p) = ^∀ (restrict L₁ c p) := by
  simp [restrict, construction, hp]

@[simp]
lemma restrict_exs (hp : IsUFormula L₁ p) : restrict L₁ c (^∃ p) = ^∃ (restrict L₁ c p) := by
  simp [restrict, construction, hp]

lemma IsSemiformula.restrict (hp : IsSemiformula L₁ n p) :
    IsSemiformula L₂ n (restrict L₁ c p) := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    by_cases hR' : L₂.IsRel k R
    · simp [restrict_rel c hR hv.isUTerm hR', hR', hv.termRestrictVec c]
    · simp [restrict_rel_of_not_isRel c hR hv.isUTerm hR']
  | nrel n k R v hR hv =>
    by_cases hR' : L₂.IsRel k R
    · simp [restrict_nrel c hR hv.isUTerm hR', hR', hv.termRestrictVec c]
    · simp [restrict_nrel_of_not_isRel c hR hv.isUTerm hR']
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq => simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  | or n p q hp hq ihp ihq => simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  | all n p hp ihp => simp [hp.isUFormula, ihp]
  | exs n p hp ihp => simp [hp.isUFormula, ihp]

lemma restrict_neg (hp : IsSemiformula L₁ n p) :
    restrict L₁ c (neg L₁ p) = neg L₂ (restrict L₁ c p) := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    by_cases hR' : L₂.IsRel k R
    · simp [hR, hv.isUTerm, restrict_rel c hR hv.isUTerm hR', restrict_nrel c hR hv.isUTerm hR',
        hR', (hv.termRestrictVec c).isUTerm]
    · simp [hR, hv.isUTerm, restrict_rel_of_not_isRel c hR hv.isUTerm hR',
        restrict_nrel_of_not_isRel c hR hv.isUTerm hR']
  | nrel n k R v hR hv =>
    by_cases hR' : L₂.IsRel k R
    · simp [hR, hv.isUTerm, restrict_rel c hR hv.isUTerm hR', restrict_nrel c hR hv.isUTerm hR',
        hR', (hv.termRestrictVec c).isUTerm]
    · simp [hR, hv.isUTerm, restrict_rel_of_not_isRel c hR hv.isUTerm hR',
        restrict_nrel_of_not_isRel c hR hv.isUTerm hR']
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    simp [hp.isUFormula, hq.isUFormula, hp.isUFormula.neg, hq.isUFormula.neg, ihp, ihq,
      (hp.restrict c).isUFormula, (hq.restrict c).isUFormula]
  | or n p q hp hq ihp ihq =>
    simp [hp.isUFormula, hq.isUFormula, hp.isUFormula.neg, hq.isUFormula.neg, ihp, ihq,
      (hp.restrict c).isUFormula, (hq.restrict c).isUFormula]
  | all n p hp ih => simp [hp.isUFormula, hp.isUFormula.neg, ih, (hp.restrict c).isUFormula]
  | exs n p hp ih => simp [hp.isUFormula, hp.isUFormula.neg, ih, (hp.restrict c).isUFormula]

lemma termRestrictVec_termShiftVec (hv : IsSemitermVec L₁ k n v) :
    termRestrictVec L₁ c k (termShiftVec L₁ k v) = termShiftVec L₂ k (termRestrictVec L₁ c k v) :=
  have h := (hv.termRestrictVec c).isUTerm
  termRestrictVec_comm c hv hv.termShiftVec (fun i hi ↦ nth_termShiftVec hv.isUTerm hi)
    (by simp [h]) (fun i hi ↦ nth_termShiftVec h hi)
    fun i hi ↦ termRestrict_termShift c (hv.nth hi)

lemma termRestrictVec_termSubstVec {m w : V} (hw : IsSemitermVec L₁ n m w)
    (hv : IsSemitermVec L₁ k n v) :
    termRestrictVec L₁ c k (termSubstVec L₁ k w v) =
      termSubstVec L₂ k (termRestrictVec L₁ c n w) (termRestrictVec L₁ c k v) :=
  have h := (hv.termRestrictVec c).isUTerm
  termRestrictVec_comm c (G₁ := fun k v ↦ termSubstVec L₁ k w v)
    (G₂ := fun k v ↦ termSubstVec L₂ k (termRestrictVec L₁ c n w) v)
    hv (hw.termSubstVec hv) (fun i hi ↦ nth_termSubstVec hv.isUTerm hi)
    (by simp [h]) (fun i hi ↦ nth_termSubstVec h hi)
    fun i hi ↦ termRestrict_termSubst c hw (hv.nth hi)

lemma restrict_shift (hp : IsSemiformula L₁ n p) :
    restrict L₁ c (shift L₁ p) = shift L₂ (restrict L₁ c p) := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    by_cases hR' : L₂.IsRel k R
    · rw [shift_rel hR hv.isUTerm, restrict_rel c hR hv.termShiftVec.isUTerm hR',
        restrict_rel c hR hv.isUTerm hR', shift_rel hR' (hv.termRestrictVec c).isUTerm,
        termRestrictVec_termShiftVec c hv]
    · simp [hR, hv.isUTerm, restrict_rel_of_not_isRel c hR hv.isUTerm hR',
        restrict_rel_of_not_isRel c hR hv.termShiftVec.isUTerm hR']
  | nrel n k R v hR hv =>
    by_cases hR' : L₂.IsRel k R
    · rw [shift_nrel hR hv.isUTerm, restrict_nrel c hR hv.termShiftVec.isUTerm hR',
        restrict_nrel c hR hv.isUTerm hR', shift_nrel hR' (hv.termRestrictVec c).isUTerm,
        termRestrictVec_termShiftVec c hv]
    · simp [hR, hv.isUTerm, restrict_nrel_of_not_isRel c hR hv.isUTerm hR',
        restrict_nrel_of_not_isRel c hR hv.termShiftVec.isUTerm hR']
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    simp [hp.isUFormula, hq.isUFormula, hp.isUFormula.shift, hq.isUFormula.shift, ihp, ihq,
      (hp.restrict c).isUFormula, (hq.restrict c).isUFormula]
  | or n p q hp hq ihp ihq =>
    simp [hp.isUFormula, hq.isUFormula, hp.isUFormula.shift, hq.isUFormula.shift, ihp, ihq,
      (hp.restrict c).isUFormula, (hq.restrict c).isUFormula]
  | all n p hp ih => simp [hp.isUFormula, hp.isUFormula.shift, ih, (hp.restrict c).isUFormula]
  | exs n p hp ih => simp [hp.isUFormula, hp.isUFormula.shift, ih, (hp.restrict c).isUFormula]

lemma restrict_subst {m w : V} (hw : IsSemitermVec L₁ n m w) (hp : IsSemiformula L₁ n p) :
    restrict L₁ c (subst L₁ w p) = subst L₂ (termRestrictVec L₁ c n w) (restrict L₁ c p) := by
  revert m w
  induction hp using IsSemiformula.pi1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    intro m w hw
    by_cases hR' : L₂.IsRel k R
    · rw [substs_rel hR hv.isUTerm, restrict_rel c hR (hw.termSubstVec hv).isUTerm hR',
        restrict_rel c hR hv.isUTerm hR', substs_rel hR' (hv.termRestrictVec c).isUTerm,
        termRestrictVec_termSubstVec c hw hv]
    · simp [hR, hv.isUTerm, restrict_rel_of_not_isRel c hR hv.isUTerm hR',
        restrict_rel_of_not_isRel c hR (hw.termSubstVec hv).isUTerm hR']
  | nrel n k R v hR hv =>
    intro m w hw
    by_cases hR' : L₂.IsRel k R
    · rw [substs_nrel hR hv.isUTerm, restrict_nrel c hR (hw.termSubstVec hv).isUTerm hR',
        restrict_nrel c hR hv.isUTerm hR', substs_nrel hR' (hv.termRestrictVec c).isUTerm,
        termRestrictVec_termSubstVec c hw hv]
    · simp [hR, hv.isUTerm, restrict_nrel_of_not_isRel c hR hv.isUTerm hR',
        restrict_nrel_of_not_isRel c hR (hw.termSubstVec hv).isUTerm hR']
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    intro m w hw
    simp [hp.isUFormula, hq.isUFormula, (hp.subst hw).isUFormula, (hq.subst hw).isUFormula,
      ihp hw, ihq hw, (hp.restrict c).isUFormula, (hq.restrict c).isUFormula]
  | or n p q hp hq ihp ihq =>
    intro m w hw
    simp [hp.isUFormula, hq.isUFormula, (hp.subst hw).isUFormula, (hq.subst hw).isUFormula,
      ihp hw, ihq hw, (hp.restrict c).isUFormula, (hq.restrict c).isUFormula]
  | all n p hp ih =>
    intro m w hw
    rw [substs_all hp.isUFormula, restrict_all c (hp.subst hw.qVec).isUFormula, ih hw.qVec,
      termRestrictVec_qVec c hw, restrict_all c hp.isUFormula,
      substs_all (hp.restrict c).isUFormula]
  | exs n p hp ih =>
    intro m w hw
    rw [substs_ex hp.isUFormula, restrict_exs c (hp.subst hw.qVec).isUFormula, ih hw.qVec,
      termRestrictVec_qVec c hw, restrict_exs c hp.isUFormula,
      substs_ex (hp.restrict c).isUFormula]

lemma restrict_substs1 {t : V} (ht : IsSemiterm L₁ n t) (hp : IsSemiformula L₁ 1 p) :
    restrict L₁ c (substs1 L₁ t p) = substs1 L₂ (termRestrict L₁ c t) (restrict L₁ c p) := by
  have h : termRestrictVec L₁ c 1 (?[t] : V) = ?[termRestrict L₁ c t] := by
    simpa using termRestrictVec_cons c (k := (0 : V)) (v := 0) ht.isUTerm (by simp)
  unfold substs1
  rw [restrict_subst c (n := 1) (m := n) (by simp [ht]) hp, h]

lemma restrict_free (hp : IsSemiformula L₁ 1 p) :
    restrict L₁ c (free L₁ p) = free L₂ (restrict L₁ c p) := by
  rw [free, restrict_substs1 c (n := 0) (by simp) hp.shift, restrict_shift c hp,
    termRestrict_fvar, free]

end formula

section derivation

variable {L₁} {T₁ : Theory L₁} [T₁.Presentation 𝚺 1] {T₂ : Theory L₂} [T₂.Presentation 𝚺 1]

/-- `t` is the image of the set `s` under `restrict`. -/
private def IsRestrictImage (t s : V) : Prop :=
  (∀ y ∈ t, ∃ x ∈ s, y = restrict L₁ c x) ∧ ∀ x ∈ s, restrict L₁ c x ∈ t

variable {c} {s s' t t' p : V}

private lemma exists_isRestrictImage (s : V) :
    ∃ t : V, IsRestrictImage (L₁ := L₁) c t s := by
  obtain ⟨t, ht, -⟩ := sigma₁_replacement (f := restrict L₁ c) (by definability) s
  exact ⟨t, fun y hy ↦ (ht y).mp hy, fun x hx ↦ (ht _).mpr ⟨x, hx, rfl⟩⟩

private lemma IsRestrictImage.eq (h : IsRestrictImage (L₁ := L₁) c t s)
    (h' : IsRestrictImage (L₁ := L₁) c t' s) : t = t' := by
  apply mem_ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := h.1 y hy
    exact h'.2 x hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := h'.1 y hy
    exact h.2 x hx

private lemma IsRestrictImage.insert (h : IsRestrictImage (L₁ := L₁) c t s) (p : V) :
    IsRestrictImage (L₁ := L₁) c (insert (restrict L₁ c p) t) (insert p s) := by
  constructor
  · intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy
    · exact ⟨p, by simp, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := h.1 y hy
      exact ⟨x, by simp [hx], rfl⟩
  · intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · simp
    · simp [h.2 x hx]

private lemma IsRestrictImage.setShift (hs : IsFormulaSet L₁ s)
    (h : IsRestrictImage (L₁ := L₁) c t s) :
    IsRestrictImage (L₁ := L₁) c (setShift L₂ t) (setShift L₁ s) := by
  constructor
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_setShift_iff.mp hy
    obtain ⟨x, hx, rfl⟩ := h.1 z hz
    exact ⟨_, shift_mem_setShift hx, (restrict_shift c (hs x hx)).symm⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_setShift_iff.mp hy
    rw [restrict_shift c (hs x hx)]
    exact shift_mem_setShift (h.2 x hx)

private lemma IsRestrictImage.isFormulaSet (hs : IsFormulaSet L₁ s)
    (h : IsRestrictImage (L₁ := L₁) c t s) : IsFormulaSet L₂ t := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.1 y hy
  exact (hs x hx).restrict c

/-- If `T₂` proves the restrictions of the axioms of `T₁`, then it derives the restrictions of the
sequents derivable from `T₁`. -/
private lemma Derivable.exists_isRestrictImage
    (h : ∀ p ∈ T₁.axiomClass (V := V), L₁.IsSentence p → Provable T₂ (restrict L₁ c p))
    (hs : Derivable T₁ s) : ∃ t, IsRestrictImage (L₁ := L₁) c t s ∧ Derivable T₂ t := by
  obtain ⟨d, rfl, hd⟩ := hs
  induction hd using Derivation.induction1 𝚺 with
  | definable =>
    unfold IsRestrictImage
    definability
  | hAxL s hs p hp hn =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    refine ⟨t, by simpa using ht, .em (ht.isFormulaSet hs) _ (ht.2 p hp) ?_⟩
    rw [← restrict_neg c (hs p hp)]
    exact ht.2 _ hn
  | hVerumIntro s hs hv =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    exact ⟨t, by simpa using ht, .verum (ht.isFormulaSet hs) (by simpa using ht.2 _ hv)⟩
  | hAnd s hs p q dp dq hpq hdp hdq ihp ihq =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    obtain ⟨t₁, ht₁, h₁⟩ := ihp
    obtain ⟨t₂, ht₂, h₂⟩ := ihq
    rw [hdp.1] at ht₁
    rw [hdq.1] at ht₂
    obtain rfl := ht₁.eq (ht.insert p)
    obtain rfl := ht₂.eq (ht.insert q)
    have hF : IsFormula L₁ p ∧ IsFormula L₁ q := by simpa using hs _ hpq
    have := ht.2 _ hpq
    rw [restrict_and c hF.1.isUFormula hF.2.isUFormula] at this
    exact ⟨t, by simpa using ht, .and_m this h₁ h₂⟩
  | hOr s hs p q d hpq hd ih =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    obtain ⟨t₁, ht₁, h₁⟩ := ih
    rw [hd.1] at ht₁
    obtain rfl := ht₁.eq ((ht.insert q).insert p)
    have hF : IsFormula L₁ p ∧ IsFormula L₁ q := by simpa using hs _ hpq
    have := ht.2 _ hpq
    rw [restrict_or c hF.1.isUFormula hF.2.isUFormula] at this
    exact ⟨t, by simpa using ht, .or_m this h₁⟩
  | hAll s hs p d hp hd ih =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    obtain ⟨t₁, ht₁, h₁⟩ := ih
    rw [hd.1] at ht₁
    obtain rfl := ht₁.eq ((ht.setShift hs).insert _)
    have hF : IsSemiformula L₁ 1 p := by simpa using hs _ hp
    have := ht.2 _ hp
    rw [restrict_all c hF.isUFormula] at this
    rw [restrict_free c hF] at h₁
    exact ⟨t, by simpa using ht, .all_m this h₁⟩
  | hExs s hs p u d hp hu hd ih =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    obtain ⟨t₁, ht₁, h₁⟩ := ih
    rw [hd.1] at ht₁
    obtain rfl := ht₁.eq (ht.insert _)
    have hF : IsSemiformula L₁ 1 p := by simpa using hs _ hp
    have := ht.2 _ hp
    rw [restrict_exs c hF.isUFormula] at this
    rw [restrict_substs1 c hu hF] at h₁
    exact ⟨t, by simpa using ht, .ex_m this (hu.termRestrict c) h₁⟩
  | hWk s hs d hds _ ih =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    obtain ⟨t₁, ht₁, h₁⟩ := ih
    refine ⟨t, by simpa using ht, h₁.wk (ht.isFormulaSet hs) ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := ht₁.1 y hy
    exact ht.2 x (hds hx)
  | hShift s _ d hsd hd ih =>
    subst hsd
    obtain ⟨t₁, ht₁, h₁⟩ := ih
    exact ⟨_, by simpa using ht₁.setShift hd.isFormulaSet, h₁.shift⟩
  | hCut s hs p d₁ d₂ hd₁ hd₂ ih₁ ih₂ =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    obtain ⟨t₁, ht₁, h₁⟩ := ih₁
    obtain ⟨t₂, ht₂, h₂⟩ := ih₂
    rw [hd₁.1] at ht₁
    rw [hd₂.1] at ht₂
    obtain rfl := ht₁.eq (ht.insert _)
    obtain rfl := ht₂.eq (ht.insert _)
    rw [restrict_neg c (hd₁.isFormulaSet p (by simp))] at h₂
    exact ⟨t, by simpa using ht, .cut _ h₁ h₂⟩
  | hRoot s hs p w hps hσ hw =>
    obtain ⟨t, ht⟩ := Bootstrapping.exists_isRestrictImage (L₁ := L₁) (c := c) s
    refine ⟨t, by simpa using ht, ?_⟩
    apply (h p (Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩) hσ).toDerivable.wk (ht.isFormulaSet hs)
    intro y hy
    obtain rfl : y = restrict L₁ c p := by simpa using hy
    exact ht.2 p hps

/-- If `T₂` proves the restrictions of the axioms of `T₁`, then it proves the restrictions of the
theorems of `T₁`. -/
theorem Provable.restrict
    (h : ∀ p ∈ T₁.axiomClass (V := V), L₁.IsSentence p → Provable T₂ (Bootstrapping.restrict L₁ c p))
    (hp : Provable T₁ p) : Provable T₂ (Bootstrapping.restrict L₁ c p) := by
  obtain ⟨t, ht, hd⟩ := hp.toDerivable.exists_isRestrictImage h
  apply Derivable.toProvable
  apply hd.ofSetEq
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := ht.1 x hx
    obtain rfl : y = p := by simpa using hy
    simp
  · intro hx
    obtain rfl : x = Bootstrapping.restrict L₁ c p := by simpa using hx
    exact ht.2 p (by simp)

end derivation

end FFL.FirstOrder.Arithmetic.Bootstrapping
