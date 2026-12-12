module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

/-!
# Normalization of coded arithmetic formulas

Every closed subterm of a coded arithmetic formula is replaced by the numeral of its value.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open Arithmetic (numeral numeralGraph)

/-! ## Terms -/

namespace TermNf

noncomputable def blueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma “y z. !qqBvarDef y z”
  fvar := .mkSigma “y x. !qqFvarDef y x”
  func := .mkSigma
    “y k f v v'. ∃ t, !qqFuncDef t k f v ∧
      ((!(isClosedSemiterm ℒₒᵣ).sigma 0 t ∧ ∃ x, !termValGraph x 0 t ∧ !numeralGraph y x) ∨
        (¬!(isClosedSemiterm ℒₒᵣ).pi 0 t ∧ !qqFuncDef y k f v'))”

open Classical in
noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar _ z := ^#z
  fvar _ x := ^&x
  func _ k f v v' :=
    if (ℒₒᵣ).IsClosedTerm (^func k f v) then numeral (termVal 0 (^func k f v)) else ^func k f v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by simp [blueprint]
  func_defined := .mk fun v ↦ by
    by_cases h : (ℒₒᵣ).IsClosedTerm (^func (v 1) (v 2) (v 3)) <;>
      simp [blueprint, h, Language.IsClosedSemiterm.defined.iff,
        Bounding.HierarchySymbol.Semiformula.val_sigma]

end TermNf

open TermNf

/-- The term obtained from `t` by replacing every closed subterm by the numeral of its value. -/
noncomputable def termNf (t : V) : V := construction.result ℒₒᵣ ![] t

noncomputable def termNfVec (k v : V) : V := construction.resultVec ℒₒᵣ ![] k v

noncomputable def termNfGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.result ℒₒᵣ

noncomputable def termNfVecGraph : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultVec ℒₒᵣ

instance termNf.defined : 𝚺ᴬ₁-Function₁ (termNf : V → V) via termNfGraph :=
  construction.result_defined

instance termNf.definable : 𝚺ᴬ₁-Function₁ (termNf : V → V) := termNf.defined.to_definable

instance termNfVec.defined : 𝚺ᴬ₁-Function₂ (termNfVec : V → V → V) via termNfVecGraph :=
  construction.resultVec_defined

instance termNfVec.definable : 𝚺ᴬ₁-Function₂ (termNfVec : V → V → V) :=
  termNfVec.defined.to_definable

variable {e k f n m t u v w w' : V}

@[simp]
lemma termNf_bvar (z : V) : termNf (^#z : V) = ^#z := by simp [termNf, construction]

@[simp]
lemma termNf_fvar (x : V) : termNf (^&x : V) = ^&x := by simp [termNf, construction]

@[simp]
lemma len_termNfVec (hv : IsUTermVec ℒₒᵣ k v) : len (termNfVec k v) = k :=
  construction.resultVec_lh ℒₒᵣ _ hv

@[simp]
lemma nth_termNfVec (hv : IsUTermVec ℒₒᵣ k v) {i : V} (hi : i < k) :
    (termNfVec k v).[i] = termNf v.[i] :=
  construction.nth_resultVec ℒₒᵣ _ hv hi

@[simp]
lemma termNfVec_nil : termNfVec 0 (0 : V) = 0 := construction.resultVec_nil ℒₒᵣ _

lemma termNfVec_cons (ht : IsUTerm ℒₒᵣ t) (hv : IsUTermVec ℒₒᵣ k v) :
    termNfVec (k + 1) (t ∷ v) = termNf t ∷ termNfVec k v :=
  construction.resultVec_cons ℒₒᵣ ![] hv ht

@[simp]
lemma termNfVec_two (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termNfVec 2 (?[t, u] : V) = ?[termNf t, termNf u] := by
  rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two],
    termNfVec_cons ht (by simpa using hu), termNfVec_cons hu (by simp), termNfVec_nil]

lemma termNf_func_of_not_isClosedTerm (hf : (ℒₒᵣ).IsFunc k f) (hv : IsUTermVec ℒₒᵣ k v)
    (h : ¬(ℒₒᵣ).IsClosedTerm (^func k f v)) : termNf (^func k f v) = ^func k f (termNfVec k v) := by
  simp [termNf, construction, hf, hv, h]
  rfl

lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.func_iff {L : Language} [L.Encodable]
    [L.LORDefinable] (hf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    L.IsClosedSemiterm n (^func k f v) ↔ ∀ i < k, L.IsClosedSemiterm n v.[i] := by
  unfold Language.IsClosedSemiterm
  rw [IsSemiterm.func, termFreeVariables_func hf hv, termFreeVariablesVec_eq_empty_iff hv,
    IsSemitermVec.iff]
  constructor
  · rintro ⟨⟨-, -, h₁⟩, h₂⟩ i hi
    exact ⟨h₁ i hi, h₂ i hi⟩
  · intro h
    exact ⟨⟨hf, hv.lh.symm, fun i hi ↦ (h i hi).1⟩, fun i hi ↦ (h i hi).2⟩

lemma termVal_eq_of_isSemiterm_zero (ht : IsSemiterm ℒₒᵣ 0 t) : termVal e t = termVal 0 t := by
  have h := termVal_termSubst (e := e) (m := 0) (w := 0) (by simp) ht
  have h' := termVal_termSubst (e := 0) (m := 0) (w := 0) (by simp) ht
  rw [termSubst_zero ht] at h h'
  rw [h, h']
  congr 1
  simp [termValVec]

lemma termNf_of_isClosedTerm (h : (ℒₒᵣ).IsClosedTerm t) : termNf t = numeral (termVal 0 t) := by
  rcases h.isSemiterm.isUTerm.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩
  · simp at h
  · exact absurd h (Language.IsClosedSemiterm.not_fvar x)
  · simp [termNf, construction, hf, hv, h]

lemma IsSemiterm.termNf (ht : IsSemiterm ℒₒᵣ n t) : IsSemiterm ℒₒᵣ n (termNf t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z hz
    simpa using hz
  · simp
  · intro k f v hf hv ih
    by_cases h : (ℒₒᵣ).IsClosedTerm (^func k f v)
    · simp [termNf_of_isClosedTerm h]
    · rw [termNf_func_of_not_isClosedTerm hf hv.isUTerm h, IsSemiterm.func]
      use hf
      apply IsSemitermVec.iff.mpr
      use len_termNfVec hv.isUTerm
      intro i hi
      rw [nth_termNfVec hv.isUTerm hi]
      exact ih i hi

lemma IsSemitermVec.termNfVec (hv : IsSemitermVec ℒₒᵣ k n v) :
    IsSemitermVec ℒₒᵣ k n (termNfVec k v) := by
  apply IsSemitermVec.iff.mpr
  use len_termNfVec hv.isUTerm
  intro i hi
  rw [nth_termNfVec hv.isUTerm hi]
  exact (hv.nth hi).termNf

lemma IsUTerm.termNf (ht : IsUTerm ℒₒᵣ t) : IsUTerm ℒₒᵣ (termNf t) := ht.isSemiterm.termNf.isUTerm

lemma IsUTermVec.termNfVec (hv : IsUTermVec ℒₒᵣ k v) : IsUTermVec ℒₒᵣ k (termNfVec k v) :=
  hv.isSemitermVec.termNfVec.isUTerm

lemma isClosedTerm_termNf_iff (ht : IsUTerm ℒₒᵣ t) :
    (ℒₒᵣ).IsClosedTerm (termNf t) ↔ (ℒₒᵣ).IsClosedTerm t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · simp
  · intro x
    simp [Language.IsClosedSemiterm.not_fvar]
  · intro k f v hf hv ih
    by_cases h : (ℒₒᵣ).IsClosedTerm (^func k f v)
    · simp [termNf_of_isClosedTerm h, h]
    · unfold Language.IsClosedTerm
      rw [termNf_func_of_not_isClosedTerm hf hv h,
        Language.IsClosedSemiterm.func_iff hf hv.termNfVec,
        Language.IsClosedSemiterm.func_iff hf hv]
      exact forall₂_congr fun i hi ↦ by
        rw [nth_termNfVec hv hi]
        exact ih i hi

@[simp]
lemma termVal_termNf (ht : IsUTerm ℒₒᵣ t) : termVal e (termNf t) = termVal e t := by
  apply IsUTerm.induction 𝚺 (P := fun t ↦ termVal e (termNf t) = termVal e t) ?_ ?_ ?_ ?_ t ht
  · definability
  · simp
  · simp
  · intro k f v hf hv ih
    by_cases h : (ℒₒᵣ).IsClosedTerm (^func k f v)
    · rw [termNf_of_isClosedTerm h, termVal_numeral]
      exact (termVal_eq_of_isSemiterm_zero h.isSemiterm).symm
    · rw [termNf_func_of_not_isClosedTerm hf hv h]
      apply termVal_func_congr hf hv.termNfVec hv
      intro i hi
      rw [nth_termNfVec hv hi, ih i hi]

lemma termNf_func_congr {a b : V} (hf : (ℒₒᵣ).IsFunc k f) (ha : IsUTermVec ℒₒᵣ k a)
    (hb : IsUTermVec ℒₒᵣ k b) (h : ∀ i < k, termNf a.[i] = termNf b.[i]) :
    termNf (^func k f a) = termNf (^func k f b) := by
  have hc : (ℒₒᵣ).IsClosedTerm (^func k f a) ↔ (ℒₒᵣ).IsClosedTerm (^func k f b) := by
    refine (Language.IsClosedSemiterm.func_iff hf ha).trans
      ((forall₂_congr fun i hi ↦ ?_).trans (Language.IsClosedSemiterm.func_iff hf hb).symm)
    have e₁ := isClosedTerm_termNf_iff (ha.nth hi)
    have e₂ := isClosedTerm_termNf_iff (hb.nth hi)
    rw [h i hi] at e₁
    exact e₁.symm.trans e₂
  by_cases hca : (ℒₒᵣ).IsClosedTerm (^func k f a)
  · rw [termNf_of_isClosedTerm hca, termNf_of_isClosedTerm (hc.mp hca)]
    congr 1
    apply termVal_func_congr hf ha hb
    intro i hi
    rw [← termVal_termNf (ha.nth hi), h i hi, termVal_termNf (hb.nth hi)]
  · rw [termNf_func_of_not_isClosedTerm hf ha hca,
      termNf_func_of_not_isClosedTerm hf hb (hc.not.mp hca)]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k (len_termNfVec ha) (len_termNfVec hb)
    intro i hi
    rw [nth_termNfVec ha hi, nth_termNfVec hb hi, h i hi]

@[simp]
lemma termNf_termNf (ht : IsUTerm ℒₒᵣ t) : termNf (termNf t) = termNf t := by
  apply IsUTerm.induction 𝚺 (P := fun t ↦ termNf (termNf t) = termNf t) ?_ ?_ ?_ ?_ t ht
  · definability
  · simp
  · simp
  · intro k f v hf hv ih
    by_cases h : (ℒₒᵣ).IsClosedTerm (^func k f v)
    · rw [termNf_of_isClosedTerm h, termNf_of_isClosedTerm (.numeral 0 _), termVal_numeral]
    · rw [termNf_func_of_not_isClosedTerm hf hv h]
      apply (termNf_func_congr hf hv.termNfVec hv ?_).trans
        (termNf_func_of_not_isClosedTerm hf hv h)
      intro i hi
      rw [nth_termNfVec hv hi, ih i hi]

lemma termNf_termSubst (hw : IsSemitermVec ℒₒᵣ n m w) (hw' : IsSemitermVec ℒₒᵣ n m w')
    (H : ∀ i < n, termNf w.[i] = termNf w'.[i]) (ht : IsSemiterm ℒₒᵣ n t) :
    termNf (termSubst ℒₒᵣ w t) = termNf (termSubst ℒₒᵣ w' (termNf t)) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z hz
    simp [H z hz]
  · simp
  · intro k f v hf hv ih
    by_cases h : (ℒₒᵣ).IsClosedTerm (^func k f v)
    · rw [termSubst_zero h.isSemiterm, termNf_of_isClosedTerm h, Arithmetic.numeral_substs hw',
        termNf_of_isClosedTerm (.numeral 0 _), termVal_numeral]
    · rw [termNf_func_of_not_isClosedTerm hf hv.isUTerm h, termSubst_func hf hv.isUTerm,
        termSubst_func hf hv.termNfVec.isUTerm]
      apply termNf_func_congr hf (hw.termSubstVec hv).isUTerm
        (hw'.termSubstVec hv.termNfVec).isUTerm
      intro i hi
      rw [nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.termNfVec.isUTerm hi,
        nth_termNfVec hv.isUTerm hi]
      exact ih i hi

lemma isClosedTerm_termBShift_iff (ht : IsUTerm ℒₒᵣ t) :
    (ℒₒᵣ).IsClosedTerm (termBShift ℒₒᵣ t) ↔ (ℒₒᵣ).IsClosedTerm t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · simp
  · intro x
    simp [Language.IsClosedSemiterm.not_fvar]
  · intro k f v hf hv ih
    unfold Language.IsClosedTerm
    rw [termBShift_func hf hv, Language.IsClosedSemiterm.func_iff hf hv.termBShiftVec,
      Language.IsClosedSemiterm.func_iff hf hv]
    exact forall₂_congr fun i hi ↦ by rw [nth_termBShiftVec hv hi]; exact ih i hi

lemma termNf_termBShift (ht : IsUTerm ℒₒᵣ t) :
    termNf (termBShift ℒₒᵣ t) = termBShift ℒₒᵣ (termNf t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · simp
  · simp
  · intro k f v hf hv ih
    by_cases h : (ℒₒᵣ).IsClosedTerm (^func k f v)
    · rw [termBShift_zero h.isSemiterm, termNf_of_isClosedTerm h, Arithmetic.numeral_bShift]
    · have h' : ¬(ℒₒᵣ).IsClosedTerm (^func k f (termBShiftVec ℒₒᵣ k v)) := by
        rwa [← termBShift_func hf hv, isClosedTerm_termBShift_iff (IsUTerm.func hf hv)]
      rw [termBShift_func hf hv, termNf_func_of_not_isClosedTerm hf hv.termBShiftVec h',
        termNf_func_of_not_isClosedTerm hf hv h, termBShift_func hf hv.termNfVec]
      simp only [qqFunc_inj, true_and]
      apply nth_ext' k (len_termNfVec hv.termBShiftVec) (len_termBShiftVec hv.termNfVec)
      intro i hi
      rw [nth_termNfVec hv.termBShiftVec hi, nth_termBShiftVec hv hi,
        nth_termBShiftVec hv.termNfVec hi, nth_termNfVec hv hi, ih i hi]


/-! ## Formulas -/

namespace Nf

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y param k R v. ∃ v', !termNfVecGraph v' k v ∧ !qqRelDef y k R v'”
  nrel := .mkSigma “y param k R v. ∃ v', !termNfVecGraph v' k v ∧ !qqNRelDef y k R v'”
  verum := .mkSigma “y param. !qqVerumDef y”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p q p' q'. !qqAndDef y p' q'”
  or := .mkSigma “y param p q p' q'. !qqOrDef y p' q'”
  all := .mkSigma “y param p ys. ∃ p', !nthDef p' ys 0 ∧ !qqAllDef y p'”
  exs := .mkSigma “y param p ys. ∃ p', !nthDef p' ys 0 ∧ !qqExsDef y p'”

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel _ := fun k R v ↦ ^rel k R (termNfVec k v)
  nrel _ := fun k R v ↦ ^nrel k R (termNfVec k v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ := fun _ _ p q ↦ p ^⋏ q
  or _ := fun _ _ p q ↦ p ^⋎ q
  all _ := fun _ ys ↦ ^∀ ys.[0]
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Nf

/-- The normal form of the formula `p`: every closed subterm of `p` is replaced by the numeral of
its value. -/
noncomputable def nf (p : V) : V := Nf.construction.result ℒₒᵣ 0 p

noncomputable def nfGraph : 𝚺ᴬ₁.Semisentence 2 :=
  Nf.blueprint.result ℒₒᵣ |>.rew (Rew.subst ![#0, ‘0’, #1])

instance nf.defined : 𝚺ᴬ₁-Function₁ (nf : V → V) via nfGraph := .mk fun v ↦ by
  simpa [nfGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    using! Nf.construction.result_defined.defined ![v 0, 0, v 1]

instance nf.definable : 𝚺ᴬ₁-Function₁ (nf : V → V) := nf.defined.to_definable

variable {p q r : V}

@[simp]
lemma nf_rel {R : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    nf (^rel k R v) = ^rel k R (termNfVec k v) := by
  simp [nf, hR, hv, Nf.construction]

@[simp]
lemma nf_nrel {R : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    nf (^nrel k R v) = ^nrel k R (termNfVec k v) := by
  simp [nf, hR, hv, Nf.construction]

@[simp]
lemma nf_verum : nf (^⊤ : V) = ^⊤ := by simp [nf, Nf.construction]

@[simp]
lemma nf_falsum : nf (^⊥ : V) = ^⊥ := by simp [nf, Nf.construction]

@[simp]
lemma nf_and (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) : nf (p ^⋏ q) = nf p ^⋏ nf q := by
  simp [nf, hp, hq, Nf.construction]

@[simp]
lemma nf_or (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) : nf (p ^⋎ q) = nf p ^⋎ nf q := by
  simp [nf, hp, hq, Nf.construction]

@[simp]
lemma nf_all (hp : IsUFormula ℒₒᵣ p) : nf (^∀ p) = ^∀ nf p := by
  simp [nf, hp, Nf.construction]

@[simp]
lemma nf_exs (hp : IsUFormula ℒₒᵣ p) : nf (^∃ p) = ^∃ nf p := by
  simp [nf, hp, Nf.construction]

lemma nf_qqQuant {Γ : Polarity} (hp : IsUFormula ℒₒᵣ p) : nf (qqQuant Γ p) = qqQuant Γ (nf p) := by
  cases Γ <;> simp [hp]

lemma nf_qqExss (hp : IsUFormula ℒₒᵣ p) (k : V) : nf (qqExss p k) = qqExss (nf p) k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => rw [qqExss_succ, nf_exs (isUFormula_qqExss.mpr hp), ih, qqExss_succ]

@[simp]
lemma IsSemiformula.nf (hp : IsSemiformula ℒₒᵣ n p) : IsSemiformula ℒₒᵣ n (nf p) := by
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hR hv
    simp [hR, hv.isUTerm, hv.termNfVec]
  · intro n k R v hR hv
    simp [hR, hv.isUTerm, hv.termNfVec]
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

lemma IsUFormula.nf (hp : IsUFormula ℒₒᵣ p) : IsUFormula ℒₒᵣ (nf p) :=
  hp.isSemiformula.nf.isUFormula

lemma nf_neg (hp : IsUFormula ℒₒᵣ p) : nf (neg ℒₒᵣ p) = neg ℒₒᵣ (nf p) := by
  apply IsUFormula.ISigma1.sigma1_succ_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv
    simp [hR, hv, hv.termNfVec]
  · intro k R v hR hv
    simp [hR, hv, hv.termNfVec]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    simp [hp, hq, hp.neg, hq.neg, hp.nf, hq.nf, ihp, ihq]
  · intro p q hp hq ihp ihq
    simp [hp, hq, hp.neg, hq.neg, hp.nf, hq.nf, ihp, ihq]
  · intro p hp ih
    simp [hp, hp.neg, hp.nf, ih]
  · intro p hp ih
    simp [hp, hp.neg, hp.nf, ih]

lemma termNfVec_termNfVec (hv : IsUTermVec ℒₒᵣ k v) : termNfVec k (termNfVec k v) = termNfVec k v :=
  nth_ext' k (len_termNfVec hv.termNfVec) (len_termNfVec hv) fun i hi ↦ by
    rw [nth_termNfVec hv.termNfVec hi, nth_termNfVec hv hi, termNf_termNf (hv.nth hi)]

@[simp]
lemma nf_nf (hp : IsUFormula ℒₒᵣ p) : nf (nf p) = nf p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv
    simp [hR, hv, hv.termNfVec, termNfVec_termNfVec hv]
  · intro k R v hR hv
    simp [hR, hv, hv.termNfVec, termNfVec_termNfVec hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    simp [hp, hq, hp.nf, hq.nf, ihp, ihq]
  · intro p q hp hq ihp ihq
    simp [hp, hq, hp.nf, hq.nf, ihp, ihq]
  · intro p hp ih
    simp [hp, hp.nf, ih]
  · intro p hp ih
    simp [hp, hp.nf, ih]


lemma termNf_nth_qVec (hw : IsSemitermVec ℒₒᵣ n m w) (hw' : IsSemitermVec ℒₒᵣ n m w')
    (H : ∀ i < n, termNf w.[i] = termNf w'.[i]) :
    ∀ i < n + 1, termNf (qVec ℒₒᵣ w).[i] = termNf (qVec ℒₒᵣ w').[i] := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · simp
  · have hj : j < n := by simpa using hi
    rw [nth_qVec_succ hw.isUTerm hj, nth_qVec_succ hw'.isUTerm hj,
      termNf_termBShift (hw.nth hj).isUTerm, termNf_termBShift (hw'.nth hj).isUTerm, H j hj]

/-- Normalizing an instance of `p` depends only on the normal forms of `p` and of the substituted
terms. -/
lemma nf_subst (hw : IsSemitermVec ℒₒᵣ n m w) (hw' : IsSemitermVec ℒₒᵣ n m w')
    (H : ∀ i < n, termNf w.[i] = termNf w'.[i]) (hp : IsSemiformula ℒₒᵣ n p) :
    nf (subst ℒₒᵣ w p) = nf (subst ℒₒᵣ w' (nf p)) := by
  revert m w w'
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hR hv m w w' hw hw' H
    rw [substs_rel hR hv.isUTerm, nf_rel hR hv.isUTerm, substs_rel hR hv.termNfVec.isUTerm,
      nf_rel hR (hw.termSubstVec hv).isUTerm, nf_rel hR (hw'.termSubstVec hv.termNfVec).isUTerm]
    simp only [qqRel_inj, true_and]
    apply nth_ext' k (by simp [(hw.termSubstVec hv).isUTerm])
      (by simp [(hw'.termSubstVec hv.termNfVec).isUTerm])
    intro i hi
    rw [nth_termNfVec (hw.termSubstVec hv).isUTerm hi,
      nth_termNfVec (hw'.termSubstVec hv.termNfVec).isUTerm hi,
      nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.termNfVec.isUTerm hi,
      nth_termNfVec hv.isUTerm hi]
    exact termNf_termSubst hw hw' H (hv.nth hi)
  · intro n k R v hR hv m w w' hw hw' H
    rw [substs_nrel hR hv.isUTerm, nf_nrel hR hv.isUTerm, substs_nrel hR hv.termNfVec.isUTerm,
      nf_nrel hR (hw.termSubstVec hv).isUTerm, nf_nrel hR (hw'.termSubstVec hv.termNfVec).isUTerm]
    simp only [qqNRel_inj, true_and]
    apply nth_ext' k (by simp [(hw.termSubstVec hv).isUTerm])
      (by simp [(hw'.termSubstVec hv.termNfVec).isUTerm])
    intro i hi
    rw [nth_termNfVec (hw.termSubstVec hv).isUTerm hi,
      nth_termNfVec (hw'.termSubstVec hv.termNfVec).isUTerm hi,
      nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.termNfVec.isUTerm hi,
      nth_termNfVec hv.isUTerm hi]
    exact termNf_termSubst hw hw' H (hv.nth hi)
  · simp
  · simp
  · intro n p q hp hq ihp ihq m w w' hw hw' H
    rw [substs_and hp.isUFormula hq.isUFormula, nf_and hp.isUFormula hq.isUFormula,
      substs_and hp.isUFormula.nf hq.isUFormula.nf,
      nf_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      nf_and (hp.nf.subst hw').isUFormula (hq.nf.subst hw').isUFormula,
      ihp hw hw' H, ihq hw hw' H]
  · intro n p q hp hq ihp ihq m w w' hw hw' H
    rw [substs_or hp.isUFormula hq.isUFormula, nf_or hp.isUFormula hq.isUFormula,
      substs_or hp.isUFormula.nf hq.isUFormula.nf,
      nf_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      nf_or (hp.nf.subst hw').isUFormula (hq.nf.subst hw').isUFormula,
      ihp hw hw' H, ihq hw hw' H]
  · intro n p hp ih m w w' hw hw' H
    rw [substs_all hp.isUFormula, nf_all hp.isUFormula, substs_all hp.isUFormula.nf,
      nf_all (hp.subst hw.qVec).isUFormula, nf_all (hp.nf.subst hw'.qVec).isUFormula,
      ih hw.qVec hw'.qVec (termNf_nth_qVec hw hw' H)]
  · intro n p hp ih m w w' hw hw' H
    rw [substs_ex hp.isUFormula, nf_exs hp.isUFormula, substs_ex hp.isUFormula.nf,
      nf_exs (hp.subst hw.qVec).isUFormula, nf_exs (hp.nf.subst hw'.qVec).isUFormula,
      ih hw.qVec hw'.qVec (termNf_nth_qVec hw hw' H)]

lemma nf_substs1_congr (hp : IsSemiformula ℒₒᵣ 1 p) (ht : IsSemiterm ℒₒᵣ 0 t)
    (hu : IsSemiterm ℒₒᵣ 0 u) (h : termNf t = termNf u) :
    nf (substs1 ℒₒᵣ t p) = nf (substs1 ℒₒᵣ u p) := by
  have hvt : IsSemitermVec ℒₒᵣ 1 0 (?[t] : V) := by simp [ht]
  have hvu : IsSemitermVec ℒₒᵣ 1 0 (?[u] : V) := by simp [hu]
  rw [substs1, substs1, nf_subst hvt hvu (by simp [h]) hp, ← nf_subst hvu hvu (fun _ _ ↦ rfl) hp]

/-! ### Bounded formulas and truth -/

@[simp]
lemma nf_qqEQ (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) : nf (t ^= u) = termNf t ^= termNf u := by
  simp [Arithmetic.qqEQ, ht, hu]

@[simp]
lemma nf_qqNEQ (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) : nf (t ^≠ u) = termNf t ^≠ termNf u := by
  simp [Arithmetic.qqNEQ, ht, hu]

@[simp]
lemma nf_qqLT (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) : nf (t ^< u) = termNf t ^< termNf u := by
  simp [Arithmetic.qqLT, ht, hu]

@[simp]
lemma nf_qqNLT (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    nf (Arithmetic.qqNLT t u) = Arithmetic.qqNLT (termNf t) (termNf u) := by
  simp [Arithmetic.qqNLT, ht, hu]

lemma nf_qqBall (hu : IsUTerm ℒₒᵣ u) (hq : IsUFormula ℒₒᵣ q) :
    nf (qqBall u q) = qqBall (termNf u) (nf q) := by
  have h : IsUFormula ℒₒᵣ (Arithmetic.qqNLT (^#0 : V) u) := by simp [Arithmetic.qqNLT, hu]
  unfold qqBall
  rw [nf_all (IsUFormula.or.mpr ⟨h, hq⟩), nf_or h hq, nf_qqNLT (by simp) hu, termNf_bvar]

lemma nf_qqBex (hu : IsUTerm ℒₒᵣ u) (hq : IsUFormula ℒₒᵣ q) :
    nf (qqBex u q) = qqBex (termNf u) (nf q) := by
  have h : IsUFormula ℒₒᵣ ((^#0 : V) ^< u) := by simp [Arithmetic.qqLT, hu]
  unfold qqBex
  rw [nf_exs (IsUFormula.and.mpr ⟨h, hq⟩), nf_and h hq, nf_qqLT (by simp) hu, termNf_bvar]

lemma IsBounded.nf (hp : IsUFormula ℒₒᵣ p) (h : IsBounded p) : IsBounded (nf p) := by
  suffices ∀ p : V, IsBounded p → IsUFormula ℒₒᵣ p → IsBounded (Bootstrapping.nf p) from
    this p h hp
  apply IsBounded.induction 𝚺 (P := fun p ↦ IsUFormula ℒₒᵣ p → IsBounded (Bootstrapping.nf p))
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
    simp [hp, hq, ihp hp, ihq hq]
  · intro p q _ _ ihp ihq h
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    simp [hp, hq, ihp hp, ihq hq]
  · intro t q ht _ ih h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    rw [nf_qqBall ht.termBShift hq, termNf_termBShift ht]
    exact IsBounded.ball ht.termNf (ih hq)
  · intro t q ht _ ih h
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBex]
    rw [nf_qqBex ht.termBShift hq, termNf_termBShift ht]
    exact IsBounded.bex ht.termNf (ih hq)

lemma eq_bvar_zero_of_termNf_eq (ht : IsUTerm ℒₒᵣ t) (h : termNf t = ^#0) : t = ^#0 := by
  by_cases hc : (ℒₒᵣ).IsClosedTerm t
  · have := (isClosedTerm_termNf_iff ht).mpr hc
    rw [h] at this
    simpa using this.isSemiterm
  rcases ht.case with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩)
  · simpa using h
  · rw [termNf_fvar] at h
    simp [qqFvar, qqBvar] at h
  · rw [termNf_func_of_not_isClosedTerm hf hv hc] at h
    simp [qqFunc, qqBvar] at h

lemma exists_eq_termBShift_of_termNf_eq (ht : IsSemiterm ℒₒᵣ (n + 1) t) (hu : IsUTerm ℒₒᵣ u)
    (h : termNf t = termBShift ℒₒᵣ u) : ∃ t', IsUTerm ℒₒᵣ t' ∧ t = termBShift ℒₒᵣ t' := by
  have hρ : IsSemitermVec ℒₒᵣ (n + 1) n (^&0 ∷ bvarVec 0 n) :=
    IsSemitermVec.cons_iff.mpr ⟨by simp, IsSemitermVec.bvarVec (by simp)⟩
  suffices ∀ t, IsSemiterm ℒₒᵣ (n + 1) t → ∀ u, IsUTerm ℒₒᵣ u → termNf t = termBShift ℒₒᵣ u →
      t = termBShift ℒₒᵣ (termSubst ℒₒᵣ (^&0 ∷ bvarVec 0 n) t) from
    ⟨_, (hρ.termSubst ht).isUTerm, this t ht u hu h⟩
  apply IsSemiterm.induction 𝚷 (P := fun t ↦ ∀ u, IsUTerm ℒₒᵣ u →
    termNf t = termBShift ℒₒᵣ u → t = termBShift ℒₒᵣ (termSubst ℒₒᵣ (^&0 ∷ bvarVec 0 n) t))
    (by definability)
  · intro z hz u hu h
    rcases zero_or_succ z with rfl | ⟨z, rfl⟩
    · rw [termNf_bvar] at h
      exact absurd h.symm (termBShift_ne_bvar_zero hu)
    · replace hz : z < n := by simpa using hz
      simp [nth_bvarVec 0 n z hz]
  · intro x u _ _
    simp
  · intro k f v hf hv ih u hu h
    by_cases hc : (ℒₒᵣ).IsClosedTerm (^func k f v)
    · rw [termSubst_zero hc.isSemiterm, termBShift_zero hc.isSemiterm]
    rw [termNf_func_of_not_isClosedTerm hf hv.isUTerm hc] at h
    have hρv := hρ.termSubstVec hv
    rcases hu.case with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩)
    · rw [termBShift_bvar] at h
      simp [qqFunc, qqBvar] at h
    · rw [termBShift_fvar] at h
      simp [qqFunc, qqFvar] at h
    rw [termBShift_func hf' hv', qqFunc_inj] at h
    obtain ⟨rfl, rfl, hvv⟩ := h
    rw [termSubst_func hf hv.isUTerm, termBShift_func hf hρv.isUTerm, qqFunc_inj]
    and_intros
    · rfl
    · rfl
    apply nth_ext' k hv.lh (by simp [hρv.isUTerm])
    intro i hi
    rw [nth_termBShiftVec hρv.isUTerm hi, nth_termSubstVec hv.isUTerm hi]
    apply ih i hi v'.[i] (hv'.nth hi)
    simpa [nth_termNfVec hv.isUTerm hi, nth_termBShiftVec hv' hi] using congrArg (·.[i]) hvv

local macro "cases_nf " hp:term : tactic =>
  `(tactic|
    (rcases ($hp).case with
        (⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp_all;
      all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]))

lemma exists_eq_or_of_nf_eq {q₁ q₂ : V} (hp : IsUFormula ℒₒᵣ p) (h : nf p = q₁ ^⋎ q₂) :
    ∃ p₁ p₂, p = p₁ ^⋎ p₂ ∧ nf p₁ = q₁ ∧ nf p₂ = q₂ := by
  cases_nf hp

lemma exists_eq_and_of_nf_eq {q₁ q₂ : V} (hp : IsUFormula ℒₒᵣ p) (h : nf p = q₁ ^⋏ q₂) :
    ∃ p₁ p₂, p = p₁ ^⋏ p₂ ∧ nf p₁ = q₁ ∧ nf p₂ = q₂ := by
  cases_nf hp

lemma exists_eq_rel_of_nf_eq {R : V} (hp : IsUFormula ℒₒᵣ p) (h : nf p = ^rel k R v) :
    ∃ v', IsUTermVec ℒₒᵣ k v' ∧ p = ^rel k R v' ∧ termNfVec k v' = v := by
  rcases hp.case with (⟨k', R', v', hR, hv, rfl⟩ | ⟨k', R', v', hR, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  case inl =>
    rw [nf_rel hR hv, qqRel_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    use v'
  all_goals simp_all
  all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

lemma exists_eq_nrel_of_nf_eq {R : V} (hp : IsUFormula ℒₒᵣ p) (h : nf p = ^nrel k R v) :
    ∃ v', IsUTermVec ℒₒᵣ k v' ∧ p = ^nrel k R v' ∧ termNfVec k v' = v := by
  rcases hp.case with (⟨k', R', v', hR, hv, rfl⟩ | ⟨k', R', v', hR, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  case inr.inl =>
    rw [nf_nrel hR hv, qqNRel_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    use v'
  all_goals simp_all
  all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

private lemma eq_bvar_zero_and_exists_termBShift_of_termNfVec_eq {a c : V}
    (ha : IsSemiterm ℒₒᵣ (n + 1) a) (hc : IsSemiterm ℒₒᵣ (n + 1) c) (hu : IsUTerm ℒₒᵣ u)
    (h : termNfVec 2 (?[a, c] : V) = ?[^#0, termBShift ℒₒᵣ u]) :
    a = ^#0 ∧ ∃ t, IsUTerm ℒₒᵣ t ∧ c = termBShift ℒₒᵣ t := by
  rw [termNfVec_two ha.isUTerm hc.isUTerm] at h
  obtain ⟨h₁, h₂⟩ := (adjoin_inj _ _ _ _).mp h
  exact ⟨eq_bvar_zero_of_termNf_eq ha.isUTerm h₁,
    exists_eq_termBShift_of_termNf_eq hc hu ((adjoin_inj _ _ _ _).mp h₂).1⟩

lemma IsBounded.of_nf (hp : IsSemiformula ℒₒᵣ n p) (h : IsBounded (Bootstrapping.nf p)) :
    IsBounded p := by
  apply IsSemiformula.pi1_structural_induction
    (P := fun n p ↦ IsBounded (Bootstrapping.nf p) → IsBounded p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp h
  · definability
  · simp
  · simp
  · simp
  · simp
  · intro n p q hp hq ihp ihq h
    rw [nf_and hp.isUFormula hq.isUFormula, IsBounded.and_iff] at h
    exact IsBounded.and_iff.mpr ⟨ihp h.1, ihq h.2⟩
  · intro n p q hp hq ihp ihq h
    rw [nf_or hp.isUFormula hq.isUFormula, IsBounded.or_iff] at h
    exact IsBounded.or_iff.mpr ⟨ihp h.1, ihq h.2⟩
  · intro n p hp ih h
    rw [nf_all hp.isUFormula] at h
    obtain ⟨_, q, ⟨u, hu, rfl⟩, hq, he⟩ := IsBounded.of_all h
    have hb := ih (by simp [he, hq, Arithmetic.qqNLT])
    obtain ⟨p₁, p₂, rfl, h₁, -⟩ := exists_eq_or_of_nf_eq hp.isUFormula he
    obtain ⟨hp₁, -⟩ := IsSemiformula.or.mp hp
    obtain ⟨v, hv, rfl, hvv⟩ := exists_eq_nrel_of_nf_eq hp₁.isUFormula h₁
    obtain ⟨a, c, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha, hc⟩ : IsSemiterm ℒₒᵣ (n + 1) a ∧ IsSemiterm ℒₒᵣ (n + 1) c := by
      simpa using hp₁
    obtain ⟨rfl, t, ht, rfl⟩ := eq_bvar_zero_and_exists_termBShift_of_termNfVec_eq ha hc hu hvv
    exact IsBounded.ball ht (IsBounded.or_iff.mp hb).2
  · intro n p hp ih h
    rw [nf_exs hp.isUFormula] at h
    obtain ⟨_, q, ⟨u, hu, rfl⟩, hq, he⟩ := IsBounded.of_ex h
    have hb := ih (by simp [he, hq, Arithmetic.qqLT])
    obtain ⟨p₁, p₂, rfl, h₁, -⟩ := exists_eq_and_of_nf_eq hp.isUFormula he
    obtain ⟨hp₁, -⟩ := IsSemiformula.and.mp hp
    obtain ⟨v, hv, rfl, hvv⟩ := exists_eq_rel_of_nf_eq hp₁.isUFormula h₁
    obtain ⟨a, c, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha, hc⟩ : IsSemiterm ℒₒᵣ (n + 1) a ∧ IsSemiterm ℒₒᵣ (n + 1) c := by
      simpa using hp₁
    obtain ⟨rfl, t, ht, rfl⟩ := eq_bvar_zero_and_exists_termBShift_of_termNfVec_eq ha hc hu hvv
    exact IsBounded.bex ht (IsBounded.and_iff.mp hb).2

lemma IsPrenexHierarchy.nf {Γ : Polarity} {s : ℕ} (hp : IsUFormula ℒₒᵣ p)
    (h : IsPrenexHierarchy Γ s p) : IsPrenexHierarchy Γ s (nf p) := by
  induction s generalizing Γ p with
  | zero => exact IsBounded.nf hp h
  | succ s ih =>
    obtain ⟨q, rfl, hq⟩ := h
    have hq' : IsUFormula ℒₒᵣ q := by cases Γ <;> simpa using hp
    exact ⟨Bootstrapping.nf q, nf_qqQuant hq', ih hq' hq⟩

lemma IsSigmaPrenex.nf {k : V} (hp : IsUFormula ℒₒᵣ p) (h : IsSigmaPrenex k p) :
    IsSigmaPrenex k (nf p) := by
  induction k using ISigma1.pi1_succ_induction generalizing p
  · definability
  case zero => simpa using IsBounded.nf hp (by simpa using h)
  case succ k ih =>
    obtain ⟨q, rfl, hq⟩ := isSigmaPrenex_succ_iff.mp h
    have hq' : IsUFormula ℒₒᵣ q := by simpa using hp
    rw [nf_exs hq']
    apply isSigmaPrenex_succ_iff.mpr
    use Bootstrapping.nf q, rfl
    rw [← nf_neg hq']
    exact ih hq'.neg hq

lemma BoundedSatisfied.nf_iff (hp : IsUFormula ℒₒᵣ p) (h : IsBounded p) :
    BoundedSatisfied e (nf p) ↔ BoundedSatisfied e p := by
  suffices ∀ p : V, IsBounded p → IsUFormula ℒₒᵣ p →
      ∀ e, (BoundedSatisfied e (nf p) ↔ BoundedSatisfied e p) from this p h hp e
  apply IsBounded.induction 𝚷 (P := fun p ↦ IsUFormula ℒₒᵣ p →
    ∀ e, (BoundedSatisfied e (nf p) ↔ BoundedSatisfied e p)) (by definability)
  · simp
  · simp
  · intro k r v h e
    rcases h.rel_cases with ⟨t, u, ht, hu, heq⟩ | ⟨t, u, ht, hu, heq⟩ <;> rw [heq]
    · rw [nf_qqEQ ht hu, eq_iff ht.termNf hu.termNf, eq_iff ht hu, termVal_termNf ht,
        termVal_termNf hu]
    · rw [nf_qqLT ht hu, lt_iff ht.termNf hu.termNf, lt_iff ht hu, termVal_termNf ht,
        termVal_termNf hu]
  · intro k r v h e
    rcases h.nrel_cases with ⟨t, u, ht, hu, heq⟩ | ⟨t, u, ht, hu, heq⟩ <;> rw [heq]
    · rw [nf_qqNEQ ht hu, neq_iff ht.termNf hu.termNf, neq_iff ht hu, termVal_termNf ht,
        termVal_termNf hu]
    · rw [nf_qqNLT ht hu, nlt_iff ht.termNf hu.termNf, nlt_iff ht hu, termVal_termNf ht,
        termVal_termNf hu]
  · intro p q _ _ ihp ihq h e
    obtain ⟨hp, hq⟩ := IsUFormula.and.mp h
    rw [nf_and hp hq, and_iff, and_iff, ihp hp e, ihq hq e]
  · intro p q hdp hdq ihp ihq h e
    obtain ⟨hp, hq⟩ := IsUFormula.or.mp h
    rw [nf_or hp hq, or_iff (hdp.nf hp) hp.nf (hdq.nf hq) hq.nf, or_iff hdp hp hdq hq, ihp hp e,
      ihq hq e]
  · intro t q ht hdq ih h e
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    rw [nf_qqBall ht.termBShift hq, termNf_termBShift ht, ball_iff ht.termNf (hdq.nf hq) hq.nf,
      ball_iff ht hdq hq, termVal_termNf ht]
    simp only [ih hq]
  · intro t q ht hdq ih h e
    have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBex]
    rw [nf_qqBex ht.termBShift hq, termNf_termBShift ht, bex_iff ht.termNf, bex_iff ht,
      termVal_termNf ht]
    simp only [ih hq]

/-! ### Free variables -/

lemma termFreeVariables_termNf (ht : IsUTerm ℒₒᵣ t) :
    termFreeVariables ℒₒᵣ (termNf t) = termFreeVariables ℒₒᵣ t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · simp
  · simp
  · intro k f v hf hv ih
    by_cases h : (ℒₒᵣ).IsClosedTerm (^func k f v)
    · rw [termNf_of_isClosedTerm h, (Language.IsClosedSemiterm.numeral 0 _).termFreeVariables_eq,
        h.termFreeVariables_eq]
    · rw [termNf_func_of_not_isClosedTerm hf hv h, termFreeVariables_func hf hv.termNfVec,
        termFreeVariables_func hf hv]
      congr 1
      apply nth_ext' k (len_termFreeVariablesVec hv.termNfVec) (len_termFreeVariablesVec hv)
      intro i hi
      rw [nth_termFreeVariablesVec hv.termNfVec hi, nth_termFreeVariablesVec hv hi,
        nth_termNfVec hv hi, ih i hi]

lemma termFreeVariablesVec_termNfVec (hv : IsUTermVec ℒₒᵣ k v) :
    termFreeVariablesVec ℒₒᵣ k (termNfVec k v) = termFreeVariablesVec ℒₒᵣ k v :=
  nth_ext' k (len_termFreeVariablesVec hv.termNfVec) (len_termFreeVariablesVec hv) fun i hi ↦ by
    rw [nth_termFreeVariablesVec hv.termNfVec hi, nth_termFreeVariablesVec hv hi,
      nth_termNfVec hv hi, termFreeVariables_termNf (hv.nth hi)]

@[simp]
lemma freeVariables_nf (hp : IsUFormula ℒₒᵣ p) :
    freeVariables ℒₒᵣ (nf p) = freeVariables ℒₒᵣ p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · definability
  · intro k R v hR hv
    simp [hR, hv, hv.termNfVec, termFreeVariablesVec_termNfVec hv]
  · intro k R v hR hv
    simp [hR, hv, hv.termNfVec, termFreeVariablesVec_termNfVec hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    simp [hp, hq, hp.nf, hq.nf, ihp, ihq]
  · intro p q hp hq ihp ihq
    simp [hp, hq, hp.nf, hq.nf, ihp, ihq]
  · intro p hp ih
    simp [hp, hp.nf, ih]
  · intro p hp ih
    simp [hp, hp.nf, ih]

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.nf (hp : (ℒₒᵣ).IsSemisentence n p) :
    (ℒₒᵣ).IsSemisentence n (nf p) :=
  ⟨hp.isSemiformula.nf, by rw [freeVariables_nf hp.isSemiformula.isUFormula, hp.freeVariables_eq]⟩

end Bootstrapping
end FFL.FirstOrder.Arithmetic
