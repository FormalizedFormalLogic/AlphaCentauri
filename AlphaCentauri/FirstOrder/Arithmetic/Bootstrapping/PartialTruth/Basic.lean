module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General
public import AlphaCentauri.FirstOrder.Arithmetic.Prenex
/-!
# Partial truth of bounded and prenex formulas
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  {e e' k m n p q r t v w x θ θ' : V} {Γ Γ' : Polarity} {s s' : ℕ}

open Arithmetic (numeral numeral_add_two qqNLT)

/-! ## Values of substituted terms -/

lemma termVal_termSubst (hw : IsSemitermVec ℒₒᵣ n m w) (ht : IsSemiterm ℒₒᵣ n t) :
    termVal e (termSubst ℒₒᵣ w t) = termVal (termValVec e n w) t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z hz
    rw [termSubst_bvar, termVal_bvar, nth_termValVec hw.isUTerm hz]
  · intro x
    simp
  · intro k f v hf hv ih
    rw [termSubst_func hf hv.isUTerm]
    apply termVal_func_congr hf (hw.termSubstVec hv).isUTerm hv.isUTerm
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, ih i hi]

lemma termValVec_qVec (hw : IsSemitermVec ℒₒᵣ n m w) :
    termValVec (x ∷ e) (n + 1) (qVec ℒₒᵣ w) = x ∷ termValVec e n w := by
  have hq : IsUTermVec ℒₒᵣ (n + 1) (qVec ℒₒᵣ w) := hw.qVec.isUTerm
  apply nth_ext' (n + 1) (by simp [hq]) (by simp [len_termValVec hw.isUTerm])
  intro i hi
  rw [nth_termValVec hq hi]
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · simp [qVec]
  · have hj : j < n := by simpa using hi
    have hnth : (qVec ℒₒᵣ w).[j + 1] = termBShift ℒₒᵣ w.[j] := by
      rw [qVec, hw.lh]
      simp [nth_termBShiftVec hw.isUTerm hj]
    rw [hnth, termVal_termBShift (hw.isUTerm.nth hj) x e]
    simp [nth_termValVec hw.isUTerm hj]

@[simp]
lemma termValVec_cons₁ (ht : IsUTerm ℒₒᵣ t) : termValVec e 1 (?[t] : V) = ?[termVal e t] := by
  simpa [termValVec, termVal] using
    TermVal.construction.resultVec_cons ℒₒᵣ ![e] (IsUTermVec.empty (L := ℒₒᵣ)) ht

lemma termValVec_cons (ht : IsUTerm ℒₒᵣ t) (hv : IsUTermVec ℒₒᵣ k v) :
    termValVec e (k + 1) (t ∷ v) = termVal e t ∷ termValVec e k v := by
  simpa [termValVec, termVal] using TermVal.construction.resultVec_cons ℒₒᵣ ![e] hv ht

@[simp]
lemma termVal_numeral (e x : V) : termVal e (numeral x) = x := by
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ x ih =>
    rcases zero_or_succ x with rfl | ⟨x, rfl⟩
    · simp
    · rw [numeral_add_two, termVal_add (Arithmetic.numeral_uterm _)
        (Arithmetic.one_semiterm (n := 0)).isUTerm, ih, termVal_one]

lemma termValVec_eq_matrixToVec {k : ℕ} (hw : IsSemitermVec ℒₒᵣ (k : V) n w) :
    termValVec e (k : V) w = matrixToVec fun i : Fin k ↦ termVal e w.[((i : ℕ) : V)] := by
  apply nth_ext' (k : V) (by simp [hw.isUTerm]) (by simp)
  intro i hi
  rw [nth_termValVec hw.isUTerm hi]
  obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat hi
  have hi' : i < k := by exact_mod_cast hi
  simpa using (matrixToVec_nth (fun i : Fin k ↦ termVal e w.[((i : ℕ) : V)]) ⟨i, hi'⟩).symm

/-! ## `𝚺ᴬ₀` satisfaction -/

namespace BoundedSatisfied

lemma neg_iff (hp : IsBounded p) (hp' : IsUFormula ℒₒᵣ p) :
    BoundedSatisfied e (neg ℒₒᵣ p) ↔ ¬BoundedSatisfied e p := by
  suffices ∀ p : V, IsBounded p → IsUFormula ℒₒᵣ p →
      ∀ e, (BoundedSatisfied e (neg ℒₒᵣ p) ↔ ¬BoundedSatisfied e p) from this p hp hp' e
  apply IsBounded.induction 𝚷 (P := fun p ↦ IsUFormula ℒₒᵣ p →
    ∀ e, (BoundedSatisfied e (neg ℒₒᵣ p) ↔ ¬BoundedSatisfied e p)) (by definability)
  · intro _ e
    simp
  · intro _ e
    simp
  · intro k r v h e
    rcases h.rel_cases with ⟨t, u, ht, hu, heq⟩ | ⟨t, u, ht, hu, heq⟩
    · rw [heq, Arithmetic.neg_eq ht hu, neq_iff ht hu, eq_iff ht hu]
    · rw [heq, Arithmetic.neg_lt ht hu, nlt_iff ht hu, lt_iff ht hu]
  · intro k r v h e
    rcases h.nrel_cases with ⟨t, u, ht, hu, heq⟩ | ⟨t, u, ht, hu, heq⟩
    · rw [heq, Arithmetic.neg_neq ht hu, eq_iff ht hu, neq_iff ht hu, not_not]
    · rw [heq, Arithmetic.neg_nlt ht hu, lt_iff ht hu, nlt_iff ht hu, not_not]
  · intro p q hdp hdq ihp ihq h e
    obtain ⟨hfp, hfq⟩ := IsUFormula.and.mp h
    rw [neg_and hfp hfq, or_iff (hdp.neg hfp) hfp.neg (hdq.neg hfq) hfq.neg, ihp hfp e, ihq hfq e,
      and_iff]
    tauto
  · intro p q hdp hdq ihp ihq h e
    obtain ⟨hfp, hfq⟩ := IsUFormula.or.mp h
    rw [neg_or hfp hfq, and_iff, ihp hfp e, ihq hfq e, or_iff hdp hfp hdq hfq]
    tauto
  · intro t q ht hdq ih h e
    have hfq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    rw [neg_qqBall ht.termBShift hfq, bex_iff ht, ball_iff ht hdq hfq]
    simp only [ih hfq, not_forall, exists_prop]
  · intro t q ht hdq ih h e
    have hfq : IsUFormula ℒₒᵣ q := by simp_all [qqBex]
    rw [neg_qqBex ht.termBShift hfq, ball_iff ht (hdq.neg hfq) hfq.neg, bex_iff ht]
    simp only [ih hfq, not_exists, not_and]

private lemma subst_rel (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n (^rel k r v)) :
    BoundedSatisfied e (Bootstrapping.subst ℒₒᵣ w (^rel k r v)) ↔
      BoundedSatisfied (termValVec e n w) (^rel k r v) := by
  rcases hp.isUFormula.rel_cases with ⟨t, u, ht, hu, heq⟩ | ⟨t, u, ht, hu, heq⟩ <;>
    rw [heq] at hp ⊢
  · obtain ⟨hts, hus⟩ : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
      simpa [Arithmetic.qqEQ] using hp
    rw [subst_qqEQ ht hu, eq_iff (hw.termSubst hts).isUTerm (hw.termSubst hus).isUTerm,
      eq_iff ht hu, termVal_termSubst hw hts, termVal_termSubst hw hus]
  · obtain ⟨hts, hus⟩ : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
      simpa [Arithmetic.qqLT] using hp
    rw [subst_qqLT ht hu, lt_iff (hw.termSubst hts).isUTerm (hw.termSubst hus).isUTerm,
      lt_iff ht hu, termVal_termSubst hw hts, termVal_termSubst hw hus]

private lemma subst_nrel (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n (^nrel k r v)) :
    BoundedSatisfied e (Bootstrapping.subst ℒₒᵣ w (^nrel k r v)) ↔
      BoundedSatisfied (termValVec e n w) (^nrel k r v) := by
  rcases hp.isUFormula.nrel_cases with ⟨t, u, ht, hu, heq⟩ | ⟨t, u, ht, hu, heq⟩ <;>
    rw [heq] at hp ⊢
  · obtain ⟨hts, hus⟩ : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
      simpa [Arithmetic.qqNEQ] using hp
    rw [subst_qqNEQ ht hu, neq_iff (hw.termSubst hts).isUTerm (hw.termSubst hus).isUTerm,
      neq_iff ht hu, termVal_termSubst hw hts, termVal_termSubst hw hus]
  · obtain ⟨hts, hus⟩ : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
      simpa [qqNLT] using hp
    rw [subst_qqNLT ht hu, nlt_iff (hw.termSubst hts).isUTerm (hw.termSubst hus).isUTerm,
      nlt_iff ht hu, termVal_termSubst hw hts, termVal_termSubst hw hus]

/-- Substituting for the bound variables of `p` and reading the result agrees with reading `p` at
the values of the substituted terms. -/
private def SubstReads (p : V) : Prop :=
  ∀ n m w e, IsSemitermVec ℒₒᵣ n m w → IsSemiformula ℒₒᵣ n p →
    (BoundedSatisfied e (Bootstrapping.subst ℒₒᵣ w p) ↔
      BoundedSatisfied (termValVec e n w) p)

private lemma substReads_and (ihp : SubstReads p) (ihq : SubstReads q) : SubstReads (p ^⋏ q) := by
  intro n m w e hw hpq
  obtain ⟨hp, hq⟩ := IsSemiformula.and.mp hpq
  rw [substs_and hp.isUFormula hq.isUFormula, and_iff, and_iff, ihp n m w e hw hp,
    ihq n m w e hw hq]

private lemma substReads_or (hdp : IsBounded p) (hdq : IsBounded q)
    (ihp : SubstReads p) (ihq : SubstReads q) : SubstReads (p ^⋎ q) := by
  intro n m w e hw hpq
  obtain ⟨hp, hq⟩ := IsSemiformula.or.mp hpq
  rw [substs_or hp.isUFormula hq.isUFormula,
    or_iff (hdp.subst hw hp) (hp.subst hw).isUFormula (hdq.subst hw hq) (hq.subst hw).isUFormula,
    or_iff hdp hp.isUFormula hdq hq.isUFormula, ihp n m w e hw hp, ihq n m w e hw hq]

private lemma substReads_ball (ht : IsUTerm ℒₒᵣ t) (hdq : IsBounded q)
    (ih : SubstReads q) : SubstReads (qqBall (termBShift ℒₒᵣ t) q) := by
  intro n m w e hw hpq
  obtain ⟨hts, hq⟩ := hpq.of_qqBall ht
  rw [subst_qqBall hw hts hq.isUFormula,
    ball_iff (hw.termSubst hts).isUTerm (hdq.subst hw.qVec hq) (hq.subst hw.qVec).isUFormula,
    ball_iff ht hdq hq.isUFormula, termVal_termSubst hw hts]
  apply forall₂_congr
  intro x _
  rw [ih (n + 1) (m + 1) (qVec ℒₒᵣ w) (x ∷ e) hw.qVec hq, termValVec_qVec hw]

private lemma substReads_bex (ht : IsUTerm ℒₒᵣ t) (ih : SubstReads q) :
    SubstReads (qqBex (termBShift ℒₒᵣ t) q) := by
  intro n m w e hw hpq
  obtain ⟨hts, hq⟩ := hpq.of_qqBex ht
  rw [subst_qqBex hw hts hq.isUFormula, bex_iff (hw.termSubst hts).isUTerm, bex_iff ht,
    termVal_termSubst hw hts]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  rw [ih (n + 1) (m + 1) (qVec ℒₒᵣ w) (x ∷ e) hw.qVec hq, termValVec_qVec hw]

lemma subst (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n p) (hp' : IsBounded p) :
    BoundedSatisfied e (Bootstrapping.subst ℒₒᵣ w p) ↔ BoundedSatisfied (termValVec e n w) p := by
  suffices SubstReads p from this n m w e hw hp
  unfold SubstReads
  apply IsBounded.induction 𝚷 (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp'
  · intro n m w e _ _
    simp
  · intro n m w e _ _
    simp
  · intro k r v n m w e hw hp
    exact subst_rel hw hp
  · intro k r v n m w e hw hp
    exact subst_nrel hw hp
  · intro p q _ _ ihp ihq
    exact substReads_and ihp ihq
  · intro p q hdp hdq ihp ihq
    exact substReads_or hdp hdq ihp ihq
  · intro t q ht hdq ih
    exact substReads_ball ht hdq ih
  · intro t q ht hdq ih
    exact substReads_bex ht ih

lemma congr (hp : IsSemiformula ℒₒᵣ n p) (hp' : IsBounded p) (h : ∀ i < n, e.[i] = e'.[i]) :
    BoundedSatisfied e p ↔ BoundedSatisfied e' p := by
  have hb : IsSemitermVec ℒₒᵣ n n (bvarVec 0 n) := IsSemitermVec.bvarVec (by simp)
  have hp₀ : Bootstrapping.subst ℒₒᵣ (bvarVec 0 n) p = p :=
    subst_eq_self hp hb fun i hi ↦ by rw [nth_bvarVec _ _ _ hi, zero_add]
  have hv : termValVec e n (bvarVec 0 n) = termValVec e' n (bvarVec 0 n) := by
    apply nth_ext' n (by simp [hb.isUTerm]) (by simp [hb.isUTerm])
    intro i hi
    simp [hb.isUTerm, hi, nth_bvarVec _ _ _ hi, h i hi]
  rw [← hp₀, subst hb hp hp', subst hb hp hp', hv]

/-- A `𝚺ᴬ₀` formula `qqQuant Γ θ` is satisfied exactly when `θ` is satisfied for all, or
some, values of the quantified variable. -/
lemma qqQuant_iff {Γ : Polarity} (h : IsBounded (qqQuant Γ θ)) (hθ : IsUFormula ℒₒᵣ θ) :
    BoundedSatisfied e (qqQuant Γ θ) ↔ PrenexSatisfied Γ 1 e θ := by
  cases Γ
  · obtain ⟨_, q, ⟨t, ht, rfl⟩, hq, rfl⟩ := IsBounded.of_ex h
    have hq' : IsUFormula ℒₒᵣ q := by simp_all [Arithmetic.qqLT]
    change BoundedSatisfied e (qqBex (termBShift ℒₒᵣ t) q) ↔ _
    rw [bex_iff ht]
    simp [ht.termBShift, termVal_termBShift ht]
  · obtain ⟨_, q, ⟨t, ht, rfl⟩, hq, rfl⟩ := IsBounded.of_all h
    have hq' : IsUFormula ℒₒᵣ q := by simp_all [qqNLT]
    change BoundedSatisfied e (qqBall (termBShift ℒₒᵣ t) q) ↔ _
    have hn : IsUFormula ℒₒᵣ (qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by simp [qqNLT, ht.termBShift]
    have hb : IsBounded (qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by simp [qqNLT]
    rw [ball_iff ht hq hq']
    apply forall_congr'
    intro x
    change _ ↔ BoundedSatisfied (x ∷ e) (qqNLT (^#0 : V) (termBShift ℒₒᵣ t) ^⋎ q)
    rw [or_iff hb hn hq hq', nlt_iff (by simp) ht.termBShift, termVal_termBShift ht]
    simp [or_iff_not_imp_left]

end BoundedSatisfied

/-- An instance of a bounded formula by closed terms is true exactly when the formula holds of the
values of the terms. -/
lemma boundedTrue_subst_quote_iff {k : ℕ} {φ : ArithmeticSemisentence k}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) (hw : IsSemitermVec ℒₒᵣ (k : V) 0 w) :
    BoundedTrue (subst ℒₒᵣ w ⌜φ⌝) ↔ V ⊧/(fun i ↦ termVal 0 w.[i]) φ := by
  have hb : IsBounded (⌜φ⌝ : V) := (isBounded_quote_iff _).mpr hφ
  have hf : IsSemiformula ℒₒᵣ (k : V) ⌜φ⌝ := by simp
  rw [BoundedTrue, BoundedSatisfied.subst hw hf hb, termValVec_eq_matrixToVec hw,
    boundedSatisfied_quote_iff hφ]

/-! ## Prenex satisfaction -/

namespace PrenexSatisfied

lemma neg_iff (hθ : IsBounded θ) (hθ' : IsUFormula ℒₒᵣ θ) :
    PrenexSatisfied Γ.alt s e (neg ℒₒᵣ θ) ↔ ¬PrenexSatisfied Γ s e θ := by
  induction s generalizing Γ e with
  | zero => simpa using BoundedSatisfied.neg_iff hθ hθ'
  | succ s ih =>
    have hσ : ∀ e, PrenexSatisfied 𝚷 s e (neg ℒₒᵣ θ) ↔
        ¬PrenexSatisfied 𝚺 s e θ := fun e ↦ ih (Γ := 𝚺)
    have hπ : ∀ e, PrenexSatisfied 𝚺 s e (neg ℒₒᵣ θ) ↔
        ¬PrenexSatisfied 𝚷 s e θ := fun e ↦ ih (Γ := 𝚷)
    cases Γ <;> simp [hσ, hπ]

lemma subst (hw : IsSemitermVec ℒₒᵣ n m w) (hθ : IsSemiformula ℒₒᵣ (n + s) θ) (hθ' : IsBounded θ) :
    PrenexSatisfied Γ s e (Bootstrapping.subst ℒₒᵣ ((qVec ℒₒᵣ)^[s] w) θ) ↔
      PrenexSatisfied Γ s (termValVec e n w) θ := by
  induction s generalizing Γ n m w e with
  | zero => simpa using BoundedSatisfied.subst hw (by simpa using hθ) hθ'
  | succ s ih =>
    have hθs : IsSemiformula ℒₒᵣ (n + 1 + s) θ := by
      simpa [add_assoc, add_comm (1 : V)] using hθ
    cases Γ <;> simp [Function.iterate_succ_apply, ih hw.qVec hθs, termValVec_qVec hw]

/-- A `𝚺ᴬ₀` formula `qqToPrenex Γ s θ` is read the same by `PrenexSatisfied Γ s`
and by `BoundedSatisfied`. -/
lemma iff_boundedSatisfied (h : IsBounded (qqToPrenex Γ s θ)) (hθ : IsUFormula ℒₒᵣ θ) :
    PrenexSatisfied Γ s e θ ↔ BoundedSatisfied e (qqToPrenex Γ s θ) := by
  match s, le_one_of_isBounded_qqToPrenex h with
  | 0, _ => simp
  | 1, _ => exact (BoundedSatisfied.qqQuant_iff h hθ).symm

/-- Two decompositions of the same code as a prenex formula with a `𝚺ᴬ₀` matrix are read the
same. -/
lemma iff_of_qqToPrenex_eq (heq : qqToPrenex Γ s θ = qqToPrenex Γ' s' θ') (hθ : IsBounded θ)
    (hθ' : IsBounded θ') (hf : IsUFormula ℒₒᵣ θ) :
    PrenexSatisfied Γ s e θ ↔ PrenexSatisfied Γ' s' e θ' := by
  have hf' : IsUFormula ℒₒᵣ θ' := isUFormula_qqToPrenex.mp (heq ▸ isUFormula_qqToPrenex.mpr hf)
  induction s generalizing Γ Γ' s' θ' e with
  | zero =>
    rw [qqToPrenex_zero] at heq
    subst heq
    rw [zero_iff, iff_boundedSatisfied hθ hf']
  | succ s ih =>
    cases s' with
    | zero =>
      rw [qqToPrenex_zero] at heq
      subst heq
      rw [zero_iff, iff_boundedSatisfied hθ' hf]
    | succ s' =>
      obtain ⟨rfl, heq⟩ := qqQuant_inj.mp heq
      cases Γ
      · exact exists_congr fun x ↦ ih heq hθ' hf'
      · exact forall_congr' fun x ↦ ih heq hθ' hf'

instance definable (Γ : Polarity) (s : ℕ) :
    𝚺ᴬ_[s + 2]-Relation (PrenexSatisfied Γ s : V → V → Prop) := by
  match Γ, s with
  | Γ, 0 => cases Γ <;> exact BoundedSatisfied.definable.of_lt (by simp)
  | 𝚺, s + 1 => exact (sigma_definable (s + 1)).of_lt (by simp)
  | 𝚷, s + 1 => exact (pi_definable (s + 1)).of_lt (by simp)

end PrenexSatisfied

instance qqToPrenex.definable (Γ : Polarity) (s : ℕ) (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ.DefinableFunction₁ (qqToPrenex Γ s : V → V) := (qqToPrenex_defined Γ s).to_definable₀

/-- `p` codes a prenex formula with a `𝚺ᴬ₀` matrix, with `s` alternating quantifiers starting
with `Γ`, which holds under the assignment `e`.
- [HP98, Theorem I.1.75] -/
def PrenexFormulaSatisfied (Γ : Polarity) (s : ℕ) (e p : V) : Prop :=
  ∃ θ ≤ p, p = qqToPrenex Γ s θ ∧ PrenexSatisfied Γ s e θ

namespace PrenexFormulaSatisfied

instance definable (Γ : Polarity) (s : ℕ) :
    𝚺ᴬ_[s + 2]-Relation (PrenexFormulaSatisfied Γ s : V → V → Prop) := by
  unfold PrenexFormulaSatisfied
  definability

/-- [HP98, Theorem I.1.75] -/
lemma quote_iff {l : ℕ} (φ : ℬ[<, ℒₒᵣ].Prenex Γ s Empty l) (v : Fin l → V) :
    PrenexFormulaSatisfied Γ s (matrixToVec v) ⌜φ.val⌝ ↔ V ⊧/v φ.val := by
  simpa [PrenexFormulaSatisfied, Bounding.Prenex.val, quote_toPrenex] using
    prenexSatisfied_quote_iff φ v

end PrenexFormulaSatisfied

/-! ## A prenex form of `PrenexSatisfied` -/

section prenex

open Bounding

/-- A prenex `Γ (s + 1)` formula `ψ(e, p)` equivalent to `PrenexSatisfied Γ (s + 1) e p` in
every model of `𝗜𝚺₁`. -/
noncomputable def prenexSatisfiedPrenex :
    (Γ : Polarity) → (s : ℕ) → ℬ[<, ℒₒᵣ].Prenex Γ (s + 1) Empty 2
  | Γ, 0 => (prenexSatisfied' Γ 0).polarity_prop.prenex
  | 𝚺, s + 1 => Prenex.pairExs <| Prenex.sigma <| Prenex.pairAnd
      (.ofΔ₀ ⟨Rew.subst ![#0, #1, #2] ▹ adjoinDef.val,
        (Hierarchy.zero_iff_bounded.mp adjoinDef.sigma_prop).rew _⟩ 𝚷 (s + 1))
      ((prenexSatisfiedPrenex 𝚷 s).rew (Rew.subst ![#0, #3]))
  | 𝚷, s + 1 => Prenex.pi <| Prenex.pairExs <| Prenex.pairAnd
      (.ofΔ₀ ⟨Rew.subst ![#0, #1, #2] ▹ adjoinDef.val,
        (Hierarchy.zero_iff_bounded.mp adjoinDef.sigma_prop).rew _⟩ 𝚺 (s + 1))
      ((prenexSatisfiedPrenex 𝚺 s).rew (Rew.subst ![#0, #3]))

lemma eval_prenexSatisfiedPrenex {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    ∀ (Γ : Polarity) (s : ℕ) (e p : V),
      V ⊧/![e, p] (prenexSatisfiedPrenex Γ s).val ↔ PrenexSatisfied Γ (s + 1) e p
  | Γ, 0, e, p => by
    have h := (Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺)
      (prenexSatisfied' Γ 0).polarity_prop).choose_spec V ![e, p] Empty.elim
    cases Γ <;> simpa [prenexSatisfiedPrenex, Hierarchy.prenex,
      (PrenexSatisfied.sigma_defined' 0).df, (PrenexSatisfied.pi_defined' 0).df] using h.symm
  | 𝚺, s + 1, e, p => by
    simp only [prenexSatisfiedPrenex, Prenex.eval_pairExs, PrenexSatisfied.sigma_succ_iff,
      Prenex.models_sigma, Prenex.eval_pairAnd, Prenex.models_ofΔ₀, Prenex.val_rew,
      Semiformula.eval_rew]
    simp [Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton,
      -Prenex.val_piInv, eval_prenexSatisfiedPrenex 𝚷 s]
  | 𝚷, s + 1, e, p => by
    simp only [prenexSatisfiedPrenex, Prenex.models_pi, PrenexSatisfied.pi_succ_iff,
      Prenex.eval_pairExs, Prenex.eval_pairAnd, Prenex.models_ofΔ₀, Prenex.val_rew,
      Semiformula.eval_rew]
    simp [Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton,
      -Prenex.val_sigmaInv, eval_prenexSatisfiedPrenex 𝚺 s]

end prenex

end Bootstrapping
end FFL.FirstOrder.Arithmetic
