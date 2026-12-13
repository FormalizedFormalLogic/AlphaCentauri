module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.Induction.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# Partial truth of bounded and prenex formulas

## References

- [HP98, 1.64(5), Theorem I.1.70, Remark I.1.77, Remark I.1.80]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section PartialTruthBasic

variable {e e' k m n p q r t v w x θ θ' : V} {Γ Γ' : Polarity} {s s' : ℕ}

open Arithmetic (numeral numeral_add_two qqNLT)

/-! ## Values of substituted terms -/

lemma termVal_termSubst (hw : IsSemitermVec ℒₒᵣ n m w) (ht : IsSemiterm ℒₒᵣ n t) :
    termVal e (termSubst ℒₒᵣ w t) = termVal (termValVec e n w) t := by
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz =>
    rw [termSubst_bvar, termVal_bvar, nth_termValVec hw.isUTerm hz]
  | fvar x =>
    simp
  | func k f v hf hv ih =>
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
  intro p hp
  induction hp using IsBounded.induction' 𝚷 with
  | definable => definability
  | verum =>
    intro _ e
    simp
  | falsum =>
    intro _ e
    simp
  | rel k r v =>
    intro h e
    rcases h.rel_cases with ⟨t, u, ht, hu, heq⟩ | ⟨t, u, ht, hu, heq⟩
    · rw [heq, Arithmetic.neg_eq ht hu, neq_iff ht hu, eq_iff ht hu]
    · rw [heq, Arithmetic.neg_lt ht hu, nlt_iff ht hu, lt_iff ht hu]
  | nrel k r v =>
    intro h e
    rcases h.nrel_cases with ⟨t, u, ht, hu, heq⟩ | ⟨t, u, ht, hu, heq⟩
    · rw [heq, Arithmetic.neg_neq ht hu, eq_iff ht hu, neq_iff ht hu, not_not]
    · rw [heq, Arithmetic.neg_nlt ht hu, lt_iff ht hu, nlt_iff ht hu, not_not]
  | and p q hdp hdq ihp ihq =>
    intro h e
    obtain ⟨hfp, hfq⟩ := IsUFormula.and.mp h
    rw [neg_and hfp hfq, or_iff (hdp.neg hfp) hfp.neg (hdq.neg hfq) hfq.neg, ihp hfp e, ihq hfq e,
      and_iff]
    tauto
  | or p q hdp hdq ihp ihq =>
    intro h e
    obtain ⟨hfp, hfq⟩ := IsUFormula.or.mp h
    rw [neg_or hfp hfq, and_iff, ihp hfp e, ihq hfq e, or_iff hdp hfp hdq hfq]
    tauto
  | ball t q ht hdq ih =>
    intro h e
    have hfq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
    rw [neg_qqBall ht.termBShift hfq, bex_iff ht, ball_iff ht hdq hfq]
    simp only [ih hfq, not_forall, exists_prop]
  | bex t q ht hdq ih =>
    intro h e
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
  clear hw hp
  induction hp' using IsBounded.induction' 𝚷 with
  | definable => definability
  | verum =>
    intro n m w e _ _
    simp
  | falsum =>
    intro n m w e _ _
    simp
  | rel k r v =>
    intro n m w e hw hp
    exact subst_rel hw hp
  | nrel k r v =>
    intro n m w e hw hp
    exact subst_nrel hw hp
  | and p q _ _ ihp ihq =>
    exact substReads_and ihp ihq
  | or p q hdp hdq ihp ihq =>
    exact substReads_or hdp hdq ihp ihq
  | ball t q ht hdq ih =>
    exact substReads_ball ht hdq ih
  | bex t q ht hdq ih =>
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

/-! ## The Tarski conditions -/

namespace Tarski

noncomputable def boundedSatisfiedVerum : ArithmeticSentence :=
  “∀ z e, !qqVerumDef.val z → !boundedSatisfied.val e z”

noncomputable def boundedSatisfiedFalsum : ArithmeticSentence :=
  “∀ z e, !qqFalsumDef.val z → ¬!boundedSatisfied.val e z”

noncomputable def boundedSatisfiedEq : ArithmeticSentence :=
  “∀ t u z e vt vu, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !qqEQDef.val z t u → !termValGraph.val vt e t → !termValGraph.val vu e u →
    (!boundedSatisfied.val e z ↔ vt = vu)”

noncomputable def boundedSatisfiedNeq : ArithmeticSentence :=
  “∀ t u z e vt vu, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !qqNEQDef.val z t u → !termValGraph.val vt e t → !termValGraph.val vu e u →
    (!boundedSatisfied.val e z ↔ vt ≠ vu)”

noncomputable def boundedSatisfiedLt : ArithmeticSentence :=
  “∀ t u z e vt vu, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !qqLTDef.val z t u → !termValGraph.val vt e t → !termValGraph.val vu e u →
    (!boundedSatisfied.val e z ↔ vt < vu)”

noncomputable def boundedSatisfiedNlt : ArithmeticSentence :=
  “∀ t u z e vt vu, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !qqNLTDef.val z t u → !termValGraph.val vt e t → !termValGraph.val vu e u →
    (!boundedSatisfied.val e z ↔ ¬(vt < vu))”

noncomputable def boundedSatisfiedAnd : ArithmeticSentence := “∀ p q z e, !qqAndDef.val z p q →
    (!boundedSatisfied.val e z ↔ !boundedSatisfied.val e p ∧ !boundedSatisfied.val e q)”

noncomputable def boundedSatisfiedOr : ArithmeticSentence :=
  “∀ p q z e, !isBounded.val p → !(isUFormula ℒₒᵣ).val p → !isBounded.val q →
    !(isUFormula ℒₒᵣ).val q → !qqOrDef.val z p q →
    (!boundedSatisfied.val e z ↔ !boundedSatisfied.val e p ∨ !boundedSatisfied.val e q)”

noncomputable def boundedSatisfiedBall : ArithmeticSentence :=
  “∀ t u q z e v, !(isUTerm ℒₒᵣ).val t → !isBounded.val q → !(isUFormula ℒₒᵣ).val q →
    !(termBShiftGraph ℒₒᵣ).val u t →
    !qqBallDef.val z u q → !termValGraph.val v e t →
    (!boundedSatisfied.val e z ↔ ∀ x < v, ∀ e', !adjoinDef.val e' x e →
      !boundedSatisfied.val e' q)”

noncomputable def boundedSatisfiedBex : ArithmeticSentence :=
  “∀ t u q z e v, !(isUTerm ℒₒᵣ).val t → !(termBShiftGraph ℒₒᵣ).val u t →
    !qqBexDef.val z u q → !termValGraph.val v e t →
    (!boundedSatisfied.val e z ↔ ∃ x < v, ∃ e', !adjoinDef.val e' x e ∧
      !boundedSatisfied.val e' q)”

noncomputable def termValBvar : ArithmeticSentence :=
  “∀ e z t v, !qqBvarDef.val t z → (!termValGraph.val v e t ↔ !nthDef.val v e z)”

noncomputable def termValZero : ArithmeticSentence :=
  “∀ e v, !termValGraph.val v e ↑Arithmetic.zero ↔ v = 0”

noncomputable def termValOne : ArithmeticSentence :=
  “∀ e v, !termValGraph.val v e ↑Arithmetic.one ↔ v = 1”

noncomputable def termValAdd : ArithmeticSentence :=
  “∀ e t u s vt vu v, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !Arithmetic.qqAddGraph.val s t u → !termValGraph.val vt e t →
    !termValGraph.val vu e u →
    (!termValGraph.val v e s ↔ v = vt + vu)”

noncomputable def termValMul : ArithmeticSentence :=
  “∀ e t u s vt vu v, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !Arithmetic.qqMulGraph.val s t u → !termValGraph.val vt e t →
    !termValGraph.val vu e u →
    (!termValGraph.val v e s ↔ v = vt * vu)”

noncomputable def adjoinTotal : ArithmeticSentence := “∀ x v, ∃ e, !adjoinDef.val e x v”

noncomputable def nthAdjoinZero : ArithmeticSentence :=
  “∀ x v e y, !adjoinDef.val e x v → (!nthDef.val y e 0 ↔ y = x)”

noncomputable def nthAdjoinSucc : ArithmeticSentence := “∀ x v e i y, !adjoinDef.val e x v →
    (!nthDef.val y e (i + 1) ↔ !nthDef.val y v i)”

noncomputable def lenNil : ArithmeticSentence := “∀ l, !lenDef.val l 0 ↔ l = 0”

noncomputable def lenAdjoin : ArithmeticSentence :=
  “∀ x v e l, !adjoinDef.val e x v → (!lenDef.val (l + 1) e ↔ !lenDef.val l v)”

noncomputable def boundedSatisfiedProper : ArithmeticSentence :=
  “∀ z e, !boundedSatisfied.sigma.val e z ↔ !boundedSatisfied.pi.val e z”


/-! ### `𝗜𝚺₁` proves the Tarski conditions -/

lemma models_boundedSatisfiedVerum : V↓[ℒₒᵣ] ⊧ boundedSatisfiedVerum := by
  suffices ∀ z e : V, z = ^⊤ → BoundedSatisfied e z by
    simpa [models_iff, boundedSatisfiedVerum] using this;
  rintro _ e rfl;
  exact BoundedSatisfied.verum e;

lemma models_boundedSatisfiedFalsum : V↓[ℒₒᵣ] ⊧ boundedSatisfiedFalsum := by
  suffices ∀ z e : V, z = ^⊥ → ¬BoundedSatisfied e z by
    simpa [models_iff, boundedSatisfiedFalsum] using this;
  rintro _ e rfl;
  exact BoundedSatisfied.falsum e;

lemma models_boundedSatisfiedEq : V↓[ℒₒᵣ] ⊧ boundedSatisfiedEq := by
  suffices ∀ t u z e vt vu : V, IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → z = t ^= u →
      vt = termVal e t → vu = termVal e u → (BoundedSatisfied e z ↔ vt = vu) by
    simpa [models_iff, boundedSatisfiedEq] using this;
  rintro t u _ e _ _ ht hu rfl rfl rfl;
  exact BoundedSatisfied.eq_iff ht hu;

lemma models_boundedSatisfiedNeq : V↓[ℒₒᵣ] ⊧ boundedSatisfiedNeq := by
  suffices ∀ t u z e vt vu : V, IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → z = t ^≠ u →
      vt = termVal e t → vu = termVal e u → (BoundedSatisfied e z ↔ vt ≠ vu) by
    simpa [models_iff, boundedSatisfiedNeq] using this;
  rintro t u _ e _ _ ht hu rfl rfl rfl;
  exact BoundedSatisfied.neq_iff ht hu;

lemma models_boundedSatisfiedLt : V↓[ℒₒᵣ] ⊧ boundedSatisfiedLt := by
  suffices ∀ t u z e vt vu : V, IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → z = t ^< u →
      vt = termVal e t → vu = termVal e u → (BoundedSatisfied e z ↔ vt < vu) by
    simpa [models_iff, boundedSatisfiedLt] using this;
  rintro t u _ e _ _ ht hu rfl rfl rfl;
  exact BoundedSatisfied.lt_iff ht hu;

lemma models_boundedSatisfiedNlt : V↓[ℒₒᵣ] ⊧ boundedSatisfiedNlt := by
  suffices ∀ t u z e vt vu : V, IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → z = t ^≮ u →
      vt = termVal e t → vu = termVal e u → (BoundedSatisfied e z ↔ ¬(vt < vu)) by
    simpa [models_iff, boundedSatisfiedNlt] using this;
  rintro t u _ e _ _ ht hu rfl rfl rfl;
  exact BoundedSatisfied.nlt_iff ht hu;

lemma models_boundedSatisfiedAnd : V↓[ℒₒᵣ] ⊧ boundedSatisfiedAnd := by
  suffices ∀ p q z e : V, z = p ^⋏ q →
    (BoundedSatisfied e z ↔ BoundedSatisfied e p ∧ BoundedSatisfied e q) by
    simpa [models_iff, boundedSatisfiedAnd] using this;
  rintro p q _ e rfl;
  exact BoundedSatisfied.and_iff;

lemma models_boundedSatisfiedOr : V↓[ℒₒᵣ] ⊧ boundedSatisfiedOr := by
  suffices ∀ p q z e : V, IsBounded p → IsUFormula ℒₒᵣ p → IsBounded q → IsUFormula ℒₒᵣ q →
      z = p ^⋎ q → (BoundedSatisfied e z ↔ BoundedSatisfied e p ∨ BoundedSatisfied e q) by
    simpa [models_iff, boundedSatisfiedOr] using this;
  rintro p q _ e hdp hfp hdq hfq rfl;
  exact BoundedSatisfied.or_iff hdp hfp hdq hfq;

lemma models_boundedSatisfiedBall : V↓[ℒₒᵣ] ⊧ boundedSatisfiedBall := by
  suffices ∀ t u q z e v : V, IsUTerm ℒₒᵣ t → IsBounded q → IsUFormula ℒₒᵣ q →
      u = termBShift ℒₒᵣ t → z = qqBall u q → v = termVal e t →
      (BoundedSatisfied e z ↔ ∀ x < v, BoundedSatisfied (x ∷ e) q) by
    simpa [models_iff, boundedSatisfiedBall] using this;
  rintro t _ q _ e _ ht hdq hfq rfl rfl rfl;
  exact BoundedSatisfied.ball_iff ht hdq hfq;

lemma models_boundedSatisfiedBex : V↓[ℒₒᵣ] ⊧ boundedSatisfiedBex := by
  suffices ∀ t u q z e v : V, IsUTerm ℒₒᵣ t → u = termBShift ℒₒᵣ t → z = qqBex u q →
      v = termVal e t → (BoundedSatisfied e z ↔ ∃ x < v, BoundedSatisfied (x ∷ e) q) by
    simpa [models_iff, boundedSatisfiedBex] using this;
  rintro t _ q _ e _ ht rfl rfl rfl;
  exact BoundedSatisfied.bex_iff ht;

lemma models_termValBvar : V↓[ℒₒᵣ] ⊧ termValBvar := by
  suffices ∀ e z t v : V, t = ^#z → (v = termVal e t ↔ v = e.[z]) by
    simpa [models_iff, termValBvar] using this;
  rintro e z _ v rfl;
  simp;

lemma models_termValZero : V↓[ℒₒᵣ] ⊧ termValZero := by
  simp [models_iff, termValZero, numeral_eq_natCast];

lemma models_termValOne : V↓[ℒₒᵣ] ⊧ termValOne := by
  simp [models_iff, termValOne, numeral_eq_natCast];

lemma models_termValAdd : V↓[ℒₒᵣ] ⊧ termValAdd := by
  suffices ∀ e t u s vt vu v : V, IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → s = t ^+ u →
      vt = termVal e t → vu = termVal e u → (v = termVal e s ↔ v = vt + vu) by
    simpa [models_iff, termValAdd] using this;
  rintro e t u _ _ _ v ht hu rfl rfl rfl;
  simp [termVal_add ht hu];

lemma models_termValMul : V↓[ℒₒᵣ] ⊧ termValMul := by
  suffices ∀ e t u s vt vu v : V, IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → s = t ^* u →
      vt = termVal e t → vu = termVal e u → (v = termVal e s ↔ v = vt * vu) by
    simpa [models_iff, termValMul] using this;
  rintro e t u _ _ _ v ht hu rfl rfl rfl;
  simp [termVal_mul ht hu];

lemma models_adjoinTotal : V↓[ℒₒᵣ] ⊧ adjoinTotal := by
  simp [models_iff, adjoinTotal];

lemma models_nthAdjoinZero : V↓[ℒₒᵣ] ⊧ nthAdjoinZero := by
  suffices ∀ x v e y : V, e = x ∷ v → (y = e.[0] ↔ y = x) by
    simpa [models_iff, nthAdjoinZero] using this;
  rintro x v _ y rfl;
  simp;

lemma models_nthAdjoinSucc : V↓[ℒₒᵣ] ⊧ nthAdjoinSucc := by
  suffices ∀ x v e i y : V, e = x ∷ v → (y = e.[i + 1] ↔ y = v.[i]) by
    simpa [models_iff, nthAdjoinSucc] using this;
  rintro x v _ i y rfl;
  simp;

lemma models_lenNil : V↓[ℒₒᵣ] ⊧ lenNil := by
  simp [models_iff, lenNil];

lemma models_lenAdjoin : V↓[ℒₒᵣ] ⊧ lenAdjoin := by
  suffices ∀ x v e l : V, e = x ∷ v → (l + 1 = len e ↔ l = len v) by
    simpa [models_iff, lenAdjoin] using this;
  rintro x v _ l rfl;
  simp;

lemma models_boundedSatisfiedProper : V↓[ℒₒᵣ] ⊧ boundedSatisfiedProper := by
  simp [models_iff, boundedSatisfiedProper, BoundedSatisfied.defined.proper.iff];

end Tarski

open Bootstrapping.Tarski in
noncomputable def tarski : ArithmeticTheory := {
  boundedSatisfiedVerum,
  boundedSatisfiedFalsum,
  boundedSatisfiedEq,
  boundedSatisfiedNeq,
  boundedSatisfiedLt,
  boundedSatisfiedNlt,
  boundedSatisfiedAnd,
  boundedSatisfiedOr,
  boundedSatisfiedBall,
  boundedSatisfiedBex,
  boundedSatisfiedProper,
  termValBvar,
  termValZero,
  termValOne,
  termValAdd,
  termValMul,
  adjoinTotal,
  nthAdjoinZero,
  nthAdjoinSucc,
  lenNil,
  lenAdjoin
}

lemma tarski_finite : tarski.Finite := by simp [tarski]

private lemma hierarchy_sigma_all {ξ : Type} {k m : ℕ} {φ : ArithmeticSemiformula ξ (k + 1)}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (m + 1) φ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1 + 1) (∀¹ φ) :=
  h.all.accum 𝚺

/-- Every Tarski condition is a `𝚷ᴬ_[s + 3]` sentence.
- [HP98, Remark I.1.77] -/
lemma hierarchy_of_tarski {s : ℕ} {σ : ArithmeticSentence} (hσ : σ ∈ tarski) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (s + 3) σ := by
  unfold tarski at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [hierarchy_sigma_all, Bounding.Hierarchy.iff_iff, Bounding.Hierarchy.dummy_pi,
    Tarski.boundedSatisfiedVerum, Tarski.boundedSatisfiedFalsum,
    Tarski.boundedSatisfiedEq, Tarski.boundedSatisfiedNeq, Tarski.boundedSatisfiedLt,
    Tarski.boundedSatisfiedNlt, Tarski.boundedSatisfiedAnd, Tarski.boundedSatisfiedOr,
    Tarski.boundedSatisfiedBall, Tarski.boundedSatisfiedBex,
    Tarski.boundedSatisfiedProper, Tarski.termValBvar, Tarski.termValZero, Tarski.termValOne,
    Tarski.termValAdd, Tarski.termValMul, Tarski.adjoinTotal, Tarski.nthAdjoinZero,
    Tarski.nthAdjoinSucc, Tarski.lenNil, Tarski.lenAdjoin]

open Bootstrapping.Tarski in
lemma models_tarski {σ : ArithmeticSentence} (h : σ ∈ tarski) : V↓[ℒₒᵣ] ⊧ σ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl;
  exacts [models_boundedSatisfiedVerum, models_boundedSatisfiedFalsum,
    models_boundedSatisfiedEq, models_boundedSatisfiedNeq, models_boundedSatisfiedLt,
    models_boundedSatisfiedNlt, models_boundedSatisfiedAnd, models_boundedSatisfiedOr,
    models_boundedSatisfiedBall, models_boundedSatisfiedBex,
    models_boundedSatisfiedProper, models_termValBvar, models_termValZero, models_termValOne,
    models_termValAdd, models_termValMul, models_adjoinTotal, models_nthAdjoinZero,
    models_nthAdjoinSucc, models_lenNil, models_lenAdjoin];

theorem _root_.FFL.FirstOrder.Arithmetic.ISigma1.provable_tarski : 𝗜𝚺₁ ⊢* tarski :=
  fun hσ ↦ Arithmetic.complete.{0} _ _ fun _ _ _ ↦ models_tarski hσ

end PartialTruthBasic

/-! ## Readings in models of `𝗣𝗔⁻` -/

namespace Reading

variable {V : Type*} [ORingStructure V]

def BoundedSatisfied (e z : V) : Prop := V ⊧/![e, z] boundedSatisfied.val

def PrenexSatisfied : Polarity → ℕ → V → V → Prop
  | _, 0 => BoundedSatisfied
  | Γ, s + 1 => fun e z ↦ V ⊧/![e, z] (prenexSatisfied' Γ s).val

def Bounded (z : V) : Prop := V ⊧/![z] isBounded.val

def UFormula (z : V) : Prop := V ⊧/![z] (isUFormula ℒₒᵣ).val

def UTerm (t : V) : Prop := V ⊧/![t] (isUTerm ℒₒᵣ).val

def Adjoin (e' x e : V) : Prop := V ⊧/![e', x, e] adjoinDef.val

def Nth (y e i : V) : Prop := V ⊧/![y, e, i] nthDef.val

def Len (l e : V) : Prop := V ⊧/![l, e] lenDef.val

def TermVal (y e t : V) : Prop := V ⊧/![y, e, t] termValGraph.val

end Reading

lemma read_prenexSatisfied_sigma_succ {V : Type*} [ORingStructure V] (s : ℕ) (p e : V) :
    Reading.PrenexSatisfied 𝚺 (s + 1) e p ↔
      ∃ x e', Reading.Adjoin e' x e ∧ Reading.PrenexSatisfied 𝚷 s e' p := by
  cases s <;> simp [Reading.PrenexSatisfied, Reading.BoundedSatisfied, Reading.Adjoin,
    prenexSatisfied', HierarchySymbol.Semiformula.val_sigma];

section Readings

open Reading

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
  (hM : ∀ σ ∈ tarski, M↓[ℒₒᵣ] ⊧ σ)

def Reading.Codes {m : ℕ} (v : Fin m → M) (ev : M) : Prop :=
  Len (m : M) ev ∧ ∀ i : Fin m, Nth (v i) ev (i.val : M)

include hM

section TarskiReadings

-- The readings are unfolded only here, to match them against the sentences of `tarski`.
attribute [local simp] models_iff Reading.BoundedSatisfied Reading.PrenexSatisfied
  Reading.Bounded Reading.UFormula Reading.UTerm Reading.Adjoin Reading.Nth Reading.Len
  Reading.TermVal

private lemma models_of_mem (σ : ArithmeticSentence) (hσ : σ ∈ tarski := by simp [tarski]) :
    M↓[ℒₒᵣ] ⊧ σ :=
  hM σ hσ

lemma read_boundedSatisfiedVerum : ∀ z e : M, M ⊧/![z] qqVerumDef.val →
    Reading.BoundedSatisfied e z := by
  simpa [Tarski.boundedSatisfiedVerum] using models_of_mem hM Tarski.boundedSatisfiedVerum;

lemma read_boundedSatisfiedFalsum : ∀ z e : M, M ⊧/![z] qqFalsumDef.val →
    ¬Reading.BoundedSatisfied e z := by
  simpa [Tarski.boundedSatisfiedFalsum] using models_of_mem hM Tarski.boundedSatisfiedFalsum;

lemma read_boundedSatisfiedEq : ∀ t u z e vt vu : M, UTerm t → UTerm u →
    M ⊧/![z, t, u] qqEQDef.val → TermVal vt e t → TermVal vu e u →
      (Reading.BoundedSatisfied e z ↔ vt = vu) := by
  simpa [Tarski.boundedSatisfiedEq] using models_of_mem hM Tarski.boundedSatisfiedEq;

lemma read_boundedSatisfiedNeq : ∀ t u z e vt vu : M, UTerm t → UTerm u →
    M ⊧/![z, t, u] qqNEQDef.val → TermVal vt e t → TermVal vu e u →
      (Reading.BoundedSatisfied e z ↔ vt ≠ vu) := by
  simpa [Tarski.boundedSatisfiedNeq] using models_of_mem hM Tarski.boundedSatisfiedNeq;

lemma read_boundedSatisfiedLt : ∀ t u z e vt vu : M, UTerm t → UTerm u →
    M ⊧/![z, t, u] qqLTDef.val → TermVal vt e t → TermVal vu e u →
      (Reading.BoundedSatisfied e z ↔ vt < vu) := by
  simpa [Tarski.boundedSatisfiedLt] using models_of_mem hM Tarski.boundedSatisfiedLt;

lemma read_boundedSatisfiedNlt : ∀ t u z e vt vu : M, UTerm t → UTerm u →
    M ⊧/![z, t, u] qqNLTDef.val → TermVal vt e t → TermVal vu e u →
    (Reading.BoundedSatisfied e z ↔ ¬(vt < vu)) := by
  simpa [Tarski.boundedSatisfiedNlt] using models_of_mem hM Tarski.boundedSatisfiedNlt;

lemma read_boundedSatisfiedAnd : ∀ p q z e : M, M ⊧/![z, p, q] qqAndDef.val →
    (Reading.BoundedSatisfied e z ↔
      Reading.BoundedSatisfied e p ∧ Reading.BoundedSatisfied e q) := by
  simpa [Tarski.boundedSatisfiedAnd] using models_of_mem hM Tarski.boundedSatisfiedAnd;

lemma read_boundedSatisfiedOr : ∀ p q z e : M, Reading.Bounded p → UFormula p →
    Reading.Bounded q → UFormula q →
    M ⊧/![z, p, q] qqOrDef.val →
      (Reading.BoundedSatisfied e z ↔
        Reading.BoundedSatisfied e p ∨ Reading.BoundedSatisfied e q) := by
  simpa [Tarski.boundedSatisfiedOr] using models_of_mem hM Tarski.boundedSatisfiedOr;

lemma read_boundedSatisfiedBall : ∀ t u q z e v : M, UTerm t → Reading.Bounded q → UFormula q →
    M ⊧/![u, t] (termBShiftGraph ℒₒᵣ).val → M ⊧/![z, u, q] qqBallDef.val → TermVal v e t →
    (Reading.BoundedSatisfied e z ↔
      ∀ x < v, ∀ e', Adjoin e' x e → Reading.BoundedSatisfied e' q) := by
  simpa [Tarski.boundedSatisfiedBall] using models_of_mem hM Tarski.boundedSatisfiedBall;

lemma read_boundedSatisfiedBex : ∀ t u q z e v : M, UTerm t →
    M ⊧/![u, t] (termBShiftGraph ℒₒᵣ).val → M ⊧/![z, u, q] qqBexDef.val → TermVal v e t →
    (Reading.BoundedSatisfied e z ↔
      ∃ x < v, ∃ e', Adjoin e' x e ∧ Reading.BoundedSatisfied e' q) := by
  simpa [Tarski.boundedSatisfiedBex] using models_of_mem hM Tarski.boundedSatisfiedBex;

lemma read_termValBvar : ∀ e z t v : M, M ⊧/![t, z] qqBvarDef.val →
    (TermVal v e t ↔ Nth v e z) := by
  simpa [Tarski.termValBvar] using models_of_mem hM Tarski.termValBvar;

lemma read_termValZero : ∀ e v : M, TermVal v e ((𝟎 : ℕ) : M) ↔ v = 0 := by
  simpa [Tarski.termValZero, numeral_eq_natCast] using models_of_mem hM Tarski.termValZero;

lemma read_termValOne : ∀ e v : M, TermVal v e ((𝟏 : ℕ) : M) ↔ v = 1 := by
  simpa [Tarski.termValOne, numeral_eq_natCast] using models_of_mem hM Tarski.termValOne;

lemma read_termValAdd : ∀ e t u s vt vu v : M, UTerm t → UTerm u →
    M ⊧/![s, t, u] Arithmetic.qqAddGraph.val → TermVal vt e t → TermVal vu e u →
    (TermVal v e s ↔ v = vt + vu) := by
  simpa [Tarski.termValAdd] using models_of_mem hM Tarski.termValAdd;

lemma read_termValMul : ∀ e t u s vt vu v : M, UTerm t → UTerm u →
    M ⊧/![s, t, u] Arithmetic.qqMulGraph.val → TermVal vt e t → TermVal vu e u →
    (TermVal v e s ↔ v = vt * vu) := by
  simpa [Tarski.termValMul] using models_of_mem hM Tarski.termValMul;

lemma read_adjoinTotal : ∀ x v : M, ∃ e, Adjoin e x v := by
  simpa [Tarski.adjoinTotal] using models_of_mem hM Tarski.adjoinTotal;

lemma read_nthAdjoinZero : ∀ x v e y : M, Adjoin e x v → (Nth y e 0 ↔ y = x) := by
  simpa [Tarski.nthAdjoinZero] using models_of_mem hM Tarski.nthAdjoinZero;

lemma read_nthAdjoinSucc : ∀ x v e i y : M, Adjoin e x v → (Nth y e (i + 1) ↔ Nth y v i) := by
  simpa [Tarski.nthAdjoinSucc] using models_of_mem hM Tarski.nthAdjoinSucc;

lemma read_lenNil : ∀ l : M, Len l 0 ↔ l = 0 := by
  simpa [Tarski.lenNil] using models_of_mem hM Tarski.lenNil;

lemma read_lenAdjoin : ∀ x v e l : M, Adjoin e x v → (Len (l + 1) e ↔ Len l v) := by
  simpa [Tarski.lenAdjoin] using models_of_mem hM Tarski.lenAdjoin;

lemma read_prenexSatisfied_pi_succ (s : ℕ) (p e : M) :
    Reading.PrenexSatisfied 𝚷 (s + 1) e p ↔
      ∀ x e', Adjoin e' x e → Reading.PrenexSatisfied 𝚺 s e' p := by
  have h := models_of_mem hM Tarski.boundedSatisfiedProper;
  cases s <;> simp_all [Tarski.boundedSatisfiedProper, prenexSatisfied',
    HierarchySymbol.Semiformula.val_sigma];

end TarskiReadings

/-! ## Disquotation in models of `𝗣𝗔⁻ ∪ tarski` -/

lemma codes_nil (v : Fin 0 → M) : Codes v 0 :=
  ⟨by simpa using (read_lenNil hM 0).mpr rfl, fun i ↦ i.elim0⟩

lemma codes_cons {m : ℕ} {v : Fin m → M} {ev ev' x : M} (h : Codes v ev)
    (hadj : Adjoin ev' x ev) : Codes (x :> v) ev' :=
  ⟨by simpa using (read_lenAdjoin hM x ev ev' (m : M) hadj).mpr h.1,
    fun i ↦ Fin.cases (by simpa using (read_nthAdjoinZero hM x ev ev' x hadj).mpr rfl)
      (fun j ↦ by
        simpa using (read_nthAdjoinSucc hM x ev ev' (j.val : M) (v j) hadj).mpr (h.2 j)) i⟩

lemma exists_codes : ∀ {m : ℕ} (v : Fin m → M), ∃ ev, Codes v ev := by
  intro m;
  induction m with
  | zero => exact fun v ↦ ⟨0, codes_nil hM v⟩;
  | succ m ih =>
    intro v;
    obtain ⟨ev, hev⟩ := ih (fun i ↦ v i.succ);
    obtain ⟨ev', hadj⟩ := read_adjoinTotal hM (v 0) ev;
    exact ⟨ev', Matrix.cons_head_tail v ▸ codes_cons hM hev hadj⟩;

omit hM in
private lemma uTerm_quote_cast {k : ℕ} (t : ClosedSemiterm ℒₒᵣ k) :
    UTerm ((⌜t⌝ : ℕ) : M) :=
  Delta1_cast₁ (isUTerm ℒₒᵣ) (by simp)

omit hM in
private lemma uFormula_quote_cast {k : ℕ} (φ : ArithmeticSemisentence k) :
    UFormula ((⌜φ⌝ : ℕ) : M) :=
  Delta1_cast₁ (isUFormula ℒₒᵣ) (by simp)

omit hM in
private lemma bounded_quote_cast {k : ℕ} {φ : ArithmeticSemisentence k}
    (h : ℬ[<, ℒₒᵣ].Closure φ) : Reading.Bounded ((⌜φ⌝ : ℕ) : M) :=
  Delta1_cast₁ isBounded (by simpa using (isBounded_quote_iff (V := ℕ) φ).mpr h)

private lemma termVal_quote_cast {k : ℕ} {v : Fin k → M} {ev : M} (hev : Codes v ev)
    (t : ClosedSemiterm ℒₒᵣ k) : TermVal (t.valb v) ev ((⌜t⌝ : ℕ) : M) := by
  induction t with
  | bvar i =>
    have hb : M ⊧/![((⌜(#i : ClosedSemiterm ℒₒᵣ k)⌝ : ℕ) : M), ((i.val : ℕ) : M)] qqBvarDef.val :=
      Sigma0_cast₂ qqBvarDef (by simp);
    simpa using (read_termValBvar hM ev _ _ (v i) hb).mpr (hev.2 i);
  | fvar x => exact x.elim;
  | @func k' f w ih =>
    match k', f, w, ih with
    | 0, .zero, w, _ =>
      rw [show (⌜(FirstOrder.Semiterm.func Language.ORing.Func.zero w : ClosedSemiterm ℒₒᵣ k)⌝
        : ℕ) = 𝟎 by simp];
      exact (read_termValZero hM ev 0).mpr rfl;
    | 0, .one, w, _ =>
      rw [show (⌜(FirstOrder.Semiterm.func Language.ORing.Func.one w : ClosedSemiterm ℒₒᵣ k)⌝
        : ℕ) = 𝟏 by simp];
      exact (read_termValOne hM ev 1).mpr rfl;
    | 2, .add, w, ih =>
      have hq : M ⊧/![((⌜FirstOrder.Semiterm.func Language.ORing.Func.add w⌝ : ℕ) : M),
          ((⌜w 0⌝ : ℕ) : M), ((⌜w 1⌝ : ℕ) : M)] Arithmetic.qqAddGraph.val :=
        Sigma1_cast₃ Arithmetic.qqAddGraph (by simp);
      exact (read_termValAdd hM ev _ _ _ _ _ _ (uTerm_quote_cast (w 0)) (uTerm_quote_cast (w 1)) hq
        (ih 0) (ih 1)).mpr rfl;
    | 2, .mul, w, ih =>
      have hq : M ⊧/![((⌜FirstOrder.Semiterm.func Language.ORing.Func.mul w⌝ : ℕ) : M),
          ((⌜w 0⌝ : ℕ) : M), ((⌜w 1⌝ : ℕ) : M)] Arithmetic.qqMulGraph.val :=
        Sigma1_cast₃ Arithmetic.qqMulGraph (by simp);
      exact (read_termValMul hM ev _ _ _ _ _ _ (uTerm_quote_cast (w 0)) (uTerm_quote_cast (w 1)) hq
        (ih 0) (ih 1)).mpr rfl;

private lemma boundedSatisfied_quote_reading {k : ℕ} {φ : ArithmeticSemisentence k}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    ∀ (v : Fin k → M) (ev : M), Codes v ev →
      (Reading.BoundedSatisfied ev ((⌜φ⌝ : ℕ) : M) ↔ M ⊧/v φ) := by
  induction hφ using Bounding.Closure.arithmetic_induction' with
  | verum m =>
    intro v ev _;
    exact iff_of_true (read_boundedSatisfiedVerum hM _ ev
      (Sigma0_cast₁ qqVerumDef (by simp [Sentence.quote_verum]))) (by simp);
  | falsum m =>
    intro v ev _;
    exact iff_of_false (read_boundedSatisfiedFalsum hM _ ev
      (Sigma0_cast₁ qqFalsumDef (by simp [Sentence.quote_falsum]))) (by simp);
  | eq m t u =>
    intro v ev hev;
    exact (read_boundedSatisfiedEq hM _ _ _ ev _ _ (uTerm_quote_cast t) (uTerm_quote_cast u)
      (Sigma1_cast₃ qqEQDef (by simp)) (termVal_quote_cast hM hev t)
      (termVal_quote_cast hM hev u)).trans (by simp [Semiformula.eval_rel]);
  | neq m t u =>
    intro v ev hev;
    exact (read_boundedSatisfiedNeq hM _ _ _ ev _ _ (uTerm_quote_cast t) (uTerm_quote_cast u)
      (Sigma1_cast₃ qqNEQDef (by simp)) (termVal_quote_cast hM hev t)
      (termVal_quote_cast hM hev u)).trans (by simp [Semiformula.eval_nrel]);
  | lt m t u =>
    intro v ev hev;
    exact (read_boundedSatisfiedLt hM _ _ _ ev _ _ (uTerm_quote_cast t) (uTerm_quote_cast u)
      (Sigma1_cast₃ qqLTDef (by simp)) (termVal_quote_cast hM hev t)
      (termVal_quote_cast hM hev u)).trans (by simp [Semiformula.eval_rel]);
  | nlt m t u =>
    intro v ev hev;
    exact (read_boundedSatisfiedNlt hM _ _ _ ev _ _ (uTerm_quote_cast t) (uTerm_quote_cast u)
      (Sigma1_cast₃ qqNLTDef (by simp)) (termVal_quote_cast hM hev t)
      (termVal_quote_cast hM hev u)).trans (by simp [Semiformula.eval_nrel]);
  | and m φ ψ _ _ ihφ ihψ =>
    intro v ev hev;
    exact (read_boundedSatisfiedAnd hM ((⌜φ⌝ : ℕ) : M) ((⌜ψ⌝ : ℕ) : M) _ ev
      (Sigma0_cast₃ qqAndDef (by simp))).trans (by simp [ihφ v ev hev, ihψ v ev hev]);
  | or m φ ψ hφ hψ ihφ ihψ =>
    intro v ev hev;
    exact (read_boundedSatisfiedOr hM _ _ _ ev (bounded_quote_cast hφ) (uFormula_quote_cast φ)
      (bounded_quote_cast hψ) (uFormula_quote_cast ψ)
      (Sigma0_cast₃ qqOrDef (by simp))).trans (by simp [ihφ v ev hev, ihψ v ev hev]);
  | ball m t φ hφ ihφ =>
    intro v ev hev;
    have hu : M ⊧/![((termBShift ℒₒᵣ (⌜t⌝ : ℕ) : ℕ) : M), ((⌜t⌝ : ℕ) : M)]
        (termBShiftGraph ℒₒᵣ).val := Sigma1_cast₂ (termBShiftGraph ℒₒᵣ) (by simp);
    have hq : M ⊧/![((⌜(∀¹[“#0 < !!(Rew.bShift t)”] φ : ArithmeticSemisentence m)⌝ : ℕ) : M),
        ((termBShift ℒₒᵣ (⌜t⌝ : ℕ) : ℕ) : M), ((⌜φ⌝ : ℕ) : M)] qqBallDef.val :=
      Sigma1_cast₃ qqBallDef (by simpa using quote_ball_sentence (V := ℕ) t φ);
    rw [read_boundedSatisfiedBall hM _ _ _ _ ev _ (uTerm_quote_cast t) (bounded_quote_cast hφ)
      (uFormula_quote_cast φ) hu hq (termVal_quote_cast hM hev t)];
    simp only [Semiformula.eval_ball, Semiformula.Operator.lt_def, Semiformula.eval_rel];
    constructor;
    · intro h x hx;
      obtain ⟨e', hadj⟩ := read_adjoinTotal hM x ev;
      exact (ihφ (x :> v) e' (codes_cons hM hev hadj)).mp
        (h x (by simpa [Function.comp_def] using hx) e' hadj);
    · intro h x hx e' hadj;
      exact (ihφ (x :> v) e' (codes_cons hM hev hadj)).mpr
        (by simpa [Function.comp_def] using h x (by simpa [Function.comp_def] using hx));
  | bex m t φ hφ ihφ =>
    intro v ev hev;
    have hu : M ⊧/![((termBShift ℒₒᵣ (⌜t⌝ : ℕ) : ℕ) : M), ((⌜t⌝ : ℕ) : M)]
        (termBShiftGraph ℒₒᵣ).val := Sigma1_cast₂ (termBShiftGraph ℒₒᵣ) (by simp);
    have hq : M ⊧/![((⌜(∃¹[“#0 < !!(Rew.bShift t)”] φ : ArithmeticSemisentence m)⌝ : ℕ) : M),
        ((termBShift ℒₒᵣ (⌜t⌝ : ℕ) : ℕ) : M), ((⌜φ⌝ : ℕ) : M)] qqBexDef.val :=
      Sigma1_cast₃ qqBexDef (by simpa using quote_bex_sentence (V := ℕ) t φ);
    rw [read_boundedSatisfiedBex hM _ _ _ _ ev _ (uTerm_quote_cast t) hu hq
      (termVal_quote_cast hM hev t)];
    simp only [Semiformula.eval_bexs, Semiformula.Operator.lt_def, Semiformula.eval_rel];
    constructor;
    · rintro ⟨x, hx, e', hadj, hsat⟩;
      exact ⟨x, by simpa [Function.comp_def] using hx,
        (ihφ (x :> v) e' (codes_cons hM hev hadj)).mp hsat⟩;
    · rintro ⟨x, hx, hsat⟩;
      obtain ⟨e', hadj⟩ := read_adjoinTotal hM x ev;
      exact ⟨x, by simpa [Function.comp_def] using hx, e', hadj,
        (ihφ (x :> v) e' (codes_cons hM hev hadj)).mpr (by simpa [Function.comp_def] using hsat)⟩;

lemma prenexSatisfied_quote_reading : ∀ {Γ : Polarity} {s k : ℕ}
    {θ : ArithmeticSemisentence (k + s)}, ℬ[<, ℒₒᵣ].Closure θ →
    ∀ (v : Fin k → M) (ev : M), Codes v ev →
      (Reading.PrenexSatisfied Γ s ev ((⌜θ⌝ : ℕ) : M) ↔ M ⊧/v (θ.toPrenex Γ s))
  | _, 0, _, _, hθ, v, ev, hev => boundedSatisfied_quote_reading hM hθ v ev hev
  | 𝚺, s + 1, k, θ, hθ, v, ev, hev => by
    have ih := prenexSatisfied_quote_reading (Γ := 𝚷)
      (closure_cast (Nat.succ_add k s).symm hθ);
    rw [read_prenexSatisfied_sigma_succ, quote_cast (Nat.succ_add k s).symm] at *;
    simp only [Polarity.quantItr_succ, Polarity.quant_sigma, Semiformula.eval_ex];
    constructor;
    · rintro ⟨x, e', hadj, hsat⟩;
      exact ⟨x, (ih (x :> v) e' (codes_cons hM hev hadj)).mp hsat⟩;
    · rintro ⟨x, hsat⟩;
      obtain ⟨e', hadj⟩ := read_adjoinTotal hM x ev;
      exact ⟨x, e', hadj, (ih (x :> v) e' (codes_cons hM hev hadj)).mpr hsat⟩;
  | 𝚷, s + 1, k, θ, hθ, v, ev, hev => by
    have ih := prenexSatisfied_quote_reading (Γ := 𝚺)
      (closure_cast (Nat.succ_add k s).symm hθ);
    rw [read_prenexSatisfied_pi_succ hM, quote_cast (Nat.succ_add k s).symm] at *;
    simp only [Polarity.quantItr_succ, Polarity.quant_pi, Semiformula.eval_all];
    constructor;
    · intro hsat x;
      obtain ⟨e', hadj⟩ := read_adjoinTotal hM x ev;
      exact (ih (x :> v) e' (codes_cons hM hev hadj)).mp (hsat x e' hadj);
    · intro hsat x e' hadj;
      exact (ih (x :> v) e' (codes_cons hM hev hadj)).mpr (hsat x);

end Readings

end FFL.FirstOrder.Arithmetic.Bootstrapping
