module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy

/-!
# Substitution and prenex decompositions of formula codes
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  {Γ Γ' : Polarity} {s s' : ℕ} {θ θ' : V} {a c k m n p q r t u v w : V}

open Arithmetic (qqNLT)

/-! ## Substitution -/

lemma IsUFormula.rel_cases (h : IsUFormula ℒₒᵣ (^rel k r v)) :
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ ^rel k r v = t ^= u) ∨
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ ^rel k r v = t ^< u) := by
  obtain ⟨hr, hv⟩ := IsUFormula.rel.mp h
  rcases Arithmetic.isRel_iff_LOR.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    obtain ⟨a, b, ha, hb, rfl⟩ := IsUTermVec.two_iff.mp hv
  · left; use a, b; exact ⟨ha, hb, rfl⟩
  · right; use a, b; exact ⟨ha, hb, rfl⟩

lemma IsUFormula.nrel_cases (h : IsUFormula ℒₒᵣ (^nrel k r v)) :
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ ^nrel k r v = t ^≠ u) ∨
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ ^nrel k r v = qqNLT t u) := by
  obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp h
  rcases Arithmetic.isRel_iff_LOR.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    obtain ⟨a, b, ha, hb, rfl⟩ := IsUTermVec.two_iff.mp hv
  · left; use a, b; exact ⟨ha, hb, rfl⟩
  · right; use a, b; exact ⟨ha, hb, rfl⟩

lemma IsSemiformula.of_qqBall (ht : IsUTerm ℒₒᵣ t)
    (h : IsSemiformula ℒₒᵣ n (qqBall (termBShift ℒₒᵣ t) p)) :
    IsSemiterm ℒₒᵣ n t ∧ IsSemiformula ℒₒᵣ (n + 1) p := by
  have h' : IsSemiterm ℒₒᵣ (n + 1) (termBShift ℒₒᵣ t) ∧ IsSemiformula ℒₒᵣ (n + 1) p := by
    simpa [qqBall, Arithmetic.qqNLT] using h
  exact ⟨h'.1.of_termBShift ht, h'.2⟩

lemma IsSemiformula.of_qqBex (ht : IsUTerm ℒₒᵣ t)
    (h : IsSemiformula ℒₒᵣ n (qqBex (termBShift ℒₒᵣ t) p)) :
    IsSemiterm ℒₒᵣ n t ∧ IsSemiformula ℒₒᵣ (n + 1) p := by
  have h' : IsSemiterm ℒₒᵣ (n + 1) (termBShift ℒₒᵣ t) ∧ IsSemiformula ℒₒᵣ (n + 1) p := by
    simpa [qqBex, Arithmetic.qqLT] using h
  exact ⟨h'.1.of_termBShift ht, h'.2⟩

section

variable (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u)
include ht hu

lemma subst_qqEQ : subst ℒₒᵣ w (t ^= u) = termSubst ℒₒᵣ w t ^= termSubst ℒₒᵣ w u := by
  simp [Arithmetic.qqEQ, ht, hu]

lemma subst_qqNEQ : subst ℒₒᵣ w (t ^≠ u) = termSubst ℒₒᵣ w t ^≠ termSubst ℒₒᵣ w u := by
  simp [Arithmetic.qqNEQ, ht, hu]

lemma subst_qqLT : subst ℒₒᵣ w (t ^< u) = termSubst ℒₒᵣ w t ^< termSubst ℒₒᵣ w u := by
  simp [Arithmetic.qqLT, ht, hu]

lemma subst_qqNLT :
    subst ℒₒᵣ w (qqNLT t u) = qqNLT (termSubst ℒₒᵣ w t) (termSubst ℒₒᵣ w u) := by
  simp [Arithmetic.qqNLT, ht, hu]

end

section

variable (hw : IsSemitermVec ℒₒᵣ n m w) (ht : IsSemiterm ℒₒᵣ n t)
  (hp : IsUFormula ℒₒᵣ p)
include hw ht hp

lemma subst_qqBall :
    subst ℒₒᵣ w (qqBall (termBShift ℒₒᵣ t) p) =
      qqBall (termBShift ℒₒᵣ (termSubst ℒₒᵣ w t)) (subst ℒₒᵣ (qVec ℒₒᵣ w) p) := by
  have hbt : IsUTerm ℒₒᵣ (termBShift ℒₒᵣ t) := ht.isUTerm.termBShift
  have hlt : IsUFormula ℒₒᵣ (qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by simp [Arithmetic.qqNLT, hbt]
  rw [qqBall, substs_all (by simp [hlt, hp]), substs_or hlt hp, subst_qqNLT (by simp) hbt,
    substs_qVec_bShift ht hw]
  simp [qVec, qqBall]

lemma subst_qqBex :
    subst ℒₒᵣ w (qqBex (termBShift ℒₒᵣ t) p) =
      qqBex (termBShift ℒₒᵣ (termSubst ℒₒᵣ w t)) (subst ℒₒᵣ (qVec ℒₒᵣ w) p) := by
  have hbt : IsUTerm ℒₒᵣ (termBShift ℒₒᵣ t) := ht.isUTerm.termBShift
  have hlt : IsUFormula ℒₒᵣ ((^#0 : V) ^< termBShift ℒₒᵣ t) := by simp [Arithmetic.qqLT, hbt]
  rw [qqBex, substs_ex (by simp [hlt, hp]), substs_and hlt hp, subst_qqLT (by simp) hbt,
    substs_qVec_bShift ht hw]
  simp [qVec, qqBex]

end

lemma IsBounded.subst (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsBounded p) : IsBounded (subst ℒₒᵣ w p) := by
  suffices ∀ p : V, IsBounded p → ∀ n m w, IsSemitermVec ℒₒᵣ n m w → IsSemiformula ℒₒᵣ n p →
      IsBounded (Bootstrapping.subst ℒₒᵣ w p) from this p h n m w hw hp
  apply IsBounded.induction 𝚷 (P := fun p ↦ ∀ n m w, IsSemitermVec ℒₒᵣ n m w →
    IsSemiformula ℒₒᵣ n p → IsBounded (Bootstrapping.subst ℒₒᵣ w p)) (by definability)
  · intro n m w _ _
    simp
  · intro n m w _ _
    simp
  · intro k r v n m w _ hp
    obtain ⟨hr, hv⟩ := IsUFormula.rel.mp hp.isUFormula
    simp [hr, hv]
  · intro k r v n m w _ hp
    obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp hp.isUFormula
    simp [hr, hv]
  · intro p q _ _ ihp ihq n m w hw hpq
    obtain ⟨hp, hq⟩ := IsSemiformula.and.mp hpq
    rw [substs_and hp.isUFormula hq.isUFormula]
    exact IsBounded.and_iff.mpr ⟨ihp n m w hw hp, ihq n m w hw hq⟩
  · intro p q _ _ ihp ihq n m w hw hpq
    obtain ⟨hp, hq⟩ := IsSemiformula.or.mp hpq
    rw [substs_or hp.isUFormula hq.isUFormula]
    exact IsBounded.or_iff.mpr ⟨ihp n m w hw hp, ihq n m w hw hq⟩
  · intro t q ht _ ih n m w hw hpq
    obtain ⟨ht', hq⟩ := hpq.of_qqBall ht
    rw [subst_qqBall hw ht' hq.isUFormula]
    exact IsBounded.ball (hw.termSubst ht').isUTerm (ih (n + 1) (m + 1) _ hw.qVec hq)
  · intro t q ht _ ih n m w hw hpq
    obtain ⟨ht', hq⟩ := hpq.of_qqBex ht
    rw [subst_qqBex hw ht' hq.isUFormula]
    exact IsBounded.bex (hw.termSubst ht').isUTerm (ih (n + 1) (m + 1) _ hw.qVec hq)

/-! ## Formulas of complexity zero -/

lemma IsUFormula.isBounded_of_formulaComplexity_eq_zero (hp : IsUFormula ℒₒᵣ p)
    (h : formulaComplexity ℒₒᵣ p = 0) : IsBounded p := by
  rcases hp.case with (⟨k, R, v, -, -, rfl⟩ | ⟨k, R, v, -, -, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩) <;>
    simp_all

lemma IsUFormula.cases_of_formulaComplexity_ne_zero (hp : IsUFormula ℒₒᵣ p)
    (h : formulaComplexity ℒₒᵣ p ≠ 0) :
    (∃ q r, IsUFormula ℒₒᵣ q ∧ IsUFormula ℒₒᵣ r ∧ p = q ^⋏ r) ∨
    (∃ q r, IsUFormula ℒₒᵣ q ∧ IsUFormula ℒₒᵣ r ∧ p = q ^⋎ r) ∨
    (∃ q, IsUFormula ℒₒᵣ q ∧ p = ^∀ q) ∨ (∃ q, IsUFormula ℒₒᵣ q ∧ p = ^∃ q) := by
  rcases hp.case with (⟨k, R, v, -, -, rfl⟩ | ⟨k, R, v, -, -, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩) <;>
    simp_all

/-! ## Prenex decompositions -/

@[simp]
lemma isUFormula_qqToPrenex : IsUFormula ℒₒᵣ (qqToPrenex Γ s θ) ↔ IsUFormula ℒₒᵣ θ := by
  induction s generalizing Γ <;> simp [*]

@[simp]
lemma isSemiformula_qqToPrenex :
    IsSemiformula ℒₒᵣ n (qqToPrenex Γ s θ) ↔ IsSemiformula ℒₒᵣ (n + s) θ := by
  induction s generalizing Γ n with
  | zero => simp
  | succ s ih => cases Γ <;> simp [ih, add_assoc, add_comm (1 : V)]

lemma neg_qqToPrenex (hθ : IsUFormula ℒₒᵣ θ) :
    neg ℒₒᵣ (qqToPrenex Γ s θ) = qqToPrenex Γ.alt s (neg ℒₒᵣ θ) := by
  induction s generalizing Γ with
  | zero => simp
  | succ s ih => simp [neg_qqQuant (isUFormula_qqToPrenex.mpr hθ), ih]

lemma subst_qqToPrenex (hθ : IsUFormula ℒₒᵣ θ) :
    subst ℒₒᵣ w (qqToPrenex Γ s θ) = qqToPrenex Γ s (subst ℒₒᵣ ((qVec ℒₒᵣ)^[s] w) θ) := by
  induction s generalizing Γ w with
  | zero => simp
  | succ s ih =>
    cases Γ <;> simp [isUFormula_qqToPrenex.mpr hθ, ih, Function.iterate_succ_apply]

lemma IsSemitermVec.iterate_qVec (hw : IsSemitermVec ℒₒᵣ n m w) (s : ℕ) :
    IsSemitermVec ℒₒᵣ (n + s) (m + s) ((Bootstrapping.qVec ℒₒᵣ)^[s] w) := by
  induction s generalizing n m w with
  | zero => simpa using hw
  | succ s ih =>
    simpa [Function.iterate_succ_apply, add_assoc, add_comm (1 : V)] using ih hw.qVec

lemma IsPrenexHierarchy.subst (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsPrenexHierarchy Γ s p) :
    IsPrenexHierarchy Γ s (subst ℒₒᵣ w p) := by
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  have hθs : IsSemiformula ℒₒᵣ (n + s) θ := isSemiformula_qqToPrenex.mp hp
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr
    ⟨_, subst_qqToPrenex hθs.isUFormula, hθ.subst (hw.iterate_qVec s) hθs⟩

lemma shift_qqToPrenex (hθ : IsUFormula ℒₒᵣ θ) :
    shift ℒₒᵣ (qqToPrenex Γ s θ) = qqToPrenex Γ s (shift ℒₒᵣ θ) := by
  induction s generalizing Γ with
  | zero => simp
  | succ s ih => cases Γ <;> simp [isUFormula_qqToPrenex.mpr hθ, ih]

lemma IsPrenexHierarchy.shift (hp : IsUFormula ℒₒᵣ p) (h : IsPrenexHierarchy Γ s p) :
    IsPrenexHierarchy Γ s (shift ℒₒᵣ p) := by
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp hp
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr ⟨_, shift_qqToPrenex hθ', hθ.shift hθ'⟩

/-- A `𝚺ᴬ₀` formula is of the form `qqToPrenex Γ s θ` only for `s ≤ 1`. -/
lemma le_one_of_isBounded_qqToPrenex (h : IsBounded (qqToPrenex Γ s θ)) : s ≤ 1 := by
  match s, h with
  | 0, _ => simp
  | 1, _ => simp
  | s + 2, h =>
    exfalso
    cases Γ
    · obtain ⟨_, _, -, -, he⟩ := IsBounded.of_ex h
      simp [qqAll, qqAnd] at he
    · obtain ⟨_, _, -, -, he⟩ := IsBounded.of_all h
      simp [qqExs, qqOr] at he

lemma qqToPrenex_eq_and (h : qqToPrenex Γ s θ = p ^⋏ q) : s = 0 := by
  rcases s with _ | s
  · rfl
  · cases Γ <;> simp [qqExs, qqAll, qqAnd] at h

lemma qqToPrenex_eq_or (h : qqToPrenex Γ s θ = p ^⋎ q) : s = 0 := by
  rcases s with _ | s
  · rfl
  · cases Γ <;> simp [qqExs, qqAll, qqOr] at h

/-! ## The `𝚺ᴬ₀` and prenex classes -/

private lemma eq_bvar_zero_and_exists_termBShift (hw : IsSemitermVec ℒₒᵣ n m w)
    (ha : IsSemiterm ℒₒᵣ (n + 1) a) (hc : IsSemiterm ℒₒᵣ (n + 1) c) (hu : IsUTerm ℒₒᵣ u)
    (h : termSubstVec ℒₒᵣ 2 (qVec ℒₒᵣ w) (?[a, c] : V) = ?[^#0, termBShift ℒₒᵣ u]) :
    a = ^#0 ∧ ∃ t, IsUTerm ℒₒᵣ t ∧ c = termBShift ℒₒᵣ t := by
  rw [termSubstVec_cons₂ ha.isUTerm hc.isUTerm] at h
  obtain ⟨h₁, h₂⟩ := (adjoin_inj _ _ _ _).mp h
  exact ⟨eq_bvar_zero_of_termSubst_qVec_eq hw ha h₁,
    exists_eq_termBShift_of_termSubst_qVec_eq hc hu ((adjoin_inj _ _ _ _).mp h₂).1⟩

lemma IsBounded.of_subst (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsBounded (Bootstrapping.subst ℒₒᵣ w p)) : IsBounded p := by
  apply IsSemiformula.pi1_structural_induction (P := fun n p ↦ ∀ m w, IsSemitermVec ℒₒᵣ n m w →
    IsBounded (Bootstrapping.subst ℒₒᵣ w p) → IsBounded p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp m w hw h
  · definability
  · simp
  · simp
  · simp
  · simp
  · intro n p q hp hq ihp ihq m w hw h
    rw [substs_and hp.isUFormula hq.isUFormula, IsBounded.and_iff] at h
    exact IsBounded.and_iff.mpr ⟨ihp m w hw h.1, ihq m w hw h.2⟩
  · intro n p q hp hq ihp ihq m w hw h
    rw [substs_or hp.isUFormula hq.isUFormula, IsBounded.or_iff] at h
    exact IsBounded.or_iff.mpr ⟨ihp m w hw h.1, ihq m w hw h.2⟩
  · intro n p hp ih m w hw h
    rw [substs_all hp.isUFormula] at h
    obtain ⟨_, q, ⟨u, hu, rfl⟩, hq, he⟩ := IsBounded.of_all h
    have hb := ih (m + 1) (qVec ℒₒᵣ w) hw.qVec (by simp [he, hq, Arithmetic.qqNLT])
    obtain ⟨p₁, p₂, rfl, h₁, -⟩ := exists_eq_or_of_subst_eq hp.isUFormula he
    obtain ⟨hp₁, -⟩ := IsSemiformula.or.mp hp
    obtain ⟨v, hv, rfl, hvv⟩ := exists_eq_nrel_of_subst_eq hp₁.isUFormula h₁
    obtain ⟨a, c, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha, hc⟩ : IsSemiterm ℒₒᵣ (n + 1) a ∧ IsSemiterm ℒₒᵣ (n + 1) c := by
      simpa using hp₁
    obtain ⟨rfl, t, ht, rfl⟩ := eq_bvar_zero_and_exists_termBShift hw ha hc hu hvv
    exact IsBounded.ball ht (IsBounded.or_iff.mp hb).2
  · intro n p hp ih m w hw h
    rw [substs_ex hp.isUFormula] at h
    obtain ⟨_, q, ⟨u, hu, rfl⟩, hq, he⟩ := IsBounded.of_ex h
    have hb := ih (m + 1) (qVec ℒₒᵣ w) hw.qVec (by simp [he, hq, Arithmetic.qqLT])
    obtain ⟨p₁, p₂, rfl, h₁, -⟩ := exists_eq_and_of_subst_eq hp.isUFormula he
    obtain ⟨hp₁, -⟩ := IsSemiformula.and.mp hp
    obtain ⟨v, hv, rfl, hvv⟩ := exists_eq_rel_of_subst_eq hp₁.isUFormula h₁
    obtain ⟨a, c, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha, hc⟩ : IsSemiterm ℒₒᵣ (n + 1) a ∧ IsSemiterm ℒₒᵣ (n + 1) c := by
      simpa using hp₁
    obtain ⟨rfl, t, ht, rfl⟩ := eq_bvar_zero_and_exists_termBShift hw ha hc hu hvv
    exact IsBounded.bex ht (IsBounded.and_iff.mp hb).2

lemma IsPrenexHierarchy.of_subst
    (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n p)
    (h : IsPrenexHierarchy Γ s (Bootstrapping.subst ℒₒᵣ w p)) : IsPrenexHierarchy Γ s p := by
  induction s generalizing Γ n m w p with
  | zero => exact IsBounded.of_subst hw hp h
  | succ s ih =>
    obtain ⟨q, hq, hqs⟩ := h
    cases Γ
    · obtain ⟨p₁, rfl, hp₁⟩ := exists_eq_exs_of_subst_eq hp.isUFormula hq
      use p₁
      exact ⟨rfl, ih hw.qVec (IsSemiformula.exs.mp hp) (hp₁ ▸ hqs)⟩
    · obtain ⟨p₁, rfl, hp₁⟩ := exists_eq_all_of_subst_eq hp.isUFormula hq
      use p₁
      exact ⟨rfl, ih hw.qVec (IsSemiformula.all.mp hp) (hp₁ ▸ hqs)⟩

/-! ## Prenex `𝚺` classes with an internal index -/

namespace SigmaPrenexUnwind

noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y p. y = p”
  succ := .mkSigma “y ih i p. ∃ b, !sndIdxDef b ih ∧ !(negGraph ℒₒᵣ) y b”

noncomputable def construction : PR.Construction V blueprint where
  zero := fun x ↦ x 0
  succ := fun _ _ ih ↦ neg ℒₒᵣ (sndIdx ih)
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, neg.defined.iff]

end SigmaPrenexUnwind

@[simp]
lemma sndIdx_qqExs (p : V) : sndIdx (^∃ p) = p := by simp [qqExs, sndIdx]

@[simp]
lemma sndIdx_qqAll (p : V) : sndIdx (^∀ p) = p := by simp [qqAll, sndIdx]

@[simp]
lemma sndIdx_qqAnd (p q : V) : sndIdx (p ^⋏ q) = ⟪p, q⟫ := by simp [qqAnd, sndIdx]

@[simp]
lemma sndIdx_qqOr (p q : V) : sndIdx (p ^⋎ q) = ⟪p, q⟫ := by simp [qqOr, sndIdx]

/-- `p` with `i` leading quantifiers removed, the body being negated after each removal. -/
noncomputable def sigmaPrenexUnwind (p i : V) : V := SigmaPrenexUnwind.construction.result ![p] i

@[simp]
lemma sigmaPrenexUnwind_zero (p : V) : sigmaPrenexUnwind p 0 = p := by
  simp [sigmaPrenexUnwind, SigmaPrenexUnwind.construction]

lemma sigmaPrenexUnwind_succ (p i : V) :
    sigmaPrenexUnwind p (i + 1) = neg ℒₒᵣ (sndIdx (sigmaPrenexUnwind p i)) := by
  simp [sigmaPrenexUnwind, SigmaPrenexUnwind.construction]

noncomputable def _root_.FFL.FirstOrder.Arithmetic.sigmaPrenexUnwindDef : 𝚺ᴬ₁.Semisentence 3 :=
  SigmaPrenexUnwind.blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance sigmaPrenexUnwind.defined :
    𝚺ᴬ₁-Function₂ (sigmaPrenexUnwind : V → V → V) via sigmaPrenexUnwindDef := .mk fun v ↦ by
  simp [SigmaPrenexUnwind.construction.result_defined_iff, sigmaPrenexUnwindDef]; rfl

instance sigmaPrenexUnwind.definable : 𝚺ᴬ₁-Function₂ (sigmaPrenexUnwind : V → V → V) :=
  sigmaPrenexUnwind.defined.to_definable

lemma sigmaPrenexUnwind_succ' (p i : V) :
    sigmaPrenexUnwind p (i + 1) = sigmaPrenexUnwind (neg ℒₒᵣ (sndIdx p)) i := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using sigmaPrenexUnwind_succ p 0
  case succ i ih => rw [sigmaPrenexUnwind_succ, ih, ← sigmaPrenexUnwind_succ]

/-- `p` is a prenex `𝚺ᴬ_[k]` formula with strictly alternating unbounded quantifiers, for an
index `k` of the model. -/
def IsSigmaPrenex (k p : V) : Prop :=
  (∀ i < k, ∃ q < sigmaPrenexUnwind p i, sigmaPrenexUnwind p i = ^∃ q) ∧
    IsBounded (sigmaPrenexUnwind p k)

instance IsSigmaPrenex.definable : 𝚫ᴬ₁-Relation (IsSigmaPrenex : V → V → Prop) := by
  unfold IsSigmaPrenex
  definability

@[simp]
lemma isSigmaPrenex_zero_iff : IsSigmaPrenex 0 p ↔ IsBounded p := by simp [IsSigmaPrenex]

lemma isSigmaPrenex_succ_iff :
    IsSigmaPrenex (k + 1) p ↔ ∃ q, p = ^∃ q ∧ IsSigmaPrenex k (neg ℒₒᵣ q) := by
  constructor
  · rintro ⟨h, hb⟩
    obtain ⟨q, -, hq⟩ := h 0 (by simp)
    simp only [sigmaPrenexUnwind_zero] at hq
    subst hq
    use q
    simp only [true_and, IsSigmaPrenex]
    constructor
    · intro i hi
      simpa [sigmaPrenexUnwind_succ'] using h (i + 1) (by simpa using hi)
    · simpa [sigmaPrenexUnwind_succ'] using hb
  · rintro ⟨q, rfl, h, hb⟩
    constructor
    · intro i hi
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simp
      · simpa [sigmaPrenexUnwind_succ'] using h i (by simpa using hi)
    · simpa [sigmaPrenexUnwind_succ'] using hb

lemma isSigmaPrenex_natCast_iff {k : ℕ} (hp : IsUFormula ℒₒᵣ p) :
    IsSigmaPrenex (k : V) p ↔ IsPrenexHierarchy 𝚺 k p := by
  induction k generalizing p with
  | zero => simp [IsPrenexHierarchy]
  | succ k ih =>
    rw [Nat.cast_succ, isSigmaPrenex_succ_iff]
    constructor
    · rintro ⟨q, rfl, h⟩
      have hq : IsUFormula ℒₒᵣ q := by simpa using hp
      use q
      simpa [hq] using ((ih hq.neg).mp h).neg hq.neg
    · rintro ⟨q, rfl, h⟩
      have hq : IsUFormula ℒₒᵣ q := by simpa using hp
      use q
      simpa using (ih hq.neg).mpr (h.neg hq)

lemma IsSigmaPrenex.subst {k p n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsSigmaPrenex k p) : IsSigmaPrenex k (subst ℒₒᵣ w p) := by
  induction k using ISigma1.pi1_succ_induction generalizing p n m w
  · definability
  case zero => simpa using IsBounded.subst hw hp (by simpa using h)
  case succ k ih =>
    obtain ⟨q, rfl, hq⟩ := isSigmaPrenex_succ_iff.mp h
    have hq' : IsSemiformula ℒₒᵣ (n + 1) q := by simpa using hp
    rw [substs_ex hq'.isUFormula]
    apply isSigmaPrenex_succ_iff.mpr
    use Bootstrapping.subst ℒₒᵣ (qVec ℒₒᵣ w) q, rfl
    rw [← substs_neg hq' hw.qVec]
    exact ih hw.qVec hq'.neg hq

end Bootstrapping
end FFL.FirstOrder.Arithmetic
