module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed

/-!
# Universal closures in coded derivations of `LJ`

The elimination and the introduction of the block of universal quantifiers `qqAlls p n` in coded
derivations.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.FirstOrder.Arithmetic
open PeanoMinus ISigma0 ISigma1

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Codes of universal closures -/

@[simp, grind =]
lemma isUFormulaᵢ_qqAlls {p k : V} : IsUFormulaᵢ L (qqAlls p k) ↔ IsUFormulaᵢ L p := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [ih]

@[grind =]
lemma bvᵢ_qqAlls {p k : V} (hp : IsUFormulaᵢ L p) : bvᵢ L (qqAlls p k) = bvᵢ L p - k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => rw [qqAlls_succ, bvᵢ_all (isUFormulaᵢ_qqAlls.mpr hp), ih, Arithmetic.sub_sub]

@[grind .]
lemma IsSemiformulaᵢ.qqAlls {n k p : V} (h : IsSemiformulaᵢ L (n + k) p) :
    IsSemiformulaᵢ L n (Bootstrapping.qqAlls p k) :=
  ⟨isUFormulaᵢ_qqAlls.mpr h.isUFormulaᵢ, by
    rw [bvᵢ_qqAlls h.isUFormulaᵢ]
    exact tsub_le_iff_right.mpr h.bv_le⟩

@[grind =]
lemma shiftᵢ_qqAlls {p : V} (hp : IsUFormulaᵢ L p) (k : V) :
    shiftᵢ L (qqAlls p k) = qqAlls (shiftᵢ L p) k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [hp, ih]

/-! ### Vectors of terms -/

@[simp, grind .]
lemma isSemitermVec_fvarVec (k : V) : IsSemitermVec L k 0 (fvarVec k) :=
  IsSemitermVec.iff.mpr ⟨by simp, fun i hi ↦ by simp [nth_fvarVec k i hi]⟩

/-- Instantiating the outermost bound variable with a closed term `t` after a substitution of
closed terms. -/
lemma termSubstVec_singleton_qVec {k u : V} (hu : IsSemitermVec L k 0 u) (t : V) :
    termSubstVec L (k + 1) ?[t] (qVec L u) = t ∷ u := by
  have hq : IsSemitermVec L (k + 1) (0 + 1) (qVec L u) := hu.qVec
  apply nth_ext' (k + 1) (by rw [len_termSubstVec hq.isUTerm]) (by simp [hu.lh])
  intro i hi
  rw [nth_termSubstVec hq.isUTerm hi]
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp [qVec]
  · have hi : i < k := by simpa using hi
    simp only [qVec, nth_adjoin_succ]
    rw [nth_termBShiftVec (by simpa [hu.lh] using hu.isUTerm) (by simp [hu.lh, hi]),
      substs_cons_bShift (hu.nth hi), substs_nil (hu.nth hi)]

private lemma adjoin_fvar_termShiftVec_fvarVec (m : V) :
    (^&0 : V) ∷ termShiftVec L m (fvarVec m) = fvarVec (m + 1) := by
  have h := isSemitermVec_fvarVec (L := L) m
  apply nth_ext' (m + 1) (by simp [h.termShiftVec.lh]) (by simp)
  intro i hi
  rw [nth_fvarVec _ i hi]
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp
  · have hi : i < m := by simpa using hi
    rw [nth_adjoin_succ, nth_termShiftVec h.isUTerm hi, nth_fvarVec _ i hi, termShift_fvar]

/-- `free` after a substitution of closed terms under a quantifier. -/
lemma freeᵢ_substᵢ_qVec {n w p : V} (hp : IsSemiformulaᵢ L (n + 1) p)
    (hw : IsSemitermVec L n 0 w) :
    freeᵢ L (substᵢ L (qVec L w) p) =
      substᵢ L (^&0 ∷ termShiftVec L n w) (shiftᵢ L p) := by
  have hw' : IsSemitermVec L n 0 (termShiftVec L n w) := hw.termShiftVec
  have h₀ : IsSemitermVec L 1 0 (?[^&0] : V) := by simp
  have hq : IsSemitermVec L (n + 1) 1 (qVec L (termShiftVec L n w)) := by
    simpa using hw'.qVec
  rw [freeᵢ, substs1ᵢ, shiftᵢ_substᵢ hp hw.qVec, termShift_qVec hw,
    substᵢ_substᵢ hp.shift h₀ hq, termSubstVec_singleton_qVec hw']

/-! ### Rules for universal closures -/

namespace Derivableᵢ

variable {s p w n : V}

lemma of_qqAlls (hp : IsSemiformulaᵢ L n p) (hw : IsSemitermVec L n 0 w)
    (h : Derivableᵢ L s (qqAlls p n)) : Derivableᵢ L s (substᵢ L w p) := by
  have key : ∀ j ≤ n, IsSemitermVec L j 0 (takeLast w j) ∧
      Derivableᵢ L s (substᵢ L (takeLast w j) (qqAlls p (n - j))) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero =>
      intro _
      have hq : IsSemiformulaᵢ L 0 (qqAlls p n) := h.isFormulaᵢ
      have e : substᵢ L 0 (qqAlls p n) = qqAlls p n := substᵢ_eq_self hq (by simp) (by simp)
      simpa [e] using h
    | succ j ih =>
      intro hj
      obtain ⟨hu, d⟩ := ih (le_trans le_self_add hj)
      have hjn : j < n := succ_le_iff_lt.mp hj
      have hlen : len w = n := hw.lh
      have ht : IsTerm L w.[n - (j + 1)] := hw.nth (tsub_lt_iff_left hj |>.mpr (by simp))
      have etake : takeLast w (j + 1) = w.[n - (j + 1)] ∷ takeLast w j := by
        rw [takeLast_succ_of_lt (by rw [hlen]; exact hjn), hlen]
      have hr : IsSemiformulaᵢ L (j + 1) (qqAlls p (n - (j + 1))) := by
        apply IsSemiformulaᵢ.qqAlls
        rwa [add_tsub_cancel_of_le hj]
      have en : n - j = n - (j + 1) + 1 := by
        rw [← Arithmetic.sub_sub, sub_add_self_of_le]
        exact pos_iff_one_le.mp (pos_sub_iff_lt.mpr hjn)
      have hu' : IsSemitermVec L (j + 1) 0 (takeLast w (j + 1)) := by
        rw [etake]
        exact hu.adjoin ht
      use hu'
      rw [en, qqAlls_succ, substᵢ_all hr.isUFormulaᵢ] at d
      have hq : IsSemitermVec L (j + 1) 1 (qVec L (takeLast w j)) := by simpa using hu.qVec
      have h₀ : IsSemitermVec L 1 0 (?[w.[n - (j + 1)]] : V) := by simp [ht]
      have := d.specialize ht
      rwa [substs1ᵢ, substᵢ_substᵢ hr h₀ hq, termSubstVec_singleton_qVec hu, ← etake] at this
  have := (key n le_rfl).2
  rwa [← show len w = n from hw.lh, takeLast_len_self, hw.lh, Arithmetic.sub_self,
    qqAlls_zero] at this

lemma qqAlls_of_fvarVec {q : V} (hq : IsSemiformulaᵢ L n q) (hsh : shiftᵢ L q = q)
    (hs : setShiftᵢ L s = s) (h : Derivableᵢ L s (substᵢ L (fvarVec n) q)) :
    Derivableᵢ L s (qqAlls q n) := by
  have key : ∀ j ≤ n, Derivableᵢ L s (substᵢ L (fvarVec (n - j)) (qqAlls q j)) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero =>
      intro _
      simpa using h
    | succ j ih =>
      intro hj
      have d := ih (le_trans le_self_add hj)
      have hjn : j < n := succ_le_iff_lt.mp hj
      have en : n - j = n - (j + 1) + 1 := by
        rw [← Arithmetic.sub_sub, sub_add_self_of_le]
        exact pos_iff_one_le.mp (pos_sub_iff_lt.mpr hjn)
      have hr : IsSemiformulaᵢ L (n - (j + 1) + 1) (qqAlls q j) := by
        apply IsSemiformulaᵢ.qqAlls
        rwa [← en, sub_add_self_of_le hjn.le]
      have hv := isSemitermVec_fvarVec (L := L) (n - (j + 1))
      have hv' : IsSemitermVec L (n - (j + 1) + 1) 1 (qVec L (fvarVec (n - (j + 1)))) := by
        simpa using hv.qVec
      rw [qqAlls_succ, substᵢ_all hr.isUFormulaᵢ]
      apply allRight (hr.subst hv')
      rw [hs, freeᵢ_substᵢ_qVec hr hv, shiftᵢ_qqAlls hq.isUFormulaᵢ, hsh,
        adjoin_fvar_termShiftVec_fvarVec, ← en]
      exact d
  have hf : IsSemiformulaᵢ L 0 (qqAlls q n) := IsSemiformulaᵢ.qqAlls (by simpa using hq)
  have := key n le_rfl
  rwa [Arithmetic.sub_self, fvarVec_zero, substᵢ_eq_self hf (by simp) (by simp)] at this

end Derivableᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
