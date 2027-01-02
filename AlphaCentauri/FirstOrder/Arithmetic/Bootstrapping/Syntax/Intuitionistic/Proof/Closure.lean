module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Depth
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed

/-!
# Universal closures on codes of intuitionistic formulas

The elimination and the introduction of the block of universal quantifiers `qqAlls p n` for
predicates on codes closed under the rules for one quantifier, such as derivability.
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
lemma qqAlls_inj {p q k : V} : qqAlls p k = qqAlls q k ↔ p = q := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [ih]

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

@[simp, grind =]
lemma depthᵢ_qqAlls {p : V} (hp : IsUFormulaᵢ L p) (k : V) :
    depthᵢ L (qqAlls p k) = depthᵢ L p + k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [hp, ih, add_assoc]

@[grind =]
lemma shiftᵢ_qqAlls {p : V} (hp : IsUFormulaᵢ L p) (k : V) :
    shiftᵢ L (qqAlls p k) = qqAlls (shiftᵢ L p) k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [hp, ih]

@[simp, grind =]
lemma freeVariablesᵢ_qqAlls {p : V} (hp : IsUFormulaᵢ L p) (k : V) :
    freeVariablesᵢ L (qqAlls p k) = freeVariablesᵢ L p := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [hp, ih]

@[simp, grind =]
lemma qqAlls_qqAlls (p k j : V) : qqAlls (qqAlls p k) j = qqAlls p (k + j) := by
  induction j using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ j ih => simp [ih, ← add_assoc]

/-! ### Vectors of terms -/

private lemma adjoin_fvar_termShiftVec_fvarVec (m : V) :
    (^&0 : V) ∷ termShiftVec L m (fvarVec m) = fvarVec (m + 1) := by
  have h := isSemitermVec_fvarVec (L := L) m 0
  apply nth_ext' (m + 1) (by simp [h.termShiftVec.lh]) (by simp)
  intro i hi
  rw [nth_fvarVec _ i hi]
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp
  · have hi : i < m := by simpa using hi
    rw [nth_adjoin_succ, nth_termShiftVec h.isUTerm hi, nth_fvarVec _ i hi, termShift_fvar]

/-- A `𝚺ᴬ₁` set of formulas closed under generalization contains the universal closure of a formula
if it contains its instance at the free variables. -/
lemma qqAlls_of_fvarVec {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (hall : ∀ p, IsSemiformulaᵢ L 1 p → P (freeᵢ L p) → P (^∀ p)) {n q : V}
    (hq : IsSemiformulaᵢ L n q) (hsh : shiftᵢ L q = q) (h : P (substᵢ L (fvarVec n) q)) :
    P (qqAlls q n) := by
  have key : ∀ j ≤ n, P (substᵢ L (fvarVec (n - j)) (qqAlls q j)) := by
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
      have hv := isSemitermVec_fvarVec (L := L) (n - (j + 1)) 0
      have hv' : IsSemitermVec L (n - (j + 1) + 1) 1 (qVec L (fvarVec (n - (j + 1)))) := by
        simpa using hv.qVec
      rw [qqAlls_succ, substᵢ_all hr.isUFormulaᵢ]
      apply hall _ (hr.subst hv')
      rw [freeᵢ_substᵢ_qVec hr hv, shiftᵢ_qqAlls hq.isUFormulaᵢ, hsh,
        adjoin_fvar_termShiftVec_fvarVec, ← en]
      exact d
  have hf : IsSemiformulaᵢ L 0 (qqAlls q n) := IsSemiformulaᵢ.qqAlls (by simpa using hq)
  have := key n le_rfl
  rwa [Arithmetic.sub_self, fvarVec_zero, substᵢ_eq_self hf (by simp) (by simp)] at this

/-! ### Rules for universal closures -/

section

variable {s p w n : V} {P : V → Prop}

/-- A predicate closed under specialization holds at the instances of a universal closure. -/
lemma substᵢ_of_qqAlls (hP : 𝚺ᴬ₁-Predicate P)
    (H : ∀ p t, IsSemiformulaᵢ L 1 p → IsTerm L t → P (^∀ p) → P (substs1ᵢ L t p))
    (hp : IsSemiformulaᵢ L n p) (hw : IsSemitermVec L n 0 w) (h : P (qqAlls p n)) :
    P (substᵢ L w p) := by
  have key : ∀ j ≤ n, IsSemitermVec L j 0 (takeLast w j) ∧
      P (substᵢ L (takeLast w j) (qqAlls p (n - j))) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero =>
      intro _
      have hq : IsSemiformulaᵢ L 0 (qqAlls p n) := IsSemiformulaᵢ.qqAlls (by simpa using hp)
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
      have := H _ _ (hr.subst hq) ht d
      rwa [substs1ᵢ, substᵢ_substᵢ hr h₀ hq, termSubstVec_singleton_qVec hu, ← etake] at this
  have := (key n le_rfl).2
  rwa [← show len w = n from hw.lh, takeLast_len_self, hw.lh, Arithmetic.sub_self,
    qqAlls_zero] at this

end

variable {s p w n m : V}

lemma BoundedDerivableᵢ.of_qqAlls (hp : IsSemiformulaᵢ L n p) (hw : IsSemitermVec L n 0 w)
    (h : BoundedDerivableᵢ L m s (qqAlls p n)) : BoundedDerivableᵢ L m s (substᵢ L w p) :=
  substᵢ_of_qqAlls (by definability) (fun _ _ _ ht d ↦ d.specialize ht) hp hw h

namespace Derivableᵢ

lemma of_qqAlls (hp : IsSemiformulaᵢ L n p) (hw : IsSemitermVec L n 0 w)
    (h : Derivableᵢ L s (qqAlls p n)) : Derivableᵢ L s (substᵢ L w p) :=
  substᵢ_of_qqAlls (by definability) (fun _ _ _ ht d ↦ d.specialize ht) hp hw h

lemma qqAlls_of_fvarVec {q : V} (hq : IsSemiformulaᵢ L n q) (hsh : shiftᵢ L q = q)
    (hs : setShiftᵢ L s = s) (h : Derivableᵢ L s (substᵢ L (fvarVec n) q)) :
    Derivableᵢ L s (qqAlls q n) :=
  Bootstrapping.qqAlls_of_fvarVec (by definability)
    (fun _ hp d ↦ .allRight hp (by rwa [hs])) hq hsh h

end Derivableᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
