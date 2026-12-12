module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.FvSubst
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.RankedDerivation
/-!
# Free-variable substitution on internal derivations
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping

open PeanoMinus ISigma0 ISigma1 InternalMeasures

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁]

section eqShift

variable {u w : V}

/-- A substitution vector reaching past `u` and sending `^&x` to `^&(x + 1)` below `u` acts on
the terms coded by a number at most `u` as the shift of free variables. -/
lemma termFvSubst_eq_termShift (hu : u < len w) (hw : ∀ x < u, w.[x] = ^&(x + 1))
    {n t : V} (ht : IsSemiterm L n t) (h : t ≤ u) : termFvSubst L w t = termShift L t := by
  revert h
  apply IsSemiterm.induction 𝚷
    (P := fun t ↦ t ≤ u → termFvSubst L w t = termShift L t) ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _ _; simp
  · intro x hx
    have hxu : x < u := lt_of_lt_of_le (by simp) hx
    rw [termFvSubst_fvar, ite_eq_left (lt_trans hxu hu), hw x hxu, termShift_fvar]
  · intro k f v hf hv ih hle
    rw [termFvSubst_func hf hv.isUTerm, termShift_func hf hv.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm]) fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hv.isUTerm hi, nth_termShiftVec hv.isUTerm hi]
    exact ih i hi
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hv.lh]; exact hi)) hle)

/-- A substitution vector reaching past `u` and sending `^&x` to `^&(x + 1)` below `u` acts on
the formulas coded by a number at most `u` as the shift of free variables. -/
lemma fvSubst_eq_shift (hu : u < len w) (hw : ∀ x < u, w.[x] = ^&(x + 1))
    {n p : V} (hp : IsSemiformula L n p) (h : p ≤ u) : fvSubst L w p = shift L p := by
  revert h
  apply IsSemiformula.pi1_structural_induction
    (P := fun _ p ↦ p ≤ u → fvSubst L w p = shift L p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hR hv hle
    rw [fvSubst_rel hR hv.isUTerm, shift_rel hR hv.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm]) fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hv.isUTerm hi, nth_termShiftVec hv.isUTerm hi]
    exact termFvSubst_eq_termShift hu hw (hv.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hv.lh]; exact hi)) hle)
  · intro n k R v hR hv hle
    rw [fvSubst_nrel hR hv.isUTerm, shift_nrel hR hv.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm]) fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hv.isUTerm hi, nth_termShiftVec hv.isUTerm hi]
    exact termFvSubst_eq_termShift hu hw (hv.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hv.lh]; exact hi)) hle)
  · intro n _; simp
  · intro n _; simp
  · intro n p q hp hq ihp ihq hle
    rw [fvSubst_and hp.isUFormula hq.isUFormula, shift_and hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p q hp hq ihp ihq hle
    rw [fvSubst_or hp.isUFormula hq.isUFormula, shift_or hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    rw [fvSubst_all hp.isUFormula, shift_all hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    rw [fvSubst_exs hp.isUFormula, shift_exs hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

/-- A substitution vector reaching past `u` and sending `^&x` to `^&(x + 1)` below `u` acts on
a coded formula set bounded by `u` as `setShift`. -/
lemma fvSubstImage_eq_setShift (hu : u < len w) (hw : ∀ x < u, w.[x] = ^&(x + 1))
    {s : V} (hs : IsFormulaSet L s) (h : s ≤ u) :
    fvSubstImage (L := L) w s = setShift L s := by
  apply mem_ext
  intro x
  rw [mem_fvSubstImage_iff, mem_setShift_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, fvSubst_eq_shift hu hw (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq,
      (fvSubst_eq_shift hu hw (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)).symm⟩

end eqShift

section shiftComp

variable {u w v : V}

/-- If `v` sends `^&x` to the image of `^&(x + 1)` under `w` for every `x < u`, then substituting
by `w` after the shift of free variables is substituting by `v`, on the terms coded by a number
at most `u`. -/
lemma termFvSubst_termShift (hv : ∀ x < u, x < len v ∧ v.[x] = termFvSubst L w ^&(x + 1))
    {n t : V} (ht : IsSemiterm L n t) (h : t ≤ u) :
    termFvSubst L w (termShift L t) = termFvSubst L v t := by
  revert h
  apply IsSemiterm.induction 𝚷
    (P := fun t ↦ t ≤ u → termFvSubst L w (termShift L t) = termFvSubst L v t) ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _ _; simp
  · intro x hx
    have hxu : x < u := lt_of_lt_of_le (by simp) hx
    rw [termShift_fvar, termFvSubst_fvar v, ite_eq_left (hv x hxu).1, (hv x hxu).2]
  · intro k f ts hf hts ih hle
    rw [termShift_func hf hts.isUTerm, termFvSubst_func hf hts.termShiftVec.isUTerm,
      termFvSubst_func hf hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.termShiftVec.isUTerm hi, nth_termShiftVec hts.isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi]
    exact ih i hi
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)

/-- If `v` sends `^&x` to the image of `^&(x + 1)` under `w` for every `x < u`, then substituting
by `w` after the shift of free variables is substituting by `v`, on the formulas coded by a number
at most `u`. -/
lemma fvSubst_shift (hv : ∀ x < u, x < len v ∧ v.[x] = termFvSubst L w ^&(x + 1))
    {n p : V} (hp : IsSemiformula L n p) (h : p ≤ u) :
    fvSubst L w (shift L p) = fvSubst L v p := by
  revert h
  apply IsSemiformula.pi1_structural_induction
    (P := fun _ p ↦ p ≤ u → fvSubst L w (shift L p) = fvSubst L v p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R ts hR hts hle
    rw [shift_rel hR hts.isUTerm, fvSubst_rel hR hts.termShiftVec.isUTerm,
      fvSubst_rel hR hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.termShiftVec.isUTerm hi, nth_termShiftVec hts.isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_termShift hv (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n k R ts hR hts hle
    rw [shift_nrel hR hts.isUTerm, fvSubst_nrel hR hts.termShiftVec.isUTerm,
      fvSubst_nrel hR hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.termShiftVec.isUTerm hi, nth_termShiftVec hts.isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_termShift hv (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n _; simp
  · intro n _; simp
  · intro n p q hp hq ihp ihq hle
    rw [shift_and hp.isUFormula hq.isUFormula,
      fvSubst_and hp.shift.isUFormula hq.shift.isUFormula, fvSubst_and hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p q hp hq ihp ihq hle
    rw [shift_or hp.isUFormula hq.isUFormula,
      fvSubst_or hp.shift.isUFormula hq.shift.isUFormula, fvSubst_or hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    rw [shift_all hp.isUFormula, fvSubst_all hp.shift.isUFormula, fvSubst_all hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    rw [shift_exs hp.isUFormula, fvSubst_exs hp.shift.isUFormula, fvSubst_exs hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

/-- If `v` sends `^&x` to the image of `^&(x + 1)` under `w` for every `x < u`, then the image
under `w` of the shift of a coded formula set bounded by `u` is its image under `v`. -/
lemma fvSubstImage_setShift (hv : ∀ x < u, x < len v ∧ v.[x] = termFvSubst L w ^&(x + 1))
    {s : V} (hs : IsFormulaSet L s) (h : s ≤ u) :
    fvSubstImage (L := L) w (setShift L s) = fvSubstImage (L := L) v s := by
  apply mem_ext
  intro x
  simp only [mem_fvSubstImage_iff, mem_setShift_iff]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, fvSubst_shift hv (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩,
      (fvSubst_shift hv (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)).symm⟩

/-- A substitution vector sending `^&x` to itself for every `x < u` fixes the terms coded by a
number at most `u`. -/
lemma termFvSubst_eq_self (hv : ∀ x < u, x < len v ∧ v.[x] = ^&x)
    {n t : V} (ht : IsSemiterm L n t) (h : t ≤ u) : termFvSubst L v t = t := by
  revert h
  apply IsSemiterm.induction 𝚷 (P := fun t ↦ t ≤ u → termFvSubst L v t = t) ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _ _; simp
  · intro x hx
    have hxu : x < u := lt_of_lt_of_le (by simp) hx
    rw [termFvSubst_fvar, ite_eq_left (hv x hxu).1, (hv x hxu).2]
  · intro k f ts hf hts ih hle
    rw [termFvSubst_func hf hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.isUTerm hi]
    exact ih i hi
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)

/-- A substitution vector sending `^&x` to itself for every `x < u` fixes the formulas coded by a
number at most `u`. -/
lemma fvSubst_eq_self (hv : ∀ x < u, x < len v ∧ v.[x] = ^&x)
    {n p : V} (hp : IsSemiformula L n p) (h : p ≤ u) : fvSubst L v p = p := by
  revert h
  apply IsSemiformula.pi1_structural_induction (P := fun _ p ↦ p ≤ u → fvSubst L v p = p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R ts hR hts hle
    rw [fvSubst_rel hR hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_eq_self hv (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n k R ts hR hts hle
    rw [fvSubst_nrel hR hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_eq_self hv (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n _; simp
  · intro n _; simp
  · intro n p q hp hq ihp ihq hle
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p q hp hq ihp ihq hle
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    rw [fvSubst_all hp.isUFormula, ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    rw [fvSubst_exs hp.isUFormula, ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

/-- A substitution vector sending `^&x` to itself for every `x < u` fixes a coded formula set
bounded by `u`. -/
lemma fvSubstImage_eq_self (hv : ∀ x < u, x < len v ∧ v.[x] = ^&x)
    {s : V} (hs : IsFormulaSet L s) (h : s ≤ u) : fvSubstImage (L := L) v s = s := by
  apply mem_ext
  intro x
  have key : ∀ q ∈ s, fvSubst L v q = q := fun q hq ↦
    fvSubst_eq_self hv (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)
  grind [mem_fvSubstImage_iff]

/-- If `v` sends the entry of `w` at `x` back to `^&x` for every `x < u`, then substituting by `w`
and then by `v` fixes the terms coded by a number at most `u`. -/
lemma termFvSubst_termFvSubst_eq_self (hw : IsSemitermVec L (len w) 0 w)
    (h : ∀ x < u, x < len w ∧ termFvSubst L v w.[x] = ^&x)
    {n t : V} (ht : IsSemiterm L n t) (htu : t ≤ u) :
    termFvSubst L v (termFvSubst L w t) = t := by
  revert htu
  apply IsSemiterm.induction 𝚷
    (P := fun t ↦ t ≤ u → termFvSubst L v (termFvSubst L w t) = t) ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _ _; simp
  · intro x hx
    have hxu : x < u := lt_of_lt_of_le (by simp) hx
    rw [termFvSubst_fvar w, ite_eq_left (h x hxu).1, (h x hxu).2]
  · intro k f ts hf hts ih hle
    have hts' : IsUTermVec L k (termFvSubstVec L k w ts) :=
      hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [termFvSubst_func hf hts.isUTerm, termFvSubst_func hf hts']
    refine congrArg _ (nth_ext' k (by simp [hts']) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact ih i hi
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)

/-- If `v` sends the entry of `w` at `x` back to `^&x` for every `x < u`, then substituting by `w`
and then by `v` fixes the formulas coded by a number at most `u`. -/
lemma fvSubst_fvSubst_eq_self (hw : IsSemitermVec L (len w) 0 w)
    (h : ∀ x < u, x < len w ∧ termFvSubst L v w.[x] = ^&x)
    {n p : V} (hp : IsSemiformula L n p) (hpu : p ≤ u) :
    fvSubst L v (fvSubst L w p) = p := by
  revert hpu
  apply IsSemiformula.pi1_structural_induction
    (P := fun _ p ↦ p ≤ u → fvSubst L v (fvSubst L w p) = p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R ts hR hts hle
    have hts' : IsUTermVec L k (termFvSubstVec L k w ts) :=
      hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_rel hR hts.isUTerm, fvSubst_rel hR hts']
    refine congrArg _ (nth_ext' k (by simp [hts']) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_termFvSubst_eq_self hw h (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n k R ts hR hts hle
    have hts' : IsUTermVec L k (termFvSubstVec L k w ts) :=
      hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_nrel hR hts.isUTerm, fvSubst_nrel hR hts']
    refine congrArg _ (nth_ext' k (by simp [hts']) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_termFvSubst_eq_self hw h (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n _; simp
  · intro n _; simp
  · intro n p q hp hq ihp ihq hle
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      fvSubst_and (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p q hp hq ihp ihq hle
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      fvSubst_or (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    rw [fvSubst_all hp.isUFormula, fvSubst_all (hp.fvSubst (hw.weaken (by simp))).isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    rw [fvSubst_exs hp.isUFormula, fvSubst_exs (hp.fvSubst (hw.weaken (by simp))).isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

/-- If `v` sends the entry of `w` at `x` back to `^&x` for every `x < u`, then the image under `v`
of the image under `w` of a coded formula set bounded by `u` is the set itself. -/
lemma fvSubstImage_fvSubstImage_eq_self (hw : IsSemitermVec L (len w) 0 w)
    (h : ∀ x < u, x < len w ∧ termFvSubst L v w.[x] = ^&x)
    {s : V} (hs : IsFormulaSet L s) (hsu : s ≤ u) :
    fvSubstImage (L := L) v (fvSubstImage (L := L) w s) = s := by
  apply mem_ext
  intro x
  have key : ∀ q ∈ s, fvSubst L v (fvSubst L w q) = q := fun q hq ↦
    fvSubst_fvSubst_eq_self hw h (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) hsu)
  grind [mem_fvSubstImage_iff]

end shiftComp

section congr

variable {n r t u w w' : V}

/-- Substituting by `w'` agrees with substituting by `w` on a term coded by a number at most `u`
whose substitution by `w` is closed, if it does so at each `^&x` with `x < u` sent by `w` to a
closed term. -/
lemma termFvSubst_eq_of_termShift_eq (hw : IsUTermVec L (len w) w)
    (h : ∀ x < u, termShift L (termFvSubst L w ^&x) = termFvSubst L w ^&x →
      termFvSubst L w' ^&x = termFvSubst L w ^&x)
    {n t : V} (ht : IsSemiterm L n t) (htu : t ≤ u)
    (hc : termShift L (termFvSubst L w t) = termFvSubst L w t) :
    termFvSubst L w' t = termFvSubst L w t := by
  revert htu hc
  apply IsSemiterm.induction 𝚷 (P := fun t ↦ t ≤ u →
      termShift L (termFvSubst L w t) = termFvSubst L w t → termFvSubst L w' t = termFvSubst L w t)
    ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _ _
    simp
  · intro x hx hc
    exact h x (lt_of_lt_of_le (by simp) hx) hc
  · intro k f ts hf hts ih hle hc
    have hts' := hw.termFvSubstVec hts.isUTerm
    rw [termFvSubst_func hf hts.isUTerm, termShift_func hf hts'] at hc
    have h' := (qqFunc_inj.mp hc).2.2
    rw [termFvSubst_func hf hts.isUTerm, termFvSubst_func hf hts.isUTerm]
    apply congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi, nth_termFvSubstVec hts.isUTerm hi]
    apply ih i hi (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)
    simpa [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi] using congrArg (·.[i]) h'

/-- Substituting by `w'` agrees with substituting by `w` on a formula coded by a number at most `u`
whose substitution by `w` has no free variables, if it does so at each `^&x` with `x < u` sent by
`w` to a closed term. -/
lemma fvSubst_eq_of_shift_eq (hw : IsSemitermVec L (len w) 0 w)
    (h : ∀ x < u, termShift L (termFvSubst L w ^&x) = termFvSubst L w ^&x →
      termFvSubst L w' ^&x = termFvSubst L w ^&x)
    {n p : V} (hp : IsSemiformula L n p) (hpu : p ≤ u)
    (hc : shift L (fvSubst L w p) = fvSubst L w p) : fvSubst L w' p = fvSubst L w p := by
  revert hpu hc
  apply IsSemiformula.pi1_structural_induction (P := fun _ p ↦ p ≤ u →
      shift L (fvSubst L w p) = fvSubst L w p → fvSubst L w' p = fvSubst L w p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R ts hR hts hle hc
    have hts' := hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_rel hR hts.isUTerm, shift_rel hR hts'] at hc
    have h' := (qqRel_inj _ _ _ _ _ _).mp hc |>.2.2
    rw [fvSubst_rel hR hts.isUTerm, fvSubst_rel hR hts.isUTerm]
    apply congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi, nth_termFvSubstVec hts.isUTerm hi]
    apply termFvSubst_eq_of_termShift_eq hw.isUTerm h (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
    simpa [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi] using congrArg (·.[i]) h'
  · intro n k R ts hR hts hle hc
    have hts' := hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_nrel hR hts.isUTerm, shift_nrel hR hts'] at hc
    have h' := (qqNRel_inj _ _ _ _ _ _).mp hc |>.2.2
    rw [fvSubst_nrel hR hts.isUTerm, fvSubst_nrel hR hts.isUTerm]
    apply congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi, nth_termFvSubstVec hts.isUTerm hi]
    apply termFvSubst_eq_of_termShift_eq hw.isUTerm h (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
    simpa [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi] using congrArg (·.[i]) h'
  · intro n _ _
    simp
  · intro n _ _
    simp
  · intro n p q hp hq ihp ihq hle hc
    have hw' := hw.weaken (zero_le (a := n))
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      shift_and (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula] at hc
    obtain ⟨h₁, h₂⟩ : shift L (fvSubst L w p) = fvSubst L w p ∧
        shift L (fvSubst L w q) = fvSubst L w q := by simpa using hc
    rw [fvSubst_and hp.isUFormula hq.isUFormula, fvSubst_and hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle) h₁,
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle) h₂]
  · intro n p q hp hq ihp ihq hle hc
    have hw' := hw.weaken (zero_le (a := n))
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      shift_or (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula] at hc
    obtain ⟨h₁, h₂⟩ : shift L (fvSubst L w p) = fvSubst L w p ∧
        shift L (fvSubst L w q) = fvSubst L w q := by simpa using hc
    rw [fvSubst_or hp.isUFormula hq.isUFormula, fvSubst_or hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle) h₁,
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle) h₂]
  · intro n p hp ih hle hc
    have hw' := hw.weaken (zero_le (a := n + 1))
    rw [fvSubst_all hp.isUFormula, shift_all (hp.fvSubst hw').isUFormula] at hc
    rw [fvSubst_all hp.isUFormula, fvSubst_all hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle) (by simpa using hc)]
  · intro n p hp ih hle hc
    have hw' := hw.weaken (zero_le (a := n + 1))
    rw [fvSubst_exs hp.isUFormula, shift_exs (hp.fvSubst hw').isUFormula] at hc
    rw [fvSubst_exs hp.isUFormula, fvSubst_exs hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle) (by simpa using hc)]


lemma exists_vec_termFvSubst_fvar_succ (w u : V) :
    ∃ v, len v = u ∧ ∀ x < u, v.[x] = termFvSubst L w ^&(x + 1) := by
  obtain ⟨v, hvl, hv⟩ := sigmaOne_skolem_vec
    (R := fun x y : V ↦ (x + 1 < len w ∧ y = w.[x + 1]) ∨ (len w ≤ x + 1 ∧ y = ^&(x + 1)))
    (by definability) (l := u) (by
      intro x _
      rcases lt_or_ge (x + 1) (len w) with h | h
      · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨h, rfl⟩⟩)
  use v, hvl
  intro x hx
  rcases hv x hx with ⟨h, e⟩ | ⟨h, e⟩
  · simp [termFvSubst_fvar, h, e]
  · simp [termFvSubst_fvar, not_lt.mpr h, e]

lemma IsSemitermVec.termFvSubst_fvar_succ (hw : IsSemitermVec L (len w) 0 w) {v u : V}
    (hvl : len v = u) (hv : ∀ x < u, v.[x] = termFvSubst L w ^&(x + 1)) :
    IsSemitermVec L (len v) 0 v := by
  apply IsSemitermVec.iff.mpr ⟨rfl, ?_⟩
  intro x hx
  rw [hv x (by rwa [← hvl]), termFvSubst_fvar]
  split_ifs with h
  · exact hw.nth h
  · simp

/-- Substituting `t ∷ w` after the shift of free variables is substituting `w`, on a formula whose
substitution by `w` has no free variables. -/
lemma fvSubst_adjoin_shift (hw : IsSemitermVec L (len w) 0 w) (hr : IsSemiformula L n r)
    (hs : L.IsSemisentence n (fvSubst L w r)) : fvSubst L (t ∷ w) (shift L r) = fvSubst L w r := by
  obtain ⟨v, hvl, hv⟩ := exists_vec_termFvSubst_fvar_succ (L := L) (t ∷ w) r
  rw [fvSubst_shift (u := r) (v := v) (fun x hx ↦ ⟨by rwa [hvl], hv x hx⟩) hr le_rfl]
  apply fvSubst_eq_of_shift_eq hw ?_ hr le_rfl hs.shift_eq
  intro x hx hc
  rw [termFvSubst_fvar w] at hc ⊢
  split_ifs at hc ⊢ with h
  · have hxv : x < len v := by rwa [hvl]
    simp [termFvSubst_fvar, hxv, hv x hx, h]
  · simp at hc

/-- Substituting the tail of `w` is substituting `w` after the shift of free variables, on a
formula whose substitution in this way has no free variables. -/
lemma fvSubst_sndIdx (hw : IsSemitermVec L (len w) 0 w) (hr : IsSemiformula L n r)
    (hs : L.IsSemisentence n (fvSubst L w (shift L r))) :
    fvSubst L (sndIdx w) r = fvSubst L w (shift L r) := by
  obtain ⟨v, hvl, hv⟩ := exists_vec_termFvSubst_fvar_succ (L := L) w r
  rw [fvSubst_shift (u := r) (v := v) (fun x hx ↦ ⟨by rwa [hvl], hv x hx⟩) hr le_rfl] at hs ⊢
  apply fvSubst_eq_of_shift_eq (hw.termFvSubst_fvar_succ hvl hv) ?_ hr le_rfl hs.shift_eq
  intro x hx hc
  have hxv : x < len v := by rwa [hvl]
  simp only [termFvSubst_fvar v, hxv, ite_true, hv x hx, termFvSubst_fvar w] at hc ⊢
  split_ifs at hc ⊢ with h
  · rcases nil_or_adjoin w with rfl | ⟨y, w', rfl⟩
    · simp at h
    · have h' : x < len w' := by simpa using h
      simp [termFvSubst_fvar, h']
  · simp at hc

/-- Substituting closed terms `w` in a term coded by a number at most `len w` gives a closed
term. -/
lemma termShift_termFvSubst_of_le (hw : IsUTermVec L (len w) w)
    (hc : ∀ i < len w, termShift L w.[i] = w.[i]) (ht : IsSemiterm L n t) (htw : t ≤ len w) :
    termShift L (termFvSubst L w t) = termFvSubst L w t := by
  revert htw
  apply IsSemiterm.induction 𝚷
    (P := fun t ↦ t ≤ len w → termShift L (termFvSubst L w t) = termFvSubst L w t) ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _ _
    simp
  · intro x hx
    have hxw : x < len w := lt_of_lt_of_le (by simp) hx
    simp [termFvSubst_fvar, hxw, hc x hxw]
  · intro k f ts hf hts ih hle
    have hts' := hw.termFvSubstVec hts.isUTerm
    rw [termFvSubst_func hf hts.isUTerm, termShift_func hf hts']
    apply congrArg _ (nth_ext' k (by simp [hts']) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact ih i hi (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)

/-- Substituting closed terms `w` in a semiformula coded by a number at most `len w` gives a
semisentence. -/
lemma isSemisentence_fvSubst_of_le (hw : IsSemitermVec L (len w) 0 w)
    (hc : ∀ i < len w, termShift L w.[i] = w.[i]) {p : V} (hp : IsSemiformula L n p)
    (hpw : p ≤ len w) : L.IsSemisentence n (fvSubst L w p) := by
  apply Language.IsSemisentence.of_shift_eq (hp.fvSubst (hw.weaken (zero_le (a := n))))
  revert hpw
  apply IsSemiformula.pi1_structural_induction
    (P := fun _ p ↦ p ≤ len w → shift L (fvSubst L w p) = fvSubst L w p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R ts hR hts hle
    have hts' := hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_rel hR hts.isUTerm, shift_rel hR hts']
    apply congrArg _ (nth_ext' k (by simp [hts']) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact termShift_termFvSubst_of_le hw.isUTerm hc (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n k R ts hR hts hle
    have hts' := hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_nrel hR hts.isUTerm, shift_nrel hR hts']
    apply congrArg _ (nth_ext' k (by simp [hts']) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact termShift_termFvSubst_of_le hw.isUTerm hc (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n _
    simp
  · intro n _
    simp
  · intro n p q hp hq ihp ihq hle
    have hw' := hw.weaken (zero_le (a := n))
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      shift_and (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p q hp hq ihp ihq hle
    have hw' := hw.weaken (zero_le (a := n))
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      shift_or (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    have hw' := hw.weaken (zero_le (a := n + 1))
    rw [fvSubst_all hp.isUFormula, shift_all (hp.fvSubst hw').isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    have hw' := hw.weaken (zero_le (a := n + 1))
    rw [fvSubst_exs hp.isUFormula, shift_exs (hp.fvSubst hw').isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

end congr

/-- A coded closed term is fixed by every free-variable substitution. -/
lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.termFvSubst_eq_self {w n t : V}
    (ht : L.IsClosedSemiterm n t) : termFvSubst L w t = t := by
  have h := ht.termShift_eq
  revert h
  apply IsSemiterm.induction 𝚷
    (P := fun t ↦ termShift L t = t → termFvSubst L w t = t) ?_ ?_ ?_ ?_ t ht.isSemiterm
  · definability
  · intro z _ _; simp
  · intro x h
    simp at h
  · intro k f ts hf hts ih h
    rw [termShift_func hf hts.isUTerm] at h
    have h' := (qqFunc_inj.mp h).2.2
    rw [termFvSubst_func hf hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.isUTerm hi]
    apply ih i hi
    simpa [nth_termShiftVec hts.isUTerm hi] using congrArg (·.[i]) h'

/-- A coded sentence is fixed by every free-variable substitution. -/
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.fvSubst_eq_self {w n p : V}
    (hp : L.IsSemisentence n p) : fvSubst L w p = p := by
  have h := hp.shift_eq
  revert h
  apply IsSemiformula.pi1_structural_induction (P := fun _ p ↦ shift L p = p → fvSubst L w p = p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp.isSemiformula
  · definability
  · intro n k R ts hR hts h
    rw [shift_rel hR hts.isUTerm] at h
    have h' := (qqRel_inj _ _ _ _ _ _).mp h |>.2.2
    rw [fvSubst_rel hR hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.isUTerm hi]
    apply Language.IsClosedSemiterm.termFvSubst_eq_self
    apply Language.IsClosedSemiterm.of_termShift_eq (hts.nth hi)
    simpa [nth_termShiftVec hts.isUTerm hi] using congrArg (·.[i]) h'
  · intro n k R ts hR hts h
    rw [shift_nrel hR hts.isUTerm] at h
    have h' := (qqNRel_inj _ _ _ _ _ _).mp h |>.2.2
    rw [fvSubst_nrel hR hts.isUTerm]
    refine congrArg _ (nth_ext' k (by simp [hts.isUTerm]) hts.lh fun i hi ↦ ?_)
    rw [nth_termFvSubstVec hts.isUTerm hi]
    apply Language.IsClosedSemiterm.termFvSubst_eq_self
    apply Language.IsClosedSemiterm.of_termShift_eq (hts.nth hi)
    simpa [nth_termShiftVec hts.isUTerm hi] using congrArg (·.[i]) h'
  · intro n _; simp
  · intro n _; simp
  · intro n p q hp hq ihp ihq h
    rw [shift_and hp.isUFormula hq.isUFormula] at h
    obtain ⟨h₁, h₂⟩ : shift L p = p ∧ shift L q = q := by simpa using h
    rw [fvSubst_and hp.isUFormula hq.isUFormula, ihp h₁, ihq h₂]
  · intro n p q hp hq ihp ihq h
    rw [shift_or hp.isUFormula hq.isUFormula] at h
    obtain ⟨h₁, h₂⟩ : shift L p = p ∧ shift L q = q := by simpa using h
    rw [fvSubst_or hp.isUFormula hq.isUFormula, ihp h₁, ihq h₂]
  · intro n p hp ih h
    rw [shift_all hp.isUFormula] at h
    rw [fvSubst_all hp.isUFormula, ih (by simpa using h)]
  · intro n p hp ih h
    rw [shift_exs hp.isUFormula] at h
    rw [fvSubst_exs hp.isUFormula, ih (by simpa using h)]

variable (L) in
/-- A predicate on sequents is closed under the rules of the one-sided calculus other than the
cut rule and the shift rule. -/
structure SequentRules (D : V → Prop) : Prop where
  em {s : V} : IsFormulaSet L s → ∀ p, p ∈ s → neg L p ∈ s → D s
  verum {s : V} : IsFormulaSet L s → ^⊤ ∈ s → D s
  and_m {s p q : V} : p ^⋏ q ∈ s → D (insert p s) → D (insert q s) → D s
  or_m {s p q : V} : p ^⋎ q ∈ s → D (insert p (insert q s)) → D s
  all_m {s p : V} : ^∀ p ∈ s → D (insert (free L p) (setShift L s)) → D s
  ex_m {s p t : V} : ^∃ p ∈ s → IsTerm L t → D (insert (substs1 L t p) s) → D s
  wk {s s' : V} : IsFormulaSet L s → s' ⊆ s → D s' → D s

variable (T) in
lemma Derivable.sequentRules : SequentRules L (Derivable (V := V) T) :=
  ⟨Derivable.em, Derivable.verum, Derivable.and_m, Derivable.or_m, Derivable.all_m,
    Derivable.ex_m, Derivable.wk⟩

lemma RankedDerivable.sequentRules {r : V} : SequentRules L (RankedDerivable (V := V) T r) :=
  ⟨RankedDerivable.em, RankedDerivable.verum, RankedDerivable.and_m, RankedDerivable.or_m,
    RankedDerivable.all_m, RankedDerivable.ex_m, RankedDerivable.wk⟩

namespace SequentRules

variable {D : V → Prop} (R : SequentRules L D) {w s : V}

include R

lemma image_axL {p : V} (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s)
    (hp : p ∈ s) (hnp : neg L p ∈ s) : D (fvSubstImage (L := L) w s) :=
  R.em (formulaSet_fvSubstImage hw hsF) _ (fvSubst_mem_fvSubstImage hp)
    (by rw [← fvSubst_neg hw (hsF p hp)]; exact fvSubst_mem_fvSubstImage hnp)

lemma image_verum (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hv : ^⊤ ∈ s) :
    D (fvSubstImage (L := L) w s) :=
  R.verum (formulaSet_fvSubstImage hw hsF) (by simpa using fvSubst_mem_fvSubstImage (L := L) hv)

lemma image_and {p q : V} (hsF : IsFormulaSet L s) (hpq : p ^⋏ q ∈ s)
    (hp : D (fvSubstImage (L := L) w (insert p s)))
    (hq : D (fvSubstImage (L := L) w (insert q s))) : D (fvSubstImage (L := L) w s) := by
  have hpqF : IsFormula L p ∧ IsFormula L q := by simpa using hsF _ hpq
  rw [fvSubstImage_insert] at hp hq
  have h := fvSubst_mem_fvSubstImage (L := L) (w := w) hpq
  rw [fvSubst_and hpqF.1.isUFormula hpqF.2.isUFormula] at h
  exact R.and_m h hp hq

lemma image_or {p q : V} (hsF : IsFormulaSet L s) (hpq : p ^⋎ q ∈ s)
    (h : D (fvSubstImage (L := L) w (insert p (insert q s)))) : D (fvSubstImage (L := L) w s) := by
  have hpqF : IsFormula L p ∧ IsFormula L q := by simpa using hsF _ hpq
  rw [fvSubstImage_insert, fvSubstImage_insert] at h
  have h' := fvSubst_mem_fvSubstImage (L := L) (w := w) hpq
  rw [fvSubst_or hpqF.1.isUFormula hpqF.2.isUFormula] at h'
  exact R.or_m h' h

lemma image_all {p : V} (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s)
    (hp : ^∀ p ∈ s)
    (h : D (fvSubstImage (L := L) (^&0 ∷ termShiftVec L (len w) w)
      (insert (free L p) (setShift L s)))) : D (fvSubstImage (L := L) w s) := by
  have hpF : IsSemiformula L 1 p := by simpa using hsF _ hp
  rw [fvSubstImage_insert, ← free_fvSubst hw hpF, ← setShift_fvSubstImage hw hsF] at h
  have h' := fvSubst_mem_fvSubstImage (L := L) (w := w) hp
  rw [fvSubst_all hpF.isUFormula] at h'
  exact R.all_m h' h

lemma image_exs {p t : V} (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s)
    (hp : ^∃ p ∈ s) (ht : IsTerm L t) (h : D (fvSubstImage (L := L) w (insert (substs1 L t p) s))) :
    D (fvSubstImage (L := L) w s) := by
  have hpF : IsSemiformula L 1 p := by simpa using hsF _ hp
  rw [fvSubstImage_insert, fvSubst_substs1 hw ht hpF] at h
  have h' := fvSubst_mem_fvSubstImage (L := L) (w := w) hp
  rw [fvSubst_exs hpF.isUFormula] at h'
  exact R.ex_m h' (ht.termFvSubst hw) h

lemma image_wk {s' : V} (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s)
    (hsub : s' ⊆ s) (h : D (fvSubstImage (L := L) w s')) : D (fvSubstImage (L := L) w s) :=
  R.wk (formulaSet_fvSubstImage hw hsF) (fun x hx ↦ by
    obtain ⟨q, hq, rfl⟩ := mem_fvSubstImage_iff.mp hx
    exact fvSubst_mem_fvSubstImage (hsub hq)) h

end SequentRules

section rewrite

variable {w s : V}

/-- The bound on the substitution vectors needed for the premises of a derivation code: the vector
itself, its shift with `&0` prepended, and the vector `x ↦ termFvSubst w ^&(x + 1)` of length
`d`. -/
private noncomputable def rewriteBound (d w : V) : V :=
  w + (^&0 ∷ termShiftVec L (len w) w) +
    termFvSubstVec L d w (termShiftVec L d (fvarVec d))

private instance : 𝚺ᴬ₁-Function₂ (rewriteBound (L := L) : V → V → V) := by
  unfold rewriteBound
  definability

private lemma le_rewriteBound_self (d w : V) : w ≤ rewriteBound (L := L) d w :=
  le_trans le_self_add le_self_add

variable (T) in
private def RewritesBelow (d w : V) : Prop :=
  ∀ d₀ < d, ∀ w' ≤ rewriteBound (L := L) d w, Derivation T d₀ → IsSemitermVec L (len w') 0 w' →
    RankedDerivable T (cutRank L d₀) (fvSubstImage (L := L) w' (fstIdx d₀))

/-- The rewritten premise of a node, of the cut rank of the node. -/
private lemma RewritesBelow.premise {d d₀ w' : V} (ih : RewritesBelow T d w) (hd₀ : d₀ < d)
    (hw' : w' ≤ rewriteBound (L := L) d w) (h : Derivation T d₀)
    (hw : IsSemitermVec L (len w') 0 w') (hr : cutRank L d₀ ≤ cutRank L d := by simp) :
    RankedDerivable T (cutRank L d) (fvSubstImage (L := L) w' (fstIdx d₀)) :=
  (ih d₀ hd₀ w' hw' h hw).of_le hr

private lemma rewrite_and {p q dp dq : V} (ih : RewritesBelow T (andIntro s p q dp dq) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hpq : p ^⋏ q ∈ s)
    (hdp : DerivationOf T dp (insert p s)) (hdq : DerivationOf T dq (insert q s)) :
    RankedDerivable T (cutRank L (andIntro s p q dp dq)) (fvSubstImage (L := L) w s) := by
  have hep := ih.premise (dp_lt_andIntro _ _ _ _ _) (le_rewriteBound_self _ w) hdp.2 hw
  have heq := ih.premise (dq_lt_andIntro _ _ _ _ _) (le_rewriteBound_self _ w) hdq.2 hw
  rw [hdp.1] at hep
  rw [hdq.1] at heq
  exact RankedDerivable.sequentRules.image_and hsF hpq hep heq

private lemma rewrite_or {p q d₀ : V} (ih : RewritesBelow T (orIntro s p q d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hpq : p ^⋎ q ∈ s)
    (hd₀ : DerivationOf T d₀ (insert p (insert q s))) :
    RankedDerivable T (cutRank L (orIntro s p q d₀)) (fvSubstImage (L := L) w s) := by
  have he := ih.premise (d_lt_orIntro _ _ _ _) (le_rewriteBound_self _ w) hd₀.2 hw
  rw [hd₀.1] at he
  exact RankedDerivable.sequentRules.image_or hsF hpq he

private lemma rewrite_all {p d₀ : V} (ih : RewritesBelow T (allIntro s p d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hp : ^∀ p ∈ s)
    (hd₀ : DerivationOf T d₀ (insert (free L p) (setShift L s))) :
    RankedDerivable T (cutRank L (allIntro s p d₀)) (fvSubstImage (L := L) w s) := by
  have he := ih.premise (s_lt_allIntro _ _ _) (le_trans le_add_self le_self_add) hd₀.2
    hw.fvar_cons_termShiftVec
  rw [hd₀.1] at he
  exact RankedDerivable.sequentRules.image_all hw hsF hp he

private lemma rewrite_exs {p t d₀ : V} (ih : RewritesBelow T (exsIntro s p t d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hp : ^∃ p ∈ s) (ht : IsTerm L t)
    (hd₀ : DerivationOf T d₀ (insert (substs1 L t p) s)) :
    RankedDerivable T (cutRank L (exsIntro s p t d₀)) (fvSubstImage (L := L) w s) := by
  have he := ih.premise (d_lt_exsIntro _ _ _ _) (le_rewriteBound_self _ w) hd₀.2 hw
  rw [hd₀.1] at he
  exact RankedDerivable.sequentRules.image_exs hw hsF hp ht he

private lemma rewrite_wk {d₀ : V} (ih : RewritesBelow T (wkRule s d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hsub : fstIdx d₀ ⊆ s)
    (hd₀ : Derivation T d₀) :
    RankedDerivable T (cutRank L (wkRule s d₀)) (fvSubstImage (L := L) w s) :=
  RankedDerivable.sequentRules.image_wk hw hsF hsub
    (ih.premise (d_lt_wkRule _ _) (le_rewriteBound_self _ w) hd₀ hw)

private lemma rewrite_shift {d₀ : V}
    (ih : RewritesBelow T (shiftRule (setShift L (fstIdx d₀)) d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hd₀ : Derivation T d₀) :
    RankedDerivable T (cutRank L (shiftRule (setShift L (fstIdx d₀)) d₀))
      (fvSubstImage (L := L) w (setShift L (fstIdx d₀))) := by
  set d := shiftRule (setShift L (fstIdx d₀)) d₀
  have hfv : IsSemitermVec L d 0 (termShiftVec L d (fvarVec d)) :=
    (isSemitermVec_fvarVec d 0).termShiftVec
  have hvl : len (termFvSubstVec L d w (termShiftVec L d (fvarVec d))) = d :=
    len_termFvSubstVec hfv.isUTerm
  have hvc : IsSemitermVec L (len (termFvSubstVec L d w (termShiftVec L d (fvarVec d)))) 0
      (termFvSubstVec L d w (termShiftVec L d (fvarVec d))) := by
    rw [hvl]
    exact hw.termFvSubstVec hfv
  have he := ih.premise (d_lt_shiftRule _ _) le_add_self hd₀ hvc (by simp [d])
  rwa [← fvSubstImage_setShift ?_ hd₀.isFormulaSet (fstIdx_le_self d₀)] at he
  intro x hx
  have hxd : x < d := lt_trans hx (d_lt_shiftRule _ _)
  refine ⟨by rwa [hvl], ?_⟩
  rw [nth_termFvSubstVec hfv.isUTerm hxd, nth_termShiftVec (isSemitermVec_fvarVec d 0).isUTerm hxd,
    nth_fvarVec d x hxd, termShift_fvar, termFvSubst_fvar]

private lemma rewrite_cut {p d₁ d₂ : V} (ih : RewritesBelow T (cutRule s p d₁ d₂) w)
    (hw : IsSemitermVec L (len w) 0 w) (h₁ : DerivationOf T d₁ (insert p s))
    (h₂ : DerivationOf T d₂ (insert (neg L p) s)) :
    RankedDerivable T (cutRank L (cutRule s p d₁ d₂)) (fvSubstImage (L := L) w s) := by
  have hpF : IsFormula L p := (IsFormulaSet.insert_iff.mp h₁.isFormulaSet).1
  have he₁ := ih.premise (d₁_lt_cutRule _ _ _ _) (le_rewriteBound_self _ w) h₁.2 hw
  have he₂ := ih.premise (d₂_lt_cutRule _ _ _ _) (le_rewriteBound_self _ w) h₂.2 hw
  rw [h₁.1, fvSubstImage_insert] at he₁
  rw [h₂.1, fvSubstImage_insert, fvSubst_neg hw hpF] at he₂
  exact .cut (by rw [formulaComplexity_fvSubst hw hpF]; simp) he₁ he₂

private lemma rewrite_axm {p : V} (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hp : p ∈ s)
    (hpT : p ∈ T.Δ₁Class) :
    RankedDerivable T (cutRank L (axm s p)) (fvSubstImage (L := L) w s) := by
  have h : fvSubst L w p = p :=
    (hT p hpT).fvSubst_eq_self
  refine ⟨axm _ p, by simp, Derivation.axm (formulaSet_fvSubstImage hw hsF)
    (h ▸ fvSubst_mem_fvSubstImage hp) hpT, by simp⟩

private lemma rewrite_aux (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p) :
    ∀ d w : V, Derivation T d → IsSemitermVec L (len w) 0 w →
      RankedDerivable T (cutRank L d) (fvSubstImage (L := L) w (fstIdx d)) := by
  apply bounded_all_sigma1_order_induction (f := rewriteBound (L := L)) inferInstance
    (P := fun d w ↦ Derivation T d → IsSemitermVec L (len w) 0 w →
      RankedDerivable T (cutRank L d) (fvSubstImage (L := L) w (fstIdx d))) (by definability)
  intro d w ih hd hw
  have hsF := hd.isFormulaSet
  rcases hd.case.2 with (⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hv⟩ |
    ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, d₀, rfl, hpq, hd₀⟩ |
    ⟨s, p, d₀, rfl, hp, hd₀⟩ | ⟨s, p, t, d₀, rfl, hp, ht, hd₀⟩ |
    ⟨s, d₀, rfl, hsub, hd₀⟩ | ⟨s, d₀, rfl, rfl, hd₀⟩ | ⟨s, p, d₁, d₂, rfl, h₁, h₂⟩ |
    ⟨s, p, rfl, hp, hpT⟩)
  · rw [fstIdx_axL] at hsF ⊢
    exact RankedDerivable.sequentRules.image_axL hw hsF hp hnp
  · rw [fstIdx_verumIntro] at hsF ⊢
    exact RankedDerivable.sequentRules.image_verum hw hsF hv
  · rw [fstIdx_andIntro] at hsF ⊢
    exact rewrite_and ih hw hsF hpq hdp hdq
  · rw [fstIdx_orIntro] at hsF ⊢
    exact rewrite_or ih hw hsF hpq hd₀
  · rw [fstIdx_allIntro] at hsF ⊢
    exact rewrite_all ih hw hsF hp hd₀
  · rw [fstIdx_exsIntro] at hsF ⊢
    exact rewrite_exs ih hw hsF hp ht hd₀
  · rw [fstIdx_wkRule] at hsF ⊢
    exact rewrite_wk ih hw hsF hsub hd₀
  · rw [fstIdx_shiftRule]
    exact rewrite_shift ih hw hd₀
  · rw [fstIdx_cutRule] at hsF ⊢
    exact rewrite_cut ih hw h₁ h₂
  · rw [fstIdx_axm] at hsF ⊢
    exact rewrite_axm hT hw hsF hp hpT

end rewrite

/-- Derivability of cut rank at most `r` is closed under free-variable substitution by a vector of
terms without bound variables, provided the axioms of the theory are free of free variables.
- [HP98, Theorem I.4.9] -/
theorem RankedDerivable.rewrite (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {r w s : V} (hw : IsSemitermVec L (len w) 0 w) (h : RankedDerivable T r s) :
    RankedDerivable T r (fvSubstImage (L := L) w s) := by
  obtain ⟨d, rfl, hd⟩ := h
  exact (rewrite_aux hT d w hd.1 hw).of_le hd.2

/-- Internal derivability is closed under free-variable substitution by a vector of terms
without bound variables, provided the axioms of the theory are free of free variables.
- [HP98, Theorem I.4.9] -/
theorem Derivable.rewrite (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p) {w s : V}
    (hw : IsSemitermVec L (len w) 0 w) (h : Derivable T s) :
    Derivable T (fvSubstImage (L := L) w s) := by
  obtain ⟨d, rfl, hd⟩ := h
  exact (rewrite_aux hT d w hd hw).toDerivable


lemma freshVec_exists_aux (u : V) : ∀ j, ∀ m ≤ u, j + m = u →
    ∃ w : V, len w = j + 1 ∧ (∀ x < j, w.[x] = ^&(m + x + 1)) ∧ w.[j] = ^&0 := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro m _ _; exact ⟨?[^&0], by simp, by simp, by simp⟩
  case succ j ih =>
    intro m _ hjm
    have hjm' : j + (m + 1) = u := by
      rw [← hjm, add_assoc, add_comm (1 : V) m]
    have hm : m + 1 ≤ u := by rw [← hjm']; simp
    obtain ⟨w, hlen, hlt, hlast⟩ := ih (m + 1) hm hjm'
    refine ⟨^&(m + 1) ∷ w, by simp [hlen], ?_, by simp [hlast]⟩
    intro x hx
    rcases zero_or_succ x with (rfl | ⟨x, rfl⟩)
    · simp
    · rw [nth_adjoin_succ, hlt x (by simpa using hx)]
      congr 2
      rw [add_assoc, add_comm (1 : V) x]

lemma freshVec_existsUnique (u : V) :
    ∃! w : V, len w = u + 1 ∧ (∀ x < u, w.[x] = ^&(x + 1)) ∧ w.[u] = ^&0 := by
  obtain ⟨w, hlen, hlt, hlast⟩ := freshVec_exists_aux u u 0 (by simp) (by simp)
  refine ⟨w, ⟨hlen, by simpa using hlt, hlast⟩, ?_⟩
  rintro v ⟨hlen', hlt', hlast'⟩
  apply nth_ext' (u + 1) hlen' hlen
  intro i hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with (h | rfl)
  · rw [hlt' i h]
    simpa using (hlt i h).symm
  · rw [hlast', hlast]

/-- `freshVec u` is the term vector of length `u + 1` whose entry at `x < u` is `^&(x + 1)` and
whose entry at `u` is `^&0`. -/
noncomputable def freshVec (u : V) : V := Classical.choose! (freshVec_existsUnique u)

@[simp]
lemma len_freshVec (u : V) : len (freshVec u : V) = u + 1 :=
  (Classical.choose!_spec (freshVec_existsUnique u)).1

lemma nth_freshVec_of_lt {u x : V} (h : x < u) : (freshVec u : V).[x] = ^&(x + 1) :=
  (Classical.choose!_spec (freshVec_existsUnique u)).2.1 x h

@[simp]
lemma nth_freshVec_self (u : V) : (freshVec u : V).[u] = ^&0 :=
  (Classical.choose!_spec (freshVec_existsUnique u)).2.2

lemma isSemitermVec_freshVec (u : V) :
    IsSemitermVec L (len (freshVec u : V)) 0 (freshVec u) :=
  IsSemitermVec.iff.mpr ⟨rfl, fun i hi ↦ by
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp (by simpa using hi)) with (h | rfl)
    · simp [nth_freshVec_of_lt h]
    · simp⟩

/-- `freshVecInverse u` is the term vector `^&u, ^&0, …, ^&(u - 1)`. -/
noncomputable def freshVecInverse (u : V) : V := ^&u ∷ fvarVec u

/-- `freshVecInverse u` is a vector of closed terms, and it and `freshVec u` undo each other on the
free variables below `u`. -/
lemma freshVecInverse_spec (u : V) :
    IsSemitermVec L (len (freshVecInverse u)) 0 (freshVecInverse u) ∧
    (∀ x < u, x < len (freshVec u : V) ∧
      termFvSubst L (freshVecInverse u) (freshVec u : V).[x] = ^&x) ∧
    (∀ x < u, x < len (freshVecInverse u) ∧
      termFvSubst L (freshVec u) (freshVecInverse u).[x] = ^&x) := by
  unfold freshVecInverse
  refine ⟨by simp [isSemitermVec_fvarVec], ?_, ?_⟩
  · intro x hx
    exact ⟨lt_trans hx (by simp), by simp [nth_freshVec_of_lt hx, hx, nth_fvarVec u x hx]⟩
  · intro x hx
    rcases zero_or_succ x with rfl | ⟨x, rfl⟩
    · simp
    · have hx' : x < u := lt_trans (by simp) hx
      have hx₁ : x < u + 1 := lt_trans hx' (by simp)
      exact ⟨by simp [hx'], by simp [nth_fvarVec u x hx', hx₁, nth_freshVec_of_lt hx']⟩

instance freshVecInverse.definable : 𝚺ᴬ₁-Function₁ (freshVecInverse : V → V) := by
  unfold freshVecInverse
  definability

/-- The internal `∀`-introduction rule with an arbitrary free variable as eigenvariable: `w`
carries the sequent to its shift and sends `^&u` to `^&0`. -/
lemma Derivable.all_of_free (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {w u p s : V}
    (hw : IsSemitermVec L (len w) 0 w) (hu : u < len w) (hwu : w.[u] = ^&0)
    (hws : fvSubstImage (L := L) w s = setShift L s)
    (hwp : fvSubst L w p = Bootstrapping.shift L p)
    (hp : IsSemiformula L 1 p) (h : Derivable T (insert (substs1 L ^&u p) s)) :
    Derivable T (insert (^∀ p) s) := by
  have h : Derivable T (fvSubstImage (L := L) w (insert (substs1 L ^&u p) s)) :=
    Derivable.rewrite hT hw h
  rw [fvSubstImage_insert, hws,
    fvSubst_substs1 hw (show IsSemiterm L 0 ^&u from by simp) hp,
    hwp, termFvSubst_fvar, ite_eq_left hu, hwu] at h
  exact Derivable.all hp h

/-- The internal `∃`-elimination rule with an arbitrary free variable as eigenvariable: `w`
carries the sequent to its shift and sends `^&u` to `^&0`.
- [HP98, Theorem I.4.9] -/
lemma Derivable.neg_exs_of_free (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {w u p s : V}
    (hw : IsSemitermVec L (len w) 0 w) (hu : u < len w) (hwu : w.[u] = ^&0)
    (hws : fvSubstImage (L := L) w s = setShift L s)
    (hwp : fvSubst L w p = Bootstrapping.shift L p)
    (hp : IsSemiformula L 1 p) (h : Derivable T (insert (neg L (substs1 L ^&u p)) s)) :
    Derivable T (insert (neg L (^∃ p)) s) := by
  have e : substs1 L ^&u (neg L p) = neg L (substs1 L ^&u p) :=
    substs_neg hp (show IsSemitermVec L 1 0 ?[^&u] from by simp)
  rw [neg_ex hp.isUFormula]
  refine Derivable.all_of_free hT hw hu hwu hws ?_ hp.neg ?_
  · rw [fvSubst_neg (hw.weaken (by simp)) hp, hwp, shift_neg hp]
  · rwa [e]

/-- The internal `∀`-introduction rule with the free variable `^&u` as eigenvariable, where `u`
bounds the codes of the sequent and of the quantified formula. -/
lemma Derivable.all_of_fresh (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {u p s : V} (hsu : s ≤ u) (hpu : p ≤ u) (hp : IsSemiformula L 1 p)
    (h : Derivable T (insert (substs1 L ^&u p) s)) : Derivable T (insert (^∀ p) s) :=
  Derivable.all_of_free hT (isSemitermVec_freshVec u) (by simp) (by simp)
    (fvSubstImage_eq_setShift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx)
      (IsFormulaSet.insert_iff.mp h.isFormulaSet).2 hsu)
    (fvSubst_eq_shift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx) hp hpu) hp h

/-- The internal `∃`-elimination rule with the free variable `^&u` as eigenvariable, where `u`
bounds the codes of the sequent and of the quantified formula.
- [HP98, Theorem I.4.9] -/
lemma Derivable.neg_exs_of_fresh (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {u p s : V} (hsu : s ≤ u) (hpu : p ≤ u)
    (hp : IsSemiformula L 1 p) (h : Derivable T (insert (neg L (substs1 L ^&u p)) s)) :
    Derivable T (insert (neg L (^∃ p)) s) :=
  Derivable.neg_exs_of_free hT (isSemitermVec_freshVec u) (by simp) (by simp)
    (fvSubstImage_eq_setShift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx)
      (IsFormulaSet.insert_iff.mp h.isFormulaSet).2 hsu)
    (fvSubst_eq_shift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx) hp hpu) hp h

end Bootstrapping
end FFL.FirstOrder.Arithmetic
