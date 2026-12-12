module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Inversion
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Measures
public import AlphaCentauri.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.CourseOfValues

/-!
# Cut-free derivations with atomic identity axioms

Cut-free derivations whose identity axioms are literals, and the expansion of identity axioms into
literal ones.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping

open PeanoMinus ISigma0 ISigma1 InternalMeasures

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- `p` is a relation atom or a negated relation atom. -/
def IsLiteral (p : V) : Prop := fstIdx p = 0 ∨ fstIdx p = 1

instance IsLiteral.definable : 𝚫ᴬ₁-Predicate (IsLiteral : V → Prop) := by
  unfold IsLiteral
  definability

@[simp] lemma isLiteral_rel (k R v : V) : IsLiteral (^rel k R v) := by
  simp [IsLiteral, qqRel, fstIdx]

@[simp] lemma isLiteral_nrel (k R v : V) : IsLiteral (^nrel k R v) := by
  simp [IsLiteral, qqNRel, fstIdx]

namespace HasAtomicAxioms

open Classical in
/-- The first immediate subderivation of a derivation code. -/
noncomputable def firstPremise (d : V) : V :=
  if tag d = 2 then pre₄ d
  else if tag d = 3 ∨ tag d = 5 then last₃ d
  else if tag d = 4 then last₂ d
  else if tag d = 6 ∨ tag d = 7 then last₁ d
  else 0

open Classical in
/-- The second immediate subderivation of a derivation code. -/
noncomputable def secondPremise (d : V) : V := if tag d = 2 then last₄ d else 0

open Classical in
instance firstPremise_definable : 𝚺ᴬ₁-Function₁ (firstPremise : V → V) := by
  unfold firstPremise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
instance secondPremise_definable : 𝚺ᴬ₁-Function₁ (secondPremise : V → V) := by
  unfold secondPremise
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- `1` if the identity axioms of `d` are literals, given the values `r` and `s` at its immediate
subderivations. -/
noncomputable def indicatorStep (d r s : V) : V :=
  if (tag d = 0 ∧ IsLiteral (last₁ d)) ∨ tag d = 1 ∨ (tag d = 2 ∧ r = 1 ∧ s = 1) ∨
      ((tag d = 3 ∨ tag d = 4 ∨ tag d = 5 ∨ tag d = 6 ∨ tag d = 7) ∧ r = 1) then 1
  else 0

open Classical in
instance indicatorStep_definable : 𝚺ᴬ₁-Function₃ (indicatorStep : V → V → V → V) := by
  unfold indicatorStep
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- `1` if the identity axioms of `d` are literals, `0` otherwise. -/
noncomputable def indicator : V → V := CourseOfValues.TreeRec.result firstPremise secondPremise
  indicatorStep

instance indicator_definable : 𝚺ᴬ₁-Function₁ (indicator : V → V) := by
  unfold indicator
  infer_instance

end HasAtomicAxioms

open HasAtomicAxioms in
/-- Every identity axiom `axL s p` occurring in the derivation code `d` is on a literal `p`. -/
def HasAtomicAxioms (d : V) : Prop := indicator d = 1

instance HasAtomicAxioms.definable : 𝚫ᴬ₁-Predicate (HasAtomicAxioms : V → Prop) := by
  unfold HasAtomicAxioms
  definability

namespace HasAtomicAxioms

private lemma indicator_eq {d : V} (h₁ : firstPremise d < d) (h₂ : secondPremise d < d) :
    indicator d = indicatorStep d (indicator (firstPremise d)) (indicator (secondPremise d)) :=
  CourseOfValues.TreeRec.result_eq_of_lt h₁ h₂

private lemma iff_step {d : V} (h₁ : firstPremise d < d) (h₂ : secondPremise d < d) :
    HasAtomicAxioms d ↔ (tag d = 0 ∧ IsLiteral (last₁ d)) ∨ tag d = 1 ∨
      (tag d = 2 ∧ HasAtomicAxioms (firstPremise d) ∧ HasAtomicAxioms (secondPremise d)) ∨
      ((tag d = 3 ∨ tag d = 4 ∨ tag d = 5 ∨ tag d = 6 ∨ tag d = 7) ∧
        HasAtomicAxioms (firstPremise d)) := by
  rw [HasAtomicAxioms, indicator_eq h₁ h₂, indicatorStep]
  split_ifs with h
  · simpa [HasAtomicAxioms] using h
  · simpa [HasAtomicAxioms] using h

@[simp] lemma axL_iff {s p : V} : HasAtomicAxioms (axL s p : V) ↔ IsLiteral p := by
  rw [iff_step (by simp [firstPremise]; simp [axL]) (by simp [secondPremise]; simp [axL])]
  simp

@[simp] lemma verumIntro (s : V) : HasAtomicAxioms (verumIntro s : V) := by
  rw [iff_step (by simp [firstPremise]; simp [Bootstrapping.verumIntro])
    (by simp [secondPremise]; simp [Bootstrapping.verumIntro])]
  simp

@[simp] lemma andIntro_iff {s p q dp dq : V} :
    HasAtomicAxioms (andIntro s p q dp dq : V) ↔ HasAtomicAxioms dp ∧ HasAtomicAxioms dq := by
  rw [iff_step (by simp [firstPremise, tag_andIntro, pre₄_andIntro])
    (by simp [secondPremise, tag_andIntro, last₄_andIntro])]
  simp [tag_andIntro, firstPremise, secondPremise, pre₄_andIntro, last₄_andIntro]

@[simp] lemma orIntro_iff {s p q d : V} :
    HasAtomicAxioms (orIntro s p q d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_orIntro, last₃_orIntro])
    (by simp [secondPremise]; simp [orIntro])]
  simp [tag_orIntro, firstPremise, last₃_orIntro]

@[simp] lemma allIntro_iff {s p d : V} :
    HasAtomicAxioms (allIntro s p d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_allIntro, last₂_allIntro])
    (by simp [secondPremise]; simp [allIntro])]
  simp [tag_allIntro, firstPremise, last₂_allIntro]

@[simp] lemma exsIntro_iff {s p t d : V} :
    HasAtomicAxioms (exsIntro s p t d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_exsIntro, last₃_exsIntro])
    (by simp [secondPremise]; simp [exsIntro])]
  simp [tag_exsIntro, firstPremise, last₃_exsIntro]

@[simp] lemma wkRule_iff {s d : V} : HasAtomicAxioms (wkRule s d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_wkRule, last₁_wkRule])
    (by simp [secondPremise]; simp [wkRule])]
  simp [tag_wkRule, firstPremise, last₁_wkRule]

@[simp] lemma shiftRule_iff {s d : V} :
    HasAtomicAxioms (shiftRule s d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_shiftRule, last₁_shiftRule])
    (by simp [secondPremise]; simp [shiftRule])]
  simp [tag_shiftRule, firstPremise, last₁_shiftRule]

end HasAtomicAxioms

variable (L) in
/-- `s` has a cut-free derivation without non-logical axioms whose identity axioms are literals. -/
def AtomicCutFreeDerivable (s : V) : Prop :=
  ∃ d, CutFreeDerivationOf (∅ : Theory L) d s ∧ HasAtomicAxioms d

instance AtomicCutFreeDerivable.definable :
    𝚺ᴬ₁-Predicate (AtomicCutFreeDerivable L : V → Prop) := by
  unfold AtomicCutFreeDerivable
  definability

namespace AtomicCutFreeDerivable

variable {s s' p q t : V}

lemma isFormulaSet (h : AtomicCutFreeDerivable L s) : IsFormulaSet L s := by
  obtain ⟨d, hd, -⟩ := h
  exact hd.isFormulaSet

lemma wk (hs : IsFormulaSet L s) (h : s' ⊆ s) (hd : AtomicCutFreeDerivable L s') :
    AtomicCutFreeDerivable L s := by
  obtain ⟨d, hd, ha⟩ := hd
  exact ⟨_, ⟨by simp, CutFreeDerivation.wkRule hs h hd⟩, by simpa using ha⟩

lemma literal (hs : IsFormulaSet L s) (hp : IsLiteral p) (h : p ∈ s) (hn : neg L p ∈ s) :
    AtomicCutFreeDerivable L s :=
  ⟨_, ⟨by simp, CutFreeDerivation.axL hs h hn⟩, by simpa using hp⟩

lemma verum (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) : AtomicCutFreeDerivable L s :=
  ⟨_, ⟨by simp, CutFreeDerivation.verumIntro hs h⟩, by simp⟩

lemma and_m (h : p ^⋏ q ∈ s) (hp : AtomicCutFreeDerivable L (insert p s))
    (hq : AtomicCutFreeDerivable L (insert q s)) : AtomicCutFreeDerivable L s := by
  obtain ⟨dp, hdp, hap⟩ := hp
  obtain ⟨dq, hdq, haq⟩ := hq
  exact ⟨_, ⟨by simp, CutFreeDerivation.andIntro h hdp hdq⟩, by simp [hap, haq]⟩

lemma or_m (h : p ^⋎ q ∈ s) (hpq : AtomicCutFreeDerivable L (insert p (insert q s))) :
    AtomicCutFreeDerivable L s := by
  obtain ⟨d, hd, ha⟩ := hpq
  exact ⟨_, ⟨by simp, CutFreeDerivation.orIntro h hd⟩, by simpa using ha⟩

lemma all_m (h : ^∀ p ∈ s) (hp : AtomicCutFreeDerivable L (insert (free L p) (setShift L s))) :
    AtomicCutFreeDerivable L s := by
  obtain ⟨d, hd, ha⟩ := hp
  exact ⟨_, ⟨by simp, CutFreeDerivation.allIntro h hd⟩, by simpa using ha⟩

lemma ex_m (h : ^∃ p ∈ s) (ht : IsTerm L t)
    (hp : AtomicCutFreeDerivable L (insert (substs1 L t p) s)) : AtomicCutFreeDerivable L s := by
  obtain ⟨d, hd, ha⟩ := hp
  exact ⟨_, ⟨by simp, CutFreeDerivation.exsIntro h ht hd⟩, by simpa using ha⟩

lemma shift_m (hd : AtomicCutFreeDerivable L s) : AtomicCutFreeDerivable L (setShift L s) := by
  obtain ⟨d, hd, ha⟩ := hd
  exact ⟨_, ⟨by simp, CutFreeDerivation.shiftRule hd⟩, by simpa using ha⟩

variable (L) in
/-- If `p` is a formula of complexity `c`, then `{p, neg L p}` has a cut-free derivation whose
identity axioms are literals. -/
private def IdentityStatement (c p : V) : Prop :=
  IsFormula L p → formulaComplexity L p = c →
    AtomicCutFreeDerivable L (insert p ({neg L p} : V))

private lemma identityStatement_definable :
    𝚺ᴬ₁-Relation (IdentityStatement L : V → V → Prop) := by
  unfold IdentityStatement
  definability

private lemma identity_bound_definable :
    𝚺ᴬ₁-Function₁ (fun p : V ↦ p + free L (sndIdx p)) := by
  definability

private lemma pair_isFormulaSet {p : V} (hp : IsFormula L p) :
    IsFormulaSet L (insert p ({neg L p} : V)) := by
  simp [hp]

private lemma of_pair {s p : V} (hs : IsFormulaSet L s) (h : p ∈ s) (hn : neg L p ∈ s)
    (hd : AtomicCutFreeDerivable L (insert p ({neg L p} : V))) : AtomicCutFreeDerivable L s :=
  wk hs (by intro x hx; grind [mem_bitInsert_iff, mem_singleton_iff]) hd

private lemma identity_pair (p : V) (hp : IsFormula L p) :
    AtomicCutFreeDerivable L (insert p ({neg L p} : V)) := by
  have key : ∀ c q : V, IdentityStatement L c q := by
    apply bounded_all_sigma1_order_induction' (identity_bound_definable (L := L))
      identityStatement_definable
    intro c q ih hq hc
    have ih' : ∀ r, IsFormula L r → formulaComplexity L r < c → r ≤ q + free L (sndIdx q) →
        AtomicCutFreeDerivable L (insert r ({neg L r} : V)) := by
      intro r hr hrc hrq
      exact ih _ hrc r hrq hr rfl
    have hsub : ∀ r < q, r ≤ q + free L (sndIdx q) := by
      intro r hr
      exact le_trans hr.le (by simp)
    rcases IsSemiformula.case_iff.mp hq with
      (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
        ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
    · exact literal (p := ^rel k R v) (pair_isFormulaSet hq) (by simp) (by simp) (by simp)
    · exact literal (p := ^nrel k R v) (pair_isFormulaSet hq) (by simp) (by simp) (by simp)
    · exact verum (pair_isFormulaSet hq) (by simp)
    · exact verum (pair_isFormulaSet hq) (by simp)
    · rw [formulaComplexity_and h₁.isUFormula h₂.isUFormula] at hc
      have hs := pair_isFormulaSet hq
      rw [neg_and h₁.isUFormula h₂.isUFormula] at hs ⊢
      apply and_m (p := p₁) (q := p₂) (by simp)
      · apply or_m (p := neg L p₁) (q := neg L p₂) (by simp)
        apply of_pair (p := p₁) (by simp_all) (by simp) (by simp)
        exact ih' p₁ h₁ (by rw [← hc]; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
          (hsub _ (by simp))
      · apply or_m (p := neg L p₁) (q := neg L p₂) (by simp)
        apply of_pair (p := p₂) (by simp_all) (by simp) (by simp)
        exact ih' p₂ h₂ (by rw [← hc]; exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
          (hsub _ (by simp))
    · rw [formulaComplexity_or h₁.isUFormula h₂.isUFormula] at hc
      have hs := pair_isFormulaSet hq
      rw [neg_or h₁.isUFormula h₂.isUFormula] at hs ⊢
      apply and_m (p := neg L p₁) (q := neg L p₂) (by simp)
      · apply or_m (p := p₁) (q := p₂) (by simp)
        apply of_pair (p := p₁) (by simp_all) (by simp) (by simp)
        exact ih' p₁ h₁ (by rw [← hc]; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
          (hsub _ (by simp))
      · apply or_m (p := p₁) (q := p₂) (by simp)
        apply of_pair (p := p₂) (by simp_all) (by simp) (by simp)
        exact ih' p₂ h₂ (by rw [← hc]; exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
          (hsub _ (by simp))
    · replace h₁ : IsSemiformula L 1 p₁ := by simpa using h₁
      rw [formulaComplexity_all h₁.isUFormula] at hc
      have hs := pair_isFormulaSet hq
      have he : substs1 L ^&0 (neg L (shift L p₁)) = neg L (free L p₁) :=
        substs_neg h₁.shift (m := 0) (by simp)
      rw [neg_all h₁.isUFormula] at hs ⊢
      apply all_m (p := p₁) (by simp)
      apply ex_m (p := neg L (shift L p₁)) (t := ^&0) ?_ (by simp)
      · rw [he]
        apply of_pair (p := free L p₁) (by simp_all) (by simp) (by simp)
        exact ih' _ h₁.free (by rw [← hc, fomulaComplexity_free h₁]; exact lt_add_one _)
          (by simp [qqAll, sndIdx])
      · rw [← shift_neg h₁, ← shift_exs h₁.neg.isUFormula]
        exact mem_bitInsert_iff.mpr (Or.inr (shift_mem_setShift (by simp)))
    · replace h₁ : IsSemiformula L 1 p₁ := by simpa using h₁
      rw [formulaComplexity_ex h₁.isUFormula] at hc
      have hs := pair_isFormulaSet hq
      have he : free L (neg L p₁) = neg L (free L p₁) := by
        rw [free, free, shift_neg h₁]
        exact substs_neg h₁.shift (m := 0) (by simp)
      rw [neg_ex h₁.isUFormula] at hs ⊢
      apply all_m (p := neg L p₁) (by simp)
      apply ex_m (p := shift L p₁) (t := ^&0) ?_ (by simp)
      · change AtomicCutFreeDerivable L (insert (free L p₁) _)
        rw [he]
        apply of_pair (p := free L p₁) (by simp_all) (by simp) (by simp)
        exact ih' _ h₁.free (by rw [← hc, fomulaComplexity_free h₁]; exact lt_add_one _)
          (by simp [qqExs, sndIdx])
      · rw [← shift_exs h₁.isUFormula]
        exact mem_bitInsert_iff.mpr (Or.inr (shift_mem_setShift (by simp)))
  exact key _ p hp rfl

/-- Every sequent containing a formula and its negation has a cut-free derivation whose identity
axioms are literals. -/
lemma em {s : V} (hs : IsFormulaSet L s) (p : V) (h : p ∈ s) (hn : neg L p ∈ s) :
    AtomicCutFreeDerivable L s :=
  of_pair hs h hn (identity_pair p (hs p h))

end AtomicCutFreeDerivable

/-- A cut-free derivation without non-logical axioms can be taken with literal identity axioms. -/
theorem CutFreeDerivable.atomicCutFreeDerivable {s : V}
    (h : CutFreeDerivable (∅ : Theory L) s) : AtomicCutFreeDerivable L s := by
  obtain ⟨d, rfl, hd⟩ := h
  apply CutFreeDerivation.induction1 𝚺 (P := fun d ↦ AtomicCutFreeDerivable L (fstIdx d))
    (by definability) hd
  · intro s hs p hp hn
    simpa using AtomicCutFreeDerivable.em hs p hp hn
  · intro s hs h
    simpa using AtomicCutFreeDerivable.verum hs h
  · intro s hs p q dp dq h hdp hdq ihp ihq
    rw [hdp.1] at ihp
    rw [hdq.1] at ihq
    simpa using AtomicCutFreeDerivable.and_m h ihp ihq
  · intro s hs p q d h hd ih
    rw [hd.1] at ih
    simpa using AtomicCutFreeDerivable.or_m h ih
  · intro s hs p d h hd ih
    rw [hd.1] at ih
    simpa using AtomicCutFreeDerivable.all_m h ih
  · intro s hs p t d h ht hd ih
    rw [hd.1] at ih
    simpa using AtomicCutFreeDerivable.ex_m h ht ih
  · intro s hs d h hd ih
    simpa using AtomicCutFreeDerivable.wk hs h ih
  · intro s hs d h hd ih
    simpa [h] using AtomicCutFreeDerivable.shift_m ih
  · intro s hs p hp hT
    exact absurd hT (not_mem_empty_Δ₁Class p)

end Bootstrapping
end FFL.FirstOrder.Arithmetic
