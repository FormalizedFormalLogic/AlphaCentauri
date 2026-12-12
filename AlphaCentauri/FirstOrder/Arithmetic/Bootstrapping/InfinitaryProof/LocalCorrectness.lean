module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.Embedding
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.PreProof

/-!
# Local correctness of pre-proofs

The last rule, the step-down argument and the immediate subproofs of a pre-proof, and the
conditions of local correctness on them.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument InternalMeasures

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

open EmbeddingData

variable {c d e i k m n s t A D M X p q r α Γ : V}

/-! ## Rule tags of cuts -/

open Classical in
/-- The tag of the cut on `A`, of rank `k` if `A` is an unbounded existential formula and of rank
`0` otherwise. -/
noncomputable def cutRule (k A : V) : V :=
  if (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A then RuleTag.cut k A else RuleTag.cut 0 A

open Classical in
instance cutRule_definable : 𝚺ᴬ₁-Function₂ (cutRule : V → V → V) := by
  unfold cutRule
  apply definableFunction_ite (by definability) (by definability)
  definability

lemma exists_cutRule_eq_cut (k A : V) : ∃ k', cutRule k A = RuleTag.cut k' A := by
  unfold cutRule
  split_ifs
  · use k
  · use 0

lemma cutRank_cutRule_le (k A : V) : RuleTag.cutRank (cutRule k A) ≤ k := by
  unfold cutRule
  split_ifs <;> simp

lemma IsCutFormula.of_cutRule_eq {k' A' : V} (h : IsCutFormula k A)
    (e : cutRule k A = RuleTag.cut k' A') : IsCutFormula k' A' := by
  unfold cutRule at e
  split_ifs at e with hc
  · obtain ⟨rfl, rfl⟩ : k = k' ∧ A = A' := by simpa [RuleTag.cut] using e
    exact h
  obtain ⟨rfl, rfl⟩ : 0 = k' ∧ A = A' := by simpa [RuleTag.cut] using e
  obtain ⟨hs, ⟨i, -, hi⟩ | hn⟩ := h
  · rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · exact ⟨hs, Or.inl ⟨0, le_rfl, hi⟩⟩
    obtain ⟨q, rfl, -⟩ := isSigmaPrenex_succ_iff.mp hi
    have hb : IsBounded (^∃ q) := by
      by_contra hb
      exact hc ⟨⟨q, by simp, rfl⟩, hb⟩
    exact ⟨hs, Or.inl ⟨0, le_rfl, by simpa using hb⟩⟩
  · exact ⟨hs, Or.inr hn⟩

lemma cutRule_eq_cut {k' A' : V} (h : cutRule k A = RuleTag.cut k' A') (hk : 1 ≤ k') :
    k' = k ∧ A' = A ∧ (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A := by
  unfold cutRule at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ : k = k' ∧ A = A' := by simpa [RuleTag.cut] using h
    exact ⟨rfl, rfl, hc⟩
  · obtain ⟨rfl, -⟩ : 0 = k' ∧ A = A' := by simpa [RuleTag.cut] using h
    simp at hk

/-- `r` is the tag of the rule introducing the existential formula `A`. -/
def IsExistentialRuleOf (A r : V) : Prop := fstIdx r = 5 ∧ π₂ (sndIdx r) = A

instance IsExistentialRuleOf.definable :
    𝚫ᴬ₁-Relation (IsExistentialRuleOf : V → V → Prop) := by
  unfold IsExistentialRuleOf
  definability

lemma IsExistentialRuleOf.eq (h : IsExistentialRuleOf A r) :
    r = RuleTag.existential (π₁ (sndIdx r)) A := by
  rcases adjoin_cases r with (rfl | ⟨y, v, rfl⟩)
  · simp [IsExistentialRuleOf, fstIdx_zero] at h
  obtain ⟨h₅, hA⟩ := h
  simp only [fstIdx_adjoin, sndIdx_adjoin] at h₅ hA ⊢
  simp [RuleTag.existential, h₅, ← hA]

@[simp]
lemma isExistentialRuleOf_existential : IsExistentialRuleOf A (RuleTag.existential m A) := by
  simp [IsExistentialRuleOf, RuleTag.existential]

/-! ## Last rules -/

open Classical in
/-- The value of `lastRule c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def lastRuleStep (c r s : V) : V :=
  if fstIdx c = 1 then embeddingRule (data c)
  else if fstIdx c = 3 then RuleTag.accumulation 0
  else if fstIdx c = 4 then cutRule (π₁ (data c)) (π₂ (data c))
  else if fstIdx c = 5 ∧ r = RuleTag.universal (π₁ (data c)) then
    RuleTag.accumulation (π₂ (data c))
  else if fstIdx c = 6 ∧ r = RuleTag.conjunction (π₁ (data c)) then
    RuleTag.accumulation (π₂ (data c))
  else if fstIdx c = 7 ∧ r = RuleTag.disjunction (data c) then RuleTag.accumulation 0
  else if 5 ≤ fstIdx c ∧ fstIdx c ≤ 7 then r
  else if fstIdx c = 8 ∧ IsExistentialRuleOf (π₂ (data c)) s then
    cutRule (π₁ (data c) - 1) (complement (allInstance (π₂ (data c)) (π₁ (sndIdx s))))
  else if fstIdx c = 8 then s
  else if (fstIdx c = 9 ∨ fstIdx c = 10) ∧ 1 ≤ RuleTag.cutRank r then RuleTag.accumulation 0
  else if fstIdx c = 9 ∨ fstIdx c = 10 then r
  else if fstIdx c = 11 then RuleTag.induction (π₁ (data c)) (π₂ (data c))
  else RuleTag.axiomLeaf

open Classical in
instance lastRuleStep_definable : 𝚺ᴬ₁-Function₃ (lastRuleStep : V → V → V → V) := by
  unfold lastRuleStep RuleTag.axiomLeaf
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The last rule of a pre-proof.
- [Fre15, Definition 2.10] -/
noncomputable def lastRule : V → V := recursion lastRuleStep

instance lastRule_definable : 𝚺ᴬ₁-Function₁ (lastRule : V → V) := by
  unfold lastRule
  infer_instance

lemma lastRule_node (t D p q : V) :
    lastRule (node t D p q) = lastRuleStep (node t D p q) (lastRule p) (lastRule q) :=
  recursion_eq lastRuleStep t D p q

@[simp]
lemma lastRule_embedding (d M e X c : V) :
    lastRule (embedding d M e X c) = embeddingRule ⟪d, M, e, X, c⟫ := by
  simp [embedding, lastRule_node, lastRuleStep]

@[simp]
lemma lastRule_axiomLeaf (α Γ : V) : lastRule (axiomLeaf α Γ) = RuleTag.axiomLeaf := by
  have h : ¬(5 : V) ≤ 2 := by exact_mod_cast (by decide : ¬(5 : ℕ) ≤ 2)
  simp [axiomLeaf, lastRule_node, lastRuleStep, h]

@[simp]
lemma lastRule_accumulation (m s p : V) :
    lastRule (accumulation m s p) = RuleTag.accumulation 0 := by
  simp [accumulation, lastRule_node, lastRuleStep]

@[simp]
lemma lastRule_cut (k A p q : V) : lastRule (cut k A p q) = cutRule k A := by
  simp [cut, lastRule_node, lastRuleStep]

private lemma tag_facts :
    ¬(7 : V) < 5 ∧ ¬(7 : V) < 6 ∧ (5 : V) ≤ 6 ∧ (5 : V) ≤ 8 ∧ ¬(8 : V) ≤ 7 ∧ (5 : V) ≤ 9 ∧
      ¬(9 : V) ≤ 7 ∧ (5 : V) ≤ 10 ∧ ¬(10 : V) ≤ 7 ∧ (5 : V) ≤ 11 ∧ ¬(11 : V) ≤ 7 := by
  and_intros <;> norm_num

@[simp]
lemma lastRule_inductionRule (Q v p : V) :
    lastRule (inductionRule Q v p) = RuleTag.induction Q v := by
  simp [inductionRule, lastRule_node, lastRuleStep, tag_facts]

lemma lastRule_inversionAll (A m p : V) :
    lastRule (inversionAll A m p) =
      if lastRule p = RuleTag.universal A then RuleTag.accumulation m else lastRule p := by
  split_ifs with h <;> simp [inversionAll, lastRule_node, lastRuleStep, h, tag_facts]

lemma lastRule_inversionAnd (A j p : V) :
    lastRule (inversionAnd A j p) =
      if lastRule p = RuleTag.conjunction A then RuleTag.accumulation j else lastRule p := by
  split_ifs with h <;> simp [inversionAnd, lastRule_node, lastRuleStep, h, tag_facts]

lemma lastRule_inversionOr (A p : V) :
    lastRule (inversionOr A p) =
      if lastRule p = RuleTag.disjunction A then RuleTag.accumulation 0 else lastRule p := by
  split_ifs with h <;> simp [inversionOr, lastRule_node, lastRuleStep, h, tag_facts]

open Classical in
lemma lastRule_reduction (k A p q : V) :
    lastRule (reduction k A p q) =
      if IsExistentialRuleOf A (lastRule q) then
        cutRule (k - 1) (complement (allInstance A (π₁ (sndIdx (lastRule q)))))
      else lastRule q := by
  split_ifs with h <;> simp [reduction, lastRule_node, lastRuleStep, h, tag_facts]

private lemma lastRule_elimination (ht : t = 9 ∨ t = 10) (p : V) :
    lastRule (node t 0 p 0) =
      if 1 ≤ RuleTag.cutRank (lastRule p) then RuleTag.accumulation 0 else lastRule p := by
  rcases ht with (rfl | rfl) <;> split_ifs with h <;>
    simp [lastRule_node, lastRuleStep, h, tag_facts]

lemma lastRule_cutEliminationZero (p : V) :
    lastRule (cutEliminationZero p) =
      if 1 ≤ RuleTag.cutRank (lastRule p) then RuleTag.accumulation 0 else lastRule p :=
  lastRule_elimination (Or.inl rfl) p

lemma lastRule_cutElimination (p : V) :
    lastRule (cutElimination p) =
      if 1 ≤ RuleTag.cutRank (lastRule p) then RuleTag.accumulation 0 else lastRule p :=
  lastRule_elimination (Or.inr rfl) p

/-! ## Step-down arguments -/

open Classical in
/-- The step-down argument `α + s` of the reduction of a pre-proof with ordinal tag `α` against a
pre-proof with step-down argument `s`, or the identity on `0` if it is not well-typed. -/
noncomputable def reductionStep (α s : V) : V :=
  if WellTyped (StepDownArgument.add α s) then StepDownArgument.add α s else identity 0

open Classical in
instance reductionStep_definable : 𝚺ᴬ₁-Function₂ (reductionStep : V → V → V) := by
  unfold reductionStep
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The coefficient `2` of the lifted step-down argument of a cut elimination of `p` whose last
rule is a cut of positive rank, and `1` otherwise. -/
noncomputable def eliminationCoefficient (p : V) : V :=
  if 1 ≤ RuleTag.cutRank (lastRule p) then 2 else 1

open Classical in
/-- The summand `2` of the lifted step-down argument of a cut elimination of `p` whose last rule
introduces an existential formula, and `1` otherwise. -/
noncomputable def eliminationSummand (p : V) : V := if fstIdx (lastRule p) = 5 then 2 else 1

open Classical in
instance eliminationCoefficient_definable :
    𝚺ᴬ₁-Function₁ (eliminationCoefficient : V → V) := by
  unfold eliminationCoefficient
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
instance eliminationSummand_definable : 𝚺ᴬ₁-Function₁ (eliminationSummand : V → V) := by
  unfold eliminationSummand
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The value of `lastStep c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def lastStepStep (c r s : V) : V :=
  if fstIdx c = 1 then embeddingStep (data c)
  else if fstIdx c = 2 then identity (π₁ (data c))
  else if fstIdx c = 3 then π₂ (data c)
  else if fstIdx c = 4 then identity (addTerm (ordinalTag (left c)) 0 1)
  else if 5 ≤ fstIdx c ∧ fstIdx c ≤ 7 then r
  else if fstIdx c = 8 then reductionStep (ordinalTag (left c)) s
  else if fstIdx c = 9 then
    threePowLift (eliminationCoefficient (left c)) (eliminationSummand (left c)) r
  else if fstIdx c = 10 then
    omegaPowLift (eliminationCoefficient (left c)) (eliminationSummand (left c)) r
  else if fstIdx c = 11 then identity (addTerm (ordinalTag (left c)) 0 2)
  else identity 0

open Classical in
instance lastStepStep_definable : 𝚺ᴬ₁-Function₃ (lastStepStep : V → V → V → V) := by
  unfold lastStepStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The step-down argument of a pre-proof.
- [Fre15, Definition 2.10] -/
noncomputable def lastStep : V → V := recursion lastStepStep

instance lastStep_definable : 𝚺ᴬ₁-Function₁ (lastStep : V → V) := by
  unfold lastStep
  infer_instance

lemma lastStep_node (t D p q : V) :
    lastStep (node t D p q) = lastStepStep (node t D p q) (lastStep p) (lastStep q) :=
  recursion_eq lastStepStep t D p q

@[simp]
lemma lastStep_accumulation (m s p : V) : lastStep (accumulation m s p) = s := by
  simp [accumulation, lastStep_node, lastStepStep]

@[simp]
lemma lastStep_cut (k A p q : V) :
    lastStep (cut k A p q) = identity (addTerm (ordinalTag p) 0 1) := by
  simp [cut, lastStep_node, lastStepStep]

@[simp]
lemma lastStep_embedding (d M e X c : V) :
    lastStep (embedding d M e X c) = embeddingStep ⟪d, M, e, X, c⟫ := by
  simp [embedding, lastStep_node, lastStepStep]

@[simp]
lemma lastStep_inversionAll (A m p : V) : lastStep (inversionAll A m p) = lastStep p := by
  simp [inversionAll, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_inversionAnd (A j p : V) : lastStep (inversionAnd A j p) = lastStep p := by
  simp [inversionAnd, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_inversionOr (A p : V) : lastStep (inversionOr A p) = lastStep p := by
  simp [inversionOr, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_reduction (k A p q : V) :
    lastStep (reduction k A p q) = reductionStep (ordinalTag p) (lastStep q) := by
  simp [reduction, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_cutEliminationZero (p : V) :
    lastStep (cutEliminationZero p) =
      threePowLift (eliminationCoefficient p) (eliminationSummand p) (lastStep p) := by
  simp [cutEliminationZero, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_cutElimination (p : V) :
    lastStep (cutElimination p) =
      omegaPowLift (eliminationCoefficient p) (eliminationSummand p) (lastStep p) := by
  simp [cutElimination, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_inductionRule (Q v p : V) :
    lastStep (inductionRule Q v p) = identity (addTerm (ordinalTag p) 0 2) := by
  simp [inductionRule, lastStep_node, lastStepStep, tag_facts]

/-! ## Immediate subproofs -/

/-- For the reduction `c` whose right subterm ends with the rule introducing its cut formula
`∃ x, C(x)` from `C(m)`, the reduction of the left subterm against `P` deriving `C(m)`, raised by
an accumulation. -/
noncomputable def crucialInstancePremise (c P : V) : V :=
  accumulation 0
    (identity (addTerm (meshingSum (ordinalTag (left c)) (ordinalTag P)) 0 1))
    (reduction (π₁ (data c)) (π₂ (data c)) (left c) P)

instance crucialInstancePremise_definable :
    𝚺ᴬ₁-Function₂ (crucialInstancePremise : V → V → V) := by
  unfold crucialInstancePremise
  definability

/-- For the reduction `c` whose right subterm ends with the rule introducing its cut formula
`∃ x, C(x)` from `C(m)`, the inversion at `m` of the left subterm deriving `¬∃ x, C(x)`. -/
noncomputable def crucialInversion (c : V) : V :=
  inversionAll (complement (π₂ (data c))) (π₁ (sndIdx (lastRule (right c)))) (left c)

instance crucialInversion_definable : 𝚺ᴬ₁-Function₁ (crucialInversion : V → V) := by
  unfold crucialInversion
  definability

open Classical in
/-- For the reduction `c` whose right subterm ends with the rule introducing its cut formula
`∃ x, C(x)` from `C(m)`, the cut of `crucialInversion c` deriving `¬C(m)` and `m ∉ N` with the
reduction of the left subterm against `P` deriving `m ∈ N`. -/
noncomputable def crucialInversionPremise (c P : V) : V :=
  if ordinalTag P ≠ 0 ∧
      WellTyped (StepDownArgument.add (ordinalTag (left c)) (toOne (ordinalTag P))) then
    cut 0 (natMem (π₁ (sndIdx (lastRule (right c)))))
      (accumulation 0 (StepDownArgument.add (ordinalTag (left c)) (toOne (ordinalTag P)))
        (crucialInversion c))
      (reduction (π₁ (data c)) (π₂ (data c)) (left c) P)
  else cut 0 (natMem (π₁ (sndIdx (lastRule (right c))))) (crucialInversion c)
      (reduction (π₁ (data c)) (π₂ (data c)) (left c) P)

open Classical in
instance crucialInversionPremise_definable :
    𝚺ᴬ₁-Function₂ (crucialInversionPremise : V → V → V) := by
  unfold crucialInversionPremise
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `i`-th immediate subproof of the reduction `c`, given the triple `b` of the `0`-th, the
`1`-st and the `i`-th immediate subproofs of its right subterm. -/
noncomputable def reductionPremise (c i b : V) : V :=
  if IsExistentialRuleOf (π₂ (data c)) (lastRule (right c)) ∧ i = 1 then
    crucialInversionPremise c (π₁ b)
  else if IsExistentialRuleOf (π₂ (data c)) (lastRule (right c)) then
    crucialInstancePremise c (π₁ (π₂ b))
  else reduction (π₁ (data c)) (π₂ (data c)) (left c) (π₂ (π₂ b))

open Classical in
instance reductionPremise_definable : 𝚺ᴬ₁-Function₃ (reductionPremise : V → V → V → V) := by
  unfold reductionPremise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The immediate subproof of the cut elimination `c`, given the triple `a` of the `0`-th, the
`1`-st and the `i`-th immediate subproofs of its subterm: the reduction of the cut eliminations
of the premises of a cut of positive rank, and the cut elimination of the `i`-th immediate
subproof otherwise. -/
noncomputable def eliminationPremise (c a : V) : V :=
  if 1 ≤ RuleTag.cutRank (lastRule (left c)) then
    reduction (π₁ (sndIdx (lastRule (left c)))) (π₂ (sndIdx (lastRule (left c))))
      (node (fstIdx c) 0 (π₁ a) 0) (node (fstIdx c) 0 (π₁ (π₂ a)) 0)
  else node (fstIdx c) 0 (π₂ (π₂ a)) 0

open Classical in
instance eliminationPremise_definable : 𝚺ᴬ₁-Function₂ (eliminationPremise : V → V → V) := by
  unfold eliminationPremise
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `i`-th immediate subproof of the induction rule with data `D = ⟪Q, v⟫` applied to `P`: the
base for `i = 0`, the step from `i - 1` to `i` for `0 < i ≤ v`, and the negation of the instance at
`v` for `v < i`. -/
noncomputable def inductionRulePremise (D P i : V) : V :=
  if i = 0 then inductionBase (inductionAxiomInstance (π₁ D) (π₂ D)) P
  else if i ≤ π₂ D then inductionStep (inductionAxiomInstance (π₁ D) (π₂ D)) P (π₂ D) (i - 1)
  else inductionNegation (inductionAxiomInstance (π₁ D) (π₂ D)) P

open Classical in
instance inductionRulePremise_definable :
    𝚺ᴬ₁-Function₃ (inductionRulePremise : V → V → V → V) := by
  unfold inductionRulePremise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `i`-th immediate subproof of `c`, given the triples `a` and `b` of the `0`-th, the `1`-st
and the `i`-th immediate subproofs of its immediate subterms. -/
noncomputable def premiseStep (c i a b : V) : V :=
  if lastRule c = RuleTag.axiomLeaf then c
  else if fstIdx c = 1 then embeddingPremise (data c) i
  else if fstIdx c = 3 then left c
  else if fstIdx c = 4 ∧ i = 1 then right c
  else if fstIdx c = 4 then left c
  else if 5 ≤ fstIdx c ∧ fstIdx c ≤ 7 then node (fstIdx c) (data c) (π₂ (π₂ a)) 0
  else if fstIdx c = 8 then reductionPremise c i b
  else if fstIdx c = 9 ∨ fstIdx c = 10 then eliminationPremise c a
  else if fstIdx c = 11 then inductionRulePremise (data c) (left c) i
  else c

open Classical in
instance premiseStep_definable : 𝚺ᴬ₁-Function₄ (premiseStep : V → V → V → V → V) := by
  unfold premiseStep RuleTag.axiomLeaf
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The value of `premisePair c`, given its values `a` and `b` at the immediate subterms. -/
noncomputable def premisePairStep (c a b : V) : V :=
  ⟪premiseStep c 0 ⟪π₁ a, π₂ a, π₁ a⟫ ⟪π₁ b, π₂ b, π₁ b⟫,
    premiseStep c 1 ⟪π₁ a, π₂ a, π₂ a⟫ ⟪π₁ b, π₂ b, π₂ b⟫⟫

instance premisePairStep_definable : 𝚺ᴬ₁-Function₃ (premisePairStep : V → V → V → V) := by
  unfold premisePairStep
  definability

/-- The pair of the `0`-th and the `1`-st immediate subproofs of a pre-proof. -/
noncomputable def premisePair : V → V := recursion premisePairStep

instance premisePair_definable : 𝚺ᴬ₁-Function₁ (premisePair : V → V) := by
  unfold premisePair
  infer_instance

/-- The position `⟪left c, n⟫` for `x = ⟪c, n⟫`. -/
noncomputable def leftPosition (x : V) : V := ⟪left (π₁ x), π₂ x⟫

/-- The position `⟪right c, n⟫` for `x = ⟪c, n⟫`. -/
noncomputable def rightPosition (x : V) : V := ⟪right (π₁ x), π₂ x⟫

instance leftPosition_definable : 𝚺ᴬ₁-Function₁ (leftPosition : V → V) := by
  unfold leftPosition
  definability

instance rightPosition_definable : 𝚺ᴬ₁-Function₁ (rightPosition : V → V) := by
  unfold rightPosition
  definability

/-- The value of `premiseAt` at `x = ⟪c, n⟫`, given its values `a` and `b` at the positions of
the immediate subterms. -/
noncomputable def premiseAtStep (x a b : V) : V :=
  premiseStep (π₁ x) (π₂ x)
    ⟪π₁ (premisePair (left (π₁ x))), π₂ (premisePair (left (π₁ x))), a⟫
    ⟪π₁ (premisePair (right (π₁ x))), π₂ (premisePair (right (π₁ x))), b⟫

instance premiseAtStep_definable : 𝚺ᴬ₁-Function₃ (premiseAtStep : V → V → V → V) := by
  unfold premiseAtStep
  definability

/-- The `n`-th immediate subproof of a pre-proof, computed along its immediate subterms for a
fixed `n`. -/
noncomputable def premiseAt (p n : V) : V :=
  CourseOfValues.TreeRec.result leftPosition rightPosition premiseAtStep ⟪p, n⟫

instance premiseAt_definable : 𝚺ᴬ₁-Function₂ (premiseAt : V → V → V) := by
  unfold premiseAt
  definability

open Classical in
/-- The `n`-th immediate subproof of a pre-proof.
- [Fre15, Definition 2.10] -/
noncomputable def premise (p n : V) : V :=
  if n = 0 then π₁ (premisePair p) else if n = 1 then π₂ (premisePair p) else premiseAt p n

open Classical in
instance premise_definable : 𝚺ᴬ₁-Function₂ (premise : V → V → V) := by
  unfold premise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

lemma premise_node (t D p q n : V) :
    premise (node t D p q) n =
      premiseStep (node t D p q) n ⟪premise p 0, premise p 1, premise p n⟫
        ⟪premise q 0, premise q 1, premise q n⟫ := by
  rcases eq_or_ne n 0 with (rfl | hn₀)
  · simp [premise, premisePair, recursion_eq, premisePairStep]
  rcases eq_or_ne n 1 with (rfl | hn₁)
  · simp [premise, premisePair, recursion_eq, premisePairStep]
  have hl : leftPosition ⟪node t D p q, n⟫ < (⟪node t D p q, n⟫ : V) := by
    simpa [leftPosition] using pair_lt_pair_left (left_lt (node_ne_zero t D p q)) n
  have hr : rightPosition ⟪node t D p q, n⟫ < (⟪node t D p q, n⟫ : V) := by
    simpa [rightPosition] using pair_lt_pair_left (right_lt (node_ne_zero t D p q)) n
  simp only [premise, hn₀, hn₁, ite_false]
  rw [premiseAt, CourseOfValues.TreeRec.result_eq_of_lt hl hr]
  simp [premiseAtStep, leftPosition, rightPosition, premiseAt]

/-- A pre-proof whose last rule is the axiom rule is its own immediate subproof.
- [Fre15, Lemma 2.11] -/
lemma premise_eq_self (h : lastRule p = RuleTag.axiomLeaf) (n : V) : premise p n = p := by
  have hstep (i a b : V) : premiseStep p i a b = p := by simp [premiseStep, h]
  unfold premise
  split_ifs
  · rw [premisePair, recursion, CourseOfValues.TreeRec.result_eq]
    simp [premisePairStep, hstep]
  · rw [premisePair, recursion, CourseOfValues.TreeRec.result_eq]
    simp [premisePairStep, hstep]
  · rw [premiseAt, CourseOfValues.TreeRec.result_eq]
    simp [premiseAtStep, hstep]

@[simp]
lemma premise_axiomLeaf (α Γ n : V) : premise (axiomLeaf α Γ) n = axiomLeaf α Γ :=
  premise_eq_self (by simp) n

@[simp]
lemma premise_accumulation (m s p n : V) : premise (accumulation m s p) n = p := by
  have hne : lastRule (accumulation m s p) ≠ RuleTag.axiomLeaf := by
    simp [RuleTag.axiomLeaf, RuleTag.accumulation]
  rw [accumulation] at hne ⊢
  rw [premise_node, premiseStep]
  simp [hne]

@[simp]
lemma premise_cut (k A p q n : V) : premise (cut k A p q) n = if n = 1 then q else p := by
  obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut k A
  have hne : lastRule (cut k A p q) ≠ RuleTag.axiomLeaf := by
    simp [hk', RuleTag.axiomLeaf, RuleTag.cut]
  rw [cut] at hne ⊢
  rw [premise_node, premiseStep]
  split_ifs <;> simp_all

lemma premise_embedding (h : embeddingRule ⟪d, M, e, X, c⟫ ≠ RuleTag.axiomLeaf) (n : V) :
    premise (embedding d M e X c) n = embeddingPremise ⟪d, M, e, X, c⟫ n := by
  rw [← lastRule_embedding] at h
  rw [embedding] at h ⊢
  rw [premise_node, premiseStep]
  simp [h]

private lemma premise_inversion (ht : 5 ≤ t ∧ t ≤ 7)
    (hr : lastRule (node t D p 0) = RuleTag.axiomLeaf → lastRule p = RuleTag.axiomLeaf) (n : V) :
    premise (node t D p 0) n = node t D (premise p n) 0 := by
  by_cases h : lastRule (node t D p 0) = RuleTag.axiomLeaf
  · rw [premise_eq_self h, premise_eq_self (hr h)]
  have h₁ : t ≠ 1 := by
    rintro rfl
    norm_num at ht
  have h₃ : t ≠ 3 := by
    rintro rfl
    norm_num at ht
  have h₄ : t ≠ 4 := by
    rintro rfl
    norm_num at ht
  rw [premise_node, premiseStep]
  simp [h, h₁, h₃, h₄, ht]

@[simp]
lemma premise_inversionAll (A m p n : V) :
    premise (inversionAll A m p) n = inversionAll A m (premise p n) := by
  apply premise_inversion (by norm_num)
  intro h
  rw [← inversionAll, lastRule_inversionAll] at h
  split_ifs at h
  · simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h
  · exact h

@[simp]
lemma premise_inversionAnd (A j p n : V) :
    premise (inversionAnd A j p) n = inversionAnd A j (premise p n) := by
  apply premise_inversion (by norm_num)
  intro h
  rw [← inversionAnd, lastRule_inversionAnd] at h
  split_ifs at h
  · simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h
  · exact h

@[simp]
lemma premise_inversionOr (A p n : V) :
    premise (inversionOr A p) n = inversionOr A (premise p n) := by
  apply premise_inversion (by norm_num)
  intro h
  rw [← inversionOr, lastRule_inversionOr] at h
  split_ifs at h
  · simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h
  · exact h

lemma premise_reduction (k A p q n : V) :
    premise (reduction k A p q) n =
      reductionPremise (reduction k A p q) n ⟪premise q 0, premise q 1, premise q n⟫ := by
  by_cases h : lastRule (reduction k A p q) = RuleTag.axiomLeaf
  · have hq : lastRule q = RuleTag.axiomLeaf := by
      rw [lastRule_reduction] at h
      split_ifs at h
      · obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut (k - 1)
          (complement (allInstance A (π₁ (sndIdx (lastRule q)))))
        simp [hk', RuleTag.cut, RuleTag.axiomLeaf] at h
      · exact h
    have hne : ¬IsExistentialRuleOf A (lastRule q) := by
      simp [IsExistentialRuleOf, hq, RuleTag.axiomLeaf]
    rw [premise_eq_self h]
    simp [reductionPremise, reduction, hne, premise_eq_self hq]
  rw [reduction] at h ⊢
  rw [premise_node, premiseStep]
  simp [h, tag_facts]

lemma premise_reduction_of_not (h : ¬IsExistentialRuleOf A (lastRule q)) (n : V) :
    premise (reduction k A p q) n = reduction k A p (premise q n) := by
  rw [premise_reduction]
  simp [reductionPremise, reduction, h]

lemma premise_reduction_one (h : IsExistentialRuleOf A (lastRule q)) :
    premise (reduction k A p q) 1 = crucialInversionPremise (reduction k A p q) (premise q 0) := by
  rw [premise_reduction, reductionPremise]
  simp [reduction, h]

lemma premise_reduction_of_ne_one (h : IsExistentialRuleOf A (lastRule q)) (hn : n ≠ 1) :
    premise (reduction k A p q) n = crucialInstancePremise (reduction k A p q) (premise q 1) := by
  rw [premise_reduction, reductionPremise]
  simp [reduction, h, hn]

private lemma premise_elimination (ht : t = 9 ∨ t = 10) (n : V) :
    premise (node t 0 p 0) n =
      if 1 ≤ RuleTag.cutRank (lastRule p) then
        reduction (π₁ (sndIdx (lastRule p))) (π₂ (sndIdx (lastRule p)))
          (node t 0 (premise p 0) 0) (node t 0 (premise p 1) 0)
      else node t 0 (premise p n) 0 := by
  by_cases h : lastRule (node t 0 p 0) = RuleTag.axiomLeaf
  · have hp : lastRule p = RuleTag.axiomLeaf ∧ ¬1 ≤ RuleTag.cutRank (lastRule p) := by
      rw [lastRule_elimination ht] at h
      split_ifs at h with hc
      · simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h
      · exact ⟨h, hc⟩
    rw [premise_eq_self h, ite_eq_right hp.2, premise_eq_self hp.1]
  rw [premise_node, premiseStep]
  rcases ht with (rfl | rfl) <;> simp [h, tag_facts, eliminationPremise]

lemma premise_cutEliminationZero_of_cut (h : lastRule p = RuleTag.cut k A) (hk : 1 ≤ k)
    (n : V) :
    premise (cutEliminationZero p) n =
      reduction k A (cutEliminationZero (premise p 0)) (cutEliminationZero (premise p 1)) := by
  simp only [cutEliminationZero]
  rw [premise_elimination (Or.inl rfl), h, RuleTag.cutRank_cut, ite_eq_left hk]
  simp [RuleTag.cut]

lemma premise_cutEliminationZero (h : RuleTag.cutRank (lastRule p) = 0) (n : V) :
    premise (cutEliminationZero p) n = cutEliminationZero (premise p n) := by
  simp only [cutEliminationZero]
  rw [premise_elimination (Or.inl rfl), h]
  simp

lemma premise_cutElimination_of_cut (h : lastRule p = RuleTag.cut k A) (hk : 1 ≤ k) (n : V) :
    premise (cutElimination p) n =
      reduction k A (cutElimination (premise p 0)) (cutElimination (premise p 1)) := by
  simp only [cutElimination]
  rw [premise_elimination (Or.inr rfl), h, RuleTag.cutRank_cut, ite_eq_left hk]
  simp [RuleTag.cut]

lemma premise_cutElimination (h : RuleTag.cutRank (lastRule p) = 0) (n : V) :
    premise (cutElimination p) n = cutElimination (premise p n) := by
  simp only [cutElimination]
  rw [premise_elimination (Or.inr rfl), h]
  simp

lemma premise_inductionRule (Q v p n : V) :
    premise (inductionRule Q v p) n = inductionRulePremise ⟪Q, v⟫ p n := by
  have hne : lastRule (inductionRule Q v p) ≠ RuleTag.axiomLeaf := by
    simp [RuleTag.axiomLeaf, RuleTag.induction]
  rw [inductionRule] at hne ⊢
  rw [premise_node, premiseStep]
  simp [hne, tag_facts]

/-! ## Local correctness -/

open OrdinalNotation StepDownArgument

open Classical in
/-- The base of the step-downs of `p`: `natBound (endSequent p)` if `p` has accumulation rank `0`,
and `threePow (natBound (endSequent p) + 1)` otherwise.
- [Fre15, p. 11] -/
noncomputable def stepBase (p : V) : V :=
  if accumulationRank p = 0 then natBound (endSequent p)
  else threePow (natBound (endSequent p) + 1)

open Classical in
instance stepBase_definable : 𝚺ᴬ₁-Function₁ (stepBase : V → V) := by
  unfold stepBase
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The cut rank of `p` bounds that of its last rule and that of its `n`-th immediate subproof.
- [Fre15, Definition 2.13] -/
def IsCutCorrectAt (p n : V) : Prop :=
  RuleTag.cutRank (lastRule p) ≤ cutRank p ∧ cutRank (premise p n) ≤ cutRank p

/-- The accumulation rank of `p` bounds that of its `n`-th immediate subproof.
- [Fre15, Definition 2.13] -/
def IsAccumulationCorrectAt (p n : V) : Prop := accumulationRank (premise p n) ≤ accumulationRank p

/-- The ordinal tag of `p` is at least `2` if its last rule is the axiom rule, and otherwise the
step-down argument of `p` leads from the ordinal tag of its `n`-th immediate subproof plus `2`,
for a rule introducing an existential formula, or plus `1` to the ordinal tag of `p`, with base at
most `stepBase p`.
- [Fre15, Definition 2.13] -/
def IsStepCorrectAt (p n : V) : Prop :=
  (lastRule p = RuleTag.axiomLeaf → Lt (oadd 0 1 0) (ordinalTag p)) ∧
    (fstIdx (lastRule p) = 5 →
      Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 2) (stepBase p) (ordinalTag p)) ∧
    (lastRule p ≠ RuleTag.axiomLeaf → fstIdx (lastRule p) ≠ 5 →
      Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 1) (stepBase p) (ordinalTag p))

/-- A last induction rule of `p` up to `v` inducts on a `𝚺ᴬ₁` prenex formula `Q`, has `v` bounded
by the end-sequent of `p`, and the end-sequent of the `n`-th immediate subproof of `p` fits it. -/
def IsInductionCorrectAt (p n : V) : Prop :=
  ∀ Q < lastRule p, ∀ v < lastRule p, lastRule p = RuleTag.induction Q v →
    (ℒₒᵣ).IsSemisentence 1 Q ∧ (∃ i ≤ 1, IsSigmaPrenex i Q) ∧ v ≤ natBound (endSequent p) ∧
    (n = 0 → endSequent (premise p n) ⊆ insert (inductionInstance Q 0) (endSequent p)) ∧
    (0 < n → n ≤ v → endSequent (premise p n) ⊆ insert (complement (inductionInstance Q (n - 1)))
      (insert (inductionInstance Q n) (endSequent p))) ∧
    (v < n → endSequent (premise p n) ⊆ insert (complement (inductionInstance Q v)) (endSequent p))

/-- The end-sequents of `p` and of its immediate subproofs fit the last rule of `p`, a last rule
cutting at rank `k` cuts a cut formula of rank `k`, unbounded and existential if `1 ≤ k`, a last
universal rule introduces an unbounded formula, and a last induction rule up to `v` inducts on a
`𝚺ᴬ₁` prenex formula and has `v` bounded by its end-sequent.
- [Fre15, Definition 2.13] -/
def IsEndCorrectAt (p n : V) : Prop :=
  (lastRule p = RuleTag.axiomLeaf → IsAxiom (endSequent p)) ∧
    (lastRule p = RuleTag.accumulation n → endSequent (premise p n) ⊆ endSequent p) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.disjunction A →
      (∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋎ A₁) ∧ A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (π₁ (sndIdx A)) (insert (π₂ (sndIdx A)) (endSequent p))) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.conjunction A →
      (∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋏ A₁) ∧ A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (π₁ (sndIdx A)) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert (π₂ (sndIdx A)) (endSequent p)) ∧
    (∀ k < lastRule p, ∀ A < lastRule p, lastRule p = RuleTag.cut k A →
      IsCutFormula k A ∧ (1 ≤ k → (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A) ∧
      endSequent (premise p 0) ⊆ insert (complement A) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert A (endSequent p)) ∧
    (∀ m < lastRule p, ∀ A < lastRule p, lastRule p = RuleTag.existential m A →
      (∃ B < A, A = ^∃ B) ∧ A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (natMem m) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert (allInstance A m) (endSequent p)) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.universal A →
      (∃ B < A, A = ^∀ B) ∧ ¬IsBounded A ∧ A ∈ endSequent p ∧
      endSequent (premise p n) ⊆ insert (natNotMem n) (insert (allInstance A n) (endSequent p))) ∧
    IsInductionCorrectAt p n

/-- The local correctness of `p` at its `n`-th immediate subproof.
- [Fre15, Definition 2.13] -/
def IsLocallyCorrectAt (p n : V) : Prop :=
  IsCutCorrectAt p n ∧ IsAccumulationCorrectAt p n ∧ IsStepCorrectAt p n ∧ IsEndCorrectAt p n

/-- `p` is locally correct at each of its immediate subproofs.
- [Fre15, Definition 2.13] -/
def IsLocallyCorrect (p : V) : Prop := ∀ n, IsLocallyCorrectAt p n

instance IsCutCorrectAt.definable : 𝚫ᴬ₁-Relation (IsCutCorrectAt : V → V → Prop) := by
  unfold IsCutCorrectAt
  definability

instance IsAccumulationCorrectAt.definable :
    𝚫ᴬ₁-Relation (IsAccumulationCorrectAt : V → V → Prop) := by
  unfold IsAccumulationCorrectAt
  definability

instance IsStepCorrectAt.definable : 𝚫ᴬ₁-Relation (IsStepCorrectAt : V → V → Prop) := by
  unfold IsStepCorrectAt Shows WellTyped RuleTag.axiomLeaf
  definability

instance IsInductionCorrectAt.definable :
    𝚫ᴬ₁-Relation (IsInductionCorrectAt : V → V → Prop) := by
  unfold IsInductionCorrectAt
  definability

instance IsEndCorrectAt.definable : 𝚫ᴬ₁-Relation (IsEndCorrectAt : V → V → Prop) := by
  unfold IsEndCorrectAt RuleTag.axiomLeaf
  definability

instance IsLocallyCorrectAt.definable : 𝚫ᴬ₁-Relation (IsLocallyCorrectAt : V → V → Prop) := by
  unfold IsLocallyCorrectAt
  definability

instance IsLocallyCorrect.definable : 𝚷ᴬ₁-Predicate (IsLocallyCorrect : V → Prop) := by
  unfold IsLocallyCorrect
  definability

/-! ## Local correctness of axioms, accumulations and cuts -/

lemma natBound_le_stepBase (p : V) : natBound (endSequent p) ≤ stepBase p := by
  unfold stepBase
  split_ifs
  · rfl
  · exact le_of_lt (lt_of_le_of_lt le_self_add (lt_threePow _))

/-- A pre-proof whose last rule is the axiom rule is locally correct when its end-sequent is an
axiom and its ordinal tag is at least `2`. -/
lemma isLocallyCorrectAt_of_lastRule_eq_axiomLeaf (h : lastRule p = RuleTag.axiomLeaf)
    (hΓ : IsAxiom (endSequent p)) (hα : Lt (oadd 0 1 0) (ordinalTag p)) (n : V) :
    IsLocallyCorrectAt p n := by
  have hp := premise_eq_self h n
  simp [IsLocallyCorrectAt, IsCutCorrectAt, IsAccumulationCorrectAt, IsStepCorrectAt,
    IsEndCorrectAt, IsInductionCorrectAt, h, hp, hΓ, hα, RuleTag.cutRank_of_ne,
    RuleTag.axiomLeaf, RuleTag.accumulation, RuleTag.disjunction, RuleTag.conjunction, RuleTag.cut,
    RuleTag.existential, RuleTag.universal, RuleTag.induction]

lemma isLocallyCorrectAt_axiomLeaf (h : IsProper (axiomLeaf α Γ)) (n : V) :
    IsLocallyCorrectAt (axiomLeaf α Γ) n := by
  obtain ⟨-, hΓ, -, hα⟩ := isProper_axiomLeaf.mp h
  exact isLocallyCorrectAt_of_lastRule_eq_axiomLeaf (by simp) (by simpa using hΓ)
    (by simpa using hα) n

lemma isLocallyCorrectAt_accumulation (h : IsProper (accumulation m s p)) (n : V) :
    IsLocallyCorrectAt (accumulation m s p) n := by
  have hs := (isProper_accumulation.mp h).1
  simp [IsLocallyCorrectAt, IsCutCorrectAt, IsAccumulationCorrectAt, IsStepCorrectAt,
    IsEndCorrectAt, IsInductionCorrectAt, RuleTag.cutRank_of_ne, RuleTag.axiomLeaf,
    RuleTag.accumulation, RuleTag.disjunction, RuleTag.conjunction, RuleTag.cut,
    RuleTag.existential, RuleTag.universal, RuleTag.induction, hs.mono (natBound_le_stepBase _),
    endSequent_subset_accumulation]

lemma isStepCorrectAt_of_shows (h₀ : lastRule p ≠ RuleTag.axiomLeaf)
    (h₅ : fstIdx (lastRule p) ≠ 5)
    (h : Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 1) (stepBase p) (ordinalTag p)) :
    IsStepCorrectAt p n := by
  unfold IsStepCorrectAt
  and_intros
  · intro h'
    exact absurd h' h₀
  · intro h'
    exact absurd h' h₅
  · intro _ _
    exact h

lemma isStepCorrectAt_of_shows_existential (h₅ : fstIdx (lastRule p) = 5)
    (h : Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 2) (stepBase p) (ordinalTag p)) :
    IsStepCorrectAt p n := by
  unfold IsStepCorrectAt
  and_intros
  · intro h'
    simp [h', RuleTag.axiomLeaf] at h₅
  · intro _
    exact h
  · intro _ h'
    exact absurd h₅ h'

lemma isEndCorrectAt_of_lastRule_eq_cut (h : lastRule p = RuleTag.cut k A)
    (hA : IsCutFormula k A) (hk : 1 ≤ k → (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A)
    (h₀ : endSequent (premise p 0) ⊆ insert (complement A) (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert A (endSequent p)) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  all_goals first
    | (intro h'; simp [RuleTag.cut, RuleTag.axiomLeaf, RuleTag.accumulation] at h')
    | (intro _ _ h'; simp [RuleTag.cut, RuleTag.disjunction, RuleTag.conjunction,
        RuleTag.universal] at h')
    | (intro k' _ A' _ h'
       obtain ⟨rfl, rfl⟩ : k = k' ∧ A = A' := by simpa [RuleTag.cut] using h'
       exact ⟨hA, hk, h₀, h₁⟩)
    | (intro _ _ _ _ h'; simp [RuleTag.cut, RuleTag.existential, RuleTag.induction] at h')

lemma isEndCorrectAt_of_lastRule_eq_conjunction {B C : V}
    (h : lastRule p = RuleTag.conjunction (B ^⋏ C)) (hA : B ^⋏ C ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert B (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert C (endSequent p)) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.conjunction, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.conjunction, RuleTag.accumulation] at h'
  · intro _ _ h'
    simp [RuleTag.conjunction, RuleTag.disjunction] at h'
  · intro A' _ h'
    obtain rfl : B ^⋏ C = A' := by simpa [RuleTag.conjunction] using h'
    exact ⟨⟨B, lt_K!_left _ _, C, lt_K!_right _ _, rfl⟩, by
      simpa [qqAnd, sndIdx] using ⟨hA, h₀, h₁⟩⟩
  · intro _ _ _ _ h'
    simp [RuleTag.conjunction, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.conjunction, RuleTag.existential] at h'
  · intro _ _ h'
    simp [RuleTag.conjunction, RuleTag.universal] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.conjunction, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_disjunction {B C : V}
    (h : lastRule p = RuleTag.disjunction (B ^⋎ C)) (hA : B ^⋎ C ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert B (insert C (endSequent p))) (n : V) :
    IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.disjunction, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.disjunction, RuleTag.accumulation] at h'
  · intro A' _ h'
    obtain rfl : B ^⋎ C = A' := by simpa [RuleTag.disjunction] using h'
    exact ⟨⟨B, lt_or_left _ _, C, lt_or_right _ _, rfl⟩, by simpa [qqOr, sndIdx] using ⟨hA, h₀⟩⟩
  · intro _ _ h'
    simp [RuleTag.disjunction, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.disjunction, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.disjunction, RuleTag.existential] at h'
  · intro _ _ h'
    simp [RuleTag.disjunction, RuleTag.universal] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.disjunction, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_accumulation (h : lastRule p = RuleTag.accumulation m)
    (h₀ : endSequent (premise p m) ⊆ endSequent p) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h'
  · intro h'
    obtain rfl : n = m := by simpa [RuleTag.accumulation, eq_comm] using h'
    exact h₀
  · intro _ _ h'
    simp [RuleTag.accumulation, RuleTag.disjunction] at h'
  · intro _ _ h'
    simp [RuleTag.accumulation, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.accumulation, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.accumulation, RuleTag.existential] at h'
  · intro _ _ h'
    simp [RuleTag.accumulation, RuleTag.universal] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.accumulation, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_universal (h : lastRule p = RuleTag.universal A)
    (hB : ∃ B < A, A = ^∀ B) (hb : ¬IsBounded A) (hA : A ∈ endSequent p)
    (h₁ : endSequent (premise p n) ⊆
      insert (natNotMem n) (insert (allInstance A n) (endSequent p))) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.universal, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.universal, RuleTag.accumulation] at h'
  · intro _ _ h'
    simp [RuleTag.universal, RuleTag.disjunction] at h'
  · intro _ _ h'
    simp [RuleTag.universal, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.universal, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.universal, RuleTag.existential] at h'
  · intro A' _ h'
    obtain rfl : A = A' := by simpa [RuleTag.universal] using h'
    exact ⟨hB, hb, hA, h₁⟩
  · intro _ _ _ _ h'
    simp [RuleTag.universal, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_existential (h : lastRule p = RuleTag.existential m A)
    (hB : ∃ B < A, A = ^∃ B) (hA : A ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert (natMem m) (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert (allInstance A m) (endSequent p)) (n : V) :
    IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.existential, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.existential, RuleTag.accumulation] at h'
  · intro _ _ h'
    simp [RuleTag.existential, RuleTag.disjunction] at h'
  · intro _ _ h'
    simp [RuleTag.existential, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.existential, RuleTag.cut] at h'
  · intro m' _ A' _ h'
    obtain ⟨rfl, rfl⟩ : m = m' ∧ A = A' := by simpa [RuleTag.existential] using h'
    exact ⟨hB, hA, h₀, h₁⟩
  · intro _ _ h'
    simp [RuleTag.existential, RuleTag.universal] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.existential, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_induction {Q v : V} (h : lastRule p = RuleTag.induction Q v)
    (hQ : (ℒₒᵣ).IsSemisentence 1 Q) (hQk : ∃ i ≤ 1, IsSigmaPrenex i Q)
    (hv : v ≤ natBound (endSequent p))
    (h₀ : n = 0 → endSequent (premise p n) ⊆ insert (inductionInstance Q 0) (endSequent p))
    (h₁ : 0 < n → n ≤ v → endSequent (premise p n) ⊆
      insert (complement (inductionInstance Q (n - 1)))
        (insert (inductionInstance Q n) (endSequent p)))
    (h₂ : v < n → endSequent (premise p n) ⊆
      insert (complement (inductionInstance Q v)) (endSequent p)) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.induction, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.induction, RuleTag.accumulation] at h'
  · intro _ _ h'
    simp [RuleTag.induction, RuleTag.disjunction] at h'
  · intro _ _ h'
    simp [RuleTag.induction, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.induction, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.induction, RuleTag.existential] at h'
  · intro _ _ h'
    simp [RuleTag.induction, RuleTag.universal] at h'
  · intro Q' _ v' _ h'
    obtain ⟨rfl, rfl⟩ : Q = Q' ∧ v = v' := by simpa [RuleTag.induction] using h'
    exact ⟨hQ, hQk, hv, h₀, h₁, h₂⟩

lemma isLocallyCorrectAt_cut (h : IsProper (cut k A p q)) (n : V) :
    IsLocallyCorrectAt (cut k A p q) n := by
  obtain ⟨hA, hpq, hp, -⟩ := isProper_cut.mp h
  obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut k A
  have hrank : k' ≤ k := by simpa [hk'] using cutRank_cutRule_le k A
  have hsub₀ : endSequent p ⊆ insert (complement A) (endSequent (cut k A p q)) := by
    intro x hx
    rcases eq_or_ne x (complement A) with (rfl | hne)
    · simp
    · simp [hx, hne, mem_bitRemove_iff]
  have hsub₁ : endSequent q ⊆ insert A (endSequent (cut k A p q)) := by
    intro x hx
    rcases eq_or_ne x A with (rfl | hne)
    · simp
    · simp [hx, hne, mem_bitRemove_iff]
  have hid := (shows_identity (nf_addTerm_zero hp.nf_ordinalTag 1)).mono
    (zero_le (a := stepBase (cut k A p q)))
  have hstep : Shows (lastStep (cut k A p q)) (addTerm (ordinalTag (premise (cut k A p q) n)) 0 1)
      (stepBase (cut k A p q)) (ordinalTag (cut k A p q)) := by
    rcases eq_or_ne n 1 with (rfl | hn)
    · simpa [← hpq] using hid
    · simpa [hn] using hid
  have hcut : IsCutCorrectAt (cut k A p q) n := by
    rcases eq_or_ne n 1 with (rfl | hn) <;> simp [IsCutCorrectAt, *]
  have hacc : IsAccumulationCorrectAt (cut k A p q) n := by
    rcases eq_or_ne n 1 with (rfl | hn) <;> simp [IsAccumulationCorrectAt, *]
  exact ⟨hcut, hacc,
    isStepCorrectAt_of_shows (by simp [hk', RuleTag.axiomLeaf, RuleTag.cut]) (by simp [hk']) hstep,
    isEndCorrectAt_of_lastRule_eq_cut (k := k') (A := A) (by simp [hk']) (hA.of_cutRule_eq hk')
      (fun h₁ ↦ (cutRule_eq_cut hk' h₁).2.2) (by simpa using hsub₀)
      (by simpa using hsub₁) n⟩

/-! ## Transferring local correctness -/

lemma stepBase_mono (ha : accumulationRank q ≤ accumulationRank p)
    (h : natBound (endSequent q) ≤ natBound (endSequent p)) : stepBase q ≤ stepBase p := by
  unfold stepBase
  split_ifs with hq hp hp
  · exact h
  · exact h.trans (le_of_lt (lt_of_le_of_lt le_self_add (lt_threePow _)))
  · exact absurd (le_antisymm (hp ▸ ha) zero_le) hq
  · exact threePow_le_threePow (by gcongr)

lemma IsStepCorrectAt.of_eq (h : IsStepCorrectAt q n)
    (h₀ : lastRule p = RuleTag.axiomLeaf ↔ lastRule q = RuleTag.axiomLeaf)
    (h₅ : fstIdx (lastRule p) = 5 ↔ fstIdx (lastRule q) = 5) (hs : lastStep p = lastStep q)
    (hα : ordinalTag p = ordinalTag q) (hπ : ordinalTag (premise p n) = ordinalTag (premise q n))
    (hb : stepBase q ≤ stepBase p) : IsStepCorrectAt p n := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [IsStepCorrectAt, h₀, h₅, hs, hα, hπ]
  and_intros
  · exact h₁
  · intro h
    exact (h₂ h).mono hb
  · intro h h'
    exact (h₃ (mt h₀.mpr h) (mt h₅.mpr h')).mono hb

/-- The ordinal tags of the immediate subproofs of a pre-proof at which it is step-correct agree.
- [Fre15, Lemma 2.14] -/
lemma IsStepCorrectAt.ordinalTag_premise_eq (hn : IsStepCorrectAt p n) (hm : IsStepCorrectAt p m)
    (hNn : NF (ordinalTag (premise p n))) (hNm : NF (ordinalTag (premise p m))) :
    ordinalTag (premise p n) = ordinalTag (premise p m) := by
  by_cases h₀ : lastRule p = RuleTag.axiomLeaf
  · rw [premise_eq_self h₀, premise_eq_self h₀]
  by_cases h₅ : fstIdx (lastRule p) = 5
  · exact addTerm_zero_injective hNn hNm ((hn.2.1 h₅).2.1.symm.trans (hm.2.1 h₅).2.1)
  · exact addTerm_zero_injective hNn hNm ((hn.2.2 h₀ h₅).2.1.symm.trans (hm.2.2 h₀ h₅).2.1)

lemma IsStepCorrectAt.ordinalTag_premise_le (h : IsStepCorrectAt p n)
    (hN : NF (ordinalTag (premise p n))) :
    ordinalTag (premise p n) = ordinalTag p ∨ Lt (ordinalTag (premise p n)) (ordinalTag p) := by
  by_cases h₀ : lastRule p = RuleTag.axiomLeaf
  · rw [premise_eq_self h₀]
    exact Or.inl rfl
  right
  obtain ⟨d, hd, hs⟩ : ∃ d ≠ 0,
      Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 d) (stepBase p) (ordinalTag p) := by
    by_cases h₅ : fstIdx (lastRule p) = 5
    · exact ⟨2, two_ne_zero, h.2.1 h₅⟩
    · exact ⟨1, one_ne_zero, h.2.2 h₀ h₅⟩
  rcases hs.eq_or_lt with (e | e)
  · rw [← e]
    exact lt_addTerm_zero hN hd
  · exact (lt_addTerm_zero hN hd).trans e

/-- End-correctness passes from `q` to `p` with the same last rule when the end-sequents of `p`
and its immediate subproofs drop at most the formula `A`, which the last rule does not
introduce. -/
lemma IsEndCorrectAt.of_subset_insert (h : IsEndCorrectAt q n) (hr : lastRule p = lastRule q)
    (hE : endSequent q ⊆ insert A (endSequent p))
    (hP : ∀ i, ∀ x ∈ endSequent (premise p i),
      x ∈ endSequent p ∨ x ∈ endSequent (premise q i) ∧ x ≠ A)
    (hA : lastRule q ≠ RuleTag.disjunction A ∧ lastRule q ≠ RuleTag.conjunction A ∧
      (∀ m, lastRule q ≠ RuleTag.existential m A) ∧ lastRule q ≠ RuleTag.universal A)
    (hax : IsAxiom (endSequent q) → IsAxiom (endSequent p))
    (hb : natBound (endSequent q) ≤ natBound (endSequent p)) : IsEndCorrectAt p n := by
  have hmem {x : V} (hx : x ∈ endSequent q) (hxA : x ≠ A) : x ∈ endSequent p := by
    simpa [hxA] using hE hx
  have hlift (i : V) (P : V → Prop)
      (hS : ∀ x ∈ endSequent (premise q i), P x ∨ x ∈ endSequent q) :
      ∀ x ∈ endSequent (premise p i), P x ∨ x ∈ endSequent p := by
    intro x hx
    rcases hP i x hx with (hx | ⟨hx, hxA⟩)
    · exact Or.inr hx
    · rcases hS x hx with (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (hmem hx hxA)
  obtain ⟨hA₁, hA₂, hA₃, hA₄⟩ := hA
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [hr]
  and_intros
  · intro h
    exact hax (h₁ h)
  · intro h x hx
    have := hlift n (fun _ ↦ False) (by
      intro y hy
      simpa using h₂ h hy) x hx
    simpa using this
  · intro B hB h
    obtain ⟨hs, hBm, hsub⟩ := h₃ B hB h
    have hBA : B ≠ A := by
      rintro rfl
      exact hA₁ h
    use hs, hmem hBm hBA
    intro x hx
    have := hlift 0 (fun x ↦ x = π₁ (sndIdx B) ∨ x = π₂ (sndIdx B)) (by
      intro y hy
      simpa [or_assoc] using hsub hy) x hx
    simpa [or_assoc] using this
  · intro B hB h
    obtain ⟨hs, hBm, hsub₀, hsub₁⟩ := h₄ B hB h
    have hBA : B ≠ A := by
      rintro rfl
      exact hA₂ h
    use hs, hmem hBm hBA
    constructor
    · intro x hx
      have := hlift 0 (fun x ↦ x = π₁ (sndIdx B)) (by
        intro y hy
        simpa using hsub₀ hy) x hx
      simpa using this
    · intro x hx
      have := hlift 1 (fun x ↦ x = π₂ (sndIdx B)) (by
        intro y hy
        simpa using hsub₁ hy) x hx
      simpa using this
  · intro k hk B hB h
    obtain ⟨hc, hk, hsub₀, hsub₁⟩ := h₅ k hk B hB h
    use hc, hk
    constructor
    · intro x hx
      have := hlift 0 (fun x ↦ x = complement B) (by
        intro y hy
        simpa using hsub₀ hy) x hx
      simpa using this
    · intro x hx
      have := hlift 1 (fun x ↦ x = B) (by
        intro y hy
        simpa using hsub₁ hy) x hx
      simpa using this
  · intro m hm B hB h
    obtain ⟨hs, hBm, hsub₀, hsub₁⟩ := h₆ m hm B hB h
    have hBA : B ≠ A := by
      rintro rfl
      exact hA₃ m h
    use hs, hmem hBm hBA
    constructor
    · intro x hx
      have := hlift 0 (fun x ↦ x = natMem m) (by
        intro y hy
        simpa using hsub₀ hy) x hx
      simpa using this
    · intro x hx
      have := hlift 1 (fun x ↦ x = allInstance B m) (by
        intro y hy
        simpa using hsub₁ hy) x hx
      simpa using this
  · intro B hB h
    obtain ⟨hs, hb, hBm, hsub⟩ := h₇ B hB h
    have hBA : B ≠ A := by
      rintro rfl
      exact hA₄ h
    use hs, hb, hmem hBm hBA
    intro x hx
    have := hlift n (fun x ↦ x = natNotMem n ∨ x = allInstance B n) (by
      intro y hy
      simpa [or_assoc] using hsub hy) x hx
    simpa [or_assoc] using this
  · intro Q hQ v hv h
    obtain ⟨hQs, hQk, hvb, hsub₀, hsub₁, hsub₂⟩ := h₈ Q hQ v hv h
    use hQs, hQk, hvb.trans hb
    and_intros
    · intro hn x hx
      have := hlift n (fun x ↦ x = inductionInstance Q 0) (by
        intro y hy
        simpa using hsub₀ hn hy) x hx
      simpa using this
    · intro hn hnv x hx
      have := hlift n (fun x ↦ x = complement (inductionInstance Q (n - 1)) ∨
          x = inductionInstance Q n) (by
        intro y hy
        simpa [or_assoc] using hsub₁ hn hnv hy) x hx
      simpa [or_assoc] using this
    · intro hn x hx
      have := hlift n (fun x ↦ x = complement (inductionInstance Q v)) (by
        intro y hy
        simpa using hsub₂ hn hy) x hx
      simpa using this

lemma IsEndCorrectAt.of_eq (h : IsEndCorrectAt q n) (hr : lastRule p = lastRule q)
    (hE : endSequent p = endSequent q)
    (hP : ∀ i, endSequent (premise p i) = endSequent (premise q i)) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt at h ⊢
  simp only [hr, hE, hP]
  exact h

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
