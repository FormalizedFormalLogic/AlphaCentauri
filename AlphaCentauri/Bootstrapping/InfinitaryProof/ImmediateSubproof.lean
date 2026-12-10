module

public import AlphaCentauri.Bootstrapping.InfinitaryProof.EmbeddingTerms
public import AlphaCentauri.Bootstrapping.InfinitaryProof.Rule

/-!
# Last rules, step-downs and immediate subproofs

The last rule, the step-down argument and the immediate subproofs of a pre-proof.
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

variable {c i n t A D p q r : V}

/-! ## Rule tags of cuts -/

open Classical in
/-- The tag of the cut on `A`, of rank `k` if `A` is existential and of rank `0` otherwise.
- [Fre15, Definition 2.12] -/
noncomputable def cutRule (k A : V) : V :=
  if ∃ B < A, A = ^∃ B then RuleTag.cut k A else RuleTag.cut 0 A

open Classical in
instance cutRule_definable : 𝚺ᴬ₁-Function₂ (cutRule : V → V → V) := by
  unfold cutRule
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- `r` is the tag of the rule introducing the existential formula `A`. -/
def IsExistentialRuleOf (A r : V) : Prop := fstIdx r = 5 ∧ π₂ (sndIdx r) = A

instance IsExistentialRuleOf.definable :
    𝚫ᴬ₁-Relation (IsExistentialRuleOf : V → V → Prop) := by
  unfold IsExistentialRuleOf
  definability

/-! ## The embedding -/

/-- The tag of the last inference of the embedded derivation. -/
noncomputable def lastInference (D : V) : V := tag (embeddedDerivation D)

instance lastInference_definable : 𝚺ᴬ₁-Function₁ (lastInference : V → V) := by
  unfold lastInference
  definability

/-- The ordinal tag `ω · (2 * d + 1)` of the embedding of `d`. -/
noncomputable def embeddingTag (D : V) : V := oadd (oadd 0 1 0) (2 * embeddedDerivation D + 1) 0

instance embeddingTag_definable : 𝚺ᴬ₁-Function₁ (embeddingTag : V → V) := by
  unfold embeddingTag
  definability

/-- The principal formula of the embedded `d = exsIntro s p t d'` is hidden by an entry. -/
def IsHiddenExistential (D : V) : Prop := ∃ x ∈ hidden D, π₁ x = existentialFormula D

instance IsHiddenExistential.definable : 𝚫ᴬ₁-Predicate (IsHiddenExistential : V → Prop) := by
  unfold IsHiddenExistential
  definability

/-- The principal formula of the embedded `d = exsIntro s p t d'` is hidden by an entry
`⟪φ, m, Z, j, v⟫` with `j < m`. -/
def IsParameterExistential (D : V) : Prop :=
  IsHiddenExistential D ∧ π₁ (π₂ (π₂ (π₂ (hidingEntry D)))) < π₁ (π₂ (hidingEntry D))

instance IsParameterExistential.definable :
    𝚫ᴬ₁-Predicate (IsParameterExistential : V → Prop) := by
  unfold IsParameterExistential
  definability

open Classical in
/-- The last rule of the embedding with data `D`.
- [Fre15, Definition 2.10] -/
noncomputable def embeddingRule (D : V) : V :=
  if IsAxiom (embeddingEndSequentOfData D) then RuleTag.axiomLeaf
  else if lastInference D = 2 then
    RuleTag.conjunction
      (closedFormula D (pre₂ (embeddedDerivation D) ^⋏ pre₃ (embeddedDerivation D)))
  else if lastInference D = 3 then
    RuleTag.disjunction
      (closedFormula D (pre₂ (embeddedDerivation D) ^⋎ pre₃ (embeddedDerivation D)))
  else if lastInference D = 4 ∧ ¬IsBounded (universalFormula D) then
    RuleTag.universal (universalFormula D)
  else if lastInference D = 5 ∧ ¬IsHiddenExistential D then
    RuleTag.existential (witnessValue D) (existentialFormula D)
  else if 4 ≤ lastInference D ∧ lastInference D ≤ 7 then RuleTag.accumulation 0
  else RuleTag.axiomLeaf

open Classical in
instance embeddingRule_definable : 𝚺ᴬ₁-Function₁ (embeddingRule : V → V) := by
  unfold embeddingRule RuleTag.axiomLeaf
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The step-down argument of the embedding with data `D`.
- [Fre15, Definition 2.10] -/
noncomputable def embeddingStep (D : V) : V :=
  if IsAxiom (embeddingEndSequentOfData D) then identity 0
  else if lastInference D = 4 ∧ IsBounded (universalFormula D) then fund 2 (embeddingTag D)
  else if lastInference D = 5 ∧ ¬IsParameterExistential D then fund 1 (embeddingTag D)
  else fund 0 (embeddingTag D)

open Classical in
instance embeddingStep_definable : 𝚺ᴬ₁-Function₁ (embeddingStep : V → V) := by
  unfold embeddingStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The embedding of the derivation `d'` with the data of `D`, raised to the ordinal tag
`ω · (2 * d)`. -/
noncomputable def inflatedPremise (D d' : V) : V := inflate (premiseLevel D) (embedWith D d')

instance inflatedPremise_definable : 𝚺ᴬ₁-Function₂ (inflatedPremise : V → V → V) := by
  unfold inflatedPremise
  definability

/-- The immediate subproof of the embedded `d = shiftRule s d'`. -/
noncomputable def shiftPremise (D : V) : V :=
  inflate (premiseLevel D)
    (embedding (last₁ (embeddedDerivation D)) (bound D) (sndIdx (environment D)) (hidden D)
      (rank D))

instance shiftPremise_definable : 𝚺ᴬ₁-Function₁ (shiftPremise : V → V) := by
  unfold shiftPremise embedding
  definability

open Classical in
/-- The `n`-th immediate subproof of the embedded `d = allIntro s p d'`. -/
noncomputable def universalPremise (D n : V) : V :=
  if IsBounded (universalFormula D) then boundedUniversalPremise D
  else inflate (premiseLevel D) (universalInstance D n)

open Classical in
instance universalPremise_definable : 𝚺ᴬ₁-Function₂ (universalPremise : V → V → V) := by
  unfold universalPremise
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `n`-th immediate subproof of the embedded `d = exsIntro s p t d'`. -/
noncomputable def existentialPremiseAt (D n : V) : V :=
  if IsParameterExistential D then parameterPremise D
  else if IsHiddenExistential D then inductionPremise D
  else if n = 1 then inflate (premiseLevel D) (existentialPremise D)
  else inflate (premiseLevel D)
    (natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D)))

open Classical in
instance existentialPremiseAt_definable : 𝚺ᴬ₁-Function₂ (existentialPremiseAt : V → V → V) := by
  unfold existentialPremiseAt
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `n`-th immediate subproof of the embedding with data `D`.
- [Fre15, Definition 2.10] -/
noncomputable def embeddingPremise (D n : V) : V :=
  if lastInference D = 2 ∧ n = 1 then inflatedPremise D (last₄ (embeddedDerivation D))
  else if lastInference D = 2 then inflatedPremise D (pre₄ (embeddedDerivation D))
  else if lastInference D = 3 then inflatedPremise D (last₃ (embeddedDerivation D))
  else if lastInference D = 4 then universalPremise D n
  else if lastInference D = 5 then existentialPremiseAt D n
  else if lastInference D = 6 then inflatedPremise D (last₁ (embeddedDerivation D))
  else if lastInference D = 7 then shiftPremise D
  else node 1 D 0 0

open Classical in
instance embeddingPremise_definable : 𝚺ᴬ₁-Function₂ (embeddingPremise : V → V → V) := by
  unfold embeddingPremise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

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

/-! ## Step-down arguments -/

open Classical in
/-- The step-down argument `α + s` of the reduction of a pre-proof with ordinal tag `α` against a
pre-proof with step-down argument `s`, or the identity on `0` if it is not well-typed.
- [Fre15, Definition 2.10] -/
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
`1`-st and the `i`-th immediate subproofs of its right subterm.
- [Fre15, Definition 2.10] -/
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
subproof otherwise.
- [Fre15, Definition 2.10] -/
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
/-- The `i`-th immediate subproof of `c`, given the triples `a` and `b` of the `0`-th, the `1`-st
and the `i`-th immediate subproofs of its immediate subterms.
- [Fre15, Definition 2.10] -/
noncomputable def premiseStep (c i a b : V) : V :=
  if lastRule c = RuleTag.axiomLeaf then c
  else if fstIdx c = 1 then embeddingPremise (data c) i
  else if fstIdx c = 3 then left c
  else if fstIdx c = 4 ∧ i = 1 then right c
  else if fstIdx c = 4 then left c
  else if 5 ≤ fstIdx c ∧ fstIdx c ≤ 7 then node (fstIdx c) (data c) (π₂ (π₂ a)) 0
  else if fstIdx c = 8 then reductionPremise c i b
  else if fstIdx c = 9 ∨ fstIdx c = 10 then eliminationPremise c a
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

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
