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

/-- `r` is the tag of the rule introducing the existential formula `A`. -/
def IsExistentialRuleOf (A r : V) : Prop := fstIdx r = 5 ∧ π₂ (sndIdx r) = A

instance IsExistentialRuleOf.definable :
    𝚫ᴬ₁-Relation (IsExistentialRuleOf : V → V → Prop) := by
  unfold IsExistentialRuleOf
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

/-- The end-sequents of `p` and of its immediate subproofs fit the last rule of `p`.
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
      endSequent (premise p 0) ⊆ insert (complement A) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert A (endSequent p)) ∧
    (∀ m < lastRule p, ∀ A < lastRule p, lastRule p = RuleTag.existential m A →
      (∃ B < A, A = ^∃ B) ∧ A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (natMem m) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert (allInstance A m) (endSequent p)) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.universal A → (∃ B < A, A = ^∀ B) ∧ A ∈ endSequent p ∧
      endSequent (premise p n) ⊆ insert (natNotMem n) (insert (allInstance A n) (endSequent p)))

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
    IsEndCorrectAt, h, hp, hΓ, hα, RuleTag.cutRank_of_ne, RuleTag.axiomLeaf, RuleTag.accumulation,
    RuleTag.disjunction, RuleTag.conjunction, RuleTag.cut, RuleTag.existential, RuleTag.universal]

lemma isLocallyCorrectAt_axiomLeaf (h : IsProper (axiomLeaf α Γ)) (n : V) :
    IsLocallyCorrectAt (axiomLeaf α Γ) n := by
  obtain ⟨-, hΓ, -, hα⟩ := isProper_axiomLeaf.mp h
  exact isLocallyCorrectAt_of_lastRule_eq_axiomLeaf (by simp) (by simpa using hΓ)
    (by simpa using hα) n

lemma isLocallyCorrectAt_accumulation (h : IsProper (accumulation m s p)) (n : V) :
    IsLocallyCorrectAt (accumulation m s p) n := by
  have hs := (isProper_accumulation.mp h).1
  simp [IsLocallyCorrectAt, IsCutCorrectAt, IsAccumulationCorrectAt, IsStepCorrectAt,
    IsEndCorrectAt, RuleTag.cutRank_of_ne, RuleTag.axiomLeaf, RuleTag.accumulation,
    RuleTag.disjunction, RuleTag.conjunction, RuleTag.cut, RuleTag.existential, RuleTag.universal,
    hs.mono (natBound_le_stepBase _), endSequent_subset_accumulation]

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
    (h₀ : endSequent (premise p 0) ⊆ insert (complement A) (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert A (endSequent p)) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt
  rw [h]
  and_intros
  all_goals first
    | (intro h'; simp [RuleTag.cut, RuleTag.axiomLeaf, RuleTag.accumulation] at h')
    | (intro _ _ h'; simp [RuleTag.cut, RuleTag.disjunction, RuleTag.conjunction,
        RuleTag.universal] at h')
    | (intro k' _ A' _ h'
       obtain ⟨rfl, rfl⟩ : k = k' ∧ A = A' := by simpa [RuleTag.cut] using h'
       exact ⟨h₀, h₁⟩)
    | (intro _ _ _ _ h'; simp [RuleTag.cut, RuleTag.existential] at h')

lemma isEndCorrectAt_of_lastRule_eq_conjunction {B C : V}
    (h : lastRule p = RuleTag.conjunction (B ^⋏ C)) (hA : B ^⋏ C ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert B (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert C (endSequent p)) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt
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

lemma isEndCorrectAt_of_lastRule_eq_disjunction {B C : V}
    (h : lastRule p = RuleTag.disjunction (B ^⋎ C)) (hA : B ^⋎ C ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert B (insert C (endSequent p))) (n : V) :
    IsEndCorrectAt p n := by
  unfold IsEndCorrectAt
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

lemma isEndCorrectAt_of_lastRule_eq_accumulation (h : lastRule p = RuleTag.accumulation 0)
    (h₀ : endSequent (premise p 0) ⊆ endSequent p) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h'
  · intro h'
    obtain rfl : n = 0 := by simpa [RuleTag.accumulation, eq_comm] using h'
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

lemma isEndCorrectAt_of_lastRule_eq_universal (h : lastRule p = RuleTag.universal A)
    (hB : ∃ B < A, A = ^∀ B) (hA : A ∈ endSequent p)
    (h₁ : endSequent (premise p n) ⊆
      insert (natNotMem n) (insert (allInstance A n) (endSequent p))) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt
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
    exact ⟨hB, hA, h₁⟩

lemma isEndCorrectAt_of_lastRule_eq_existential (h : lastRule p = RuleTag.existential m A)
    (hB : ∃ B < A, A = ^∃ B) (hA : A ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert (natMem m) (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert (allInstance A m) (endSequent p)) (n : V) :
    IsEndCorrectAt p n := by
  unfold IsEndCorrectAt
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

lemma isLocallyCorrectAt_cut (h : IsProper (cut k A p q)) (n : V) :
    IsLocallyCorrectAt (cut k A p q) n := by
  obtain ⟨-, hpq, hp, -⟩ := isProper_cut.mp h
  obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut k A
  have hrank : k' ≤ k := by
    have : RuleTag.cutRank (cutRule k A) ≤ k := by
      unfold cutRule
      split_ifs <;> simp
    simpa [hk'] using this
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
    isEndCorrectAt_of_lastRule_eq_cut (k := k') (A := A) (by simp [hk']) (by simpa using hsub₀)
      (by simpa using hsub₁) n⟩

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
