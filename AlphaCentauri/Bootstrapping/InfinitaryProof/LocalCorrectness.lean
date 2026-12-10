module

public import AlphaCentauri.Bootstrapping.InfinitaryProof.ImmediateSubproof

/-!
# Local correctness of pre-proofs

The conditions on the last rule, the step-down argument and the immediate subproofs of a pre-proof.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

open Classical in
/-- The base of the step-downs of `p`: `natBound (endSequent p)` if `p` has accumulation rank `0`,
and `threePow (natBound (endSequent p) + 1)` otherwise.
- [Fre15, Definition 2.13] -/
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
    (∀ A < lastRule p, lastRule p = RuleTag.disjunction A → A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (π₁ (sndIdx A)) (insert (π₂ (sndIdx A)) (endSequent p))) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.conjunction A → A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (π₁ (sndIdx A)) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert (π₂ (sndIdx A)) (endSequent p)) ∧
    (∀ k < lastRule p, ∀ A < lastRule p, lastRule p = RuleTag.cut k A →
      endSequent (premise p 0) ⊆ insert (complement A) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert A (endSequent p)) ∧
    (∀ m < lastRule p, ∀ A < lastRule p, lastRule p = RuleTag.existential m A →
      A ∈ endSequent p ∧ endSequent (premise p 0) ⊆ insert (natMem m) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert (allInstance A m) (endSequent p)) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.universal A → A ∈ endSequent p ∧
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

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
