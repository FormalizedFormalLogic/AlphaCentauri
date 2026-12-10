module

public import AlphaCentauri.Bootstrapping.InfinitaryProof.PreProof

/-!
# Rules of the infinitary proof system

The tags of the rules of the infinitary proof system and their cut ranks.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace RuleTag

variable {k m n A r : V}

/-- The tag of the axiom rule.
- [Fre15, Definition 2.9] -/
noncomputable def axiomLeaf : V := 0 ∷ 0

/-- The tag of the accumulation rule repeating the `n`-th premise.
- [Fre15, Definition 2.9] -/
noncomputable def accumulation (n : V) : V := 1 ∷ n

/-- The tag of the rule introducing the disjunction `A` from both disjuncts.
- [Fre15, Definition 2.9] -/
noncomputable def disjunction (A : V) : V := 2 ∷ A

/-- The tag of the rule introducing the conjunction `A`.
- [Fre15, Definition 2.9] -/
noncomputable def conjunction (A : V) : V := 3 ∷ A

/-- The tag of the cut on `A` of rank `k`.
- [Fre15, Definition 2.9] -/
noncomputable def cut (k A : V) : V := 4 ∷ ⟪k, A⟫

/-- The tag of the rule introducing the existential formula `A` from its instance at `m`.
- [Fre15, Definition 2.9] -/
noncomputable def existential (m A : V) : V := 5 ∷ ⟪m, A⟫

/-- The tag of the `ω`-rule introducing the universal formula `A`.
- [Fre15, Definition 2.9] -/
noncomputable def universal (A : V) : V := 6 ∷ A

instance accumulation_definable : 𝚺ᴬ₁-Function₁ (accumulation : V → V) := by
  unfold accumulation
  definability

instance disjunction_definable : 𝚺ᴬ₁-Function₁ (disjunction : V → V) := by
  unfold disjunction
  definability

instance conjunction_definable : 𝚺ᴬ₁-Function₁ (conjunction : V → V) := by
  unfold conjunction
  definability

instance cut_definable : 𝚺ᴬ₁-Function₂ (cut : V → V → V) := by
  unfold cut
  definability

instance existential_definable : 𝚺ᴬ₁-Function₂ (existential : V → V → V) := by
  unfold existential
  definability

instance universal_definable : 𝚺ᴬ₁-Function₁ (universal : V → V) := by
  unfold universal
  definability

@[simp] lemma fstIdx_axiomLeaf : fstIdx (axiomLeaf : V) = 0 := by simp [axiomLeaf]

@[simp] lemma fstIdx_accumulation (n : V) : fstIdx (accumulation n) = 1 := by simp [accumulation]

@[simp] lemma fstIdx_disjunction (A : V) : fstIdx (disjunction A) = 2 := by simp [disjunction]

@[simp] lemma fstIdx_conjunction (A : V) : fstIdx (conjunction A) = 3 := by simp [conjunction]

@[simp] lemma fstIdx_cut (k A : V) : fstIdx (cut k A) = 4 := by simp [cut]

@[simp] lemma fstIdx_existential (m A : V) : fstIdx (existential m A) = 5 := by
  simp [existential]

@[simp] lemma fstIdx_universal (A : V) : fstIdx (universal A) = 6 := by simp [universal]

@[simp] lemma accumulation_inj : accumulation m = accumulation n ↔ m = n := by
  simp [accumulation]

@[simp] lemma disjunction_inj : disjunction A = disjunction n ↔ A = n := by simp [disjunction]

@[simp] lemma conjunction_inj : conjunction A = conjunction n ↔ A = n := by simp [conjunction]

@[simp] lemma universal_inj : universal A = universal n ↔ A = n := by simp [universal]

/-- The cut rank of a rule: `k` for the cut of rank `k`, and `0` for the other rules.
- [Fre15, Definition 2.12] -/
noncomputable def cutRank (r : V) : V := if fstIdx r = 4 then π₁ (sndIdx r) else 0

open Classical in
instance cutRank_definable : 𝚺ᴬ₁-Function₁ (cutRank : V → V) := by
  unfold cutRank
  apply definableFunction_ite (by definability) (by definability)
  definability

@[simp] lemma cutRank_cut (k A : V) : cutRank (cut k A) = k := by simp [cutRank, cut]

lemma cutRank_of_ne (h : fstIdx r ≠ 4) : cutRank r = 0 := by simp [cutRank, h]

end RuleTag

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
