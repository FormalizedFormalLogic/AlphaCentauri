module

public import AlphaCentauri.Bootstrapping.InfinitaryProof.PreProof
public import AlphaCentauri.Bootstrapping.Proof.AtomicIdentity

/-!
# Proper proofs of the infinitary proof system $Z_\infty$

The $\Delta_1$ predicate singling out the pre-proofs that denote infinitary proofs.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument
open Arithmetic (numeral)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

variable {c d e j k m s A M X Z Γ p q x α : V}

/-! ## Side conditions -/

/-- `A` may be cut at rank `k`: a formula of $Z_\infty$ that is a prenex $\Sigma_i$ formula for
some $i \le k$, or of the form $n \in \mathrm{N}$.
- [Fre15, Definition 2.4] -/
def IsCutFormula (k A : V) : Prop :=
  IsSequentFormula A ∧ ((∃ i ≤ k, IsSigmaPrenex i A) ∨ ∃ n < A, A = natMem n)

instance IsCutFormula.definable : 𝚫ᴬ₁-Relation (IsCutFormula : V → V → Prop) := by
  unfold IsCutFormula
  definability

/-- `x = ⟪φ, m, Z, j, v⟫` is an entry of `X` recording that `φ` is obtained from the closed normal
form of the negated induction axiom of an induction matrix `Z` of rank at most `c` with `m`
parameters by instantiating its first `j ≤ m` existential quantifiers, the last one by `v`. -/
def IsInductionEntry (c X x : V) : Prop :=
  ∃ φ ≤ x, ∃ m ≤ x, ∃ Z ≤ x, ∃ j ≤ x, ∃ v ≤ x, x = ⟪φ, m, Z, j, v⟫ ∧
    (ℒₒᵣ).IsSemisentence (m + 1) Z ∧ (∃ i ≤ c, IsSigmaPrenex i Z) ∧ j ≤ m ∧
    (j = 0 → φ = nf (neg ℒₒᵣ (prenexInductionAxiom m Z))) ∧
    (j ≠ 0 → ∃ y ∈ X, π₁ (π₂ y) = m ∧ π₁ (π₂ (π₂ y)) = Z ∧ π₁ (π₂ (π₂ (π₂ y))) = j - 1 ∧
      φ = allInstance (π₁ y) v)

instance IsInductionEntry.definable : 𝚫ᴬ₁-Relation₃ (IsInductionEntry : V → V → V → Prop) := by
  unfold IsInductionEntry
  definability

/-- The side condition of the embedding $[d]_{(M, e)}$ hiding the entries of `X` with cut rank
`c`: `d` is a cut-free derivation whose identity axioms are on literals, bounded by `M`, `e` is a
list of numerals of values at most `M` closing the end-sequent of `d`, and `X` consists of entries
of induction axioms of rank at most `c`.
- [Fre15, Definition 2.6] -/
def IsEmbeddingCondition (d M e X c : V) : Prop :=
  CutFreeDerivation (∅ : Theory ℒₒᵣ) d ∧ HasAtomicAxioms d ∧ d ≤ M ∧
    (∀ i < len e, ∃ a ≤ M, e.[i] = numeral a) ∧
    (∀ p ∈ fstIdx d, (ℒₒᵣ).IsSentence (fvSubst ℒₒᵣ e p)) ∧ ∀ x ∈ X, IsInductionEntry c X x

instance IsEmbeddingCondition.definable :
    𝚫ᴬ₁-Relation₅ (IsEmbeddingCondition : V → V → V → V → V → Prop) := by
  unfold IsEmbeddingCondition
  definability

/-- The side condition of the axiom $\mathrm{Ax}^\alpha_\Gamma$: `Γ` is an axiom of $Z_\infty$
and `α` is an ordinal notation at least $2$.
- [Fre15, Definition 2.4] -/
def IsAxiomCondition (α Γ : V) : Prop := IsSequent Γ ∧ IsAxiom Γ ∧ NF α ∧ Lt (oadd 0 1 0) α

instance IsAxiomCondition.definable : 𝚫ᴬ₁-Relation (IsAxiomCondition : V → V → Prop) := by
  unfold IsAxiomCondition
  definability

/-- The side condition of the accumulation $\mathrm{Acc}_{m, s} p$:
$s \vdash \mathrm{Ord}(p) + 1 \le_{k(\Gamma)} \mathrm{top}(s)$ for its end-sequent $\Gamma$.
- [Fre15, Definition 2.6] -/
def IsAccumulationCondition (m s p : V) : Prop :=
  Shows s (addTerm (ordinalTag p) 0 1) (natBound (endSequent (accumulation m s p))) (top s)

instance IsAccumulationCondition.definable :
    𝚫ᴬ₁-Relation₃ (IsAccumulationCondition : V → V → V → Prop) := by
  unfold IsAccumulationCondition Shows WellTyped accumulation
  definability

/-- The side condition of the cut elimination $E_0$: `p` has accumulation rank $0$ and an ordinal
tag below $\omega^2$.
- [Fre15, Definition 2.6] -/
def IsCutEliminationZeroCondition (p : V) : Prop :=
  accumulationRank p = 0 ∧ Lt (ordinalTag p) (oadd (oadd 0 2 0) 1 0)

instance IsCutEliminationZeroCondition.definable :
    𝚫ᴬ₁-Predicate (IsCutEliminationZeroCondition : V → Prop) := by
  unfold IsCutEliminationZeroCondition
  definability

/-- The side condition of Definition 2.6 at a node with tag `t`, data `D` and immediate subterms
`p` and `q`, apart from the properness of `p` and `q`.
- [Fre15, Definition 2.6] -/
def IsLocallyProperAt (t D p q : V) : Prop :=
  (t = 1 ∧ IsEmbeddingCondition (π₁ D) (π₁ (π₂ D)) (π₁ (π₂ (π₂ D))) (π₁ (π₂ (π₂ (π₂ D))))
      (π₂ (π₂ (π₂ (π₂ D))))) ∨
    (t = 2 ∧ IsAxiomCondition (π₁ D) (π₂ D)) ∨
    (t = 3 ∧ IsAccumulationCondition (π₁ D) (π₂ D) p) ∨
    (t = 4 ∧ IsCutFormula (π₁ D) (π₂ D) ∧ ordinalTag p = ordinalTag q) ∨
    (t = 5 ∧ ∃ B < π₁ D, π₁ D = ^∀ B) ∨
    (t = 6 ∧ ∃ A₀ < π₁ D, ∃ A₁ < π₁ D, π₁ D = A₀ ^⋏ A₁) ∨
    (t = 7 ∧ ∃ A₀ < D, ∃ A₁ < D, D = A₀ ^⋎ A₁) ∨
    (t = 8 ∧ 1 ≤ π₁ D ∧ IsCutFormula (π₁ D) (π₂ D) ∧ (∃ B < π₂ D, π₂ D = ^∃ B) ∧
      Meshes (ordinalTag p) (ordinalTag q)) ∨
    (t = 9 ∧ IsCutEliminationZeroCondition p) ∨
    t = 10

instance IsLocallyProperAt.definable :
    𝚫ᴬ₁-Relation₄ (IsLocallyProperAt : V → V → V → V → Prop) := by
  unfold IsLocallyProperAt Meshes
  definability

open Classical in
/-- `1` if the pre-proof `c` and, by the values `r` and `s`, its immediate subterms are proper. -/
noncomputable def properIndicatorStep (c r s : V) : V :=
  if IsLocallyProperAt (fstIdx c) (data c) (left c) (right c) ∧
      (fstIdx c = 1 ∨ fstIdx c = 2 ∨ r = 1) ∧ ((fstIdx c ≠ 4 ∧ fstIdx c ≠ 8) ∨ s = 1) then 1
  else 0

open Classical in
instance properIndicatorStep_definable :
    𝚺ᴬ₁-Function₃ (properIndicatorStep : V → V → V → V) := by
  unfold properIndicatorStep
  apply definableFunction_ite _ (by definability) (by definability)
  apply Bounding.HierarchySymbol.Definable.and
  · exact Bounding.HierarchySymbol.DefinableRel₄.comp (P := IsLocallyProperAt) (by definability)
      (by definability) (by definability) (by definability) (by definability)
  · definability

/-- `1` if the pre-proof `p` is proper, `0` otherwise. -/
noncomputable def properIndicator : V → V := recursion properIndicatorStep

instance properIndicator_definable : 𝚺ᴬ₁-Function₁ (properIndicator : V → V) := by
  unfold properIndicator
  infer_instance

/-- The pre-proof `p` is proper: it denotes a proof of $Z_\infty$.
- [Fre15, Definition 2.6] -/
def IsProper (p : V) : Prop := properIndicator p = 1

instance IsProper.definable : 𝚫ᴬ₁-Predicate (IsProper : V → Prop) := by
  unfold IsProper
  definability

private lemma isProper_node (t D p q : V) :
    IsProper (node t D p q) ↔ IsLocallyProperAt t D p q ∧ (t = 1 ∨ t = 2 ∨ IsProper p) ∧
      ((t ≠ 4 ∧ t ≠ 8) ∨ IsProper q) := by
  have : properIndicator (node t D p q) =
      properIndicatorStep (node t D p q) (properIndicator p) (properIndicator q) :=
    recursion_eq _ _ _ _ _
  rw [IsProper, this, properIndicatorStep]
  split_ifs with h
  · simpa [IsProper] using h
  · simpa [IsProper] using h

@[simp]
lemma isProper_embedding :
    IsProper (embedding d M e X c) ↔ IsEmbeddingCondition d M e X c := by
  simp [embedding, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_axiomLeaf : IsProper (axiomLeaf α Γ) ↔ IsAxiomCondition α Γ := by
  simp [axiomLeaf, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_accumulation :
    IsProper (accumulation m s p) ↔ IsAccumulationCondition m s p ∧ IsProper p := by
  simp [accumulation, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_cut :
    IsProper (cut k A p q) ↔
      IsCutFormula k A ∧ ordinalTag p = ordinalTag q ∧ IsProper p ∧ IsProper q := by
  simp [cut, isProper_node, IsLocallyProperAt, and_assoc]

@[simp]
lemma isProper_inversionAll :
    IsProper (inversionAll A m p) ↔ (∃ B < A, A = ^∀ B) ∧ IsProper p := by
  simp [inversionAll, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_inversionAnd :
    IsProper (inversionAnd A j p) ↔ (∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋏ A₁) ∧ IsProper p := by
  simp [inversionAnd, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_inversionOr :
    IsProper (inversionOr A p) ↔ (∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋎ A₁) ∧ IsProper p := by
  simp [inversionOr, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_reduction :
    IsProper (reduction k A p q) ↔
      1 ≤ k ∧ IsCutFormula k A ∧ (∃ B < A, A = ^∃ B) ∧ Meshes (ordinalTag p) (ordinalTag q) ∧
        IsProper p ∧ IsProper q := by
  simp [reduction, isProper_node, IsLocallyProperAt, and_assoc]

@[simp]
lemma isProper_cutEliminationZero :
    IsProper (cutEliminationZero p) ↔ IsCutEliminationZeroCondition p ∧ IsProper p := by
  simp [cutEliminationZero, isProper_node, IsLocallyProperAt]

@[simp]
lemma isProper_cutElimination : IsProper (cutElimination p) ↔ IsProper p := by
  simp [cutElimination, isProper_node, IsLocallyProperAt]

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
