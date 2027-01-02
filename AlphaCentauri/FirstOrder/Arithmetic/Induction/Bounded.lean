module

public meta import AlphaCentauri.Zoo.Attribute
public import Foundation.FirstOrder.Arithmetic.Schemata
import OpenProblem
/-! # Induction for bounded existential formulas

Induction for bounded existential formulas over `𝗣𝗔⁻`.

- [Wil85]
- [Smi93, Definition 2.1, Definition 2.2]
- [DAq05, §8]
- [Car16]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.Entailment

section BoundedInduction

variable {ξ : Type*}

mutual

/-- `Eₖ` formulas: a block `∃ x₁ < t₁, ⋯, ∃ xₘ < tₘ` over a `Uₖ₋₁` formula, or an open formula
for `k = 0`, where the bound `tᵢ` of `xᵢ` mentions only the earlier variables.
- [Wil85]
- [Smi93, Definition 2.1] -/
inductive IsBoundedExistential : ℕ → {n : ℕ} → ArithmeticSemiformula ξ n → Prop
  | of_open {k n : ℕ} {φ : ArithmeticSemiformula ξ n} : φ.Open → IsBoundedExistential k φ
  | of_boundedUniversal {k n : ℕ} {φ : ArithmeticSemiformula ξ n} :
      IsBoundedUniversal k φ → IsBoundedExistential (k + 1) φ
  | bexsLT {k n : ℕ} (t : ArithmeticSemiterm ξ n) {φ : ArithmeticSemiformula ξ (n + 1)} :
      IsBoundedExistential (k + 1) φ → IsBoundedExistential (k + 1) (Semiformula.bexsLT t φ)

/-- `Uₖ` formulas: a block `∀ x₁ < t₁, ⋯, ∀ xₘ < tₘ` over an `Eₖ₋₁` formula, or an open formula
for `k = 0`, where the bound `tᵢ` of `xᵢ` mentions only the earlier variables.
- [Wil85]
- [Smi93, Definition 2.1] -/
inductive IsBoundedUniversal : ℕ → {n : ℕ} → ArithmeticSemiformula ξ n → Prop
  | of_open {k n : ℕ} {φ : ArithmeticSemiformula ξ n} : φ.Open → IsBoundedUniversal k φ
  | of_boundedExistential {k n : ℕ} {φ : ArithmeticSemiformula ξ n} :
      IsBoundedExistential k φ → IsBoundedUniversal (k + 1) φ
  | ballLT {k n : ℕ} (t : ArithmeticSemiterm ξ n) {φ : ArithmeticSemiformula ξ (n + 1)} :
      IsBoundedUniversal (k + 1) φ → IsBoundedUniversal (k + 1) (Semiformula.ballLT t φ)

end

mutual

lemma IsBoundedExistential.succ {k n : ℕ} {φ : ArithmeticSemiformula ξ n} :
    IsBoundedExistential k φ → IsBoundedExistential (k + 1) φ
  | .of_open h => .of_open h
  | .of_boundedUniversal h => .of_boundedUniversal h.succ
  | .bexsLT t h => .bexsLT t h.succ

lemma IsBoundedUniversal.succ {k n : ℕ} {φ : ArithmeticSemiformula ξ n} :
    IsBoundedUniversal k φ → IsBoundedUniversal (k + 1) φ
  | .of_open h => .of_open h
  | .of_boundedExistential h => .of_boundedExistential h.succ
  | .ballLT t h => .ballLT t h.succ

end

mutual

lemma IsBoundedExistential.hierarchy {k n : ℕ} {φ : ArithmeticSemiformula ξ n} :
    IsBoundedExistential k φ → ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ
  | .of_open h => .of_open h
  | .of_boundedUniversal h => h.hierarchy
  | .bexsLT _ h => by simpa using h.hierarchy

lemma IsBoundedUniversal.hierarchy {k n : ℕ} {φ : ArithmeticSemiformula ξ n} :
    IsBoundedUniversal k φ → ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ
  | .of_open h => .of_open h
  | .of_boundedExistential h => h.hierarchy
  | .ballLT _ h => by simpa using h.hierarchy

end

/-- Induction for `IsBoundedExistential k` formulas over `𝗣𝗔⁻`.
- [Wil85]
- [Smi93, Definition 2.2] -/
abbrev IE (k : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ (IsBoundedExistential k)

@[inherit_doc]
notation "𝗜𝗘₁" => IE 1

@[inherit_doc]
notation "𝗜𝗘₂" => IE 2

instance (k : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ IE k :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻)
    (Entailment.WeakerThan.ofSubset Set.subset_union_left)

lemma IOpen_subset_IE (k : ℕ) : 𝗜𝗢𝗽𝗲𝗻 ⊆ IE k :=
  Set.union_subset_union_right _ (InductionScheme_subset .of_open)

lemma IE_subset_IE_succ (k : ℕ) : IE k ⊆ IE (k + 1) :=
  Set.union_subset_union_right _ (InductionScheme_subset IsBoundedExistential.succ)

lemma IE_subset_ISigma0 (k : ℕ) : IE k ⊆ 𝗜𝚺₀ :=
  (Set.union_subset_union_right _ (InductionScheme_subset IsBoundedExistential.hierarchy)).trans
    (InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero 𝚺 𝚺).ge

@[zoo]
instance : 𝗜𝗢𝗽𝗲𝗻 ⪯ 𝗜𝗘₁ := Entailment.WeakerThan.ofSubset (IOpen_subset_IE 1)

@[zoo]
instance : 𝗜𝗘₁ ⪯ 𝗜𝗘₂ := Entailment.WeakerThan.ofSubset (IE_subset_IE_succ 1)

@[zoo]
instance : 𝗜𝗘₂ ⪯ 𝗜𝚺₀ := Entailment.WeakerThan.ofSubset (IE_subset_ISigma0 2)

section

variable {V : Type*} [ORingStructure V]

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝗘₁] : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  Semantics.ModelsSet.of_subset (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝗘₁) Set.subset_union_left

instance {k : ℕ} [V↓[ℒₒᵣ] ⊧* IE k] :
    V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (IsBoundedExistential k) :=
  Semantics.ModelsSet.of_subset (inferInstance : V↓[ℒₒᵣ] ⊧* IE k) Set.subset_union_right

end

/-- Is `𝗜𝗘₁` strictly weaker than `𝗜𝚺₀`?
- [DAq05, §8] -/
open_problem IE1_strictlyWeakerThan_ISigma0 := 𝗜𝗘₁ ⪱ 𝗜𝚺₀

/-- Is `IE k` strictly weaker than `IE (k + 1)` for each
`1 ≤ k`?
- [Wil85, §4.13, Problem (1)]
- [Car16] -/
open_problem IE_strictlyWeakerThan_IE_succ := ∀ k : ℕ, 1 ≤ k → IE k ⪱ IE (k + 1)

/-- Does `𝗜𝗘₁` prove the least number principle for `U₁` formulas?
- [Wil85, §4.13, Problem (2)] -/
open_problem LeastNumberScheme_boundedUniversal_weakerThan_IE1 :=
  𝗣𝗔⁻ ∪ LeastNumberScheme (IsBoundedUniversal 1) ⪯ 𝗜𝗘₁

end BoundedInduction

end FFL.FirstOrder.Arithmetic
