module

public meta import AlphaCentauri.Zoo.Attribute
public import Foundation.FirstOrder.Arithmetic.IDelta.Basic
public import Foundation.FirstOrder.Arithmetic.Schema.DeltaInduction
import AlphaCentauri.OpenProblem
/-! # `𝚫` induction schemes -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.Entailment


/-! ## The `Δ` induction scheme over the broad hierarchy

`𝗜𝚫⁺ s` is the variant of Foundation's `𝗜𝚫 s` whose `Δ` induction scheme ranges over the broad
hierarchy `ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s` instead of the prenex one.

- [Sla04, §1.2]
-/

/-- The `Δ` induction scheme for the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s`. -/
abbrev IDeltaOnBroadHierarchy (s : ℕ) : ArithmeticTheory :=
  𝗜𝚺₀ ∪ DeltaInductionScheme (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s)

prefix:max "𝗜𝚫⁺ " => IDeltaOnBroadHierarchy

notation "𝗜𝚫⁺₀" => IDeltaOnBroadHierarchy 0

lemma IDelta_subset_IDeltaOnBroadHierarchy (s : ℕ) : 𝗜𝚫 s ⊆ 𝗜𝚫⁺ s :=
  Set.union_subset_union_right _ (DeltaInductionScheme_subset (·.hierarchy))

instance IDelta_weakerThan_IDeltaOnBroadHierarchy (s : ℕ) : 𝗜𝚫 s ⪯ 𝗜𝚫⁺ s :=
  WeakerThan.ofSubset (IDelta_subset_IDeltaOnBroadHierarchy s)

@[zoo]
instance IDelta1_weakerThan_IDeltaOnBroadHierarchy1 : 𝗜𝚫₁ ⪯ 𝗜𝚫⁺ 1 :=
  IDelta_weakerThan_IDeltaOnBroadHierarchy 1

@[zoo]
instance IDelta2_weakerThan_IDeltaOnBroadHierarchy2 : 𝗜𝚫 2 ⪯ 𝗜𝚫⁺ 2 :=
  IDelta_weakerThan_IDeltaOnBroadHierarchy 2

@[zoo]
theorem IDeltaOnBroadHierarchy_zero_equiv_ISigma0 : 𝗜𝚫⁺₀ ≊ 𝗜𝚺₀ := by
  apply Equiv.antisymm
  constructor
  · apply weakerThan_of_models.{0}
    intro V _ _
    apply Semantics.ModelsSet.union_iff.mpr
    constructor
    · infer_instance
    · apply Semantics.ModelsSet.setOf_iff.mpr
      rintro _ ⟨φ, ψ, hφ, -, rfl⟩
      apply (models_deltaInd_iff φ ψ).mpr
      intro f _ zero succ x
      induction x using ISigma0.succ_induction with
      | hP => exact Bounding.definablePred_of_hierarchy hφ f
      | zero => exact zero
      | succ x ih => exact succ x ih
  · exact WeakerThan.ofSubset Set.subset_union_left

instance models_IDeltaOnBroadHierarchy (s : ℕ) : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝚫⁺ s := by
  apply Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, ψ, -, -, rfl⟩
  apply models_deltaInd_iff _ _ |>.mpr
  intro f _ hzero hsucc x
  induction x with
  | zero => exact hzero
  | succ x ih => exact hsucc x ih



/-! ## The `Δ` induction schemes between `𝗜𝚺 n` and `𝗕𝚺(n + 1)`

A `𝚫ᴬ_[n + 1]` predicate of a model of `𝗕𝚺(n + 1)` obeys successor induction, also when it is
defined by formulas of the broad hierarchy; whether `𝗜𝚫(n + 1)` proves `𝗕𝚺(n + 1)` is open.

- [Sla04, §2.1]
-/

/-- Stopgap form of `succ_induction_of_complementary_exists_pi` usable with `induction`, until it
is restated in Foundation. -/
@[elab_as_elim]
lemma succ_induction_of_complementary_exists_pi' {V : Type*} [ORingStructure V] {s : ℕ}
    [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1)] {motive : V → Prop}
    (definable : ∃ Q R : V → V → Prop, 𝚷ᴬ_[s].DefinableRel Q ∧ 𝚷ᴬ_[s].DefinableRel R ∧
      (∀ x, motive x ↔ ∃ w, Q x w) ∧ ∀ x, ¬motive x ↔ ∃ w, R x w)
    (zero : motive 0) (succ : ∀ x, motive x → motive (x + 1)) (x : V) : motive x := by
  obtain ⟨Q, R, hQ, hR, hPQ, hPR⟩ := definable
  exact succ_induction_of_complementary_exists_pi hQ hR hPQ hPR zero succ x

/-- Every model of `𝗕𝚺(n + 1)` satisfies `𝗜𝚫⁺(n + 1)`.
- [Sla04, §2.1] -/
lemma models_IDeltaOnBroadHierarchy_of_models_BSigma_succ (n : ℕ) (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1)] : V↓[ℒₒᵣ] ⊧* 𝗜𝚫⁺(n + 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1))
  have h₀ : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1))
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n :=
    have : 𝗕𝚷 n ⪯ 𝗕𝚺 (n + 1) := CollectionOnPrenexHierarchy_weakerThan_BSigma_succ 𝚷 n
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1))
  apply Semantics.ModelsSet.union_iff.mpr ⟨h₀, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, ψ, hφ, hψ, rfl⟩
  apply (models_deltaInd_iff φ ψ).mpr
  intro f heq zero succ x
  induction x using succ_induction_of_complementary_exists_pi' (V := V) (s := n) with
  | definable =>
    obtain ⟨Q, hQ, hQiff⟩ := exists_pi_definableRel_iff (Bounding.definablePred_of_hierarchy hφ f)
    obtain ⟨R, hR, hRiff⟩ := exists_pi_definableRel_iff (Bounding.definablePred_of_hierarchy hψ f)
    exact ⟨Q, R, hQ, hR, hQiff, fun x ↦ by rw [heq x, not_not]; exact hRiff x⟩
  | zero => exact zero
  | succ x ih => exact succ x ih

/-- `𝗜𝚫⁺(n + 1)` is at most as strong as `𝗕𝚺(n + 1)`.
- [Sla04, §2.1] -/
theorem IDeltaOnBroadHierarchy_weakerThan_BSigma (n : ℕ) : 𝗜𝚫⁺(n + 1) ⪯ 𝗕𝚺(n + 1) :=
  weakerThan_of_models.{0} _ _ fun V _ _ ↦
    models_IDeltaOnBroadHierarchy_of_models_BSigma_succ n V

@[zoo]
instance IDeltaOnBroadHierarchy1_weakerThan_BSigma1 : 𝗜𝚫⁺ 1 ⪯ 𝗕𝚺₁ :=
  IDeltaOnBroadHierarchy_weakerThan_BSigma 0

@[zoo]
instance IDeltaOnBroadHierarchy2_weakerThan_BSigma2 : 𝗜𝚫⁺ 2 ⪯ 𝗕𝚺 2 :=
  IDeltaOnBroadHierarchy_weakerThan_BSigma 1

/-- Does `𝗜𝚫(n + 1)` prove `𝗕𝚺 (n + 1)` for every `n`? It holds once
exponentiation is adjoined to `𝗜𝚺₀`.
- [HP98, Remark after Theorem I.2.5]
- [Sla04] -/
open_problem BSigma_weakerThan_IDelta := ∀ n : ℕ, 𝗕𝚺(n + 1) ⪯ 𝗜𝚫(n + 1)


end FFL.FirstOrder.Arithmetic
