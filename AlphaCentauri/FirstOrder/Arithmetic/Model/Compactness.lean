module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import AlphaCentauri.FirstOrder.ConstantExtension
public import AlphaCentauri.Logic.Compact
public import Foundation.FirstOrder.Tarski.Ultraproduct

/-!
# Nonstandard elements and compactness

What holds at every nonstandard element of every model of a theory holds above a standard number.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Semiformula
open Semantics (modelsSet_iff)

variable {T : ArithmeticTheory} [𝗣𝗔⁻ ⪯ T] {k : ℕ}

/-- If `φ` holds at `a :> v` for all nonstandard `a` and all `v` in all models of `T`, then `T`
proves `φ` for all values of the first variable from some standard number on. -/
theorem exists_provable_allClosure_of_isNonstandardElement {φ : ArithmeticSemisentence (k + 1)}
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] [M↓[ℒₒᵣ] ⊧* T] (a : M) (v : Fin k → M),
      IsNonstandardElement a → M ⊧/(a :> v) φ) :
    ∃ m : ℕ, T ⊢ ∀¹* (“↑m < #0” 🡒 φ) := by
  by_contra! hcon
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let θ (m : ℕ) : ArithmeticSemisentence (k + 1) := “↑m < #0” ⋏ ∼φ
  let Tn (n : ℕ) : Theory (Language.oringConst (k + 1)) :=
    𝗘𝗤 _ ∪ Semiformula.lMap (Language.Hom.add₁ ℒₒᵣ _) '' T ∪ (fun m ↦ lift (θ m)) '' {m | m < n}
  have hTn : Cumulative Tn := by
    intro n
    apply Set.union_subset_union_right
    apply Set.image_mono
    intro _ hm
    exact Nat.lt_succ_of_lt hm
  have sat : Satisfiable (⋃ n, Tn n) := Compact.satisfiable_iUnion hTn <| by
    intro n
    obtain ⟨M, _, _, hM⟩ := exists_countermodel_of_unprovable (hcon n)
    have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory M 𝗣𝗔⁻ T inferInstance
    obtain ⟨a, ha, hφ⟩ : ∃ a : Fin (k + 1) → M, ↑n < a 0 ∧ ¬M ⊧/a φ := by
      simpa [models_iff, eval_allClosure] using hM
    use strucOfTuple M a
    apply modelsSet_iff.mpr
    rintro σ ((hσ | hσ) | ⟨m, hm, rfl⟩)
    · exact modelsSet_iff.mp (strucOfTuple_models_eq M a) hσ
    · exact modelsSet_iff.mp (strucOfTuple_models_lMap_image M a inferInstance) hσ
    · apply (strucOfTuple_models_lift_iff M a _).mpr
      have hm : (m : M) < a 0 := lt_trans (by exact_mod_cast hm) ha
      simpa [θ, hφ] using hm
  have hsub : 𝗘𝗤 (Language.oringConst (k + 1)) ∪
      Semiformula.lMap (Language.Hom.add₁ ℒₒᵣ _) '' T ⊆ ⋃ n, Tn n :=
    Set.subset_iUnion_of_subset 0 Set.subset_union_left
  have : 𝗘𝗤 (Language.oringConst (k + 1)) ⪯ ⋃ n, Tn n :=
    WeakerThan.ofSubset <| Set.subset_union_left.trans hsub
  have : (ModelOfSatEq sat)↓[ℒₒᵣ] ⊧* T :=
    models_of_lMap_image_subset sat <| Set.subset_union_right.trans hsub
  have : (ModelOfSatEq sat)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    ModelsTheory.of_provably_subtheory _ 𝗣𝗔⁻ T inferInstance
  have hθ (m : ℕ) : (m : ModelOfSatEq sat) < cstVal sat 0 ∧
      ¬φ.Evalb (cstVal sat) := by
    simpa [θ] using (models_lift_iff sat _).mp <| modelsSet_iff.mp (ModelOfSatEq.models sat) <|
      Set.mem_iUnion_of_mem (m + 1) <| Set.mem_union_right _ ⟨m, Nat.lt_succ_self m, rfl⟩
  apply (hθ 0).2
  have := h (ModelOfSatEq sat) (cstVal sat 0) (fun i ↦ cstVal sat i.succ) fun m ↦ (hθ m).1
  rwa [show (cstVal sat 0 :> fun i : Fin k ↦ cstVal sat i.succ) = cstVal sat from
    Matrix.cons_head_tail (cstVal sat)] at this

universe u

/-- What holds at all nonstandard elements holds, in all models of `T`, from some standard number
on. -/
lemma exists_forall_of_isNonstandardElement {φ : ArithmeticSemisentence (k + 1)}
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] [M↓[ℒₒᵣ] ⊧* T] (a : M) (v : Fin k → M),
      IsNonstandardElement a → M ⊧/(a :> v) φ) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] [V↓[ℒₒᵣ] ⊧* T] (a : V)
      (v : Fin k → V), ↑m ≤ a → V ⊧/(a :> v) φ := by
  obtain ⟨m, hm⟩ := exists_provable_allClosure_of_isNonstandardElement h
  use m + 1
  intro V _ _ _ a v ha
  have h : ∀ b : Fin (k + 1) → V, ↑m < b 0 → V ⊧/b φ := by
    simpa [models_iff, eval_allClosure] using models_of_provable (M := V) inferInstance hm
  exact h (a :> v) <| lt_iff_succ_le.mpr <| by simpa using ha

end FFL.FirstOrder.Arithmetic
