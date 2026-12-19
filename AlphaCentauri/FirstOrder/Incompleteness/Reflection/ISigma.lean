module

public meta import AlphaCentauri.Zoo.Attribute
public import Foundation.FirstOrder.Incompleteness.Reflection.Local
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Soundness
public import AlphaCentauri.FirstOrder.Arithmetic.ISigma.Finite
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local
public import AlphaCentauri.FirstOrder.Incompleteness.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.Q.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Omega1.Strictness
/-!
# Reflection principles proved by the fragments of arithmetic

Reflection principles proved by the fragments `𝗜𝚺 n` of arithmetic.
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment ProvabilityAbstraction

variable {k m n s : ℕ}

/-- For `n ≤ k` and `s ≤ k + 3`, `𝗜𝚺 (k + 1)` proves the local reflection principle of
`𝗜𝚺 n` for prenex `𝚷ᴬ_[s]` sentences.
- [HP98, Corollary I.4.34(3)] -/
theorem ISigma.provable_localReflectionOn_Pi (hn : n ≤ k) (hs : s ≤ k + 3) :
    𝗜𝚺 (k + 1) ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] (𝗜𝚺 n) := by
  intro φ hφ
  obtain ⟨_, ⟨π, rfl⟩, rfl⟩ := (Provability.mem_localReflectionOn_iff _).mp hφ
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := π.val_prenexHierarchy.exists_eval_iff_of_le hs
  have himp : 𝗜𝚺 n ⊢ ∀¹* (π.val 🡒 ψ.val) := Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq]
    intro e
    exact (hψ V e _).mp
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_InductionOnPrenexHierarchy_of_le (n := 1) (m := k + 1) (by omega)
  apply Semantics.Imp.models_imply.mpr
  intro hp
  have := Bootstrapping.models_of_provable_substNumerals
    (Bootstrapping.admitsFalseBlockReplacement_ISigma hn) ψ (![] : Fin 0 → V)
    (Bootstrapping.provable_substNumerals_of_provable_imp himp
      (by simpa [models_iff, standardProvability_def, -Bounding.Prenex.val_piInv] using hp))
  simpa [models_iff] using (hψ V ![] Empty.elim).mpr (by simpa [models_iff] using this)

private lemma ISigma.provable_uniformReflectionSchema_ElementaryArithmetic_of_eval_iff {m : ℕ}
    {φ : ArithmeticSemisentence m} (ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (k + 3) Empty m)
    (hψ : ∀ (V : Type) [ORingStructure V] (e : Fin m → V), V ⊧/e φ ↔ V ⊧/e ψ.val) :
    𝗜𝚺 (k + 1) ⊢ 𝗘𝗔.uniformReflectionSchema φ := by
  have himp : 𝗘𝗔 ⊢ ∀¹* (φ 🡒 ψ.val) := Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    simpa [models_iff] using fun e ↦ (hψ V e).mp
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 (k + 1) := InductionOnPrenexHierarchy_weakerThan_of_le (by omega)
  apply provable_uniformReflectionSchema_of_models
  intro V _ _ _ v hv
  apply (hψ V v).mpr
  exact Bootstrapping.models_of_provable_substNumerals
    Bootstrapping.admitsFalseBlockReplacement_ElementaryArithmetic ψ v
    (Bootstrapping.provable_substNumerals_of_provable_imp himp hv)

/-- For `s ≤ k + 3`, `𝗜𝚺 (k + 1)` proves the uniform reflection principle of
`𝗘𝗔` for prenex `𝚷ᴬ_[s]` formulas.
- [Bek05, Theorem 7]
- [Lei83] -/
theorem ISigma.provable_uniformReflectionOn_Pi_ElementaryArithmetic (hs : s ≤ k + 3) :
    𝗜𝚺 (k + 1) ⊢* 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] 𝗘𝗔 := by
  intro σ hσ
  obtain ⟨m, φ, hφ, rfl⟩ := mem_uniformReflectionOn_iff.mp hσ
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := hφ.exists_eval_iff_of_le hs
  exact ISigma.provable_uniformReflectionSchema_ElementaryArithmetic_of_eval_iff ψ
    fun V _ e ↦ hψ V e _

-- Private, so that the theory zoo, which instantiates indices only up to a bound, draws the levels
-- `k + 3` of `ISigma_union_localReflectionOn_Pi_weakerThan_ISigma` rather than the levels `s`.
private lemma union_localReflectionOn_Pi_weakerThan_ISigma_of_le (hn : n ≤ k) (hs : s ≤ k + 3) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] (𝗜𝚺 n) ⪯ 𝗜𝚺 (k + 1) :=
  WeakerThan.ofAxm! <| by
    rintro σ (hσ | hσ)
    · exact (InductionOnPrenexHierarchy_weakerThan_of_le (by omega)).pbl (by_axm hσ)
    · exact ISigma.provable_localReflectionOn_Pi hn hs hσ

/-- For `n ≤ k`, `𝗜𝚺 (k + 1)` proves `𝗜𝚺 n` together with its local reflection principle for
prenex `𝚷ᴬ_[k + 3]` sentences.
- [HP98, Corollary I.4.34(3)] -/
theorem ISigma_union_localReflectionOn_Pi_weakerThan_ISigma (hn : n ≤ k) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (k + 3)] (𝗜𝚺 n) ⪯ 𝗜𝚺 (k + 1) :=
  union_localReflectionOn_Pi_weakerThan_ISigma_of_le hn le_rfl

theorem ISigma.provable_localReflectionOn_Sigma1 (hk : 1 ≤ k) :
    𝗜𝚺 (k + 1) ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] (𝗜𝚺 k) := by
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 k := InductionOnPrenexHierarchy_weakerThan_of_le hk
  apply provable_localReflectionOn_hierarchy_of_prenexHierarchy
  · exact InductionOnPrenexHierarchy_weakerThan_of_le (by omega)
  · exact provable_localReflectionOn_prenexHierarchy_of_lt
      (InductionOnPrenexHierarchy_weakerThan_of_le (by omega))
      (by omega) (ISigma.provable_localReflectionOn_Pi le_rfl le_rfl)

theorem ISigma.provable_localReflectionOn_Sigma1_of_lt (hm : 1 ≤ m) (hmn : m < n) :
    𝗜𝚺 n ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] (𝗜𝚺 m) := fun hσ ↦
  (InductionOnPrenexHierarchy_weakerThan_of_le hmn).pbl
    (ISigma.provable_localReflectionOn_Sigma1 hm hσ)

/-- For `1 ≤ m < n`, `𝗜𝚺 n` proves `𝗜𝚺 m` together with its local reflection principle for `𝚺ᴬ₁`
sentences. -/
theorem ISigma_union_localReflectionOn_Sigma1_weakerThan_ISigma (hm : 1 ≤ m) (hmn : m < n) :
    𝗜𝚺 m ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] (𝗜𝚺 m) ⪯ 𝗜𝚺 n :=
  WeakerThan.ofAxm! <| by
    rintro σ (hσ | hσ)
    · exact (InductionOnPrenexHierarchy_weakerThan_of_le hmn.le).pbl (by_axm hσ)
    · exact ISigma.provable_localReflectionOn_Sigma1_of_lt hm hmn hσ

/-- For `m < n`, `𝗜𝚺 n` proves the consistency of `𝗜𝚺 m`.
- [HP98, Corollary I.4.34(1)] -/
theorem ISigma.provable_con_ISigma (hmn : m < n) : 𝗜𝚺 n ⊢ (𝗜𝚺 m).consistent.val := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
    models_InductionOnPrenexHierarchy_of_le (n := 1) (m := m + k + 1) (by omega)
  exact (Bootstrapping.consistent.defined _).mpr <|
    Bootstrapping.consistent_ISigma (k := m + k) (by omega)

/-- For `m < n`, `𝗜𝚺 n` proves `𝗜𝚺 m` together with its consistency.
- [HP98, Corollary I.4.34(1)] -/
theorem ISigma_union_con_weakerThan_ISigma (hmn : m < n) : 𝗜𝚺 m ∪ (𝗜𝚺 m).Con ⪯ 𝗜𝚺 n :=
  WeakerThan.ofAxm! <| by
    rintro σ (hσ | rfl)
    · exact (InductionOnPrenexHierarchy_weakerThan_of_le hmn.le).pbl (by_axm hσ)
    · exact ISigma.provable_con_ISigma hmn

/-- `𝗜𝚺₁` proves the consistency of `𝗤`.
- [HP98, Corollary I.4.34(1)] -/
theorem ISigma1.provable_con_RobinsonQ : 𝗜𝚺₁ ⊢ 𝗤.consistent.val := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (Bootstrapping.consistent.defined _).mpr
  intro h
  apply Bootstrapping.consistent_ISigma (V := V) (k := 0) (n := 0) le_rfl
  apply Bootstrapping.Derivable.toProvable
  apply h.toDerivable.of_forall_provable
  intro p hp _
  replace hp : V ⊧/![p] (Theory.Δ₁.ofList RobinsonQ.finite.toFinset.toList).ch.val := hp
  obtain ⟨σ, hσ, rfl⟩ := (Bootstrapping.satisfies_ofList_ch _ p).mp hp
  exact Bootstrapping.internalize_provability <|
    ((inferInstance : 𝗤 ⪯ 𝗣𝗔⁻).trans inferInstance : 𝗤 ⪯ 𝗜𝚺₀).pbl (by_axm (by simpa using hσ))

/-- `𝗜𝚺₁` together with the consistency of `𝗤` is equivalent to `𝗜𝚺₁`.
- [HP98, Corollary I.4.34(1)] -/
@[zoo]
theorem ISigma1_union_con_RobinsonQ_equiv_ISigma1 : 𝗜𝚺₁ ∪ 𝗤.Con ≊ 𝗜𝚺₁ := by
  apply Equiv.antisymm_iff.mpr
  constructor
  · apply WeakerThan.ofAxm!
    rintro σ (hσ | rfl)
    · exact by_axm hσ
    · exact ISigma1.provable_con_RobinsonQ
  · exact WeakerThan.ofSubset Set.subset_union_left

/-- For every `n`, `𝗣𝗔` proves the full local reflection of `𝗜𝚺 n`.
- [HP98, Corollary I.4.34(3)] -/
theorem Peano.provable_localReflection_ISigma (n : ℕ) : 𝗣𝗔 ⊢* 𝗥𝗳𝗻 (𝗜𝚺 n) := by
  rintro _ ⟨σ, -, rfl⟩
  obtain ⟨s, hs⟩ := ℬ[<, ℒₒᵣ].exists_prenexHierarchy_eval_iff σ
  obtain ⟨ψ, H⟩ := hs 𝚷 (s + n + 1 + 3) (by omega)
  have hψ := ψ.val_prenexHierarchy
  generalize ψ.val = σ' at H hψ
  have he : 𝗜𝚺 n ⊢ σ 🡘 σ' := by
    simpa using provable_iff_of_models_iff.{0} (n := 0) fun V _ _ e ↦ by
      simpa [models_iff] using H V e Empty.elim
  have h₁ : 𝗣𝗔 ⊢ (𝗜𝚺 n).standardProvability.refl σ' := WeakerThan.pbl <|
    ISigma.provable_localReflectionOn_Pi (k := s + n + 1) (by omega) (by omega) ⟨σ', hψ, rfl⟩
  have h₂ : 𝗣𝗔 ⊢ (𝗜𝚺 n).standardProvability σ 🡘 (𝗜𝚺 n).standardProvability σ' :=
    WeakerThan.pbl <| Provability.ext (𝔅 := (𝗜𝚺 n).standardProvability) he
  have h₃ : 𝗣𝗔 ⊢ σ 🡘 σ' := WeakerThan.pbl he
  cl_prover [h₁, h₂, h₃]

/-- `𝗣𝗔` proves the full uniform reflection of `𝗘𝗔`.
- [AB05, Theorem 152] -/
theorem Peano.provable_uniformReflection_ElementaryArithmetic : 𝗣𝗔 ⊢* 𝗥𝗙𝗡 𝗘𝗔 := by
  rintro _ ⟨m, φ, -, rfl⟩
  obtain ⟨s, hs⟩ := ℬ[<, ℒₒᵣ].exists_prenexHierarchy_eval_iff φ
  obtain ⟨ψ, hψ⟩ := hs 𝚷 (s + 3) (by omega)
  apply WeakerThan.pbl (𝓢 := 𝗜𝚺 (s + 1))
  exact ISigma.provable_uniformReflectionSchema_ElementaryArithmetic_of_eval_iff ψ
    fun V _ e ↦ hψ V e _

/-- For every `n`, `𝗣𝗔` proves `𝗜𝚺 n` together with its full local reflection.
- [HP98, Corollary I.4.34(3)] -/
theorem ISigma_union_localReflection_weakerThan_Peano (n : ℕ) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻 (𝗜𝚺 n) ⪯ 𝗣𝗔 :=
  WeakerThan.ofAxm! <| by
    rintro σ (hσ | hσ)
    · exact WeakerThan.pbl (by_axm hσ)
    · exact Peano.provable_localReflection_ISigma n hσ

/-- For `n < m`, `𝗜𝚺 m` is not contained in `𝗜𝚺 n` together with any `𝚷ᴬ₁` sentence true in `ℕ`.
- [Bek05, Proposition 2.16]
- [HP98, Theorem V.1.4] -/
lemma not_ISigma_weakerThan_insert_ISigma {π : 𝚷ᴬ₁.Sentence} (hnm : n < m)
    (hπ : ℕ↓[ℒₒᵣ] ⊧ π.val) : ¬𝗜𝚺 m ⪯ insert π.val (𝗜𝚺 n) := by
  intro h
  rcases n with _ | n
  · apply not_provable_omega1_BSigma1_union {π} (by simpa using hπ)
    apply (WeakerThan.ofSubset _).pbl <| h.pbl <|
      ((inferInstance : 𝗜𝚺₀ ∪ 𝝮₁ ⪯ 𝗜𝚺₁).trans
        (InductionOnPrenexHierarchy_weakerThan_of_le hnm)).pbl <|
        by_axm <| Set.mem_union_right _ .omega
    rintro σ (rfl | hσ)
    · exact Set.mem_union_right _ ⟨π, rfl, rfl⟩
    · exact Set.mem_union_left _ (Set.mem_union_left _ hσ)
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 (n + 1) := InductionOnPrenexHierarchy_weakerThan_of_le (by omega)
  have hR : insert π.val (𝗜𝚺 (n + 1)) ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 (n + 1)) :=
    provable_localReflectionOn_prenexHierarchy_of_lt (WeakerThan.ofSubset (Set.subset_insert _ _))
      (by omega : 1 < n + 1 + 3) fun hσ ↦
        ((InductionOnPrenexHierarchy_weakerThan_of_le hnm).trans h).pbl <|
        ISigma.provable_localReflectionOn_Pi le_rfl le_rfl hσ
  apply (inconsistent_of_provable_localReflectionOn_insert π.pi_prop hR).not_con
  apply Theory.consistent_of_satisfiable
  use ℕ↓[ℒₒᵣ]
  exact Semantics.ModelsSet.insert_iff.mpr ⟨hπ, inferInstance⟩

@[zoo]
theorem ISigma0_union_con_strictlyWeakerThan_ISigma1 : 𝗜𝚺₀ ∪ 𝗜𝚺₀.Con ⪱ 𝗜𝚺₁ := by
  constructor
  · exact ISigma_union_con_weakerThan_ISigma zero_lt_one
  · intro h
    have : Entailment.Consistent 𝗜𝚺₀ := Theory.consistent_of_satisfiable ⟨ℕ↓[ℒₒᵣ], inferInstance⟩
    apply not_ISigma_weakerThan_insert_ISigma (n := 0) zero_lt_one (π := 𝗜𝚺₀.consistent)
    · simp [models_iff]
    · apply h.trans
      apply WeakerThan.ofSubset
      rw [Set.insert_eq, Set.union_comm]

/-- For `n < m`, `𝗜𝚺 m` is not contained in `𝗜𝚺 n` together with its full local reflection.
- [Bek05, Proposition 2.16, Corollary 2.19] -/
lemma not_ISigma_weakerThan_ISigma_union_localReflection (hnm : n < m) :
    ¬𝗜𝚺 m ⪯ 𝗜𝚺 n ∪ 𝗥𝗳𝗻 (𝗜𝚺 n) := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e := (ISigma.finiteAxiomatizableBy k).equiv_singleton
  obtain ⟨π, hπ, hA⟩ := exists_true_Pi1_of_provable_union_localReflection <|
    h.pbl <| e.symm.le.pbl <| by_axm <| Set.mem_singleton _
  apply not_ISigma_weakerThan_insert_ISigma hnm hπ
  apply e.le.trans
  apply WeakerThan.ofAxm!
  rintro _ rfl
  exact hA

/-- `𝗜𝚺 (n + 1)` is not contained in `𝗜𝚺 n` together with its full local reflection.
- [Bek05, Proposition 2.16, Corollary 2.19] -/
theorem not_ISigma_succ_weakerThan_ISigma_union_localReflection (n : ℕ) :
    ¬𝗜𝚺 (n + 1) ⪯ 𝗜𝚺 n ∪ 𝗥𝗳𝗻 (𝗜𝚺 n) :=
  not_ISigma_weakerThan_ISigma_union_localReflection (Nat.lt_succ_self n)

/-- For every `n`, `𝗜𝚺 n` together with its full local reflection is strictly weaker than `𝗣𝗔`.
- [Bek05, Proposition 2.16, Corollary 2.19] -/
theorem ISigma_union_localReflection_strictlyWeakerThan_Peano (n : ℕ) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻 (𝗜𝚺 n) ⪱ 𝗣𝗔 := by
  constructor
  · exact ISigma_union_localReflection_weakerThan_Peano n
  · intro h
    exact not_ISigma_weakerThan_ISigma_union_localReflection (m := n + 1) (by omega) <|
      (inferInstance : 𝗜𝚺 (n + 1) ⪯ 𝗣𝗔).trans h

@[zoo]
instance : 𝗜𝚺 2 ∪ 𝗥𝗳𝗻 (𝗜𝚺 2) ⪱ 𝗣𝗔 :=
  ISigma_union_localReflection_strictlyWeakerThan_Peano 2

/-- For `n ≤ k`, `𝗜𝚺 n` together with its local reflection principle for prenex `𝚷ᴬ_[k + 3]`
sentences is strictly weaker than `𝗜𝚺 (k + 1)`.
- [Bek05, Proposition 2.16, Corollary 2.19] -/
theorem ISigma_union_localReflectionOn_Pi_strictlyWeakerThan_ISigma (hn : n ≤ k) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (k + 3)] (𝗜𝚺 n) ⪱ 𝗜𝚺 (k + 1) := by
  constructor
  · exact ISigma_union_localReflectionOn_Pi_weakerThan_ISigma hn
  · intro h
    apply not_ISigma_weakerThan_ISigma_union_localReflection (by omega : n < k + 1)
    exact h.trans <| WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
      (𝗜𝚺 n).standardProvability.localReflectionOn_mono fun _ _ ↦ trivial

@[zoo]
instance : 𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 4] 𝗜𝚺₁ ⪱ 𝗜𝚺 2 :=
  ISigma_union_localReflectionOn_Pi_strictlyWeakerThan_ISigma (n := 1) (k := 1) le_rfl

/-- For `1 ≤ m < n`, `𝗜𝚺 m` together with its local reflection principle for `𝚺ᴬ₁` sentences is
strictly weaker than `𝗜𝚺 n`.
- [Bek05, Proposition 2.16, Corollary 2.19] -/
theorem ISigma_union_localReflectionOn_Sigma1_strictlyWeakerThan_ISigma (hm : 1 ≤ m)
    (hmn : m < n) : 𝗜𝚺 m ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] (𝗜𝚺 m) ⪱ 𝗜𝚺 n := by
  constructor
  · exact ISigma_union_localReflectionOn_Sigma1_weakerThan_ISigma hm hmn
  · intro h
    apply not_ISigma_weakerThan_ISigma_union_localReflection hmn
    exact h.trans <| WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
      (𝗜𝚺 m).standardProvability.localReflectionOn_mono fun _ _ ↦ trivial

theorem ISigma_union_localReflectionOn_weakerThan_of_le (hmn : m ≤ n) (hn : 1 ≤ n)
    (C : ArithmeticSentence → Prop) : 𝗜𝚺 m ∪ 𝗥𝗳𝗻[C] (𝗜𝚺 m) ⪯ 𝗜𝚺 n ∪ 𝗥𝗳𝗻[C] (𝗜𝚺 n) := by
  have hU : 𝗜𝚺 n ⪯ 𝗜𝚺 n ∪ 𝗥𝗳𝗻[C] (𝗜𝚺 n) := WeakerThan.ofSubset Set.subset_union_left
  apply WeakerThan.ofAxm!
  rintro φ (hφ | ⟨σ, hσ, rfl⟩)
  · exact (InductionOnPrenexHierarchy_weakerThan_of_le hmn).trans hU |>.pbl (by_axm hφ)
  · have h : 𝗜𝚺 n ∪ 𝗥𝗳𝗻[C] (𝗜𝚺 n) ⊢ (𝗜𝚺 n).standardProvability σ 🡒 σ :=
      by_axm (Set.mem_union_right _ ⟨σ, hσ, rfl⟩)
    exact C_trans (((InductionOnPrenexHierarchy_weakerThan_of_le hn).trans hU).pbl
      (ISigma.provable_standardProvability_imp_of_le hmn σ)) h

theorem ISigma_union_con_weakerThan_of_le (hmn : m ≤ n) (hn : 1 ≤ n) :
    𝗜𝚺 m ∪ (𝗜𝚺 m).Con ⪯ 𝗜𝚺 n ∪ (𝗜𝚺 n).Con := by
  have hU : 𝗜𝚺 n ⪯ 𝗜𝚺 n ∪ (𝗜𝚺 n).Con := WeakerThan.ofSubset Set.subset_union_left
  apply WeakerThan.ofAxm!
  rintro φ (hφ | rfl)
  · exact (InductionOnPrenexHierarchy_weakerThan_of_le hmn).trans hU |>.pbl (by_axm hφ)
  · have h : 𝗜𝚺 n ∪ (𝗜𝚺 n).Con ⊢ (𝗜𝚺 n).consistent.val := by_axm (Set.mem_union_right _ rfl)
    rw [Bootstrapping.consistent_eq] at h ⊢
    exact contra (((InductionOnPrenexHierarchy_weakerThan_of_le hn).trans hU).pbl
      (ISigma.provable_standardProvability_imp_of_le hmn ⊥)) ⨀ h

@[zoo]
instance ISigma2_strictlyWeakerThan_ISigma2_union_con : 𝗜𝚺 2 ⪱ 𝗜𝚺 2 ∪ (𝗜𝚺 2).Con :=
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 2 := InductionOnPrenexHierarchy_weakerThan_of_le one_le_two
  StrictlyWeakerThan.of_unprovable_provable (φ := (𝗜𝚺 2).consistent) (consistent_unprovable _)
    (by_axm (Set.mem_union_right _ rfl))

theorem ISigma_union_localReflection_strictlyWeakerThan_succ (n : ℕ) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻 (𝗜𝚺 n) ⪱ 𝗜𝚺 (n + 1) ∪ 𝗥𝗳𝗻 (𝗜𝚺 (n + 1)) := by
  constructor
  · exact ISigma_union_localReflectionOn_weakerThan_of_le (Nat.le_succ n) (Nat.succ_pos n) _
  · intro h
    exact not_ISigma_succ_weakerThan_ISigma_union_localReflection n <|
      (WeakerThan.ofSubset Set.subset_union_left).trans h

@[zoo]
instance : 𝗜𝚺₁ ∪ 𝗥𝗳𝗻 𝗜𝚺₁ ⪱ 𝗜𝚺 2 ∪ 𝗥𝗳𝗻 (𝗜𝚺 2) :=
  ISigma_union_localReflection_strictlyWeakerThan_succ 1

end FFL.FirstOrder.Arithmetic
