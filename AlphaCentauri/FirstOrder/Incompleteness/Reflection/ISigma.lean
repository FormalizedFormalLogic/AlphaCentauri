module

public import Foundation.FirstOrder.Incompleteness.Reflection.Local
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.LocalReflection
public import AlphaCentauri.FirstOrder.Arithmetic.Q.Basic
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
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (s₁ := 1) (s₂ := k + 1) (by omega)
  apply Semantics.Imp.models_imply.mpr
  intro hp
  have := Bootstrapping.models_of_provable_substNumerals
    (Bootstrapping.admitsFalseBlockReplacement_ISigma hn) ψ (![] : Fin 0 → V)
    (Bootstrapping.provable_substNumerals_of_provable_imp himp
      (by simpa [models_iff, standardProvability_def, -Bounding.Prenex.val_piInv] using hp))
  simpa [models_iff] using (hψ V ![] Empty.elim).mpr (by simpa [models_iff] using this)

/-- For `s ≤ k + 3`, `𝗜𝚺 (k + 1)` proves the uniform reflection principle of
`𝗘𝗔` for prenex `𝚷ᴬ_[s]` formulas.
- [Bek05, Theorem 7]
- [Lei83] -/
theorem ISigma.provable_uniformReflectionOn_Pi_ElementaryArithmetic (hs : s ≤ k + 3) :
    𝗜𝚺 (k + 1) ⊢* 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] 𝗘𝗔 := by
  intro σ hσ
  obtain ⟨m, φ, hφ, rfl⟩ := mem_uniformReflectionOn_iff.mp hσ
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := hφ.exists_eval_iff_of_le hs
  have himp : 𝗘𝗔 ⊢ ∀¹* (φ 🡒 ψ.val) := Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq]
    intro e
    exact (hψ V e _).mp
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (s₁ := 1) (s₂ := k + 1) (by omega)
  rw [models_iff, models_uniformReflectionSchema_iff]
  intro v hv
  apply (hψ V v Empty.elim).mpr
  exact Bootstrapping.models_of_provable_substNumerals
    Bootstrapping.admitsFalseBlockReplacement_ElementaryArithmetic ψ v
    (Bootstrapping.provable_substNumerals_of_provable_imp himp hv)

-- Private, so that the theory zoo, which instantiates indices only up to a bound, draws the levels
-- `k + 3` of `ISigma_union_localReflectionOn_Pi_weakerThan_ISigma` rather than the levels `s`.
private lemma union_localReflectionOn_Pi_weakerThan_ISigma_of_le (hn : n ≤ k) (hs : s ≤ k + 3) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] (𝗜𝚺 n) ⪯ 𝗜𝚺 (k + 1) :=
  WeakerThan.ofAxm! <| by
    rintro σ (hσ | hσ)
    · exact (ISigma_weakerThan_of_le (by omega)).pbl (by_axm hσ)
    · exact ISigma.provable_localReflectionOn_Pi hn hs hσ

/-- For `n ≤ k`, `𝗜𝚺 (k + 1)` proves `𝗜𝚺 n` together with its local reflection principle for
prenex `𝚷ᴬ_[k + 3]` sentences.
- [HP98, Corollary I.4.34(3)] -/
theorem ISigma_union_localReflectionOn_Pi_weakerThan_ISigma (hn : n ≤ k) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (k + 3)] (𝗜𝚺 n) ⪯ 𝗜𝚺 (k + 1) :=
  union_localReflectionOn_Pi_weakerThan_ISigma_of_le hn le_rfl

instance ISigma0_union_localReflectionOn_Pi1_weakerThan_ISigma1 :
    𝗜𝚺₀ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗜𝚺₀ ⪯ 𝗜𝚺₁ :=
  union_localReflectionOn_Pi_weakerThan_ISigma_of_le (n := 0) (k := 0) le_rfl (by omega)

instance ISigma0_union_localReflectionOn_Pi2_weakerThan_ISigma1 :
    𝗜𝚺₀ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗜𝚺₀ ⪯ 𝗜𝚺₁ :=
  union_localReflectionOn_Pi_weakerThan_ISigma_of_le (n := 0) (k := 0) le_rfl (by omega)

theorem ISigma.provable_localReflectionOn_Sigma1 (hk : 1 ≤ k) :
    𝗜𝚺 (k + 1) ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] (𝗜𝚺 k) := by
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 k := ISigma_weakerThan_of_le hk
  apply provable_localReflectionOn_hierarchy_of_prenexHierarchy
  · exact ISigma_weakerThan_of_le (by omega)
  · exact provable_localReflectionOn_prenexHierarchy_of_lt (ISigma_weakerThan_of_le (by omega))
      (by omega) (ISigma.provable_localReflectionOn_Pi le_rfl le_rfl)

theorem ISigma.provable_localReflectionOn_Sigma1_of_lt (hm : 1 ≤ m) (hmn : m < n) :
    𝗜𝚺 n ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] (𝗜𝚺 m) := fun hσ ↦
  (ISigma_weakerThan_of_le hmn).pbl (ISigma.provable_localReflectionOn_Sigma1 hm hσ)

/-- For `1 ≤ m < n`, `𝗜𝚺 n` proves `𝗜𝚺 m` together with its local reflection principle for `𝚺ᴬ₁`
sentences. -/
theorem ISigma_union_localReflectionOn_Sigma1_weakerThan_ISigma (hm : 1 ≤ m) (hmn : m < n) :
    𝗜𝚺 m ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] (𝗜𝚺 m) ⪯ 𝗜𝚺 n :=
  WeakerThan.ofAxm! <| by
    rintro σ (hσ | hσ)
    · exact (ISigma_weakerThan_of_le hmn.le).pbl (by_axm hσ)
    · exact ISigma.provable_localReflectionOn_Sigma1_of_lt hm hmn hσ

/-- For `m < n`, `𝗜𝚺 n` proves the consistency of `𝗜𝚺 m`.
- [HP98, Corollary I.4.34(1)] -/
theorem ISigma.provable_con_ISigma (hmn : m < n) : 𝗜𝚺 n ⊢ (𝗜𝚺 m).consistent.val := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (s₁ := 1) (s₂ := m + k + 1) (by omega)
  exact (Bootstrapping.consistent.defined _).mpr <|
    Bootstrapping.consistent_ISigma (k := m + k) (by omega)

/-- For `m < n`, `𝗜𝚺 n` proves `𝗜𝚺 m` together with its consistency.
- [HP98, Corollary I.4.34(1)] -/
theorem ISigma_union_con_weakerThan_ISigma (hmn : m < n) : 𝗜𝚺 m ∪ (𝗜𝚺 m).Con ⪯ 𝗜𝚺 n :=
  WeakerThan.ofAxm! <| by
    rintro σ (hσ | rfl)
    · exact (ISigma_weakerThan_of_le hmn.le).pbl (by_axm hσ)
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
theorem ISigma1_union_con_RobinsonQ_equiv_ISigma1 : 𝗜𝚺₁ ∪ 𝗤.Con ≊ 𝗜𝚺₁ := by
  apply Equiv.antisymm_iff.mpr
  constructor
  · apply WeakerThan.ofAxm!
    rintro σ (hσ | rfl)
    · exact by_axm hσ
    · exact ISigma1.provable_con_RobinsonQ
  · exact WeakerThan.ofSubset Set.subset_union_left

/-- For every `n`, `𝗣𝗔` proves the local reflection principle of `𝗜𝚺 n`.
- [HP98, Corollary I.4.34(3)] -/
theorem Peano.provable_localReflection_ISigma (n : ℕ) : 𝗣𝗔 ⊢* 𝗥𝗳𝗻[fun _ ↦ True] (𝗜𝚺 n) := by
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

/-- For every `n`, `𝗣𝗔` proves `𝗜𝚺 n` together with its local reflection principle.
- [HP98, Corollary I.4.34(3)] -/
theorem ISigma_union_localReflection_weakerThan_Peano (n : ℕ) :
    𝗜𝚺 n ∪ 𝗥𝗳𝗻[fun _ ↦ True] (𝗜𝚺 n) ⪯ 𝗣𝗔 :=
  WeakerThan.ofAxm! <| by
    rintro σ (hσ | hσ)
    · exact WeakerThan.pbl (by_axm hσ)
    · exact Peano.provable_localReflection_ISigma n hσ

end FFL.FirstOrder.Arithmetic
