module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma.Finite
/-!
# Finite axiomatizability of `𝗕𝚺 n`

`𝗕𝚺 n` is finitely axiomatizable for `2 ≤ n`.

## References

- [HP98, Theorem I.2.52]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping
open _root_.FFL.Entailment

namespace BSigma

variable {n : ℕ}

/-- The finite theory equivalent to `𝗕𝚺 (n + 2)`: the one equivalent to `𝗜𝚺 (n + 1)`, and one
collection axiom.
- [HP98, Theorem I.2.52] -/
noncomputable def finiteAxiomatization (n : ℕ) : ArithmeticTheory :=
  insert (ISigma.collSentence (n + 1)) (ISigma.finiteAxiomatization n)

@[simp]
lemma finiteAxiomatization_finite : (finiteAxiomatization n).Finite :=
  ISigma.finiteAxiomatization_finite.insert _

instance : 𝗘𝗤 ℒₒᵣ ⪯ finiteAxiomatization n :=
  WeakerThan.trans (𝓣 := ISigma.finiteAxiomatization n) inferInstance
    (WeakerThan.ofSubset (Set.subset_insert _ _))

lemma provable_finiteAxiomatization (n : ℕ) : 𝗕𝚺 (n + 2) ⊢* finiteAxiomatization n := by
  rintro σ (rfl | hσ)
  · exact CollectionOnHierarchy_equiv_CollectionOnPrenexHierarchy.le.pbl <| by_axm <|
      Set.mem_union_right _ <| mem_CollectionScheme_of_mem ISigma.hierarchy_collFormula
  · exact (ISigma_weakerThan_BSigma_succ (n := n + 1)).pbl <|
      ISigma.provable_finiteAxiomatization n hσ

lemma models_BSigma {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* finiteAxiomatization n] :
    M↓[ℒₒᵣ] ⊧* 𝗕𝚺 (n + 2) := by
  have : M↓[ℒₒᵣ] ⊧* ISigma.finiteAxiomatization n :=
    models_of_ss (U := finiteAxiomatization n) inferInstance (Set.subset_insert _ _)
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ISigma.models_peanoMinus (n := n)
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 (n + 1) := ISigma.models_ISigma
  have hColl : M↓[ℒₒᵣ] ⊧ ISigma.collSentence (n + 1) :=
    Theory.models (T := finiteAxiomatization n) M (Set.mem_insert _ _)
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact models_ISigmaZero_of_models_InductionOnPrenexHierarchy M 𝚺 (n + 1)
  · apply Semantics.ModelsSet.setOf_iff.mpr
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact (models_collectionAxiom_iff _).mpr <|
      ISigma.collection_prenex (ISigma.models_tarski (n := n)) hColl φ

lemma finiteAxiomatization_equiv (n : ℕ) : finiteAxiomatization n ≊ 𝗕𝚺 (n + 2) :=
  Equiv.antisymm ⟨WeakerThan.ofAxm! (provable_finiteAxiomatization n),
    weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_BSigma⟩

theorem finiteAxiomatizableBy (n : ℕ) :
    FiniteAxiomatizableBy (𝗕𝚺 (n + 2)) (finiteAxiomatization n) :=
  ⟨finiteAxiomatization_finite, (finiteAxiomatization_equiv n).symm⟩

/-- For `2 ≤ n`, `𝗕𝚺 n` is finitely axiomatizable.
- [HP98, Theorem I.2.52] -/
theorem finiteAxiomatizable (n : ℕ) (hn : 2 ≤ n) : Entailment.FiniteAxiomatizable (𝗕𝚺 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (finiteAxiomatizableBy m).finiteAxiomatizable

end BSigma

end FFL.FirstOrder.Arithmetic
