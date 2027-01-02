module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Provability.IteratedConsistency
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Provability.LocalReflectionConservativity
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.Basic
/-!
# Finite local reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T]

/-- `Con(Tₙ)` is not provable in `T` from any `n` instances of the local reflection schema of `T`,
provided that `Tₙ` is consistent.
- [AB05, Theorem 27] -/
theorem not_provable_con_iterCon_of_localReflection_instances {n : ℕ} [Consistent (T.iterCon n)]
    (φ : Fin n → ArithmeticSentence) :
    T ⊬ ⋀(List.ofFn fun i ↦ T.standardProvability (φ i) 🡒 φ i) 🡒 (T.iterCon n).consistent.val := by
  intro h
  let R := ⋀(List.ofFn fun i ↦ T.standardProvability.refl (φ i))
  have h₁ :
      T ⊢ (T.iterCon n).consistent.val 🡘 ∼T.standardProvability (T.standardProvability^[n] ⊥) := by
    rw [← Function.iterate_succ_apply' (f := T.standardProvability)]
    exact WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot n)
  have h₂ : T ⊢ T.standardProvability (T.standardProvability^[n] ⊥) 🡒 ∼R := by
    change T ⊢ R 🡒 _ at h
    cl_prover [h, h₁]
  have h₃ : T ⊢ ∼R 🡒 T.standardProvability (∼R) 🡒 T.standardProvability^[n] ⊥ :=
    T.standardProvability.iterate_bot_of_strongly_refuted_localReflection φ
  have h₄ : T ⊢ T.standardProvability^[n] ⊥ :=
    ProvabilityAbstraction.löb_theorem (𝔅 := T.standardProvability) <|
      mdp₁ (C_trans h₂ h₃) <|
        C_trans (WeakerThan.pbl T.standardProvability.D3)
          (WeakerThan.pbl (T.standardProvability.mono h₂))
  exact (inconsistent_iterCon_of_provable_iterate_standardProvability_bot h₄).not_con inferInstance

instance [T.SoundOnHierarchy 𝚺 1] (n : ℕ) : Consistent (T.iterCon n) :=
  Consistent.of_le inferInstance (iterCon_weakerThan_localReflection n)

variable [∀ n, Consistent (T.iterCon n)]

lemma not_finiteAxiomatizable_over_localReflectionOn {Γ : ArithmeticSentence → Prop}
    (hΓ : ∀ σ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ → Γ σ) :
    ¬∃ F : Finset ArithmeticSentence, T ∪ 𝗥𝗳𝗻[Γ] T ≊ T ∪ ↑F := by
  rintro ⟨F, e⟩
  have hF : T ∪ 𝗥𝗳𝗻[Γ] T ⊢ F.conj :=
    e.symm.le.pbl <| FConj_iff_forall_provable.mpr fun σ hσ ↦ by_axm <| Set.mem_union_right _ hσ
  obtain ⟨⟨s, hs⟩, hsF⟩ := Theory.compact_add_right hF
  have hσ (i : Fin s.toList.length) : ∃ σ, T.standardProvability.refl σ = s.toList.get i := by
    obtain ⟨σ, -, h⟩ := T.standardProvability.mem_localReflectionOn_iff.mp <|
      hs <| Finset.mem_toList.mp <| List.get_mem _ _
    use σ
    exact h.symm
  choose φ hφ using hσ
  have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[Γ] T :=
    (inferInstance : 𝗜𝚺₁ ⪯ T).trans <| WeakerThan.ofSubset Set.subset_union_left
  have hcon : T ∪ 𝗥𝗳𝗻[Γ] T ⊢ (T.iterCon s.toList.length).consistent.val :=
    K_right (WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot _)) ⨀
      provable_neg_iterate_standardProvability_bot
        (fun hψ ↦ by_axm <| Set.mem_union_right _ <|
          T.standardProvability.localReflectionOn_mono hΓ hψ) _
  obtain ⟨⟨t, ht⟩, htF⟩ := Theory.compact_add_right (e.le.pbl hcon)
  apply not_provable_con_iterCon_of_localReflection_instances (T := T) φ
  change T ⊢ ⋀(List.ofFn fun i ↦ T.standardProvability.refl (φ i)) 🡒 _
  rw [(congrArg List.ofFn (funext hφ)).trans (List.ofFn_get _)]
  exact C_trans hsF <| C_trans (CFConjFConj_of_subset ht) htF

/-- `𝗥𝗳𝗻 T` is not finitely axiomatizable over `T` if every `Tₙ` is consistent.
- [AB05, Theorem 28] -/
theorem not_finiteAxiomatizable_over_localReflection :
    ¬∃ F : Finset ArithmeticSentence, T ∪ 𝗥𝗳𝗻 T ≊ T ∪ ↑F :=
  not_finiteAxiomatizable_over_localReflectionOn fun _ _ ↦ trivial

/-- `𝗥𝗳𝗻[𝚺 m] T` is not finitely axiomatizable over `T` for `1 ≤ m` if every `Tₙ` is consistent.
- [AB05, Theorem 28] -/
theorem not_finiteAxiomatizable_over_localReflectionOn_Sigma {m : ℕ} (hm : 1 ≤ m) :
    ¬∃ F : Finset ArithmeticSentence, T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m] T ≊ T ∪ ↑F :=
  not_finiteAxiomatizable_over_localReflectionOn fun _ hσ ↦ hσ.mono hm

/-- `𝗥𝗳𝗻 𝗣𝗔` is not finitely axiomatizable over `𝗣𝗔`.
- [AB05, Theorem 28] -/
theorem Peano_not_finiteAxiomatizable_over_localReflection :
    ¬∃ F : Finset ArithmeticSentence, 𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔 ≊ 𝗣𝗔 ∪ ↑F :=
  not_finiteAxiomatizable_over_localReflection

end FFL.FirstOrder.Arithmetic
