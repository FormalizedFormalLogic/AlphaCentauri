module

public import AlphaCentauri.Reflection.Provability.IteratedConsistency
public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.FiniteLocalReflection

/-!
# Conservativity of local reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment ProvabilityAbstraction

variable {T : ArithmeticTheory} [T.Δ₁] [𝗜𝚺₁ ⪯ T] {π : ArithmeticSentence}

lemma provable_standardProvability_imp_or_iterate (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π)
    {ρ : ArithmeticSentence} {i : ℕ} (h : T ⊢ ρ 🡒 π ⋎ T.standardProvability^[i] ⊥) :
    T ⊢ T.standardProvability ρ 🡒 π ⋎ T.standardProvability^[i + 1] ⊥ := by
  rw [Function.iterate_succ_apply']
  set 𝔅 := T.standardProvability
  have h₁ : T ⊢ ∼π 🡒 𝔅 (∼π) := WeakerThan.pbl (provable_sigma_one_complete (by simpa using hπ.neg))
  have h₂ : T ⊢ 𝔅 ρ 🡒 𝔅 (∼π 🡒 𝔅^[i] ⊥) := WeakerThan.pbl (𝔅.mono (by cl_prover [h]))
  have h₃ : T ⊢ 𝔅 (∼π 🡒 𝔅^[i] ⊥) 🡒 𝔅 (∼π) 🡒 𝔅 (𝔅^[i] ⊥) := WeakerThan.pbl 𝔅.D2
  generalize 𝔅 ρ = α at *
  generalize 𝔅 (∼π 🡒 𝔅^[i] ⊥) = γ at *
  generalize 𝔅 (∼π) = δ at *
  generalize 𝔅 (𝔅^[i] ⊥) = ε at *
  cl_prover [h₁, h₂, h₃]

/-- `T` together with any `n` instances of the local reflection schema of `T` is
$\Pi_1$-conservative over `Tₙ`.
- [AB05, Theorem 29] -/
theorem provable_iterCon_of_provable_localReflection_instances {n : ℕ}
    (φ : Fin n → ArithmeticSentence) (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    T ⊢ ⋀(List.ofFn fun i ↦ T.standardProvability (φ i) 🡒 φ i) 🡒 π → T.iterCon n ⊢ π := by
  intro h
  rcases n with _ | m
  · exact h ⨀ Conj₂_intro (by simp)
  set 𝔅 := T.standardProvability
  have h₁ : T ⊢ (⩕ i : Fin (m + 1), 𝔅.refl (𝔅.collapseSeq π i)) 🡒 π := by
    apply Provability.collapse_localReflection (T₀ := 𝗜𝚺₁) 𝔅 (τ := φ)
    apply C_trans _ h
    apply right_Conj₂_intro
    intro ψ hψ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hψ
    exact left_Uconj_intro (fun i ↦ 𝔅.refl (φ i)) i
  have e (i : ℕ) : T ⊢ 𝔅.collapseSeq π i 🡒 π ⋎ 𝔅^[i] ⊥ := by
    induction i with
    | zero => exact or₁
    | succ i ih =>
      have h₃ := provable_standardProvability_imp_or_iterate hπ ih
      have h₄ : T ⊢ 𝔅^[i] ⊥ 🡒 𝔅^[i + 1] ⊥ := boxBot_monotone i.le_succ
      change T ⊢ _ ⋎ _ 🡒 _
      cl_prover [ih, h₃, h₄]
  have h₂ : T ⊢ ∼π ⋏ ∼𝔅^[m + 1] ⊥ 🡒 ⩕ i : Fin (m + 1), 𝔅.refl (𝔅.collapseSeq π i) := by
    apply right_Uconj_intro
    intro i
    have h₃ := provable_standardProvability_imp_or_iterate hπ (e i)
    have h₄ : T ⊢ 𝔅^[i + 1] ⊥ 🡒 𝔅^[m + 1] ⊥ := boxBot_monotone i.isLt
    change T ⊢ _ ⋏ _ 🡒 𝔅 (𝔅.collapseSeq π i) 🡒 𝔅.collapseSeq π i
    cl_prover [h₃, h₄]
  have h₃ : T.iterCon (m + 1) ⊢ ∼𝔅^[m + 1] ⊥ := by
    have : 𝗜𝚺₁ ⪯ T.iterCon (m + 1) := (inferInstance : 𝗜𝚺₁ ⪯ T).trans (weakerThan_iterCon _)
    exact C_of_E_mp (WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot m))
      ⨀ by_axm (Set.mem_union_right _ rfl)
  exact (weakerThan_iterCon (m + 1)).pbl (by cl_prover [h₁, h₂] : T ⊢ ∼𝔅^[m + 1] ⊥ 🡒 π) ⨀ h₃

/-- `T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T` and `⋃ₙ Tₙ` prove the same $\Pi_1$ sentences.
- [AB05, Theorem 30] -/
theorem provable_localReflection_iff_provable_iterCon (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T ⊢ π ↔ ∃ n, T.iterCon n ⊢ π := by
  constructor
  · intro h
    obtain ⟨⟨s, hs⟩, hsπ⟩ := Theory.compact_add_right h
    have hl (i : Fin s.toList.length) : ∃ τ, T.standardProvability.refl τ = s.toList.get i := by
      obtain ⟨τ, -, hτ⟩ := hs (Finset.mem_toList.mp (List.get_mem _ _))
      use τ
    choose φ hφ using hl
    use s.toList.length
    apply provable_iterCon_of_provable_localReflection_instances φ hπ
    apply C_trans _ hsπ
    apply right_Fconj_intro
    intro σ hσ
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hσ)
    exact left_Conj₂_intro (List.mem_ofFn.mpr ⟨i, hφ i⟩)
  · rintro ⟨n, h⟩
    have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T :=
      (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left)
    have hU : T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
      rintro _ ⟨σ, -, rfl⟩
      exact by_axm (Set.mem_union_right _ ⟨σ, trivial, rfl⟩)
    suffices T.iterCon n ⪯ T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T from this.pbl h
    clear h
    induction n with
    | zero => exact WeakerThan.ofSubset Set.subset_union_left
    | succ n ih =>
      apply WeakerThan.ofAxm!
      rintro φ (hφ | rfl)
      · exact ih.pbl (by_axm hφ)
      · exact C_of_E_mpr
          (WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot n))
          ⨀ provable_neg_iterate_standardProvability_bot hU (n + 1)

/-- For a $\Sigma_1$-sound `T`, the extension of `T` by all iterated consistency statements
`Con(Tₙ)` is a proper subtheory of `T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T`.
- [Lin97, Theorem 4(a)] -/
axiom iterCon_strictlyWeakerThan_localReflection [𝗜𝚺₁ ⪯ T] [T.SoundOnHierarchy 𝚺 1] :
    T ∪ Set.range (fun n ↦ (T.iterCon n).consistent.val) ⪱ T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T

end FFL.FirstOrder.Arithmetic
