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

lemma provable_standardProvability_or_imp (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π)
    (σ : ArithmeticSentence) : T ⊢ T.standardProvability (π ⋎ σ) 🡒 π ⋎ T.standardProvability σ := by
  have h₁ : T ⊢ ∼π 🡒 T.standardProvability (∼π) :=
    WeakerThan.pbl (provable_sigma_one_complete (by simpa using hπ.neg))
  have h₂ : T ⊢ T.standardProvability (π ⋎ σ) 🡒 T.standardProvability (∼π 🡒 σ) :=
    WeakerThan.pbl (T.standardProvability.mono (by cl_prover))
  have h₃ : T ⊢ T.standardProvability (∼π 🡒 σ) 🡒 T.standardProvability (∼π) 🡒
      T.standardProvability σ := WeakerThan.pbl T.standardProvability.D2
  generalize T.standardProvability (π ⋎ σ) = α at *
  generalize T.standardProvability (∼π 🡒 σ) = β at *
  generalize T.standardProvability (∼π) = γ at *
  generalize T.standardProvability σ = δ at *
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
      have h₁ : T ⊢ 𝔅 (𝔅.collapseSeq π i) 🡒 𝔅 (π ⋎ 𝔅^[i] ⊥) := WeakerThan.pbl (𝔅.mono ih)
      have h₂ := provable_standardProvability_or_imp (T := T) hπ (𝔅^[i] ⊥)
      have h₃ : T ⊢ 𝔅^[i] ⊥ 🡒 𝔅^[i + 1] ⊥ := boxBot_monotone i.le_succ
      rw [Function.iterate_succ_apply'] at h₃ ⊢
      change T ⊢ _ ⋎ _ 🡒 _
      generalize 𝔅.collapseSeq π i = ρ at *
      generalize 𝔅^[i] ⊥ = β at *
      generalize 𝔅 (π ⋎ β) = γ at *
      generalize 𝔅 ρ = δ at *
      generalize 𝔅 β = ε at *
      cl_prover [ih, h₁, h₂, h₃]
  have h₂ : T ⊢ ∼π ⋏ ∼𝔅^[m + 1] ⊥ 🡒 ⩕ i : Fin (m + 1), 𝔅.refl (𝔅.collapseSeq π i) := by
    apply right_Uconj_intro
    intro i
    have h₃ : T ⊢ 𝔅 (𝔅.collapseSeq π i) 🡒 𝔅 (π ⋎ 𝔅^[i] ⊥) := WeakerThan.pbl (𝔅.mono (e i))
    have h₄ := provable_standardProvability_or_imp (T := T) hπ (𝔅^[i] ⊥)
    have h₅ : T ⊢ 𝔅^[i + 1] ⊥ 🡒 𝔅^[m + 1] ⊥ := boxBot_monotone i.isLt
    have h₆ := e i
    rw [Function.iterate_succ_apply'] at h₅
    change T ⊢ _ ⋏ _ 🡒 𝔅 (𝔅.collapseSeq π i) 🡒 𝔅.collapseSeq π i
    generalize 𝔅.collapseSeq π i = ρ at *
    generalize 𝔅^[i] ⊥ = β at *
    generalize 𝔅^[m + 1] ⊥ = β' at *
    generalize 𝔅 (π ⋎ β) = γ at *
    generalize 𝔅 ρ = δ at *
    generalize 𝔅 β = ε at *
    cl_prover [h₃, h₄, h₅, h₆]
  have h₇ : T.iterCon (m + 1) ⊢ ∼𝔅^[m + 1] ⊥ := by
    have : 𝗜𝚺₁ ⪯ T.iterCon (m + 1) := (inferInstance : 𝗜𝚺₁ ⪯ T).trans (weakerThan_iterCon _)
    have h₈ : T.iterCon (m + 1) ⊢ (T.iterCon m).consistent.val :=
      by_axm (Set.mem_union_right _ rfl)
    exact C_of_E_mp (WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot m))
      ⨀ h₈
  exact (weakerThan_iterCon (m + 1)).pbl (by cl_prover [h₁, h₂] : T ⊢ ∼𝔅^[m + 1] ⊥ 🡒 π) ⨀ h₇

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

end FFL.FirstOrder.Arithmetic
