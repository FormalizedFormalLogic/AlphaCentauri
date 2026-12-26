module

public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.Height

@[expose] public section
/-!
# Sentences of exact height

The sentences `𝔅^[n + 1] ⊥ ⋏ ∼𝔅^[n] ⊥` are pairwise incompatible, and each of them is consistent
with a sound theory.
-/

namespace FFL.FirstOrder

open FFL.Entailment ProvabilityAbstraction

namespace ProvabilityAbstraction.Provability

variable {L : Language} [L.ReferenceableBy L] {T₀ T : Theory L} {𝔅 : Provability T₀ T} {n m : ℕ}

/-- The sentence `𝔅^[n + 1] ⊥ ⋏ ∼𝔅^[n] ⊥`. For the standard provability predicate of an arithmetic
theory `T` extending `𝗜𝚺₁`, it is true in `ℕ` if and only if `T.height = n`. -/
def exactHeight (𝔅 : Provability T₀ T) (n : ℕ) : Sentence L := 𝔅^[n + 1] ⊥ ⋏ ∼𝔅^[n] ⊥

lemma exactHeight_incompatible [𝔅.HBL3] (h : n ≠ m) :
    T₀ ⊢ ∼(𝔅.exactHeight n ⋏ 𝔅.exactHeight m) := by
  unfold exactHeight
  rcases h.lt_or_gt with h | h <;>
    cl_prover [𝔅.provable_boxItr_bot_mono (Nat.succ_le_of_lt h)]

@[grind =]
lemma provable_neg_exactHeight_iff [L.DecidableEq] [Diagonalization T₀] [T₀ ⪯ T] [𝔅.HBL] :
    T ⊢ ∼𝔅.exactHeight n ↔ T ⊢ 𝔅^[n] ⊥ := by
  constructor
  · intro h
    apply löb_theorem (𝔅 := 𝔅)
    rw [← Function.iterate_succ_apply' (f := 𝔅)]
    unfold exactHeight at h
    cl_prover [h]
  · intro h
    unfold exactHeight
    cl_prover [h]

theorem exactHeight_unrefutable [L.DecidableEq] [Diagonalization T₀] [T₀ ⪯ T] [𝔅.HBL]
    [𝔅.Kreisel] [Consistent T] : T ⊬ ∼𝔅.exactHeight n :=
  provable_neg_exactHeight_iff.not.mpr <| iIncon_unprovable_of_sigma1_sound n

end ProvabilityAbstraction.Provability

namespace Arithmetic

variable (T : ArithmeticTheory) [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T]

/-- There is a model of `T` in which the sentence of exact height `m` is true for `m = n` only, if
and only if `n < T.height`. -/
theorem exists_model_exactHeight_iff_lt_height (n : ℕ) :
    (∃ (M : Type*) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* T ∧
      ∀ m, M↓[ℒₒᵣ] ⊧ T.standardProvability.exactHeight m ↔ m = n) ↔ n < T.height := by
  have h₀ : n < T.height ↔ T ⊬ ∼T.standardProvability.exactHeight n := by
    rw [← not_le, Provability.height_le_iff_boxBot,
      ← Provability.provable_neg_exactHeight_iff (𝔅 := T.standardProvability)]
  rw [h₀]
  constructor
  · rintro ⟨M, _, hM, h⟩ h₁
    have h₂ := models_of_provable hM h₁
    have h₃ := (h n).mpr rfl
    simp_all
  · intro h₁
    by_contra! h
    apply h₁
    have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗜𝚺₁) inferInstance inferInstance
    apply complete
    intro M _ hM
    obtain ⟨m, h₂⟩ := h M inferInstance hM
    by_cases hm : m = n
    · simp_all
    · have h₃ : M↓[ℒₒᵣ] ⊧ ∼(T.standardProvability.exactHeight m ⋏
          T.standardProvability.exactHeight n) :=
        models_of_provable hM <| WeakerThan.pbl <|
          T.standardProvability.exactHeight_incompatible hm
      simp_all

/-- For every `n` there is a model of `T` in which the sentence of exact height `m` is true for
`m = n` only. -/
lemma exists_model_exactHeight_iff [T.SoundOnHierarchy 𝚺 1] (n : ℕ) :
    ∃ (M : Type*) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* T ∧
      ∀ m, M↓[ℒₒᵣ] ⊧ T.standardProvability.exactHeight m ↔ m = n := by
  apply (exists_model_exactHeight_iff_lt_height T n).mpr
  simp [height_eq_top_of_sigma1_sound T]

end Arithmetic

end FFL.FirstOrder
