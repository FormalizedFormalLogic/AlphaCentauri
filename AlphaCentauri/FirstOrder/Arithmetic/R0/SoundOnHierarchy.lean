module

public import Foundation.FirstOrder.Arithmetic.R0.Basic
public import Foundation.Meta.ClProver

/-!
# Soundness for `𝚷ᴬ_[k + 1]` sentences

A true `𝚺ᴬ_[k + 1]` sentence follows over `𝗥₀` from the true `𝚷ᴬ_[k]` sentences. So a theory that
extends `𝗥₀` is sound for `𝚷ᴬ_[k + 1]` sentences as soon as it is sound for `𝚺ᴬ_[k]` sentences.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment ORingStructure

variable {k : ℕ}

section model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀]

omit [M↓[ℒₒᵣ] ⊧* 𝗥₀] in
lemma evalb_numeral_of_hierarchy_pi
    (hM : ∀ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚷 k σ → ℕ↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ)
    {n : ℕ} {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 k φ) {bv : Fin n → ℕ}
    (h : φ.Evalb bv) : φ.Evalb (M := M) (numeral ∘ bv) := by
  let v : Fin n → ClosedTerm ℒₒᵣ := fun i ↦ (Semiterm.Operator.numeral ℒₒᵣ (bv i)).const
  have h₁ := hM (φ ⇜ v) (by simpa using hφ) <| by
    simpa [v, Semiformula.eval_substs, Function.comp_def, Matrix.empty_eq] using h
  simpa [v, Semiformula.eval_substs, Function.comp_def, Matrix.empty_eq] using h₁

/-- In a model of `𝗥₀` that satisfies the true `𝚷ᴬ_[k]` sentences, numerals satisfy the
`𝚺ᴬ_[k + 1]` formulas that hold in `ℕ`. -/
lemma evalb_numeral_of_hierarchy_sigma_succ
    (hM : ∀ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚷 k σ → ℕ↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ)
    {n : ℕ} {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (k + 1) φ)
    {bv : Fin n → ℕ} : φ.Evalb bv → φ.Evalb (M := M) (numeral ∘ bv) := by
  generalize hΓ : (𝚺 : Polarity) = Γ, hs : k + 1 = s at hφ
  induction hφ with
  | bounded Γ s n h => exact evalb_numeral_of_hierarchy_pi hM (.bounded _ _ _ h)
  | and _ _ ihφ ihψ => simpa using fun h₁ h₂ ↦ ⟨ihφ hΓ hs h₁, ihψ hΓ hs h₂⟩
  | or _ _ ihφ ihψ => simpa using Or.imp (ihφ hΓ hs) (ihψ hΓ hs)
  | @ball Γ s n R φ t hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    suffices (∀ x < t.val bv Empty.elim, φ.Evalb (x :> bv)) →
        ∀ x < numeral (t.val bv Empty.elim), φ.Evalb (M := M) (x :> numeral ∘ bv) by
      have ht := val_numeral (M := M) bv Empty.elim t
      rw [Empty.eq_elim (numeral ∘ Empty.elim)] at ht
      simpa [Semiformula.Operator.lt_def, ht]
    intro h x hx
    obtain ⟨i, rfl⟩ := lt_numeral_iff.mp hx
    simpa using ih hΓ hs (h i i.isLt)
  | @bexs Γ s n R φ t hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    suffices (∃ x < t.val bv Empty.elim, φ.Evalb (x :> bv)) →
        ∃ x < numeral (t.val bv Empty.elim), φ.Evalb (M := M) (x :> numeral ∘ bv) by
      have ht := val_numeral (M := M) bv Empty.elim t
      rw [Empty.eq_elim (numeral ∘ Empty.elim)] at ht
      simpa [Semiformula.Operator.lt_def, ht]
    rintro ⟨x, hx, h⟩
    exact ⟨numeral x, by simpa using hx, by simpa using ih hΓ hs h⟩
  | exs _ ih =>
    simp only [Semiformula.eval_ex]
    rintro ⟨x, h⟩
    exact ⟨numeral x, by simpa using ih hΓ hs h⟩
  | sigma hφ =>
    obtain rfl := Nat.succ_injective hs
    simp only [Semiformula.eval_ex]
    rintro ⟨x, h⟩
    exact ⟨numeral x, by simpa using evalb_numeral_of_hierarchy_pi hM hφ h⟩
  | dummy_sigma hφ =>
    obtain rfl := Nat.succ_injective hs
    exact evalb_numeral_of_hierarchy_pi hM hφ.all
  | all | pi | dummy_pi => cases hΓ

end model

/-- A theory extending `𝗥₀` that is sound for `𝚺ᴬ_[k]` sentences is sound for `𝚷ᴬ_[k + 1]`
sentences. -/
theorem soundOnHierarchy_pi_succ_of_sigma (T : ArithmeticTheory) [𝗥₀ ⪯ T]
    [T.SoundOnHierarchy 𝚺 k] : T.SoundOnHierarchy 𝚷 (k + 1) := by
  classical
  refine ⟨fun {π} h hπ ↦ by_contra fun hπ' ↦ ?_⟩
  let R : ArithmeticTheory := {σ | ℬ[<, ℒₒᵣ].Hierarchy 𝚷 k σ ∧ ℕ↓[ℒₒᵣ] ⊧ σ}
  have : 𝗥₀ ⪯ T ∪ R := (inferInstance : 𝗥₀ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left)
  have : 𝗘𝗤 _ ⪯ T ∪ R := WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance
  have h₁ : T ∪ R ⊢ ∼π := complete.{0} _ _ <| fun M _ _ ↦ by
    have : M↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory M 𝗥₀ (T ∪ R) inferInstance
    have := evalb_numeral_of_hierarchy_sigma_succ (M := M) (k := k) (bv := ![])
      (fun σ hσ h ↦ models_of_mem (T := T ∪ R) (Set.mem_union_right T ⟨hσ, h⟩))
      (φ := ∼π) (by simpa using hπ) (by simpa using hπ')
    simpa [Matrix.empty_eq] using this
  obtain ⟨⟨s, hs⟩, h₂⟩ := Theory.compact_add_right h₁
  have h₃ : T ⊢ ∼s.conj := by cl_prover [h, h₂]
  have h₄ := T.soundOnHierarchy 𝚺 k h₃ <|
    Bounding.Hierarchy.neg (Γ := 𝚷) <| by simpa [Finset.conj] using fun σ hσ ↦ (hs hσ).1
  exact Semantics.Not.models_not.mp h₄ <|
    Semantics.models_finset_conj.mpr fun σ hσ ↦ (hs hσ).2

end FFL.FirstOrder.Arithmetic

end
