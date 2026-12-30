module

public import Foundation.FirstOrder.Arithmetic.R0.Basic
public import Foundation.Meta.ClProver

/-!
# Soundness for `𝚷ᴬ_[k + 1]` and for `𝚺ᴬ_[k]` sentences
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment ORingStructure

variable {k : ℕ}

/-- In a model of `𝗥₀` that satisfies the true `𝚷ᴬ_[k]` sentences, numerals satisfy the
`𝚺ᴬ_[k + 1]` formulas that hold in `ℕ`. -/
lemma evalb_numeral_of_hierarchy_sigma_succ {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀]
    (hM : ∀ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚷 k σ → ℕ↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ)
    {n : ℕ} {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (k + 1) φ) :
    ∀ bv : Fin n → ℕ, φ.Evalb bv → φ.Evalb (M := M) (numeral ∘ bv) := by
  revert n φ
  apply Bounding.Hierarchy.sigma_succ_induction
  · intro n φ hφ bv h
    let v (i) : ClosedTerm ℒₒᵣ := (Semiterm.Operator.numeral ℒₒᵣ (bv i)).const
    simpa [v, Semiformula.eval_substs, Function.comp_def, Matrix.empty_eq] using
      hM (φ ⇜ v) (by simpa using hφ) <| by
        simpa [v, Semiformula.eval_substs, Function.comp_def, Matrix.empty_eq] using h
  · intro n φ ψ _ _ ihφ ihψ bv
    simpa using fun h₁ h₂ ↦ ⟨ihφ bv h₁, ihψ bv h₂⟩
  · intro n φ ψ _ _ ihφ ihψ bv
    simpa using Or.imp (ihφ bv) (ihψ bv)
  · rintro R hR n t φ _ ih bv
    obtain rfl := Set.mem_singleton_iff.mp hR
    suffices (∀ x < t.val bv Empty.elim, φ.Evalb (x :> bv)) →
        ∀ x < numeral (t.val bv Empty.elim), φ.Evalb (M := M) (x :> numeral ∘ bv) by
      simpa [Semiformula.Operator.lt_def, ← val_numeral, Empty.eq_elim]
    intro h x hx
    obtain ⟨i, rfl⟩ := lt_numeral_iff.mp hx
    simpa using ih _ (h i i.isLt)
  · rintro R hR n t φ _ ih bv
    obtain rfl := Set.mem_singleton_iff.mp hR
    suffices (∃ x < t.val bv Empty.elim, φ.Evalb (x :> bv)) →
        ∃ x < numeral (t.val bv Empty.elim), φ.Evalb (M := M) (x :> numeral ∘ bv) by
      simpa [Semiformula.Operator.lt_def, ← val_numeral, Empty.eq_elim]
    rintro ⟨x, hx, h⟩
    exact ⟨numeral x, by simpa using hx, by simpa using ih _ h⟩
  · intro n φ _ ih bv
    simpa using fun x h ↦ ⟨numeral x, by simpa using ih _ h⟩

/-- The true `𝚺ᴬ_[k + 1]` sentences are those which follow over `𝗥₀` from the true `𝚷ᴬ_[k]`
sentences. -/
lemma provable_iff_of_hierarchy_sigma_succ {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (k + 1) σ) :
    𝗥₀ ∪ {π | ℬ[<, ℒₒᵣ].Hierarchy 𝚷 k π ∧ ℕ↓[ℒₒᵣ] ⊧ π} ⊢ σ ↔ ℕ↓[ℒₒᵣ] ⊧ σ := by
  constructor
  · intro h
    have : ℕ↓[ℒₒᵣ] ⊧* {π : ArithmeticSentence | ℬ[<, ℒₒᵣ].Hierarchy 𝚷 k π ∧ ℕ↓[ℒₒᵣ] ⊧ π} := by
      simp [Semantics.modelsSet_iff]
    exact models_of_provable (Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, this⟩) h
  · intro h
    have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗥₀ ∪ {π | ℬ[<, ℒₒᵣ].Hierarchy 𝚷 k π ∧ ℕ↓[ℒₒᵣ] ⊧ π} :=
      (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗥₀).trans inferInstance
    apply Arithmetic.complete.{0}
    intro M _ hM
    obtain ⟨_, hM⟩ := Semantics.ModelsSet.union_iff.mp hM
    simpa [Matrix.empty_eq] using
      evalb_numeral_of_hierarchy_sigma_succ (M := M) (fun π hπ h ↦ hM.models_set ⟨hπ, h⟩) hσ ![]
        (by simpa using h)

/-- For an extension of `𝗥₀`, soundness for `𝚷ᴬ_[k + 1]` sentences is soundness for `𝚺ᴬ_[k]`
sentences. -/
theorem soundOnHierarchy_pi_succ_iff {T : ArithmeticTheory} [𝗥₀ ⪯ T] :
    T.SoundOnHierarchy 𝚷 (k + 1) ↔ T.SoundOnHierarchy 𝚺 k := by
  classical
  constructor
  · intro _
    exact ⟨fun h hσ ↦ T.soundOnHierarchy 𝚷 (k + 1) h (hσ.strict_mono _ k.lt_succ_self)⟩
  · intro _
    constructor
    intro π h hπ
    by_contra hπ'
    obtain ⟨⟨s, hs⟩, h₁⟩ := Theory.compact_add_right <|
      (provable_iff_of_hierarchy_sigma_succ (k := k) (σ := ∼π) (by simpa using hπ)).mpr <| by
        simpa using hπ'
    replace h₁ : T ⊢ s.conj 🡒 ∼π := WeakerThan.pbl h₁
    have h₂ : ℕ↓[ℒₒᵣ] ⊧ ∼s.conj := by
      apply T.soundOnHierarchy 𝚺 k (by cl_prover [h, h₁])
      apply Bounding.Hierarchy.neg (Γ := 𝚷)
      simpa [Finset.conj] using fun σ hσ ↦ (hs hσ).1
    exact Semantics.Not.models_not.mp h₂ <|
      Semantics.models_finset_conj.mpr fun σ hσ ↦ (hs hσ).2

end FFL.FirstOrder.Arithmetic
