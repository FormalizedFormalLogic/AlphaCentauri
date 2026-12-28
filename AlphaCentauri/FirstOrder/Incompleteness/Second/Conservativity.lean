module

public import Foundation.FirstOrder.Incompleteness.FGH
public import Foundation.FirstOrder.Incompleteness.Löb

/-!
# Partial conservativity of consistency and inconsistency statements

- [HP98]
- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping Bounding

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T]

/-- The inconsistency statement of `T` is `𝚷ᴬ₁`-conservative over `T`.
- [HP98]
- [Lin97] -/
theorem union_incon_conservative_pi1 : T ∪ T.Incon ⪯[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T := by
  intro π hπ h
  rw [Set.union_singleton] at h
  have h₁ : T ⊢ ∼T.consistent.val 🡒 π := deduction_iff.mp h
  have h₂ : 𝗜𝚺₁ ⊢ ∼π 🡒 provabilityPred T (∼π) :=
    provable_sigma_one_complete (by simpa using hπ.hierarchy)
  have h₃ : 𝗜𝚺₁ ⊢ provabilityPred T (∼π) 🡒 provabilityPred T π 🡒 ∼T.consistent.val := by
    apply complete.{0}
    intro V _ _
    simpa [Theory.Consistent] using fun hn hp ↦ provable_bot_of_provable_of_provable_neg hp hn
  have h₄ : T ⊢ ∼π 🡒 provabilityPred T π 🡒 π :=
    C_trans (WeakerThan.pbl <| C_trans h₂ h₃) (by cl_prover [h₁])
  exact löb_theorem <| by cl_prover [h₄]

private lemma provable_consistent_imp_exs_imp_fghSentence (θ : ℬ[<, ℒₒᵣ].Semisentence 1) :
    𝗜𝚺₁ ⊢ T.consistent.val 🡒 (∃¹ θ.val) 🡒 T.fghSentence θ := by
  apply complete.{0}
  intro V _ _
  have h₁ : V↓[ℒₒᵣ] ⊧ T.fghSentence θ ↔ T.WitnessedBefore θ (⌜T.fghSentence θ⌝ : V) := by
    simpa [Theory.fghSentence'] using models_of_provable (M := V) inferInstance
      (diagonal_fghSentence (T := T) (θ := θ))
  suffices T.Consistent V → ∀ w, V ⊧/![w] θ.val →
      T.WitnessedBefore θ (⌜T.fghSentence θ⌝ : V) by simpa [← h₁] using this
  intro hT w hw
  have hd : 𝚺ᴬ₁-Predicate fun w : V ↦ V ⊧/![w] θ.val :=
    HierarchySymbol.Defined.to_definable (φ := .mkSigma θ.val) <| .mk fun v ↦ by
      simp [← Matrix.fun_eq_vec_one]
  obtain ⟨w, hw, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hd hw
  by_contra hn
  obtain ⟨p, hpw, hp⟩ : ∃ p < w, Proof T p (⌜T.fghSentence θ⌝ : V) := by
    by_contra! h
    exact hn ⟨w, hw, h⟩
  have h₂ : Provable T (⌜∼T.fghSentence θ⌝ : V) :=
    modus_ponens_sentence T
      (internalize_provability (WeakerThan.pbl refutable_fghSentence_of_provedBefore)) <|
      Bootstrapping.Arithmetic.sigma_one_complete T (by simp) <| models_iff.mpr <| by
        simpa using ⟨p, hp, fun z hz ↦ hmin z (hz.trans_lt hpw)⟩
  exact hT <| provable_bot_of_provable_of_provable_neg ⟨p, hp⟩ h₂

/-- The consistency statement of a consistent theory `T` is `𝚺ᴬ₁`-conservative over `T` if and only
if `T` is `𝚺ᴬ₁`-sound.
- [HP98] -/
theorem union_con_conservative_sigma1_iff [Consistent T] :
    T ∪ T.Con ⪯[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] T ↔ T.SoundOnHierarchy 𝚺 1 := by
  have : 𝗥₀ ⪯ T := (inferInstance : 𝗥₀ ⪯ 𝗜𝚺₁).trans inferInstance
  have hT : T.Consistent ℕ := (standard_consistent T).mpr inferInstance
  rw [Set.union_singleton]
  constructor
  · intro h
    constructor
    intro σ hσ hσ'
    obtain ⟨θ, hθ⟩ := ISigma1.exists_matrix_provable_of_sentence hσ'
    obtain ⟨ρ, hρ, e⟩ := exists_prenexHierarchy_of_hierarchy 𝗜𝚺₁ (T.fghSentence' θ).sigma_prop
    replace e : 𝗜𝚺₁ ⊢ T.fghSentence θ 🡘 ρ := E_trans diagonal_fghSentence e
    have h₁ : T ⊢ T.consistent.val 🡒 (∃¹ θ.val) 🡒 T.fghSentence θ :=
      WeakerThan.pbl <| provable_consistent_imp_exs_imp_fghSentence θ
    have h₂ : T ⊢ ∃¹ θ.val := WeakerThan.pbl (K_left hθ) ⨀ hσ
    have h₃ : T ⊢ T.fghSentence θ 🡘 ρ := WeakerThan.pbl e
    have h₄ : T ⊢ ρ := h ρ hρ <| deduction_iff.mpr <| by cl_prover [h₁, h₂, h₃]
    have h₅ : (∃ w, ℕ ⊧/![w] θ.val) ∨ Provable T (⌜(⊥ : ArithmeticSentence)⌝ : ℕ) :=
      provable_fghSentence_iff.mp <| internalize_provability <| K_right h₃ ⨀ h₄
    have h₆ : ℕ↓[ℒₒᵣ] ⊧ (∃¹ θ.val) 🡒 σ := models_of_provable inferInstance (K_right hθ)
    exact Semantics.Imp.models_imply.mp h₆ <| by simpa [models_iff] using h₅.resolve_right hT
  · intro _ σ hσ h
    have h₁ : ℕ↓[ℒₒᵣ] ⊧ T.consistent.val 🡒 σ :=
      T.soundOnHierarchy 𝚺 1 (deduction_iff.mp h) (by simpa using hσ.hierarchy)
    apply sigma_one_completeness hσ.hierarchy
    simpa [models_iff, hT] using h₁

end FFL.FirstOrder.Arithmetic
