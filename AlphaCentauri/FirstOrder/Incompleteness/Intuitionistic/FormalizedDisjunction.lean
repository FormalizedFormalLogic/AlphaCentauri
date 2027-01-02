module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.WitnessComparison
public import AlphaCentauri.FirstOrder.Incompleteness.Intuitionistic.Second

@[expose] public section
/-!
# Unprovability of the formalized disjunction property

No theory containing `𝗛𝗔` with a `𝚺ᴬ₁`-presentation proves the disjunction property of its
provability predicate, unless it proves its own inconsistency.

- [Vis02]
-/

namespace FFL.FirstOrder

open FFL.Entailment ProvabilityAbstraction Arithmetic Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Arithmetic.HeytingArithmetic in
private lemma exists_witness_comparison_pair (T : ArithmeticTheoryᵢ) [𝗛𝗔 ⪯ T]
    [T.Presentation 𝚺 1] :
    ∃ σ τ : Sentenceᵢ ℒₒᵣ,
      𝔅[T].FormalizedCompleteOn σ ∧
      𝔅[T].FormalizedCompleteOn τ ∧
      𝗛𝗔 ⊢ σ 🡒 𝔅[T] τ ∧ 𝗛𝗔 ⊢ τ 🡒 𝔅[T] σ ∧ 𝗛𝗔 ⊢ ∼(σ ⋏ τ) ∧
      𝗛𝗔 ⊢ 𝔅[T] σ ⋎ 𝔅[T] τ 🡒 σ ⋎ τ := by
  obtain ⟨α, β, h⟩ := exists_sigma1_comparison T
  obtain ⟨σ, τ, eσ, eτ⟩ := exists_fixedpoint_pair α.valⁱ β.valⁱ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h σ τ
  simp only [Rewriting.subst, ← Semiformula.toIntuitionistic_rew] at eσ eτ h₁ h₂ h₃ h₄
  have hcomplete {χ : Sentenceᵢ ℒₒᵣ} {ξ : ArithmeticSentence} (hξ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ξ)
      (e : 𝗛𝗔 ⊢ χ 🡘 ξⁱ) : 𝔅[T].FormalizedCompleteOn χ :=
    ⟨C_trans (K_left e) <| C_trans (provable_imp_fefermanProvability _ hξ) <|
      Provabilityᵢ.mono <| WeakerThan.pbl (K_right e)⟩
  use σ, τ, hcomplete (α.sigma_prop.rew _) eσ, hcomplete (β.sigma_prop.rew _) eτ
  and_intros
  · exact C_trans (K_left eσ) h₁
  · exact C_trans (K_left eτ) h₂
  · exact C_trans (CKK_of_C_of_C (K_left eσ) (K_left eτ)) h₃
  · apply C_trans (CA_of_C_of_C or₂ or₁)
    exact C_trans h₄ <| CA_of_C_of_C (C_trans (K_right eσ) or₁) (C_trans (K_right eτ) or₂)

/-- `T ⊬ □ (σ ⋎ τ) 🡒 □ σ ⋎ □ τ` for some sentences `σ` and `τ` if and only if `T ⊬ □ ⊥`.

- [Vis02]
-/
theorem Theoryᵢ.exists_unprovable_formalized_disjunction_iff (T : ArithmeticTheoryᵢ) [𝗛𝗔 ⪯ T]
    [T.Presentation 𝚺 1] :
    (∃ σ τ : Sentenceᵢ ℒₒᵣ, T ⊬ 𝔅[T] (σ ⋎ τ) 🡒 𝔅[T] σ ⋎ 𝔅[T] τ) ↔ T ⊬ 𝔅[T] ⊥ := by
  constructor
  · rintro ⟨σ, τ, h⟩ hb
    have h₁ : T ⊢ 𝔅[T] ⊥ 🡒 𝔅[T] σ :=
      WeakerThan.pbl (𝓢 := 𝗛𝗔) <| Provabilityᵢ.mono efq
    exact h <| C_of_conseq <| or₁ ⨀ (h₁ ⨀ hb)
  · intro h
    obtain ⟨σ, τ, _, _, hστ, hτσ, hn, hor⟩ := exists_witness_comparison_pair T
    exact ⟨σ, τ, Provabilityᵢ.unprovable_formalized_disjunction hστ hτσ hn hor h⟩

/-- `𝗛𝗔` does not prove the formalized disjunction property of its provability predicate.

- [AM18]
- [Fri75]
- [Myh73]
-/
theorem Arithmetic.HeytingArithmetic.exists_unprovable_formalized_disjunction :
    ∃ σ τ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊬ 𝔅[𝗛𝗔] (σ ⋎ τ) 🡒 𝔅[𝗛𝗔] σ ⋎ 𝔅[𝗛𝗔] τ := by
  apply (Theoryᵢ.exists_unprovable_formalized_disjunction_iff 𝗛𝗔).mpr
  by_contra h
  exact inconsistent_unprovable <| dni' h

end FFL.FirstOrder
