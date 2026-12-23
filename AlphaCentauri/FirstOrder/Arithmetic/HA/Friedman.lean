module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Friedman

@[expose] public section
/-!
# Friedman's translation for `𝗛𝗔`
-/

namespace FFL.FirstOrder.Arithmetic

/-- If `𝗛𝗔` proves `σ`, then it proves the Friedman translation of `σ` by `A`.

- [Fri78]
- [TvD88] -/
theorem HeytingArithmetic.provable_friedmanTranslation (A : Sentenceᵢ ℒₒᵣ) {σ : Sentenceᵢ ℒₒᵣ}
    (h : 𝗛𝗔 ⊢ σ) : 𝗛𝗔 ⊢ σ^[A] := by
  have d := InductionCalculus.Derivable.friedmanTranslation (fun A σ hσ ↦
    ⟨(InductionCalculus.Derivation.axm hσ).cutOne <| .ofLJ <|
      LJ.Derivation.friedmanTranslationOfHasCoherentAntecedents A _
        (by simpa using IntuitionisticPeanoMinus.hasCoherentAntecedents σ hσ)⟩)
    (fun _ _ _ ↦ trivial) (provable_iff.mp h) (A : Propositionᵢ ℒₒᵣ)
  apply provable_iff.mpr
  rw [InductionCalculus.provable_iff_derivable, Rewriting.emb, Semiformulaᵢ.rew_friedmanTranslation]
  simpa using d

end FFL.FirstOrder.Arithmetic
