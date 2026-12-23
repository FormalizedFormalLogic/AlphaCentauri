module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Friedman

@[expose] public section
/-!
# Friedman's translation for `𝗛𝗔`
-/

namespace FFL.FirstOrder.Arithmetic

namespace HeytingArithmetic

/-- The Friedman translation by `A` of a sequent derivable in Heyting arithmetic is derivable, where
an empty succedent becomes `A`. -/
@[grind .]
lemma derivable_friedmanTranslation {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ}
    (h : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] Ξ) (A : Propositionᵢ ℒₒᵣ) :
    Γ.map (·^[A]) ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (Ξ.elim A (·^[A])) :=
  InductionCalculus.Derivable.friedmanTranslation (fun A σ hσ ↦
    ⟨(InductionCalculus.Derivation.axm hσ).cutOne <| .ofLJ <|
      LJ.Derivation.friedmanTranslationOfHasCoherentAntecedents A _
        (by simpa using IntuitionisticPeanoMinus.hasCoherentAntecedents σ hσ)⟩)
    (fun _ _ _ ↦ trivial) h A

/-- If `𝗛𝗔` proves `σ`, then it proves the Friedman translation of `σ` by `A`.

- [Fri78]
- [TvD88] -/
theorem provable_friedmanTranslation (A : Sentenceᵢ ℒₒᵣ) {σ : Sentenceᵢ ℒₒᵣ}
    (h : 𝗛𝗔 ⊢ σ) : 𝗛𝗔 ⊢ σ^[A] := by
  apply provable_iff.mpr
  rw [InductionCalculus.provable_iff_derivable, Rewriting.emb, Semiformulaᵢ.rew_friedmanTranslation]
  simpa using derivable_friedmanTranslation (provable_iff.mp h) (A : Propositionᵢ ℒₒᵣ)

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
