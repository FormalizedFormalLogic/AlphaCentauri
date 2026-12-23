module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.LJ.Induction.Friedman

@[expose] public section
/-!
# Friedman's translation for `𝗛𝗔`
-/

namespace FFL.FirstOrder.Arithmetic

/-- If `𝗛𝗔` derives a sequent, then it derives the Friedman translation of the sequent, where an
empty succedent becomes `A`.

- [Fri78]
- [TvD88] -/
theorem HeytingArithmetic.derivable_friedmanTranslation (A : Propositionᵢ ℒₒᵣ) {Γ : LJ.Sequent ℒₒᵣ}
    {Ξ : LJ.Head ℒₒᵣ} (h : Γ ⊢ᴵ[𝗛𝗔] Ξ) :
    Γ.map (·^[A]) ⊢ᴵ[𝗛𝗔] some (Ξ.elim A (·^[A])) :=
  LJI.Derivable.friedmanTranslation (fun A σ hσ ↦
    ⟨(LJI.Derivation.axm hσ).cutOne <| .ofLJ <|
      LJ.Derivation.friedmanTranslationOfHasCoherentAntecedents A _
        (by simpa using IntuitionisticPeanoMinus.hasCoherentAntecedents σ hσ)⟩)
    (fun _ _ _ ↦ trivial) h A

end FFL.FirstOrder.Arithmetic
