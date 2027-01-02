module

public import AlphaCentauri.ModalLogic.K.Basic
public import AlphaCentauri.ProvabilityLogic.Enumerability
public import AlphaCentauri.ProvabilityLogic.Kripke.Decidability
public import Foundation.Logic.Decidability

/-!
# Decidability of `𝐊`

- [CZ97]
-/

@[expose] public section

namespace FFL.ModalLogic.Logic

open ProvabilityLogic ProvabilityLogic.Logic ProvabilityLogic.Kripke Entailment

variable {α : Type*} [Denumerable α]

lemma K.rePred_provable : REPred ((𝐊 : Logic α) ⊢ ·) :=
  normalOf.rePred_provable <| (ComputablePred.const False).to_re

/-- `𝐊` is decidable.

- [CZ97] -/
theorem K.computablePred_provable : ComputablePred ((𝐊 : Logic α) ⊢ ·) := by
  apply ProvabilityLogic.Logic.computablePred_provable K.rePred_provable
    (ComputablePred.const True).to_re
  intro A
  constructor
  · exact fun h c _ ↦ K.sound c.model h
  · intro h
    apply K.iff_valid_finite.mpr
    intro _ _ _ M
    obtain ⟨c, -, hc⟩ := ModelCode.exists_relIso M A
    exact hc.mp <| h c trivial

instance : Entailment.Decidable (𝐊 : Logic α) := ⟨K.computablePred_provable⟩

end FFL.ModalLogic.Logic

end
