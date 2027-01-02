module

public import AlphaCentauri.ModalLogic.K4.Basic
public import AlphaCentauri.ProvabilityLogic.Enumerability
public import AlphaCentauri.ProvabilityLogic.Kripke.Decidability
public import Foundation.Logic.Decidability

/-!
# Decidability of `𝐊𝟒`

- [CZ97]
-/

@[expose] public section

namespace FFL.ModalLogic.Logic

open ProvabilityLogic ProvabilityLogic.Logic ProvabilityLogic.Kripke Entailment

variable {α : Type*} [Denumerable α]

lemma K4.rePred_provable : REPred ((𝐊𝟒 : Logic α) ⊢ ·) := by
  have h : PrimrecRel fun A B : Formula α ↦ A = □B 🡒 □□B := by primrec
  apply normalOf.rePred_provable
  apply (ComputablePred.rePred_exists (p := fun A B : Formula α ↦ A = □B 🡒 □□B)
    h.computablePred).of_eq
  simp [eq_comm]

/-- `𝐊𝟒` is decidable.

- [CZ97] -/
theorem K4.computablePred_provable : ComputablePred ((𝐊𝟒 : Logic α) ⊢ ·) := by
  apply ProvabilityLogic.Logic.computablePred_provable K4.rePred_provable
    ModelCode.primrecPred_isTrans.computablePred.to_re
  intro A
  constructor
  · exact fun h c _ ↦ K4.sound c.model h
  · intro h
    apply K4.iff_valid_finite.mpr
    intro _ _ _ M _
    obtain ⟨c, ⟨e⟩, hc⟩ := ModelCode.exists_relIso M A
    exact hc.mp <| h c e.symm.toRelEmbedding.isTrans

instance : Entailment.Decidable (𝐊𝟒 : Logic α) := ⟨K4.computablePred_provable⟩

end FFL.ModalLogic.Logic

end
