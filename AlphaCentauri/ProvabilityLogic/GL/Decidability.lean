module

public import AlphaCentauri.ProvabilityLogic.Enumerability
public import AlphaCentauri.ProvabilityLogic.Kripke.Decidability
public import Foundation.Logic.Decidability
public import Foundation.ProvabilityLogic.GL.Basic

/-!
# Decidability of `𝐆𝐋`

- [AB05]
- [CZ97]
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic.GL

open Entailment Kripke

variable {α : Type*} [Denumerable α]

lemma rePred_provable : REPred ((𝐆𝐋 : Logic α) ⊢ ·) := by
  have h : PrimrecRel fun A B : Formula α ↦ A = □B 🡒 □□B ∨ A = □(□B 🡒 B) 🡒 □B := by primrec
  apply normalOf.rePred_provable
  apply (ComputablePred.rePred_exists (p := fun A B : Formula α ↦
    A = □B 🡒 □□B ∨ A = □(□B 🡒 B) 🡒 □B) h.computablePred).of_eq
  simp [eq_comm, exists_or]

/-- `𝐆𝐋` is decidable.

- [AB05]
- [CZ97] -/
theorem computablePred_provable : ComputablePred ((𝐆𝐋 : Logic α) ⊢ ·) := by
  apply Logic.computablePred_provable rePred_provable
    (ModelCode.primrecPred_isTrans.and ModelCode.primrecPred_irrefl).computablePred.to_re
  intro A
  constructor
  · rintro h c ⟨_, _⟩
    have : c.model.IsFiniteGL := {}
    exact sound c.model h
  · intro h
    apply iff_valid_finite.mpr
    intro _ _ M _
    obtain ⟨c, ⟨e⟩, hc⟩ := ModelCode.exists_relIso M A
    exact hc.mp <| h c ⟨e.symm.toRelEmbedding.isTrans, e.symm.toRelEmbedding.irrefl⟩

instance : Entailment.Decidable (𝐆𝐋 : Logic α) := ⟨computablePred_provable⟩

end FFL.ProvabilityLogic.Logic.GL

end
