module

public import AlphaCentauri.ModalLogic.S4.Basic
public import AlphaCentauri.ProvabilityLogic.Enumerability
public import AlphaCentauri.ProvabilityLogic.Kripke.Decidability
public import Foundation.Logic.Decidability

/-!
# Decidability of normal modal logics

- [CZ97]
-/

@[expose] public section

namespace FFL.ModalLogic.Logic

open ProvabilityLogic ProvabilityLogic.Logic ProvabilityLogic.Kripke Entailment

variable {α : Type*} [Denumerable α]

/-! ### The logic `𝐊` -/

lemma K.rePred_provable : REPred ((𝐊 : Logic α) ⊢ ·) :=
  normalOf.rePred_provable <| (ComputablePred.const False).to_re

/-- `𝐊` is decidable.

- [CZ97] -/
theorem K.computablePred_provable : ComputablePred ((𝐊 : Logic α) ⊢ ·) := by
  apply ProvabilityLogic.Logic.computablePred_provable K.rePred_provable (.const True)
  intro A
  constructor
  · exact fun h c _ ↦ K.sound c.model h
  · intro h
    apply K.iff_valid_finite.mpr
    intro _ _ _ M
    obtain ⟨c, -, hc⟩ := ModelCode.exists_relIso M A
    exact hc.mp <| h c trivial

instance : Entailment.Decidable (𝐊 : Logic α) := ⟨K.computablePred_provable⟩

/-! ### The logic `𝐊𝟒` -/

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
    ModelCode.primrecPred_isTrans
  intro A
  constructor
  · exact fun h c _ ↦ K4.sound c.model h
  · intro h
    apply K4.iff_valid_finite.mpr
    intro _ _ _ M _
    obtain ⟨c, ⟨e⟩, hc⟩ := ModelCode.exists_relIso M A
    exact hc.mp <| h c e.symm.toRelEmbedding.isTrans

instance : Entailment.Decidable (𝐊𝟒 : Logic α) := ⟨K4.computablePred_provable⟩

/-! ### The logic `𝐒𝟒` -/

lemma S4.rePred_provable : REPred ((𝐒𝟒 : Logic α) ⊢ ·) := by
  have h : PrimrecRel fun A B : Formula α ↦ A = □B 🡒 □□B ∨ A = □B 🡒 B := by primrec
  apply normalOf.rePred_provable
  apply (ComputablePred.rePred_exists (p := fun A B : Formula α ↦ A = □B 🡒 □□B ∨ A = □B 🡒 B)
    h.computablePred).of_eq
  simp [eq_comm, exists_or]

/-- `𝐒𝟒` is decidable.

- [CZ97] -/
theorem S4.computablePred_provable : ComputablePred ((𝐒𝟒 : Logic α) ⊢ ·) := by
  apply ProvabilityLogic.Logic.computablePred_provable S4.rePred_provable
    (ModelCode.primrecPred_refl.and ModelCode.primrecPred_isTrans)
  intro A
  constructor
  · exact fun h c ⟨_, _⟩ ↦ S4.sound c.model h
  · intro h
    apply S4.iff_valid_finite.mpr
    intro _ _ _ M _ _
    obtain ⟨c, ⟨e⟩, hc⟩ := ModelCode.exists_relIso M A
    exact hc.mp <| h c ⟨e.symm.toRelEmbedding.stdRefl, e.symm.toRelEmbedding.isTrans⟩

instance : Entailment.Decidable (𝐒𝟒 : Logic α) := ⟨S4.computablePred_provable⟩

end FFL.ModalLogic.Logic

end
