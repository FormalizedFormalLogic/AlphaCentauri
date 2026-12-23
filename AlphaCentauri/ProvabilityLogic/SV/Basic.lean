module

public import AlphaCentauri.ProvabilityLogic.GLV.Basic
public import AlphaCentauri.ProvabilityLogic.Logic
public import Foundation.ProvabilityLogic.S.Basic

/-! # The logic `𝐒𝐕` -/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment

/-- - [Boo93, Chapter 9, p. 136] -/
abbrev Logic.SV {α : Type*} : Logic α := 𝐆𝐋𝐕.sumMdp {□A 🡒 A | A}

notation "𝐒𝐕" => Logic.SV

namespace Logic.SV

variable {α : Type*} {A : Formula α}

lemma of_GLV (h : 𝐆𝐋𝐕 ⊢ A) : 𝐒𝐕 ⊢ A := sumMdp.mem₁ h

lemma axiomT : 𝐒𝐕 ⊢ □A 🡒 A := sumMdp.mem₂ ⟨A, rfl⟩

lemma of_GLV_rflSubfmls [DecidableEq α] (h : 𝐆𝐋𝐕 ⊢ A.rflSubfmls.conj 🡒 A) : 𝐒𝐕 ⊢ A := by
  apply of_GLV h ⨀ (right_Fconj_intro ⊤ _ _ ⨀ verum)
  intro B hB
  obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hB
  exact C_of_conseq axiomT

end Logic.SV

end FFL.ProvabilityLogic

end
