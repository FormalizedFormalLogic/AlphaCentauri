module

public import Foundation.ProvabilityLogic.GL.Basic

/-! # The logic `𝐆𝐋𝐕` -/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment

/-- - [Boo93, Chapter 9, p. 135] -/
abbrev Logic.GLV {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {#a 🡒 □#a | a})

notation "𝐆𝐋𝐕" => Logic.GLV

namespace Logic.GLV

variable {α : Type*} {A : Formula α}

lemma of_GL (h : 𝐆𝐋 ⊢ A) : 𝐆𝐋𝐕 ⊢ A := by
  induction (h : NormalOf _ A) with
  | axm hA => exact normalOf.axm (Or.inl hA)
  | mdp _ _ ihAB ihA => exact normalOf.mdp ihAB ihA
  | nec _ ih => exact normalOf.nec ih
  | axiomK => exact normalOf.axiomK
  | _ => simp

lemma axiomPersistence (a : α) : 𝐆𝐋𝐕 ⊢ #a 🡒 □#a := normalOf.axm (Or.inr ⟨a, rfl⟩)

end Logic.GLV

end FFL.ProvabilityLogic

end
