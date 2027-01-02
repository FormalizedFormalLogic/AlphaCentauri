module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic

/-!
# The logic `𝐢𝐆𝐋𝐂`

The extension of `𝐢𝐆𝐋` by the completeness principle `A 🡒 □A`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`, `□(□A 🡒 A) 🡒 □A` and
`A 🡒 □A`.

- [AM18]
-/
abbrev Logic.iGLC {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {A 🡒 □A | A})

notation "𝐢𝐆𝐋𝐂" => Logic.iGLC

namespace Logic.iGLC

open normalOf

variable {α : Type*} {A : Formula α}

@[simp, grind .] lemma axiom4 : 𝐢𝐆𝐋𝐂 ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomL : 𝐢𝐆𝐋𝐂 ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

@[simp, grind .] lemma axiomCP : 𝐢𝐆𝐋𝐂 ⊢ A 🡒 □A := axm (by simp)

lemma of_iGL (h : 𝐢𝐆𝐋 ⊢ A) : 𝐢𝐆𝐋𝐂 ⊢ A := of_subset Set.subset_union_left h

end Logic.iGLC

end FFL.IntuitionisticProvabilityLogic

end
