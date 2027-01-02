module

public import AlphaCentauri.IntuitionisticProvabilityLogic.SigmaRelation
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLC.Basic

/-!
# The logic `𝐢𝐇𝛔*`

The extension of `𝐢𝐆𝐋𝐂` by the axioms `□A 🡒 □B` for `A ▶* B`.

- [AM19]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

/-- The normal intuitionistic modal logic with the axioms of `𝐢𝐆𝐋𝐂` and `□A 🡒 □B` for `A ▶* B`.

- [AM19]
-/
abbrev Logic.iHσStar {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {A 🡒 □A | A} ∪
    {C | ∃ A B, A ▶* B ∧ C = □A 🡒 □B})

notation "𝐢𝐇𝛔*" => Logic.iHσStar

namespace Logic.iHσStar

open normalOf

variable {α : Type*} {A B : Formula α}

lemma of_iGLC (h : 𝐢𝐆𝐋𝐂 ⊢ A) : 𝐢𝐇𝛔* ⊢ A := of_subset Set.subset_union_left h

lemma of_iGL (h : 𝐢𝐆𝐋 ⊢ A) : 𝐢𝐇𝛔* ⊢ A := of_iGLC <| iGLC.of_iGL h

@[grind ←]
lemma box_imp_box_of_sigmaRelStar (h : A ▶* B) : 𝐢𝐇𝛔* ⊢ □A 🡒 □B := axm <| .inr ⟨A, B, h, rfl⟩

end Logic.iHσStar

end FFL.IntuitionisticProvabilityLogic

end
