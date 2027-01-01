module

public import AlphaCentauri.IntuitionisticProvabilityLogic.LLePlus.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.SigmaRelation

/-!
# The logic `iHσ`

The extension of `LLe⁺` by the axioms `□A 🡒 □B` for `A ▶ B`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

/-- The normal intuitionistic modal logic with the axioms of `𝐋𝐋𝐞⁺` and `□A 🡒 □B` for `A ▶ B`.

- [AM18]
-/
abbrev Logic.iHσ {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □(atom a) | a} ∪
    {□A 🡒 □A.leivant | A} ∪ {C | ∃ A B, A ▶ B ∧ C = □A 🡒 □B})

notation "𝐢𝐇𝛔" => Logic.iHσ

namespace Logic.iHσ

open normalOf

variable {α : Type*} {A B : Formula α}

lemma of_LLePlus (h : 𝐋𝐋𝐞⁺ ⊢ A) : 𝐢𝐇𝛔 ⊢ A := of_subset Set.subset_union_left h

lemma of_iGL (h : 𝐢𝐆𝐋 ⊢ A) : 𝐢𝐇𝛔 ⊢ A := of_LLePlus <| LLePlus.of_iGL h

@[grind ←]
lemma box_imp_box_of_sigmaRel (h : A ▶ B) : 𝐢𝐇𝛔 ⊢ □A 🡒 □B := axm <| .inr ⟨A, B, h, rfl⟩

end Logic.iHσ

end FFL.IntuitionisticProvabilityLogic

end
