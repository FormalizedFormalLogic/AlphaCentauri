module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCaHσ.Conservativity
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Completeness

/-!
# `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` as the `𝚺ᴬ₁`-provability logic of `𝗛𝗔`

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.iGLCaHσ

open Entailment FirstOrder
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {ν π : Type*} {A : Formula (ν ⊕ π)}

/-- A modal formula is a theorem of `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` iff its interpretation under every `𝚺ᴬ₁`-realization
is provable in `𝗛𝗔`.

- [Moj22] -/
theorem sigma1_arithmetical_completeness_iff : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A ↔
    ∀ f : Sigma1Realization (ν ⊕ π), 𝗛𝗔 ⊢ A.interpret f.toRealization 𝗛𝗔.standardProvability :=
  provable_iff_iHσ.trans iHσ.sigma1_arithmetical_completeness_iff

/-- The `𝚺ᴬ₁`-provability logic of `𝗛𝗔` is `𝐢𝐆𝐋𝐂𝐚𝐇𝛔`.

- [Moj22] -/
theorem provabilityLogicOn_sigma1_eq :
    𝗛𝗔.provabilityLogicOn 𝗛𝗔.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) =
      (𝐢𝐆𝐋𝐂𝐚𝐇𝛔 : Logic (ν ⊕ π)) :=
  Set.ext fun _ ↦ sigma1_arithmetical_completeness_iff.symm

end FFL.IntuitionisticProvabilityLogic.Logic.iGLCaHσ

end
