module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.SelfCompletion
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Arithmetic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσStar.BoxTranslation

/-!
# Arithmetical soundness of `𝐢𝐇𝛔*`

Every theorem of `𝐢𝐇𝛔*` is provable in `𝗛𝗔⋆` under every `𝚺ᴬ₁`-realization.

- [AM19]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.iHσStar

open Entailment FirstOrder FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α : Type*} {A : Formula α} {f : Sigma1Realization α}

/-- Every theorem of `𝐢𝐇𝛔*` is provable in `𝗛𝗔⋆` under every `𝚺ᴬ₁`-realization.

- [AM19]
-/
theorem arithmetical_soundness (h : 𝐢𝐇𝛔* ⊢ A) :
    𝗛𝗔⋆ ⊢ A.interpret f.toRealization 𝗛𝗔⋆.standardProvability :=
  HeytingArithmeticStar.provable_interpret_iff.mpr <|
    iHσ.arithmetical_soundness <| iHσ.boxTranslation_of_iHσStar h

/-- `𝐢𝐇𝛔*` is contained in the `𝚺ᴬ₁`-provability logic of `𝗛𝗔⋆`.

- [AM19]
-/
theorem subset_provabilityLogicOn_sigma1 :
    (𝐢𝐇𝛔* : Logic α) ⊆
      𝗛𝗔⋆.provabilityLogicOn 𝗛𝗔⋆.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) :=
  fun _ h _ ↦ arithmetical_soundness h

end FFL.IntuitionisticProvabilityLogic.Logic.iHσStar

end
