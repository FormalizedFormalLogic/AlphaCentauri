module

public import AlphaCentauri.ProvabilityLogic.GL.Decidability
public import Foundation.ProvabilityLogic.Grz.Boxdot

/-!
# Decidability of `𝐆𝐫𝐳`

- [CZ97]
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic

open Entailment Formula

variable {α : Type*}

/-- `𝐆𝐫𝐳` is decidable.

- [CZ97] -/
theorem Grz.computablePred_provable [Denumerable α] : ComputablePred ((𝐆𝐫𝐳 : Logic α) ⊢ ·) :=
  GL.computablePred_provable_of_iff primrec_boxdotTranslate fun _ ↦ Grz.iff_boxdotTranslate_GL

instance [Denumerable α] : Entailment.Decidable (𝐆𝐫𝐳 : Logic α) := ⟨Grz.computablePred_provable⟩

end FFL.ProvabilityLogic.Logic

end
