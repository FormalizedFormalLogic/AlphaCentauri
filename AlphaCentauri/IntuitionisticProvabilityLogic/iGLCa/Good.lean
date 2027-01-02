module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCa.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCp.Good

/-!
# Completeness of `𝐢𝐆𝐋𝐂ₐ` for good Kripke models
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic

open Kripke

universe u

/-- - [Moj22] -/
theorem iGLCa.isCharacterizedBy_good {α : Type u} :
    (𝐢𝐆𝐋𝐂ₐ : Logic α).IsCharacterizedBy (ModelClass.good.{u} Set.univ) := by
  have h := normalOf.isCharacterizedBy_good (Set.univ (α := α))
  rwa [Set.image_univ] at h

end FFL.IntuitionisticProvabilityLogic.Logic

end
