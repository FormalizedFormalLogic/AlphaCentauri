module

public import AlphaCentauri.Logic.ProvabilityModel.Generated
public import AlphaCentauri.ProvabilityLogic.ProvabilityModel.GL

/-!
# Generated provability models of `𝐆𝐋`

- [MBS25]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

instance {κ α : Type*} [Nonempty κ] {M : Kripke.Model κ α} [M.IsTree] : IsTreeRel M.Rel' where
  tree h₁ h₂ := (Kripke.Model.IsTree.tree (M := M) h₁ h₂).imp_right <| .imp .single .single

namespace ProvabilityModel

open FFL.ProvabilityModel

variable {κ α : Type*} [Nonempty κ] {P : ProvabilityModel κ α} [IsConverseWellFounded _ P.Rel']
  [IsTreeRel P.Rel']

instance : IsBoxImpClosed {A : Formula α | A.Modalized} where
  box_mem _ := Formula.Modalized.box
  imp_mem := Formula.Modalized.imp

theorem generated.stronglySound_GL : (P.generated {A | A.Modalized}).StronglySound 𝐆𝐋 :=
  ProvabilityModel.stronglySound_GL

end ProvabilityModel

end FFL.ProvabilityLogic

end
