module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Perfect
public import AlphaCentauri.IntuitionisticProvabilityLogic.OfPropositional
public import AlphaCentauri.Propositional.Kripke.Basic

/-!
# Propositional Kripke models as birelational Kripke models
-/

@[expose] public section

namespace FFL

variable {κ α : Type*} {M : Propositional.Kripke.Model κ α} {A : Propositional.Formula α}

open IntuitionisticProvabilityLogic.Kripke.Model.World

/-- The birelational model on `M` in which no world sees another. -/
def Propositional.Kripke.Model.toModal (M : Propositional.Kripke.Model κ α) :
    IntuitionisticProvabilityLogic.Kripke.Model κ α where
  IRel' := M.Rel'
  MRel' _ _ := False
  Val' := M.Val'
  iRel_refl := M.rel_refl
  iRel_trans := M.rel_trans
  val_persistent := M.val_persistent
  mRel_of_iRel_mRel _ := id

namespace IntuitionisticProvabilityLogic.Kripke

instance : M.toModal.IsPerfect where
  mRel_of_mRel_iRel := False.elim
  cwf := ⟨fun _ ↦ ⟨_, fun _ ↦ False.elim⟩⟩
  iRel_of_mRel := False.elim

lemma Model.World.forces_toModal {x : κ} :
    x ⊩[M.toModal] A.toModal ↔ Propositional.Kripke.Model.World.Forces M x A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB => exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr ihA ihB

end IntuitionisticProvabilityLogic.Kripke

end FFL

end
