module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.ModelClass
public import AlphaCentauri.IntuitionisticProvabilityLogic.NNIL

/-!
# Preservation of `NNIL` formulas in intuitionistic submodels

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Kripke.Model

open Formula World

variable {κ : Type*}

section

variable {α : Type*} {K : Model κ α} [IsTrans _ K.MRel] {x : K.World} {X : Set K.World}
  {y : (K.intuitionisticSubmodel x X).World} {A : Formula α}

@[simp, grind =]
lemma forces_intuitionisticSubmodel_box : y ⊩ □A ↔ y.val ⊩ □A := by
  have h {z : K.World} (hz : y.val ⊏ z) : ∀ w, z ◀ w → w ∈ K.submodelWorlds x X :=
    fun _ ↦ mem_submodelWorlds_of_mRel_reaches y.prop hz
  constructor
  · exact fun hA z Ryz ↦ (forces_restrict <| h Ryz).mp <| hA ⟨z, h Ryz z <| reaches_refl z⟩ Ryz
  · exact fun hA z Ryz ↦ (forces_restrict <| h Ryz).mpr <| hA z Ryz

@[grind =>]
lemma forces_intuitionisticSubmodel_iff_of_impModalized (hA : A.ImpModalized) :
    y ⊩ A ↔ y.val ⊩ A := by
  induction A with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA hA.1) (ihB hA.2)
  | or A B ihA ihB => exact or_congr (ihA hA.1) (ihB hA.2)
  | imp => exact hA.elim
  | box => exact forces_intuitionisticSubmodel_box

end

/-- `NNIL` formulas are preserved in intuitionistic submodels of transitive models.

- [Moj22] -/
theorem forces_intuitionisticSubmodel_of_isNNIL {ν π : Type*} {K : Model κ (ν ⊕ π)}
    [IsTrans _ K.MRel] {x : K.World} {X : Set K.World}
    {y : (K.intuitionisticSubmodel x X).World} {A : Formula (ν ⊕ π)} (hA : A.IsNNIL)
    (h : y.val ⊩ A) : y ⊩ A := by
  induction A generalizing y with
  | atom | falsum => exact h
  | and A B ihA ihB => exact ⟨ihA hA.1 h.1, ihB hA.2 h.2⟩
  | or A B ihA ihB => exact h.imp (ihA hA.1) (ihB hA.2)
  | imp A B _ ihB =>
    obtain ⟨hA, hB⟩ := isNNIL_imp.mp hA
    exact fun z Ryz hz ↦
      ihB hB <| h z Ryz <| (forces_intuitionisticSubmodel_iff_of_impModalized hA).mp hz
  | box => exact forces_intuitionisticSubmodel_box.mpr h

end FFL.IntuitionisticProvabilityLogic.Kripke.Model

end
