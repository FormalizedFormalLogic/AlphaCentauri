module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCa.Good

/-!
# Logics complete for an extensible class of Kripke models

Three conditions on a logic and a class of rooted Kripke models for which it is complete, and the
logics `𝐢𝐆𝐋𝐂𝐩` and `𝐢𝐆𝐋𝐂𝐚` as instances.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic

open Kripke Kripke.Model

universe u v w

section

variable {ν π : Type*}

/-- `L` contains `𝐢𝐊𝟒𝐂𝐩` and is complete for the class `𝓜` of rooted transitive models, which is
closed under generated submodels and has the extension property. [Moj22] calls this TYPE-0.

- [Moj22] -/
structure ExtensiblyComplete (L : Logic (ν ⊕ π)) (𝓜 : ModelClass.{w} (ν ⊕ π)) : Prop where
  iK4Cp_subset : 𝐢𝐊𝟒𝐂𝐩 ⊆ L
  isCharacterizedBy : L.IsCharacterizedBy 𝓜
  exists_isRoot {κ} {K : Model κ (ν ⊕ π)} : 𝓜 K → ∃ x : K.World, IsRoot x
  isTrans {κ} {K : Model κ (ν ⊕ π)} : 𝓜 K → IsTrans _ K.MRel
  cone {κ} {K : Model κ (ν ⊕ π)} : 𝓜 K → ∀ x : K.World, 𝓜 (K.cone x)
  hasExtensionProperty : 𝓜.HasExtensionProperty

end

/-- `L` is complete for the class `𝓜` of good models, which has the extension property and the
intuitionistic submodel property. -/
structure GoodComplete {α : Type*} (L : Logic α) (𝓜 : ModelClass.{w} α) : Prop where
  isCharacterizedBy : L.IsCharacterizedBy 𝓜
  isGood {κ} {K : Model κ α} : 𝓜 K → K.IsGood
  hasExtensionProperty : 𝓜.HasExtensionProperty
  hasIntuitionisticSubmodelProperty : 𝓜.HasIntuitionisticSubmodelProperty

/-- `L` contains `𝐢𝐆𝐋𝐂𝐩`, is closed under substitutions for variables, is axiomatized by formulas
whose variables are inside boxes, and is complete for the class `𝓜` of good models as in
`GoodComplete`. [Moj22] calls this TYPE-α.

- [Moj22] -/
structure GoodCompleteCp {ν π : Type*} (L : Logic (ν ⊕ π)) (𝓜 : ModelClass.{w} (ν ⊕ π)) : Prop
    extends L.GoodComplete 𝓜 where
  iGLCp_subset : 𝐢𝐆𝐋𝐂𝐩 ⊆ L
  substVar {A : Formula (ν ⊕ π)} : L ⊢ A → ∀ θ : Formula.VarSubstitution ν π, L ⊢ A.substVar θ
  outerClosedAxiomatizable : L.OuterClosedAxiomatizable

/-- `L` contains `𝐢𝐆𝐋𝐂𝐚` and is complete for the class `𝓜` of good models as in `GoodComplete`.
[Moj22] calls this TYPE-σ.

- [Moj22] -/
structure GoodCompleteCa {α : Type*} (L : Logic α) (𝓜 : ModelClass.{w} α) : Prop
    extends L.GoodComplete 𝓜 where
  iGLCa_subset : 𝐢𝐆𝐋𝐂𝐚 ⊆ L

section

variable {ν π : Type*} {L : Logic (ν ⊕ π)} {𝓜 : ModelClass.{w} (ν ⊕ π)}

lemma GoodComplete.extensiblyComplete (h : L.GoodComplete 𝓜) (hL : 𝐢𝐊𝟒𝐂𝐩 ⊆ L) :
    L.ExtensiblyComplete 𝓜 where
  iK4Cp_subset := hL
  isCharacterizedBy := h.isCharacterizedBy
  exists_isRoot hK := (h.isGood hK).exists_isRoot
  isTrans hK := (h.isGood hK).toIsTrans
  cone := h.hasIntuitionisticSubmodelProperty.cone
  hasExtensionProperty := h.hasExtensionProperty

lemma GoodCompleteCp.extensiblyComplete (h : L.GoodCompleteCp 𝓜) : L.ExtensiblyComplete 𝓜 :=
  h.toGoodComplete.extensiblyComplete fun _ hA ↦ h.iGLCp_subset <| iGLCp.of_iK4Cp hA

lemma GoodCompleteCa.extensiblyComplete (h : L.GoodCompleteCa 𝓜) : L.ExtensiblyComplete 𝓜 :=
  h.toGoodComplete.extensiblyComplete fun _ hA ↦
    h.iGLCa_subset <| iGLCa.of_iGLCp <| iGLCp.of_iK4Cp hA

end

/-- - [Moj22] -/
theorem iGLCp.goodCompleteCp {ν : Type u} {π : Type v} :
    (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)).GoodCompleteCp (ModelClass.good.{max u v} (Set.range Sum.inr)) where
  isCharacterizedBy := isCharacterizedBy_good
  isGood hK := hK.1
  hasExtensionProperty := ModelClass.good_hasExtensionProperty
  hasIntuitionisticSubmodelProperty := ModelClass.good_hasIntuitionisticSubmodelProperty
  iGLCp_subset := subset_rfl
  substVar := iGLCp.substVar
  outerClosedAxiomatizable := outerClosedAxiomatizable

/-- - [Moj22] -/
theorem iGLCa.goodCompleteCa {α : Type u} :
    (𝐢𝐆𝐋𝐂𝐚 : Logic α).GoodCompleteCa (ModelClass.good.{u} Set.univ) where
  isCharacterizedBy := isCharacterizedBy_good
  isGood hK := hK.1
  hasExtensionProperty := ModelClass.good_hasExtensionProperty
  hasIntuitionisticSubmodelProperty := ModelClass.good_hasIntuitionisticSubmodelProperty
  iGLCa_subset := subset_rfl

end FFL.IntuitionisticProvabilityLogic.Logic

end
