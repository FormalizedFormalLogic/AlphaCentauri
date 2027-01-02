module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.SelfCompletion
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Sigma1
public import AlphaCentauri.IntuitionisticProvabilityLogic.BoxTranslation

/-!
# The `𝚺ᴬ₁`-provability logic of `𝗛𝗔⋆`

The box translation reduces provability in `𝗛𝗔⋆` of interpretations under `𝚺ᴬ₁`-realizations to
provability in `𝗛𝗔`, and the `𝚺ᴬ₁`-provability logic of `𝗛𝗔⋆` to that of `𝗛𝗔`.

- [AM19]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmeticStar

open FFL.Entailment IntuitionisticProvabilityLogic IntuitionisticProvabilityLogic.Formula
  ProvabilityAbstraction Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α : Type*} {f : Sigma1Realization α} {A : IntuitionisticProvabilityLogic.Formula α}

/-- `𝗛𝗔` proves that the box translation of the interpretation of `A` for `𝗛𝗔⋆` is equivalent to the
interpretation of the box translation of `A` for `𝗛𝗔`.

- [AM19] -/
@[simp, grind .]
theorem provable_boxTranslation_interpret_iff (f : Sigma1Realization α)
    (A : IntuitionisticProvabilityLogic.Formula α) :
    𝗛𝗔 ⊢ 𝗛𝗔.boxTranslation (A.interpret f.toRealization 𝗛𝗔⋆.standardProvability) 🡘
      A.boxTranslation.interpret f.toRealization 𝗛𝗔.standardProvability := by
  induction A with
  | atom a =>
    obtain ⟨σ, hσ, e⟩ := f.mem a
    have h₁ : 𝗛𝗔 ⊢ 𝗛𝗔.boxTranslation σⁱ 🡘 σⁱ := 𝗛𝗔.provable_boxTranslation_iff hσ
    have h₂ : 𝗛𝗔 ⊢ σⁱ 🡒 𝗛𝗔.standardProvability σⁱ := provable_imp_fefermanProvability _ hσ
    simpa [e] using E_trans h₁ <| E_intro (CK_of_C_of_C C_id h₂) and₁
  | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB =>
    have h := ECC_of_E_of_E ihA ihB
    exact EKK_of_E_of_E h <|
      E_trans (𝗛𝗔.provable_standardProvabilityAt_zero _) (Provabilityᵢ.ext h)
  | box A ih =>
    obtain ⟨σ, hσ, e⟩ := exists_sigma1_interpret_eq (T := 𝗛𝗔⋆) f (impModalized_box (A := A))
    have h : 𝗛𝗔 ⊢ 𝗛𝗔.boxTranslation σⁱ 🡘 σⁱ := 𝗛𝗔.provable_boxTranslation_iff hσ
    rw [← e] at h
    exact E_trans h <| E_trans (provable_standardProvability_iff _) (Provabilityᵢ.ext ih)

/-- The interpretation of `A` is provable in `𝗛𝗔⋆` iff the interpretation of the box translation of
`A` is provable in `𝗛𝗔`.

- [AM19] -/
@[grind =]
theorem provable_interpret_iff :
    𝗛𝗔⋆ ⊢ A.interpret f.toRealization 𝗛𝗔⋆.standardProvability ↔
      𝗛𝗔 ⊢ A.boxTranslation.interpret f.toRealization 𝗛𝗔.standardProvability :=
  provable_iff.trans <| iff_of_E <| provable_boxTranslation_interpret_iff f A

/-- A formula is in the `𝚺ᴬ₁`-provability logic of `𝗛𝗔⋆` iff its box translation is in that of `𝗛𝗔`.

- [AM19] -/
@[grind =]
theorem provable_provabilityLogicOn_sigma1_iff :
    𝗛𝗔⋆.provabilityLogicOn 𝗛𝗔⋆.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) ⊢ A ↔
      𝗛𝗔.provabilityLogicOn 𝗛𝗔.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) ⊢ A.boxTranslation :=
  forall_congr' fun _ ↦ provable_interpret_iff

end FFL.FirstOrder.Arithmetic.HeytingArithmeticStar
