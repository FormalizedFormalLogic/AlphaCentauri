module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Interpret
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic
public import Foundation.Meta.IntProver

/-!
# Arithmetical soundness of `𝐢𝐆𝐋`
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction

namespace Logic.iGL

section

variable {α : Type*} {L : Language} [L.ReferenceableByᵢ L] {S₀ S : Type*}
  [Entailment S₀ (Sentenceᵢ L)] [Entailment S (Sentenceᵢ L)] {𝓢₀ : S₀} {𝓢 : S}
  [Entailment.Int 𝓢₀] [Diagonalizationᵢ 𝓢₀] [𝓢₀ ⪯ 𝓢]
  {𝔅 : Provabilityᵢ 𝓢₀ 𝓢} [𝔅.HBL] {f : Realization α L} {A : Formula α}

/-- Every theorem of `𝐢𝐆𝐋` is provable in `𝓢₀` under every interpretation.

- [Vis82]
- [Smo85]
-/
theorem arithmetical_soundness (h : 𝐢𝐆𝐋 ⊢ A) : 𝓢₀ ⊢ A.interpret f 𝔅 := by
  classical
  induction h with
  | axm hA =>
    rcases hA with ⟨B, rfl⟩ | ⟨B, rfl⟩
    · exact 𝔅.D3
    · exact Provabilityᵢ.formalized_löb_theorem
  | nec _ ih => exact 𝔅.D1 (WeakerThan.pbl ih)
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | axiomK => exact 𝔅.D2
  | _ => simp only [Formula.interpret]; int_prover

end

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic
