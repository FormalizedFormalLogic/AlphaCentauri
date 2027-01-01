module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.HA.FixedPoint
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Interpret
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic
public import Foundation.Meta.IntProver

/-!
# Arithmetical soundness of `𝐢𝐆𝐋`

Every theorem of `𝐢𝐆𝐋` is provable under every arithmetical interpretation, so `𝐢𝐆𝐋` is contained
in the provability logic of every theory whose provability predicate satisfies the derivability
conditions, and in particular in that of `𝗛𝗔`.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction

namespace Logic.iGL

section

variable {α : Type*} {L : Language} [L.ReferenceableByᵢ L] {T₀ T : Theoryᵢ L}
  [Diagonalizationᵢ T₀] [T₀ ⪯ T]
  {𝔅 : Provabilityᵢ T₀ T} [𝔅.HBL] {f : Realization α L} {A : Formula α}

/-- Every theorem of `𝐢𝐆𝐋` is provable in `T₀` under every interpretation.

- [Vis82]
-/
theorem arithmetical_soundness (h : 𝐢𝐆𝐋 ⊢ A) : T₀ ⊢ A.interpret f 𝔅 := by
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

/-- `𝐢𝐆𝐋` is contained in the provability logic of `T` for `𝔅` relative to every extension `U` of
`T₀`.

- [Vis82]
-/
theorem subset_provabilityLogicRelativeTo {α : Type*} {T₀ T U : ArithmeticTheoryᵢ}
    [Diagonalizationᵢ T₀] [T₀ ⪯ T] [T₀ ⪯ U]
    {𝔅 : Provabilityᵢ T₀ T} [𝔅.HBL] : (𝐢𝐆𝐋 : Logic α) ⊆ T.provabilityLogicRelativeTo 𝔅 U :=
  fun _ h _ ↦ WeakerThan.pbl (arithmetical_soundness h)

/-- `𝐢𝐆𝐋` is contained in the provability logic of `T` for `𝔅` relative to `U` under the
realizations in any class `Γ`.

- [AM18]
-/
theorem subset_provabilityLogicRelativeToOn {α : Type*} {T₀ T U : ArithmeticTheoryᵢ}
    [Diagonalizationᵢ T₀] [T₀ ⪯ T] [T₀ ⪯ U] {𝔅 : Provabilityᵢ T₀ T} [𝔅.HBL]
    {Γ : ArithmeticSentence → Prop} : (𝐢𝐆𝐋 : Logic α) ⊆ T.provabilityLogicRelativeToOn 𝔅 U Γ :=
  fun _ h _ ↦ WeakerThan.pbl (arithmetical_soundness h)

/-- `𝐢𝐆𝐋` is contained in the provability logic of `𝗛𝗔`.

- [Vis82]
-/
theorem subset_provabilityLogic_heytingArithmetic {α : Type*} :
    (𝐢𝐆𝐋 : Logic α) ⊆ 𝗛𝗔.provabilityLogic 𝗛𝗔.standardProvability :=
  subset_provabilityLogicRelativeTo

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic
