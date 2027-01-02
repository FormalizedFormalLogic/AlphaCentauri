module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.HA.FixedPoint
public import AlphaCentauri.FirstOrder.Incompleteness.Intuitionistic.FormalizedMarkovRule
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Interpret
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLLei.Unprovable
public import Foundation.Meta.IntProver

/-!
# Arithmetical soundness of `𝐢𝐆𝐋`

Every theorem of `𝐢𝐆𝐋` is provable under every arithmetical interpretation, so `𝐢𝐆𝐋` is contained
in the provability logic of every theory whose provability predicate satisfies the derivability
conditions, and in particular in that of `𝗛𝗔`. The latter inclusion is strict, because `𝗛𝗔` proves
its own closure under Markov's rule.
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

/-! ### Formalized Markov's rule -/

section

open FirstOrder.Arithmetic FirstOrder.Arithmetic.Bootstrapping HeytingArithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α : Type*} {A : Formula α}

private lemma exists_sigma1_interpret_disj_box_eq (f : Realization α ℒₒᵣ) :
    (Γ : List (Formula α)) → ∃ σ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ ∧
      (⋁Γ.map (□·)).interpret f 𝗛𝗔.standardProvability = σⁱ
  | [] => ⟨⊥, by simp, by simp⟩
  | [A] => ⟨_, hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 _, fefermanProvability_apply _⟩
  | A :: B :: Γ => by
    obtain ⟨σ, hσ, e⟩ := exists_sigma1_interpret_disj_box_eq f (B :: Γ)
    exact ⟨_, .or (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 (A.interpret f 𝗛𝗔.standardProvability)) hσ,
      by simp_all [fefermanProvability_apply]⟩

/-- - [Vis82] -/
theorem provabilityLogic_heytingArithmetic_provable_box_dne_box :
    𝗛𝗔.provabilityLogic 𝗛𝗔.standardProvability ⊢ □(∼∼□A) 🡒 □□A := by
  intro f
  simp only [Formula.interpret, fefermanProvability_apply (σ := A.interpret _ _)]
  exact provable_standardProvability_dne (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 _)

/-- - [Vis82] -/
theorem provabilityLogic_heytingArithmetic_provable_box_lem_box_of_dne :
    𝗛𝗔.provabilityLogic 𝗛𝗔.standardProvability ⊢ □(∼∼□A 🡒 □A) 🡒 □(□A ⋎ ∼□A) := by
  intro f
  simp only [Formula.interpret, fefermanProvability_apply (σ := A.interpret _ _)]
  exact provable_standardProvability_lem_of_dne (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 _)

/-- The formalized Markov scheme.

- [Iem01A] -/
theorem provabilityLogic_heytingArithmetic_provable_box_dne_box_imp_disj_box
    {Γ : List (Formula α)} :
    𝗛𝗔.provabilityLogic 𝗛𝗔.standardProvability ⊢
      □(∼∼(□A 🡒 ⋁Γ.map (□·))) 🡒 □(□A 🡒 ⋁Γ.map (□·)) := by
  intro f
  obtain ⟨σ, hσ, e⟩ := exists_sigma1_interpret_disj_box_eq f Γ
  simp only [Formula.interpret, fefermanProvability_apply (σ := A.interpret _ _), e]
  exact provable_standardProvability_dne_imp (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 _) hσ

/-- `𝐢𝐆𝐋` is strictly contained in the provability logic of `𝗛𝗔`. -/
theorem Logic.iGL.ssubset_provabilityLogic_heytingArithmetic :
    (𝐢𝐆𝐋 : Logic α) ⊂ 𝗛𝗔.provabilityLogic 𝗛𝗔.standardProvability :=
  Set.ssubset_iff_of_subset subset_provabilityLogic_heytingArithmetic |>.mpr
    ⟨_, provabilityLogic_heytingArithmetic_provable_box_dne_box (A := ⊥),
      fun h ↦ iGLLei.unprovable_box_dne_box_bot <| iGLLei.of_iGL h⟩

end

end FFL.IntuitionisticProvabilityLogic
