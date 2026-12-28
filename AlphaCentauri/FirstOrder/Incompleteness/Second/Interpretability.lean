module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflexive
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.ISigma
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Interpretable
public import AlphaCentauri.FirstOrder.LK.Interpretation.Basic
public import Foundation.FirstOrder.Incompleteness.Second

/-!
# The second incompleteness theorem for interpretability

A consistent theory with a `𝚺ᴬ₁` axiomatization does not interpret `𝗜𝚺₁`
together with its own consistency.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗘𝗤 ℒₒᵣ ⪯ T] [Entailment.Consistent T]

/-- A consistent theory with a `𝚺ᴬ₁` axiomatization does not interpret
`𝗜𝚺₁ ∪ T.Con`.
- [HP98, Lemma III.4.8] -/
theorem not_interprets_ISigma1_union_con : T ⋫ 𝗜𝚺₁ ∪ T.Con := by
  constructor
  intro π
  have h₀ : 𝗜𝚺₁ ⪯ 𝗜𝚺₁ ∪ T.Con := inferInstance
  have hcon (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (hV : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ ∪ T.Con) :
      T.Consistent V := by
    simpa [models_iff] using hV.models_set (Or.inr rfl)
  have : 𝗜𝚺₁ ⪯ π.taggedTheory := Entailment.WeakerThan.trans h₀ inferInstance
  have : 𝗘𝗤 ℒₒᵣ ⪯ π.taggedTheory := Entailment.WeakerThan.trans inferInstance this
  have : Entailment.Consistent π.taggedTheory := (π.ofWeakerThanRight (U' := _)).consistent
  apply consistent_unprovable π.taggedTheory
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := π.taggedTheory) inferInstance
  have h₁ := hcon V (models_of_subtheory (U := π.taggedTheory) inferInstance)
  have h₂ := (π.interpretable_taggedTheory (V := V)).consistent
    Language.SymbolsStandard.oRing h₁
  simpa [models_iff] using h₂

/-- If `π` interprets `𝗜𝚺₁` in a consistent theory `T` with a `𝚺ᴬ₁`
axiomatization, then `T` does not prove the `π`-translation of `T.Con`.
- [HP98, Lemma III.4.8] -/
theorem unprovable_translate_consistent (π : T ⊳! 𝗜𝚺₁) : T ⊬ π.trln.translate T.consistent.val := by
  intro h
  apply (not_interprets_ISigma1_union_con (T := T)).false
  exact {
    trln := π.trln
    interpret_theory σ hσ := by
      rcases hσ with hσ | rfl
      · exact π.interpret_theory σ hσ
      · exact h }

theorem ISigma1_not_interprets_ISigma2 : 𝗜𝚺₁ ⋫ 𝗜𝚺₂ := by
  have : 𝗜𝚺₁ ∪ 𝗜𝚺₁.Con ⪯ 𝗜𝚺₂ := ISigma_union_con_weakerThan_ISigma (by decide)
  exact not_interprets_ISigma1_union_con.of_right (DirectInterpretation.ofWeakerThan _ _)

/-- A finite theory `W` weaker than a consistent extension `T` of `𝗣𝗔` does not interpret `T`.
- [Lin97] -/
theorem not_interprets_of_finite {T W : ArithmeticTheory} [𝗣𝗔 ⪯ T] [Entailment.Consistent T]
    [𝗘𝗤 ℒₒᵣ ⪯ W] [W ⪯ T] (hW : W.Finite) : W ⋫ T := by
  let _ := Theory.Presentation.ofFinite W hW
  have : Entailment.Consistent W := .of_le ‹_› ‹W ⪯ T›
  have h₁ : 𝗣𝗔 ∪ W ⪯ T := Entailment.WeakerThan.ofAxm! <| by
    rintro σ (hσ | hσ)
    · exact ‹𝗣𝗔 ⪯ T›.pbl <| Entailment.by_axm hσ
    · exact ‹W ⪯ T›.pbl <| Entailment.by_axm hσ
  have : 𝗜𝚺₁ ∪ W.Con ⪯ T := Entailment.WeakerThan.ofAxm! <| by
    rintro σ (hσ | rfl)
    · exact ((inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔).trans ‹_›).pbl <| Entailment.by_axm hσ
    · exact h₁.pbl <|
        Peano.essentiallyReflexive _ Set.subset_union_left W Set.subset_union_right hW
  exact not_interprets_ISigma1_union_con.of_right (DirectInterpretation.ofWeakerThan _ _)

theorem RobinsonQ_not_interprets_Peano : 𝗤 ⋫ 𝗣𝗔 := by
  have : 𝗤 ⪯ 𝗣𝗔 := (inferInstance : 𝗤 ⪯ 𝗣𝗔⁻).trans inferInstance
  exact not_interprets_of_finite RobinsonQ.finite

end FFL.FirstOrder.Arithmetic
