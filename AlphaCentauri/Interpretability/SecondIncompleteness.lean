module

public import AlphaCentauri.Axiomatizability.Reflexive
public import AlphaCentauri.Bootstrapping.Interpretability.TaggedTheory
public import AlphaCentauri.Interpretability.Basic
public import AlphaCentauri.Interpretability.NotInterprets
public import Foundation.FirstOrder.Incompleteness.Second

/-!
# The second incompleteness theorem for interpretability

A consistent theory with a $\Delta_1$ axiomatization does not interpret $\mathsf{I}\Sigma_1$
together with its own consistency.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping

variable {T : ArithmeticTheory} [T.Δ₁] [𝗘𝗤 ℒₒᵣ ⪯ T] [Entailment.Consistent T]

/-- A consistent theory with a $\Delta_1$ axiomatization does not interpret
$\mathsf{I}\Sigma_1 + \mathrm{Con}_T$.
- [HP98, Lemma III.4.8] -/
theorem not_interprets_ISigma1_union_con : T ⋫ 𝗜𝚺₁ ∪ T.Con := by
  constructor
  intro κ
  have h₀ : 𝗜𝚺₁ ⪯ 𝗜𝚺₁ ∪ T.Con := inferInstance
  have hcon (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (hV : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ ∪ T.Con) :=
    Theory.Δ₁.sentential_consistent T (V := V) <| by
      simpa [models_iff] using hV.models_set (Or.inr rfl)
  let : T.Δ₁ := Theory.Δ₁.sentential T inferInstance
  have : 𝗜𝚺₁ ⪯ κ.taggedTheory := Entailment.WeakerThan.trans h₀ inferInstance
  have : 𝗘𝗤 ℒₒᵣ ⪯ κ.taggedTheory := Entailment.WeakerThan.trans inferInstance this
  have : Entailment.Consistent κ.taggedTheory := (κ.ofWeakerThanRight (U' := _)).consistent
  apply consistent_unprovable κ.taggedTheory
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := κ.taggedTheory) inferInstance
  have h₁ := hcon V (models_of_subtheory (U := κ.taggedTheory) inferInstance)
  have h₂ := (κ.interpretable_taggedTheory (V := V)).consistent
    (Theory.Δ₁.Sentential.forall_isSentence T) Language.SymbolsStandard.oRing h₁
  simpa [models_iff] using h₂

/-- If `κ` interprets $\mathsf{I}\Sigma_1$ in a consistent theory `T` with a $\Delta_1$
axiomatization, then `T` does not prove the `κ`-translation of $\mathrm{Con}_T$.
- [HP98, Lemma III.4.8] -/
theorem unprovable_translate_consistent (κ : T ⊳ 𝗜𝚺₁) : T ⊬ κ.trln.translate T.consistent.val := by
  intro h
  apply (not_interprets_ISigma1_union_con (T := T)).false
  exact {
    trln := κ.trln
    interpret_theory σ hσ := by
      rcases hσ with hσ | rfl
      · exact κ.interpret_theory σ hσ
      · exact h }

theorem ISigma1_not_interprets_ISigma2 : 𝗜𝚺₁ ⋫ 𝗜𝚺 2 := by
  have : 𝗜𝚺₁ ∪ 𝗜𝚺₁.Con ⪯ 𝗜𝚺 2 := Entailment.WeakerThan.ofAxm! <| by
    rintro σ (hσ | rfl)
    · exact (ISigma_weakerThan_of_le (by decide : 1 ≤ 2)).pbl (Entailment.by_axm hσ)
    · exact ISigma.provable_con_ISigma1
  exact not_interprets_ISigma1_union_con.of_right (DirectInterpretation.ofWeakerThan _ _)

theorem RobinsonQ_not_interprets_Peano : 𝗤 ⋫ 𝗣𝗔 := by
  have : 𝗜𝚺₁ ∪ 𝗤.Con ⪯ 𝗣𝗔 := Entailment.WeakerThan.ofAxm! <| by
    rintro σ (hσ | rfl)
    · exact Entailment.WeakerThan.pbl (Entailment.by_axm hσ)
    · exact Peano.provable_con_RobinsonQ
  exact not_interprets_ISigma1_union_con.of_right (DirectInterpretation.ofWeakerThan _ _)

end FFL.FirstOrder.Arithmetic
