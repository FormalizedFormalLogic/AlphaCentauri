module

public import Foundation.ProvabilityLogic.Logic

/-! # Sums closed under modus ponens -/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment

variable {α : Type*}

/-- The derivability predicate of `Logic.sumMdp`. -/
inductive Logic.SumMdp (L₁ L₂ : Logic α) : Formula α → Prop
  | mem₁ {A}   : A ∈ L₁ → SumMdp L₁ L₂ A
  | mem₂ {A}   : A ∈ L₂ → SumMdp L₁ L₂ A
  | mdp  {A B} : SumMdp L₁ L₂ (A 🡒 B) → SumMdp L₁ L₂ A → SumMdp L₁ L₂ B

/-- The smallest logic containing `L₁` and `L₂` and closed under modus ponens. -/
def Logic.sumMdp (L₁ L₂ : Logic α) : Logic α := Set.ofPred (Logic.SumMdp L₁ L₂)

namespace Logic.sumMdp

variable {L₁ L₂ : Logic α} {A : Formula α}

lemma mem₁ (h : L₁ ⊢ A) : L₁.sumMdp L₂ ⊢ A := SumMdp.mem₁ h

lemma mem₂ (h : A ∈ L₂) : L₁.sumMdp L₂ ⊢ A := SumMdp.mem₂ h

instance : ModusPonens (L₁.sumMdp L₂) := ⟨SumMdp.mdp⟩
instance [HasAxiomImplyK L₁] : HasAxiomImplyK (L₁.sumMdp L₂) := ⟨mem₁ implyK⟩
instance [HasAxiomImplyS L₁] : HasAxiomImplyS (L₁.sumMdp L₂) := ⟨mem₁ implyS⟩
instance [HasAxiomAndInst L₁] : HasAxiomAndInst (L₁.sumMdp L₂) := ⟨mem₁ and₃⟩

instance [Entailment.Minimal L₁] : Entailment.Minimal (L₁.sumMdp L₂) where
  verum := mem₁ verum
  and₁ := mem₁ and₁
  and₂ := mem₁ and₂
  or₁ := mem₁ or₁
  or₂ := mem₁ or₂
  or₃ := mem₁ or₃

instance [Entailment.Cl L₁] : Entailment.Cl (L₁.sumMdp L₂) where
  dne := mem₁ dne

end Logic.sumMdp

end FFL.ProvabilityLogic

end
