module

public import AlphaCentauri.FirstOrder.LJ.Entailment
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Intuitionistic theories of arithmetic
-/

namespace FFL.FirstOrder

/-- Theories over intuitionistic logic in the language of ordered rings. -/
abbrev ArithmeticTheoryᵢ := Theoryᵢ ℒₒᵣ

namespace ArithmeticTheoryᵢ

/-- The sentences in `F` provable in `T` are true. -/
class ClassicalSoundOn (T : ArithmeticTheoryᵢ) (F : ArithmeticSentence → Prop) where
  sound {σ} : T ⊢ σⁱ → F σ → ℕ↓[ℒₒᵣ] ⊧ σ

/-- `T` is closed under double negation elimination for the sentences in `F`. -/
class ClassicalDNERuleOn (T : ArithmeticTheoryᵢ) (F : ArithmeticSentence → Prop) where
  dne {σ} : T ⊢ ∼∼σⁱ → F σ → T ⊢ σⁱ

abbrev HierarchyClassicalSoundOn (T : ArithmeticTheoryᵢ) (Γ : Polarity) (k : ℕ) :=
  T.ClassicalSoundOn (ℬ[<, ℒₒᵣ].Hierarchy Γ k)

abbrev HierarchyClassicalDNERuleOn (T : ArithmeticTheoryᵢ) (Γ : Polarity) (k : ℕ) :=
  T.ClassicalDNERuleOn (ℬ[<, ℒₒᵣ].Hierarchy Γ k)

instance (T : ArithmeticTheoryᵢ) [T.HierarchyClassicalSoundOn 𝚺 1] :
    Entailment.Consistent T :=
  Entailment.consistent_iff_unprovable_bot.mpr <| by
    by_contra h
    simpa using ClassicalSoundOn.sound (T := T) (F := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (σ := ⊥)
      (by simpa using h) (by simp)

end ArithmeticTheoryᵢ

end FFL.FirstOrder
