module

public import Foundation.ProvabilityLogic.Arithmetic.ModifiedSolovaySentences

@[expose] public section
/-!
# Witness comparisons

Properties of the witness comparisons `WitnessLE` and `WitnessLT` of two predicates in a model of
arithmetic.
-/

namespace FFL.FirstOrder.Arithmetic.Bootstrapping.ModifiedSolovaySentences

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] {P Q : V → Prop}

@[grind →]
lemma not_witnessLT_of_witnessLE [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (h : WitnessLE P Q) : ¬WitnessLT Q P := by
  rintro ⟨w, hw, hP⟩
  obtain ⟨v, hv, hQ⟩ := h
  rcases lt_or_ge w v with h | h
  · exact hQ w h hw
  · exact hP v h hv

lemma witnessLE_or_witnessLT [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (hP : 𝚺ᴬ₁-Predicate P) (hQ : 𝚺ᴬ₁-Predicate Q)
    (h : (∃ w, P w) ∨ ∃ w, Q w) : WitnessLE P Q ∨ WitnessLT Q P := by
  obtain ⟨j, h₁, h₂⟩ := exists_cheapest (fun b : Bool ↦ bif b then Q else P)
    (by rintro (_ | _) <;> assumption) Bool.toNat <| by
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  cases j
  · exact .inl <| h₂ true (by simp)
  · exact .inr <| h₁ false (by simp)

end FFL.FirstOrder.Arithmetic.Bootstrapping.ModifiedSolovaySentences
