module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Provable
public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform

/-! # Uniform reflection in models of `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace EA

open _root_.FFL.FirstOrder.Arithmetic.EA.Bootstrapping Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

lemma models_uniformReflectionSchema_iff (T : ArithmeticTheory) [T.Presentation 𝚺 1] {k : ℕ}
    (φ : ArithmeticSemisentence k) :
    V ⊧/![] (T.uniformReflectionSchema φ) ↔
      ∀ v : Fin k → V,
        Provable T (Bootstrapping.Arithmetic.substNumerals (((⌜φ⌝ : ℕ) : ℕ) : V) v) →
          V ⊧/v φ := by
  simp [Theory.uniformReflectionSchema, Sentence.quote_eq_encode, numeral_eq_natCast]

end EA
end FFL.FirstOrder.Arithmetic
