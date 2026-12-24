module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Coding

/-!
# Presentations of intuitionistic theories
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Theoryᵢ

variable {L : Language} [L.Encodable] [L.LORDefinable]

class Presentation (T : Theoryᵢ L) (Γ : outParam Polarity) (s : outParam ℕ) where
  formula (T) : Γᴬ_[s].Semisentence 1
  mem_iff : ∀ σ : Sentenceᵢ L, ℕ ⊧/![⌜σ⌝] formula.val ↔ σ ∈ T

end FFL.FirstOrder.Theoryᵢ
