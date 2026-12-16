module

public import Foundation.FirstOrder.Arithmetic.IOpen.Basic

/-!
# Projections of triples

Notation for the components of a triple `⟪a, b, c⟫ = ⟪a, ⟪b, c⟫⟫`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

/-- The first component of a triple `⟪a, b, c⟫`. -/
macro:80 "π³₁ " a:term:80 : term => `(π₁ $a)

/-- The second component of a triple `⟪a, b, c⟫`. -/
macro:80 "π³₂ " a:term:80 : term => `(π₁ (π₂ $a))

/-- The third component of a triple `⟪a, b, c⟫`. -/
macro:80 "π³₃ " a:term:80 : term => `(π₂ (π₂ $a))

end FFL.FirstOrder.Arithmetic

end
