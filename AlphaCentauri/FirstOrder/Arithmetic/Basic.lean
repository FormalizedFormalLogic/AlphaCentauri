module

public import Foundation.FirstOrder.Arithmetic.Basic.Misc
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Intuitionistic theories of arithmetic
-/

namespace FFL.FirstOrder

/-- Theories over intuitionistic logic in the language of ordered rings. -/
abbrev ArithmeticTheoryᵢ := Theoryᵢ ℒₒᵣ

end FFL.FirstOrder
