module

public import Foundation.FirstOrder.Arithmetic.Basic.Misc

/-!
# Structures of ordered rings with exponentiation
-/

@[expose] public section

namespace FFL

/-- The operations interpreting `ℒₑₓₚ`: those of `ℒₒᵣ` and a unary exponential. -/
class ExponentialStructure (α : Type*) extends ORingStructure α, Exp α

instance {α : Type*} [Zero α] [One α] [Add α] [Mul α] [LT α] [Exp α] : ExponentialStructure α where

end FFL
