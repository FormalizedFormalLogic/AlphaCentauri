module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma1.TotalFunction.Elab
public import Foundation.FirstOrder.Arithmetic.HFS.Vec
public import Foundation.FirstOrder.Arithmetic.Exponential.Exp

/-!
# Registered total functions of hereditarily finite sets

Symbols for the functions on hereditarily finite sets and for exponentiation.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

total_function pair_defined
total_function pi₁_defined
total_function pi₂_defined
total_function fstIdx_defined
total_function sndIdx_defined
total_function adjoin_defined
total_function znth_defined
total_function exp_defined_deltaZero

end FFL.FirstOrder.Arithmetic
