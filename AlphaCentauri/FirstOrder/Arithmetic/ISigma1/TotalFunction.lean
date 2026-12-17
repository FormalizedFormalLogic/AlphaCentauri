module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma1.TotalFunction.Elab
public import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-!
# Registered total functions of hereditarily finite sets

Pairing, its projections, and the head, the tail and adjoining of vectors as total function
symbols.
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

end FFL.FirstOrder.Arithmetic
