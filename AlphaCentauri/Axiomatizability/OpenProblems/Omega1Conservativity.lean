module

public import AlphaCentauri.ToFoundation.FirstOrder.Axiomatizability
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
public import Foundation.FirstOrder.Arithmetic.Omega1.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Basic
public import Foundation.FirstOrder.Arithmetic.Schemata
import AlphaCentauri.OpenProblem

/-!
# `𝚷ᴬ₁`-conservativity of `𝝮₁` over `𝗜𝚺₀`

An open problem on conservativity of `𝝮₁` over `𝗜𝚺₀`.

- [HP98, §V.1(a), p. 274, §V.5(g), p. 395]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder


/-- Is `𝗜𝚺₀ ∪ 𝝮₁` `𝚷ᴬ₁`-conservative over `𝗜𝚺₀`?
- [HP98, §V.1(a), p. 274, §V.5(g), p. 395] -/
open_problem Arithmetic.ISigma0_union_Omega1_weakerThanOn_Pi1_ISigma0 :=
  𝗜𝚺₀ ∪ 𝝮₁ ⪯[fun σ ↦ ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 σ] 𝗜𝚺₀


end FFL.FirstOrder
