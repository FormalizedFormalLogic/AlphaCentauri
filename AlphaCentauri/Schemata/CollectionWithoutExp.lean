module

public import Foundation.FirstOrder.Arithmetic.EA.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
import AlphaCentauri.OpenProblem

/-! # `𝚺ᴬ₁` collection without exponentiation

Whether `𝗜𝚺₀` together with the failure of exponentiation proves
`𝗕𝚺₁` is open.

- [WP89]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic


/-- Does `𝗜𝚺₀ ∪ {∼expAxiom}` prove `𝗕𝚺₁`?
- [WP89] -/
open_problem BSigma1_weakerThan_ISigma0_union_not_exp := 𝗕𝚺 1 ⪯ 𝗜𝚺₀ ∪ {∼expAxiom}


end FFL.FirstOrder.Arithmetic
