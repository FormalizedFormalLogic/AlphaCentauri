module

public import AlphaCentauri.ToFoundation.FirstOrder.Axiomatizability
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
public import Foundation.FirstOrder.Arithmetic.Omega1.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Basic
public import Foundation.FirstOrder.Arithmetic.Schemata
import AlphaCentauri.OpenProblem

/-!
# Complete extensions of `𝗜𝚺₀` by `𝚺ᴬ_[n]` sentences

An open problem on complete extensions of `𝗜𝚺₀`.

- [ELV25, Question 1.2]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder


/-- Does `𝗜𝚺₀` have a consistent complete extension axiomatized by `𝚺ᴬ_[n]`
sentences for some `n`?
- [ELV25, Question 1.2] -/
open_problem Arithmetic.exists_complete_extension_ISigma0_of_restricted_complexity :=
  ∃ (n : ℕ) (U : ArithmeticTheory), (∀ σ ∈ U, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n σ) ∧
    𝗜𝚺₀ ⪯ U ∧ Entailment.Consistent U ∧ Entailment.Complete U


end FFL.FirstOrder
