module

public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Prenex

/-!
# Finite axiomatizability of uniform reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {T : ArithmeticTheory} [T.Δ₁]

/-- `RFN` for $\Sigma_n$ is finitely axiomatizable over `T`, for `n ≥ 1`.
- [AB05, §4.2] -/
axiom exists_finiteAxiomatization_uniformReflectionOn_Sigma [𝗜𝚺₁ ⪯ T] {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : ArithmeticSentence, T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] T ≊ insert σ T

end FFL.FirstOrder.Arithmetic
