module

public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.FastGrowing
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing

/-!
# Uniform $\Sigma_1$ reflection and the fast-growing hierarchy

Uniform $\Sigma_1$ reflection over $\mathsf{I}\Sigma_n$ and the totality of $F_{\omega_n}$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {n : ℕ}

/-- For $n \ge 1$, $\mathsf{I}\Sigma_1 + \mathrm{RFN}_{\Sigma_1}(\mathsf{I}\Sigma_n) \vdash
F_{\omega_n}\downarrow$.
- [Fre15, p. 2]
- [Som95, Proposition 6.8] -/
axiom ISigma.uniformReflection_provable_fastGrowingTotal (hn : 1 ≤ n) :
    𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n) ⊢
      isProvablyTotal (fastGrowingGraph (ONote.omegaTower n 1))

end FFL.FirstOrder.Arithmetic
