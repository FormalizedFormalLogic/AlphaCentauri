module

public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.FastGrowing
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing

/-!
# Uniform `𝚺ᴬ₁` reflection and the fast-growing hierarchy

Uniform `𝚺ᴬ₁` reflection over `𝗜𝚺 n` and the totality of `ONote.fastGrowing (ONote.omegaTower n 1)`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {n : ℕ}

/-- For `1 ≤ n`, `𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)` proves the totality of
`ONote.fastGrowing (ONote.omegaTower n 1)`.
- [Fre15, p. 2]
- [Som95, Proposition 6.8] -/
axiom ISigma.uniformReflection_provable_fastGrowingTotal (hn : 1 ≤ n) :
    𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n) ⊢
      isProvablyTotal (fastGrowingGraph (ONote.omegaTower n 1))

end FFL.FirstOrder.Arithmetic
