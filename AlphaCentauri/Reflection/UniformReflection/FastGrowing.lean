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

open FFL.Entailment

variable {n : ℕ}

/-- For `1 ≤ n`, `𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)` proves the totality of
`ONote.fastGrowing (ONote.omegaTower n 1)`.
- [Fre15, p. 2]
- [Som95, Proposition 6.8] -/
axiom ISigma.uniformReflection_provable_fastGrowingTotal (hn : 1 ≤ n) :
    𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n) ⊢
      isProvablyTotal (fastGrowingGraph (ONote.omegaTower n 1))

/-- `𝗜𝚺₁` plus the totality of `ONote.fastGrowing (ONote.omegaTower 1 1)` proves
`𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗜𝚺₁`.
- [Som95, Proposition 6.8] -/
axiom ISigma1.uniformReflection_of_fastGrowingTotal :
    insert (isProvablyTotal (fastGrowingGraph (ONote.omegaTower 1 1))) 𝗜𝚺₁ ⊢*
      𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗜𝚺₁

/-- For `2 ≤ n`, `𝗜𝚺₁` plus the totality of `ONote.fastGrowing (ONote.omegaTower n 1)` proves
`𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)`.
- [Fre15, Theorem 3.12] -/
axiom ISigma.uniformReflection_of_fastGrowingTotal (hn : 2 ≤ n) :
    insert (isProvablyTotal (fastGrowingGraph (ONote.omegaTower n 1))) 𝗜𝚺₁ ⊢*
      𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)

/-- For `1 ≤ n`, `𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)` and the totality of
`ONote.fastGrowing (ONote.omegaTower n 1)` are equivalent over `𝗜𝚺₁`.
- [Fre15, p. 2, Theorem 3.12]
- [Som95, Proposition 6.8] -/
theorem ISigma.uniformReflection_equiv_fastGrowingTotal (hn : 1 ≤ n) :
    𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n) ≊
      insert (isProvablyTotal (fastGrowingGraph (ONote.omegaTower n 1))) 𝗜𝚺₁ := by
  apply Equiv.antisymm
  constructor
  · apply WeakerThan.ofAxm!
    rintro σ (hσ | hσ)
    · exact by_axm (Set.mem_insert_of_mem _ hσ)
    · rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn
      · exact ISigma1.uniformReflection_of_fastGrowingTotal hσ
      · exact ISigma.uniformReflection_of_fastGrowingTotal hn hσ
  · apply WeakerThan.ofAxm!
    rintro σ (rfl | hσ)
    · exact ISigma.uniformReflection_provable_fastGrowingTotal hn
    · exact by_axm (Set.mem_union_left _ hσ)

end FFL.FirstOrder.Arithmetic
