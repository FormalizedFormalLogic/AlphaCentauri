module

public import AlphaCentauri.Reflection.Definability.UniformReflectionCode
public import Foundation.FirstOrder.Incompleteness.Consistency

/-!
# Internal uniform $\Pi_1$ reflection from consistency
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

/-- In a model of `𝗜𝚺₁`, every internal axiom of uniform $\Pi_1$ reflection for `U` is internally
provable from `U` together with the consistency statement of `U`. -/
axiom provable_union_con_of_mem_uniformReflectionOn_Pi1 {U : ArithmeticTheory} [U.Δ₁] [𝗜𝚺₁ ⪯ U]
    {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {p : V}
    (hp : p ∈ Theory.Δ₁Class (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] U)) : Provable (U ∪ U.Con) p

end FFL.FirstOrder.Arithmetic.Bootstrapping
