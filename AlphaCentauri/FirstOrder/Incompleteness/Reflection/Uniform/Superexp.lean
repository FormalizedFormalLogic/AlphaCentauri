module

public meta import AlphaCentauri.Zoo.Attribute
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Superexp
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Incompleteness
/-! # Uniform `𝚷ᴬ₂` reflection over `𝗘𝗔` and iterated exponentiation -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

/-- `𝗘𝗔` with uniform reflection for prenex `𝚷ᴬ₂` formulas proves that every iterate of
`x ↦ 2 ^ x` is defined everywhere.
- [Bek05, Corollary 3.8] -/
theorem provable_superexpTotal_ElementaryArithmetic_union_uniformReflectionOn_Pi2 :
    𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 ⊢ superexpTotal := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 :=
    WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔) inferInstance
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 :=
    ModelsTheory.of_add_left V 𝗘𝗔 (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔)
  have : V↓[ℒₒᵣ] ⊧* 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 :=
    ModelsTheory.of_add_right V 𝗘𝗔 (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔)
  have hrfn : V ⊧/![] (𝗘𝗔.uniformReflectionSchema iteratedExponentialTotal) :=
    models_iff.mp <| Semantics.ModelsSet.models _
      (show _ ∈ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 from
        ⟨_, _, iteratedExponentialTotal_prenexHierarchy, rfl⟩)
  apply models_iff.mpr
  simp only [superexpTotal, Semiformula.eval_all]
  intro n
  have hprov := EA.Bootstrapping.provable_substNumerals_of_provable_zero_of_provable_succ
    (T := 𝗘𝗔) iteratedExponentialTotal EA.provable_iteratedExponentialTotal_zero
    EA.provable_iteratedExponentialTotal_succ n ![]
  simpa using (EA.models_uniformReflectionSchema_iff 𝗘𝗔 iteratedExponentialTotal).mp hrfn _ hprov

@[zoo]
theorem ElementaryArithmetic_strictlyWeakerThan_ElementaryArithmetic_union_uniformReflectionOn_Pi2 :
    𝗘𝗔 ⪱ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 := by
  constructor
  · exact WeakerThan.ofSubset Set.subset_union_left
  · intro h
    exact not_provable_superexpTotal_ElementaryArithmetic <|
      h.pbl provable_superexpTotal_ElementaryArithmetic_union_uniformReflectionOn_Pi2

end FFL.FirstOrder.Arithmetic
