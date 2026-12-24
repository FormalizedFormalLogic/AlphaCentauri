module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.HA.FixedPoint

@[expose] public section
/-!
# Gödel's second incompleteness theorem for intuitionistic theories of arithmetic
-/

namespace FFL.FirstOrder

open FFL.Entailment ProvabilityAbstraction Arithmetic Bootstrapping

namespace Theoryᵢ

variable (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1]

/-- Gödel's second incompleteness theorem. -/
theorem consistent_unprovable [𝗛𝗔 ⪯ T] [Consistent T] : T ⊬ T.standardProvability.con :=
  Provabilityᵢ.con_unprovable

/-- The consistency of `T` is irrefutable in `T`. -/
theorem inconsistent_unprovable [T.HierarchyClassicalSoundOn 𝚺 1]
    [T.HierarchyClassicalDNERuleOn 𝚺 1] : T ⊬ ∼T.standardProvability.con :=
  Provabilityᵢ.con_unrefutable

/-- The consistency of `T` is irrefutable in `𝗛𝗔`. -/
theorem inconsistent_unprovable_heytingArithmetic [Consistent T] :
    𝗛𝗔 ⊬ ∼T.standardProvability.con :=
  Provabilityᵢ.con_unrefutable

end Theoryᵢ

namespace Arithmetic.HeytingArithmetic

theorem consistent_unprovable : 𝗛𝗔 ⊬ 𝗛𝗔.standardProvability.con :=
  Theoryᵢ.consistent_unprovable 𝗛𝗔

theorem inconsistent_unprovable : 𝗛𝗔 ⊬ ∼𝗛𝗔.standardProvability.con :=
  Theoryᵢ.inconsistent_unprovable_heytingArithmetic 𝗛𝗔

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
