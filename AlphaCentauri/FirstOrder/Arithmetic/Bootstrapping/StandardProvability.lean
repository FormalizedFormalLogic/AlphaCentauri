module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D3

/-!
# The standard provability predicate of intuitionistic arithmetical theories
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open ProvabilityAbstraction

/-- The provability predicate given by the `𝚺ᴬ₁`-presentation of `T`. -/
noncomputable abbrev _root_.FFL.FirstOrder.Theoryᵢ.standardProvability (T : ArithmeticTheoryᵢ)
    [τ : T.Presentation 𝚺 1] : Provabilityᵢ 𝗛𝗔 T := fefermanProvability τ

@[inherit_doc Theoryᵢ.standardProvability]
scoped[FFL.FirstOrder.Arithmetic] notation:max "𝔅[" T "]" => Theoryᵢ.standardProvability T

end FFL.FirstOrder.Arithmetic.Bootstrapping
