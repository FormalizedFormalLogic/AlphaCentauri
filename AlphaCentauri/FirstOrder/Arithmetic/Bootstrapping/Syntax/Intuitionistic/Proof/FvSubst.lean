module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Depth

/-!
# Substitution for free variables in coded derivations of `LJ`

Derivability in `LJ` on codes inside a model of `𝗜𝚺₁` is closed under substitution of terms for
the free variables.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- Derivability is closed under substitution of terms for free variables. -/
theorem Derivableᵢ.fvSubst {s r w : V} (hw : IsSemitermVec L (len w) 0 w) (h : Derivableᵢ L s r) :
    Derivableᵢ L (fvSubstImageᵢ L w s) (fvSubstᵢ L w r) := by
  obtain ⟨n, h⟩ := derivableᵢ_iff_exists_boundedDerivableᵢ.mp h
  exact (h.fvSubst hw).derivableᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
