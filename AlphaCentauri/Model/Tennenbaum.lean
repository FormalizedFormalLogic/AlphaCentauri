module

public import AlphaCentauri.Model.Basic
public import Mathlib.Computability.Partrec

/-!
# Tennenbaum's theorem

Nonstandard models of $\mathsf{I}\Sigma_1$ are not recursive.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

/-- The addition of a nonstandard model of $\mathsf{I}\Sigma_1$, transported to `ℕ` along a
bijection, is not computable.
- [Kay91, Theorem 11.7, Theorem 11.8] -/
axiom not_computable_add {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [IsNonstandard M]
    (e : M ≃ ℕ) : ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a + e.symm b))

/-- The multiplication of a nonstandard model of $\mathsf{I}\Sigma_1$, transported to `ℕ` along a
bijection, is not computable.
- [Kay91, Theorem 11.7, Theorem 11.8] -/
axiom not_computable_mul {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [IsNonstandard M]
    (e : M ≃ ℕ) : ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a * e.symm b))

end FFL.FirstOrder.Arithmetic
