module

public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-!
# Primitive recursion of provably total functions

Over $\mathsf{I}\Sigma_1$, the provably total functions are closed under primitive recursion.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

namespace Arithmetic

variable {n : ℕ}

/-- The blueprint of the primitive recursion with base graph `φ` and step graph `ψ`; the step
graph `ψ(u, i, z, v⃗)` takes the counter `i` before the previous value `z`. -/
def primitiveRecursionBlueprint (φ : 𝚺ᴬ₁.Semisentence (n + 1)) (ψ : 𝚺ᴬ₁.Semisentence (n + 3)) :
    PR.Blueprint n where
  zero := φ
  succ := .mkSigma “u z i. !ψ u i z ⋯”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  {φ : 𝚺ᴬ₁.Semisentence (n + 1)} {ψ : 𝚺ᴬ₁.Semisentence (n + 3)}
  {F : (Fin n → V) → V} {G : (Fin (n + 2) → V) → V}

/-- The primitive recursion in `V` with base `F` and step `G`. -/
def primitiveRecursionConstruction (hF : 𝚺ᴬ₁.DefinedFunction F φ)
    (hG : 𝚺ᴬ₁.DefinedFunction G ψ) : PR.Construction V (primitiveRecursionBlueprint φ ψ) where
  zero := F
  succ v i z := G (i :> z :> v)
  zero_defined := hF
  succ_defined := .mk fun v ↦ by
    simp [primitiveRecursionBlueprint, hG.iff, Function.comp_def, Matrix.comp_vecCons']

end Arithmetic

open Arithmetic

namespace ArithmeticTheory

variable {T : ArithmeticTheory} [𝗜𝚺₁ ⪯ T] {n : ℕ} {f : (Fin n → ℕ) → ℕ}
  {g : (Fin (n + 2) → ℕ) → ℕ}

/-- Over $\mathsf{I}\Sigma_1$, the provably total functions are closed under primitive recursion.
- [HP98, Theorem I.1.54] -/
lemma IsProvablyTotalFunction.primitiveRecursion (hf : T.IsProvablyTotalFunction f)
    (hg : T.IsProvablyTotalFunction g) :
    T.IsProvablyTotalFunction fun v : Fin (n + 1) → ℕ ↦
      (v 0).rec (f (v ·.succ)) (fun y ih ↦ g (y :> ih :> (v ·.succ))) := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨ψ, hψ⟩ := hg
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := eq_weakerThan_of_ISigma (s := 1)
  use (primitiveRecursionBlueprint φ ψ).resultDef
  apply IsProvablyTotalFunctionVia.of_models
  · convert (primitiveRecursionConstruction hφ.defined hψ.defined).result_defined using 3 with v
    induction v 0 with
    | zero => simp [primitiveRecursionConstruction]
    | succ x ih => simp [primitiveRecursionConstruction, ih]
  · intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ T inferInstance
    let c := primitiveRecursionConstruction (hφ.definedFunction V) (hψ.definedFunction V)
    use fun v ↦ c.result (v ·.succ) (v 0)
    exact c.result_defined

end ArithmeticTheory

end FFL.FirstOrder
