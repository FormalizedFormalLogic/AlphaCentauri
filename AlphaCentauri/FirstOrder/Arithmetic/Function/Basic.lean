module

public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-!
# Primitive recursion of provably total functions

Over `𝗜𝚺₁`, the provably total functions are closed under primitive recursion.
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

/-- Over `𝗜𝚺₁`, the provably total functions are closed under primitive recursion.
- [HP98, Theorem I.1.54] -/
lemma IsProvablyTotalFunction.primitiveRecursion (hf : T.IsProvablyTotalFunction f)
    (hg : T.IsProvablyTotalFunction g) :
    T.IsProvablyTotalFunction fun v : Fin (n + 1) → ℕ ↦
      (v 0).rec (f (v ·.succ)) (fun y ih ↦ g (y :> ih :> (v ·.succ))) := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨ψ, hψ⟩ := hg
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans inferInstance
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

/-!
## The minimal graph of a `𝚺ᴬ₁` formula

In every model of `𝗕𝚺₁` the minimal graph of a `𝚺ᴬ₁` formula is a partial function that selects one
of the values allowed by the formula.
-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁] {k : ℕ} {φ : 𝚺ᴬ₁.Semisentence (k + 1)}
  {v : Fin k → V} {y z : V}

@[grind →]
lemma evalb_of_evalb_minimalGraph (h : (minimalGraph φ).val.Evalb (y :> v)) :
    φ.val.Evalb (y :> v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗕𝚺₁ inferInstance
  obtain ⟨_, ⟨w, _, _, hw⟩, _, _⟩ := (eval_minimalPairGraph _ _).mp h
  exact (evalb_iff_exists_minimalGraphMatrix φ (y :> v)).mpr ⟨w, by simpa using hw⟩

lemma eq_of_evalb_minimalGraph (hy : (minimalGraph φ).val.Evalb (y :> v))
    (hz : (minimalGraph φ).val.Evalb (z :> v)) : y = z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗕𝚺₁ inferInstance
  obtain ⟨n, ⟨w, hw, e, h⟩, hn, hy⟩ := (eval_minimalPairGraph _ _).mp hy
  obtain ⟨n', ⟨w', hw', e', h'⟩, hn', hz⟩ := (eval_minimalPairGraph _ _).mp hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at *
  obtain rfl : n = n' := by
    rcases lt_trichotomy n n' with hlt | rfl | hlt
    · exact (hn' n hlt ⟨y, e ▸ le_add_self, w, hw, e, h⟩).elim
    · rfl
    · exact (hn n' hlt ⟨z, e' ▸ le_add_self, w', hw', e', h'⟩).elim
  rcases lt_trichotomy y z with hlt | rfl | hlt
  · exact (hz y hlt ⟨w, hw, e, h⟩).elim
  · rfl
  · exact (hy z hlt ⟨w', hw', e', h'⟩).elim

/-- In a model of `𝗕𝚺₁` the minimal graph of a `𝚺ᴬ₁` formula is a function where the formula has a
value. -/
theorem existsUnique_evalb_minimalGraph (h : ∃ y, φ.val.Evalb (y :> v)) :
    ∃! y, (minimalGraph φ).val.Evalb (y :> v) := by
  obtain ⟨y, hy⟩ := ArithmeticTheory.IsProvablyTotalFunctionVia.exists_minimalGraph h
  exact ⟨y, hy, fun _ hz ↦ eq_of_evalb_minimalGraph hz hy⟩

end FFL.FirstOrder.Arithmetic
