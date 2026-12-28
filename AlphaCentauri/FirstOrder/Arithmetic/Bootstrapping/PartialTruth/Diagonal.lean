module

public import AlphaCentauri.FirstOrder.Syntax
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# Properness of the arithmetical hierarchy in models of arithmetic

## References

- [Kay91, §9.3]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping

variable {M : Type*} [ORingStructure M] {n : ℕ}

namespace Bootstrapping

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The prenex `𝚺ᴬ_[n + 1]` formula whose matrix is coded by `π₁ x` is satisfied by `x` followed by
the parameters `π₂ x`. -/
def DiagonalSatisfied (n : ℕ) (x : M) : Prop := PrenexSatisfied 𝚺 (n + 1) (x ∷ π₂ x) (π₁ x)

/-- The formula defining `DiagonalSatisfied n`. -/
noncomputable def diagonalSatisfied (n : ℕ) : 𝚺ᴬ_[n + 1].Semisentence 1 := .mkSigma
  “x. ∃ c v e, !pi₁Def c x ∧ !pi₂Def v x ∧ !adjoinDef e x v ∧ !(prenexSatisfied 𝚺 n).val e c”
  (by simp [(prenexSatisfied 𝚺 n).sigma_prop])

instance DiagonalSatisfied.defined (n : ℕ) :
    𝚺ᴬ_[n + 1]-Predicate (DiagonalSatisfied n : M → Prop) via diagonalSatisfied n := .mk fun v ↦ by
  simp [diagonalSatisfied, DiagonalSatisfied, (PrenexSatisfied.sigma_defined n).df]

instance DiagonalSatisfied.definable (n : ℕ) :
    𝚺ᴬ_[n + 1]-Predicate (DiagonalSatisfied n : M → Prop) := (defined n).to_definable

lemma not_prenexDefinablePred_not_diagonalSatisfied :
    ¬PrenexDefinablePred 𝚺 (n + 1) fun x : M ↦ ¬DiagonalSatisfied n x := by
  intro h
  obtain ⟨f, _, ⟨φ, rfl⟩, hφ⟩ := h.exists_eval_iff
  let ψ := φ.rew (φ.val.paramSubst ![#0])
  let v : M := matrixToVec fun i : Fin φ.val.fvSup ↦ f i
  let x : M := ⟪⌜ψ.matrix.val⌝, v⟫
  have h₁ : DiagonalSatisfied n x ↔ φ.val.Eval ![x] f := by
    rw [DiagonalSatisfied, pi₁_pair, pi₂_pair,
      show x ∷ v = matrixToVec (x :> fun i : Fin φ.val.fvSup ↦ f i) by simp [v],
      prenexSatisfied_quote_iff, Bounding.Prenex.val_rew]
    exact Semiformula.eval_toSemisentence_one φ.val x f
  have h₂ : ¬DiagonalSatisfied n x ↔ φ.val.Eval ![x] f := hφ ![x]
  tauto

end Bootstrapping

section

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [M↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1)]

lemma not_sigma_definable_not_diagonalSatisfied :
    ¬𝚺ᴬ_[n + 1]-Predicate fun x : M ↦ ¬DiagonalSatisfied n x := fun h ↦
  not_prenexDefinablePred_not_diagonalSatisfied <| .of_definable (Γ' := 𝚺) h

lemma not_pi_definable_diagonalSatisfied :
    ¬𝚷ᴬ_[n + 1]-Predicate (DiagonalSatisfied n : M → Prop) := fun h ↦
  not_sigma_definable_not_diagonalSatisfied <| .not h

end

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- In every model of `𝗣𝗔` some parameter-free `𝚷ᴬ_[n + 1]` formula is not equivalent to any
`𝚺ᴬ_[n + 1]` formula with parameters.
- [Kay91, Theorem 9.15, Exercise 9.11] -/
theorem exists_pi_not_sigma_definable (n : ℕ) :
    ∃ φ : 𝚷ᴬ_[n + 1].Semisentence 1, ¬𝚺ᴬ_[n + 1]-Predicate fun x : M ↦ M ⊧/![x] φ.val := by
  have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1) := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  use .mkPi (∼(diagonalSatisfied n).val)
  simpa using not_sigma_definable_not_diagonalSatisfied (M := M)

/-- In every model of `𝗣𝗔` some parameter-free `𝚺ᴬ_[n + 1]` formula is not equivalent to any
`𝚷ᴬ_[n + 1]` formula with parameters.
- [Kay91, Theorem 9.15, Exercise 9.11] -/
theorem exists_sigma_not_pi_definable (n : ℕ) :
    ∃ φ : 𝚺ᴬ_[n + 1].Semisentence 1, ¬𝚷ᴬ_[n + 1]-Predicate fun x : M ↦ M ⊧/![x] φ.val := by
  have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1) := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  use diagonalSatisfied n
  simpa using not_pi_definable_diagonalSatisfied (M := M)

end FFL.FirstOrder.Arithmetic
