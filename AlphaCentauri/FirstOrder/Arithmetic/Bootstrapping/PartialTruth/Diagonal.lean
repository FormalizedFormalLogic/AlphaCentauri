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

open Bootstrapping FFL.Entailment

variable {M : Type*} [ORingStructure M] {n : ℕ}

namespace Bootstrapping

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- In a model of `𝗜𝚺₁` satisfaction for `𝚺ᴬ₀` formulas is not `𝚺ᴬ₀`-definable, even with
parameters. -/
theorem not_delta0_definable_boundedSatisfied :
    ¬𝚺ᴬ₀-Relation (BoundedSatisfied : M → M → Prop) := by
  classical
  intro h
  have : Inhabited M := ⟨0⟩
  have : Bounded₂ (adjoin : M → M → M) :=
    ⟨‘x y. (x + y + 1) * (x + y + 1) + 1’, fun v ↦ by
      simpa [adjoin_def, sq] using pair_polybound (v 0) (v 1)⟩
  obtain ⟨φ, hφ⟩ : 𝚺ᴬ₀-Predicate fun x : M ↦ ¬BoundedSatisfied (x ∷ π₂ x) (π₁ x) := by
    definability
  let ψ := Rew.rewriteMap φ.val.idxOfFVar ▹ φ.val
  let f := φ.val.enumerateFVar
  let v := fun i : Fin ψ.fvSup ↦ f i
  let x : M := ⟪⌜ψ.toSemisentence ![#0]⌝, matrixToVec v⟫
  have h₁ : ψ.Eval ![x] f ↔ ¬BoundedSatisfied (x ∷ π₂ x) (π₁ x) := by
    simp [ψ, f, Semiformula.eval_rewriteMap, hφ.iff]
  have h₂ : ℬ[<, ℒₒᵣ].Closure (ψ.toSemisentence ![#0]) :=
    Bounding.Hierarchy.zero_iff_bounded.mp <| .rew _ <| .rew _ φ.sigma_prop
  have h₃ : BoundedSatisfied (x ∷ π₂ x) (π₁ x) ↔ ψ.Eval ![x] f := by
    rw [pi₁_pair, pi₂_pair, show x ∷ matrixToVec v = matrixToVec (x :> v) by simp,
      boundedSatisfied_quote_iff h₂]
    exact Semiformula.eval_toSemisentence_one ψ x f
  tauto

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

variable (n)

/-- In every model of `𝗜𝚺₁` and `𝗕𝚺(n + 1)` some parameter-free `𝚷ᴬ_[n + 1]` formula is not
equivalent to any `𝚺ᴬ_[n + 1]` formula with parameters.
- [Kay91, Theorem 9.15, Exercise 9.11] -/
theorem exists_pi_not_sigma_definable :
    ∃ φ : 𝚷ᴬ_[n + 1].Semisentence 1, ¬𝚺ᴬ_[n + 1]-Predicate fun x : M ↦ M ⊧/![x] φ.val := by
  use .mkPi (∼(diagonalSatisfied n).val)
  simpa using not_sigma_definable_not_diagonalSatisfied (M := M)

/-- In every model of `𝗜𝚺₁` and `𝗕𝚺(n + 1)` some parameter-free `𝚺ᴬ_[n + 1]` formula is not
equivalent to any `𝚷ᴬ_[n + 1]` formula with parameters.
- [Kay91, Theorem 9.15, Exercise 9.11] -/
theorem exists_sigma_not_pi_definable :
    ∃ φ : 𝚺ᴬ_[n + 1].Semisentence 1, ¬𝚷ᴬ_[n + 1]-Predicate fun x : M ↦ M ⊧/![x] φ.val := by
  use diagonalSatisfied n
  simpa using not_pi_definable_diagonalSatisfied (M := M)

end

/-- `𝗜𝚺₁` refutes that satisfaction for `𝚺ᴬ₀` formulas is equivalent to a given `𝚺ᴬ₀` formula. -/
theorem provable_not_boundedSatisfied_iff_delta0 (θ : 𝚺ᴬ₀.Semisentence 2) :
    𝗜𝚺₁ ⊢ ∼“∀ e z, !θ.val e z ↔ !boundedSatisfied.sigma.val e z” := by
  apply complete.{0}
  intro M _ _
  apply Semantics.Not.models_not.mpr
  intro h
  have h₁ : ∀ e z : M, M ⊧/![e, z] θ.val ↔ BoundedSatisfied e z := by
    simpa [models_iff] using h
  have h₂ : 𝚺ᴬ₀-Relation (BoundedSatisfied : M → M → Prop) via θ := .mk fun v ↦ by
    rw [← h₁, ← Matrix.fun_eq_vec_two v]
  exact not_delta0_definable_boundedSatisfied h₂.to_definable

/-- In a consistent extension of `𝗜𝚺₁` satisfaction for `𝚺ᴬ₀` formulas is not equivalent to any
`𝚺ᴬ₀` formula.
- [Kay91] -/
lemma unprovable_boundedSatisfied_iff_delta0 {T : ArithmeticTheory} [𝗜𝚺₁ ⪯ T] [Consistent T]
    (θ : 𝚺ᴬ₀.Semisentence 2) :
    T ⊬ “∀ e z, !θ.val e z ↔ !boundedSatisfied.sigma.val e z” := fun h ↦
  Consistent.not_inc inferInstance <| inconsistent_of_provable_of_unprovable h <|
    WeakerThan.pbl <| provable_not_boundedSatisfied_iff_delta0 θ

end FFL.FirstOrder.Arithmetic
