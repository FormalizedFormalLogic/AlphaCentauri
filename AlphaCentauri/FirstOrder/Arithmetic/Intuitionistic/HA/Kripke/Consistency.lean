module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DepthNegativeTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Kripke.DefinableTree
public import AlphaCentauri.FirstOrder.Incompleteness.Interpretability

/-!
# Kripke models of `𝗛𝗔` on finite trees from consistency statements

Theories on a finite rooted tree, each of which proves the consistency of its immediate successors
for derivations of every standard complexity, have models that are the structures of the worlds of a
Kripke model of `𝗛𝗔`.

- [AM18]
- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping Kripke.Structure
open FFL.Entailment
open scoped FFL.FirstOrder.KripkeStructure

universe u

variable {P : Type*} [PartialOrder P] [OrderBot P] [PredOrder P] [Finite P]

/-- Let `P` be a finite rooted tree and `T x` r.e. extensions of `𝗣𝗔` such that, for every immediate
successor `y` of `x` and every number `n`, `T x` proves that `T y` is not refuted by a derivation in
which every formula has complexity at most `n`. Every model `M` of the theory at the root is, up to
isomorphism, the structure at the root of a Kripke model of `𝗛𝗔` on `P` whose structure at `x` is a
model of `T x`.

- [AM18]
- [Tro73] -/
theorem HeytingArithmetic.exists_models_of_provable_not_boundedProvable {T : P → ArithmeticTheory}
    [∀ x, (T x).Presentation 𝚺 1] [∀ x, 𝗣𝗔 ⪯ T x]
    (hT : ∀ x y, x ⋖ y → ∀ n : ℕ,
      T x ⊢ ∼((boundedProvable (T y)).val ⇜ ![↑n, ⌜(⊥ : ArithmeticSentence)⌝]))
    (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T ⊥] :
    ∃ (N : P → Type u) (_ : ∀ x, ORingStructure (N x)) (e : ∀ x y, x ≤ y → N x →ₛ[ℒₒᵣ] N y)
      (_ : DirectedSystem N (e · · ·)), Nonempty (M ≃ₛ[ℒₒᵣ] N ⊥) ∧
        (∀ x, (N x)↓[ℒₒᵣ] ⊧* T x) ∧ ofDirectedSystem e ⊧* 𝗛𝗔 := by
  apply exists_models_of_interpretable
  intro x y hxy
  have : 𝗘𝗤 ℒₒᵣ ⪯ T y := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔).trans inferInstance
  exact interpretable_of_forall_provable_not_boundedProvable (hT x y hxy)

/-- Let `P` be a finite rooted tree and `θ x` sentences such that, for every immediate successor `y`
of `x` and every number `n`, `𝗣𝗔` with the axiom `θ x` proves that `∼(θ y)ⁱ` has no derivation from
the axioms of `𝗛𝗔` in which every formula has depth at most `n`. Every model `M` of `𝗣𝗔` and `θ ⊥`
is, up to isomorphism, the structure at the root of a Kripke model of `𝗛𝗔` on `P` whose structure at
`x` is a model of `𝗣𝗔` and `θ x`.

- [AM18]
- [Tro73] -/
theorem HeytingArithmetic.exists_models_of_provable_not_depthDerivableᵢ {θ : P → ArithmeticSentence}
    (hθ : ∀ x y, x ⋖ y → ∀ n : ℕ,
      insert (θ x) 𝗣𝗔 ⊢ ∼(depthDerivableᵢ.val ⇜ ![↑n, ‘0’, ⌜∼(θ y)ⁱ⌝]))
    (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* insert (θ ⊥) 𝗣𝗔] :
    ∃ (N : P → Type u) (_ : ∀ x, ORingStructure (N x)) (e : ∀ x y, x ≤ y → N x →ₛ[ℒₒᵣ] N y)
      (_ : DirectedSystem N (e · · ·)), Nonempty (M ≃ₛ[ℒₒᵣ] N ⊥) ∧
        (∀ x, (N x)↓[ℒₒᵣ] ⊧* insert (θ x) 𝗣𝗔) ∧ ofDirectedSystem e ⊧* 𝗛𝗔 := by
  have (x : P) : 𝗣𝗔 ⪯ insert (θ x) 𝗣𝗔 := WeakerThan.ofSubset (Set.subset_insert _ _)
  apply exists_models_of_provable_not_boundedProvable (T := fun x ↦ insert (θ x) 𝗣𝗔)
  intro x y hxy n
  obtain ⟨k, hk⟩ := exists_forall_depthDerivableᵢ_neg_of_boundedProvable_insert.{0} (θ y)
  have : 𝗜𝚺₁ ⪯ insert (θ x) 𝗣𝗔 := (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔).trans inferInstance
  apply complete (insert (θ x) 𝗣𝗔) _
  intro (V : Type) _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ (insert (θ x) 𝗣𝗔) inferInstance
  have h₁ : ¬DepthDerivableᵢ (3 * (n : V) + k) ∅ ⌜∼(θ y)ⁱ⌝ := by
    simpa [models_iff, Semiformula.eval_substs, Matrix.comp_vecCons', emptyset_def,
      Matrix.constant_eq_singleton] using
      models_of_provable (M := V) inferInstance (hθ x y hxy (3 * n + k))
  simpa [models_iff, Semiformula.eval_substs, Matrix.comp_vecCons', Matrix.constant_eq_singleton,
    Sentence.quote_falsum] using mt (hk V n) h₁

end FFL.FirstOrder.Arithmetic
