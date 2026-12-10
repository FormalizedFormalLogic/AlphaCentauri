module

public import AlphaCentauri.ToFoundation.FirstOrder.Model.Elementary
public import AlphaCentauri.ToFoundation.FirstOrder.Axiomatizability
public import AlphaCentauri.ToFoundation.FirstOrder.ConstantExtension
public import AlphaCentauri.ToFoundation.FirstOrder.Hierarchy
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness
public import Foundation.Vorspiel.Computability
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.DirectedInverseSystem

/-!
# Definable elements
-/

@[expose] public section

namespace FFL.FirstOrder

open Semiformula Tarski.Structure

universe u v w

variable {L : Language} {ℬ : Bounding L} {M : Type u} {N : Type v} {K : Type w}
  [Tarski.Structure L M] [Tarski.Structure L N] [Tarski.Structure L K] {T : Theory L}

/-! ## Definable elements -/

section

variable {M : Type*} [Tarski.Structure L M]

/-- A formula satisfying `C`, with parameters from `A`, which defines `a` in `M`: `a` is the only
element of `M` satisfying it. -/
structure DefiningFormula (A : Set M) (C : Semiformula L A 1 → Prop) (a : M) where
  formula : Semiformula L A 1
  formula_mem : C formula
  eval_iff : ∀ x : M, formula.Eval ![x] Subtype.val ↔ x = a

/-- The elements of `M` definable over `A` by a formula satisfying `C`.
- [Kay91, §8.1] -/
def definableElementsOver (A : Set M) (C : Semiformula L A 1 → Prop) : Set M :=
  {a | Nonempty (DefiningFormula A C a)}

variable (L) in
/-- The definable closure of `A`: the elements of `M` definable over `A`.
- [Kay91, §8.1] -/
abbrev definableClosure (A : Set M) : Set M :=
  definableElementsOver A (⊤ : Semiformula L A 1 → Prop)

variable (L M) in
/-- The elements of `M` definable without parameters. -/
abbrev definableElements : Set M := definableClosure L (∅ : Set M)

lemma definableElementsOver_mono {A : Set M} {C D : Semiformula L A 1 → Prop}
    (h : ∀ φ, C φ → D φ) : definableElementsOver A C ⊆ definableElementsOver A D := by
  rintro a ⟨φ, hφ, ha⟩
  use φ, h φ hφ, ha

end

section

variable {M : Type} [Tarski.Structure L M]

/-- Over no parameters, a class of formulas closed under renaming the free variables defines the
same elements by formulas as by sentences. -/
lemma mem_definableElementsOver_empty_iff {C : ∀ {ξ : Type}, Semiformula L ξ 1 → Prop}
    (hC : ∀ {ξ ζ : Type} (f : ξ → ζ) {φ : Semiformula L ξ 1}, C φ → C (Rew.rewriteMap f ▹ φ))
    {a : M} : a ∈ definableElementsOver (∅ : Set M) C ↔
      ∃ φ : Semisentence L 1, C φ ∧ ∀ x, M ⊧/![x] φ ↔ x = a := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    use Rew.rewriteMap (fun i ↦ isEmptyElim i) ▹ θ
    and_intros
    · exact hC _ hθ
    · intro x
      rw [← h x, eval_rewriteMap]
      exact iff_of_eq (congrArg (fun f ↦ Eval ![x] f θ) (Subsingleton.elim _ _))
  · rintro ⟨φ, hφ, h⟩
    use Rew.rewriteMap Empty.elim ▹ φ
    · exact hC _ hφ
    · intro x
      rw [← h x, eval_rewriteMap]
      exact iff_of_eq (congrArg (fun f ↦ Eval ![x] f φ) (Subsingleton.elim _ _))

lemma mem_definableElements_iff {a : M} :
    a ∈ definableElements L M ↔ ∃ φ : Semisentence L 1, ∀ x, M ⊧/![x] φ ↔ x = a :=
  (mem_definableElementsOver_empty_iff (C := fun _ ↦ True) fun _ _ h ↦ h).trans (by simp)

end

end FFL.FirstOrder
