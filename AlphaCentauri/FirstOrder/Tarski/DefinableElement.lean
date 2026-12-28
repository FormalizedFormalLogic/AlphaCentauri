module

public import AlphaCentauri.FirstOrder.Tarski.Elementary
public import AlphaCentauri.FirstOrder.Axiomatizability
public import AlphaCentauri.FirstOrder.ConstantExtension
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Hierarchy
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

/-- For a class `C` of formulas closed under rewriting, conjunction and `∃¹`, an element defined
uniquely by a formula of `C` from elements definable by formulas of `C` is itself so definable. -/
lemma mem_definableElementsOver_of_unique {A : Set M} {C : ∀ {n : ℕ}, Semiformula L A n → Prop}
    (hrew : ∀ {n m : ℕ} (ω : Rew L A n A m) {φ : Semiformula L A n}, C φ → C (ω ▹ φ))
    (hand : ∀ {n : ℕ} {φ ψ : Semiformula L A n}, C φ → C ψ → C (φ ⋏ ψ))
    (hexs : ∀ {n : ℕ} {φ : Semiformula L A (n + 1)}, C φ → C (∃¹ φ))
    {n : ℕ} {φ : Semiformula L A (n + 1)} (hφ : C φ) {v : Fin n → M}
    (hv : ∀ i, v i ∈ definableElementsOver A C) {a : M}
    (ha : ∀ x, φ.Eval (x :> v) Subtype.val ↔ x = a) : a ∈ definableElementsOver A C := by
  induction n with
  | zero => exact ⟨⟨φ, hφ, by simpa [Matrix.empty_eq] using ha⟩⟩
  | succ n ih =>
    obtain ⟨θ, hθ, h₀⟩ := hv 0
    apply ih (φ := ∃¹ (θ ⇜ ![#0] ⋏ φ ⇜ (#1 :> #0 :> fun i ↦ #i.succ.succ))) (v := Fin.tail v)
      (hexs <| hand (hrew _ hθ) (hrew _ hφ)) fun i ↦ hv i.succ
    intro x
    have hw : Semiterm.val (v 0 :> x :> Fin.tail v) Subtype.val ∘
        (#1 :> #0 :> fun i ↦ #i.succ.succ : Fin (n + 2) → Semiterm L A (n + 2)) = x :> v := by
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => cases i using Fin.cases <;> simp [Fin.tail]
    simp [← ha x, h₀, hw, -Matrix.comp_vecCons'']

end

section

variable {M : Type*} [Tarski.Structure L M]

/-- Over no parameters, formulas satisfying `C` define the same elements as sentences satisfying
`D`, if `C` and `D` correspond to each other under renaming the free variables. -/
lemma mem_definableElementsOver_empty_iff {C : Semiformula L (∅ : Set M) 1 → Prop}
    {D : Semisentence L 1 → Prop} (hC : ∀ φ f, C φ → D (Rew.rewriteMap f ▹ φ))
    (hD : ∀ φ f, D φ → C (Rew.rewriteMap f ▹ φ)) {a : M} :
    a ∈ definableElementsOver ∅ C ↔ ∃ φ, D φ ∧ ∀ x, M ⊧/![x] φ ↔ x = a := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    use Rew.rewriteMap isEmptyElim ▹ θ
    and_intros
    · exact hC _ _ hθ
    · intro x
      rw [← h x, eval_rewriteMap]
      exact iff_of_eq (congrArg (fun f ↦ Eval ![x] f θ) (Subsingleton.elim _ _))
  · rintro ⟨φ, hφ, h⟩
    use Rew.rewriteMap Empty.elim ▹ φ
    · exact hD _ _ hφ
    · intro x
      rw [← h x, eval_rewriteMap]
      exact iff_of_eq (congrArg (fun f ↦ Eval ![x] f φ) (Subsingleton.elim _ _))

lemma mem_definableElements_iff {a : M} :
    a ∈ definableElements L M ↔ ∃ φ : Semisentence L 1, ∀ x, M ⊧/![x] φ ↔ x = a :=
  (mem_definableElementsOver_empty_iff (D := fun _ ↦ True) (by simp) (by simp)).trans (by simp)

end

end FFL.FirstOrder
