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

/-- An elementary embedding maps the elements definable without parameters onto those of the
extension. -/
lemma image_definableElements {N : Type*} [Tarski.Structure L N] [Nonempty M] [Nonempty N] [L.Eq]
    [Tarski.Structure.Eq L M] [Tarski.Structure.Eq L N] (e : M ≼ₑ[L] N) :
    e '' definableElements L M = definableElements L N := by
  have : M ≡ₑ[L] N := .of_elementarySubstructure e
  have he (θ : Semisentence L 1) (a : M) : N ⊧/![e a] θ ↔ M ⊧/![a] θ := by
    simpa [eval_emb, Matrix.comp_vecCons'', Matrix.empty_eq] using
      e.isElementary (φ := Rewriting.emb θ) trivial ![a] fun _ ↦ a
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨θ, hθ⟩ := mem_definableElements_iff.mp ha
    have h₁ := (ElementaryEquiv.existsUnique_iff (N := N) θ).mp
      ⟨a, (hθ a).mpr rfl, fun x ↦ (hθ x).mp⟩
    have h₂ := (he θ a).mpr ((hθ a).mpr rfl)
    exact mem_definableElements_iff.mpr ⟨θ, fun x ↦ ⟨(h₁.unique · h₂), (· ▸ h₂)⟩⟩
  · intro hb
    obtain ⟨θ, hθ⟩ := mem_definableElements_iff.mp hb
    obtain ⟨a, ha, h₁⟩ := (ElementaryEquiv.existsUnique_iff (M := M) θ).mpr
      ⟨b, (hθ b).mpr rfl, fun x ↦ (hθ x).mp⟩
    exact ⟨a, mem_definableElements_iff.mpr ⟨θ, fun x ↦ ⟨h₁ x, (· ▸ ha)⟩⟩,
      (hθ _).mp ((he θ a).mpr ha)⟩

end

end FFL.FirstOrder
