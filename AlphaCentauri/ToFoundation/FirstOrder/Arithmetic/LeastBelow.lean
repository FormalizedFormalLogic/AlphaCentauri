module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Definability

/-!
# Bounded minimization

The least number below a bound satisfying a predicate, in models of `𝗜𝚺₁`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {P : V → Prop} {b y y' : V}

/-- `y` is the least `x < b` with `P x`, or `0` when there is none. -/
def IsLeastBelow (P : V → Prop) (b y : V) : Prop :=
  (y < b ∧ P y ∧ ∀ x < y, ¬P x) ∨ (y = 0 ∧ ∀ x < b, ¬P x)

lemma IsLeastBelow.unique (h : IsLeastBelow P b y) (h' : IsLeastBelow P b y') : y = y' := by
  rcases h with ⟨hy, hPy, hmin⟩ | ⟨rfl, hnone⟩ <;>
    rcases h' with ⟨hy', hPy', hmin'⟩ | ⟨rfl, hnone'⟩
  · rcases lt_trichotomy y y' with hlt | heq | hlt
    · exact absurd hPy (hmin' y hlt)
    · exact heq
    · exact absurd hPy' (hmin y' hlt)
  · exact absurd hPy (hnone' y hy)
  · exact absurd hPy' (hnone y' hy')
  · rfl

lemma exists_isLeastBelow (hP : 𝚺ᴬ₁-Predicate P) (b : V) : ∃ y, IsLeastBelow P b y := by
  by_cases h : ∃ x < b, P x
  · obtain ⟨x, hxb, hx⟩ := h
    have hQ : 𝚺ᴬ₁-Predicate fun x : V ↦ x < b ∧ P x := by definability
    obtain ⟨y, ⟨hyb, hy⟩, hmin⟩ := LeastNumberOnHierarchy.least_number 𝚺 1 hQ ⟨hxb, hx⟩
    use y
    left
    use hyb, hy
    intro z hz hPz
    exact hmin z hz ⟨lt_trans hz hyb, hPz⟩
  · use 0
    right
    use rfl
    intro x hx hPx
    exact h ⟨x, hx, hPx⟩

open Classical in
/-- The least `x < b` with `P x`, or `0` when there is none. -/
noncomputable def leastBelow (P : V → Prop) (b : V) : V :=
  if h : ∃ y, IsLeastBelow P b y then h.choose else 0

lemma isLeastBelow_leastBelow (hP : 𝚺ᴬ₁-Predicate P) (b : V) :
    IsLeastBelow P b (leastBelow P b) := by
  unfold leastBelow
  split
  · next h => exact h.choose_spec
  · next h => exact absurd (exists_isLeastBelow hP b) h

lemma leastBelow_eq_iff (hP : 𝚺ᴬ₁-Predicate P) : y = leastBelow P b ↔ IsLeastBelow P b y := by
  constructor
  · rintro rfl
    exact isLeastBelow_leastBelow hP b
  · intro h
    exact h.unique (isLeastBelow_leastBelow hP b)

lemma leastBelow_lt_of_exists (hP : 𝚺ᴬ₁-Predicate P) (h : ∃ x < b, P x) : leastBelow P b < b := by
  rcases isLeastBelow_leastBelow hP b with ⟨hy, -⟩ | ⟨-, hnone⟩
  · exact hy
  · obtain ⟨x, hx, hPx⟩ := h
    exact absurd hPx (hnone x hx)

lemma leastBelow_spec (hP : 𝚺ᴬ₁-Predicate P) (h : ∃ x < b, P x) : P (leastBelow P b) := by
  rcases isLeastBelow_leastBelow hP b with ⟨-, hy, -⟩ | ⟨-, hnone⟩
  · exact hy
  · obtain ⟨x, hx, hPx⟩ := h
    exact absurd hPx (hnone x hx)

instance leastBelow_definable {P : V → V → Prop} [hP : 𝚫ᴬ₁-Relation P] :
    𝚺ᴬ₁-Function₂ (fun a b ↦ leastBelow (P a) b) := by
  apply Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v ↦ IsLeastBelow (P (v 1)) (v 2) (v 0))
  · unfold IsLeastBelow
    definability
  · intro v
    have hPa : 𝚺ᴬ₁-Predicate (P (v 1)) := by definability
    exact leastBelow_eq_iff hPa

end FFL.FirstOrder.Arithmetic
