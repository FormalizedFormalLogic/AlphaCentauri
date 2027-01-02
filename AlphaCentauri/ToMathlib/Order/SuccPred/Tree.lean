module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.SuccPred.Basic

/-!
# Recursion along trees

A finite partial order in which the elements below any element form a chain has a predecessor
function. In a partial order with a predecessor function, everything below `y` is at most the
predecessor of `y`. If the order is well-founded, functions and inverse systems on it are given by
recursion along `x ⋖ y`.
-/

@[expose] public section

open Classical in
/-- A finite partial order in which the elements below any element form a chain has a predecessor
function. -/
noncomputable abbrev PredOrder.ofFiniteTree {P : Type*} [PartialOrder P] [Finite P]
    (h : ∀ {x y z : P}, y ≤ x → z ≤ x → y ≤ z ∨ z ≤ y) : PredOrder P :=
  have h₁ (x : P) (hx : ∃ y, y < x) : ∃ y, y < x ∧ ∀ z, z < x → z ≤ y := by
    obtain ⟨y, hy, hm⟩ := (Set.toFinite {y | y < x}).exists_maximal hx
    exact ⟨y, hy, fun z hz ↦ (h (le_of_lt hz) (le_of_lt hy)).elim id fun h ↦ hm hz h⟩
  { pred x := if hx : ∃ y, y < x then (h₁ x hx).choose else x
    pred_le x := by
      split_ifs with hx
      · exact (h₁ x hx).choose_spec.1.le
      · exact le_rfl
    min_of_le_pred := by
      intro x h₂
      split_ifs at h₂ with hx
      · exact (h₂.not_gt (h₁ x hx).choose_spec.1).elim
      · exact isMin_iff_forall_not_lt.mpr fun y hy ↦ hx ⟨y, hy⟩
    le_pred_of_lt := by
      intro y x hy
      have hx : ∃ y, y < x := ⟨y, hy⟩
      simpa [hx] using (h₁ x hx).choose_spec.2 y hy }

open Classical in
/-- A function on a tree is built up from its value at the root, each value being chosen in
dependence on the value at the predecessor. -/
lemma exists_forall_covBy {P β : Type*} [PartialOrder P] [OrderBot P] [PredOrder P]
    [WellFoundedLT P] {C : P → β → Prop} {R : P → P → β → β → Prop} {b : β} (hb : C ⊥ b)
    (h : ∀ x y, x ⋖ y → ∀ a, C x a → ∃ b, C y b ∧ R x y a b) :
    ∃ g : P → β, g ⊥ = b ∧ (∀ x, C x (g x)) ∧ ∀ x y, x ⋖ y → R x y (g x) (g y) := by
  have h₁ : ∀ x y a, ∃ b, x ⋖ y → C x a → C y b ∧ R x y a b := by
    intro x y a
    by_cases hxy : x ⋖ y ∧ C x a
    · obtain ⟨b, hb⟩ := h x y hxy.1 a hxy.2
      exact ⟨b, fun _ _ ↦ hb⟩
    · exact ⟨a, fun h₁ h₂ ↦ (hxy ⟨h₁, h₂⟩).elim⟩
  choose s hs using h₁
  let F (y : P) (g : ∀ x, x < y → β) : β :=
    if hy : y = ⊥ then b else s (Order.pred y) y <| g (Order.pred y) <|
      Order.pred_lt_of_not_isMin <| isMin_iff_eq_bot.not.mpr hy
  let g := (wellFounded_lt (α := P)).fix F
  have h₂ : g ⊥ = b := by simp [g, F, WellFounded.fix_eq]
  have h₃ : ∀ x y, x ⋖ y → g y = s x y (g x) := by
    intro x y hxy
    obtain rfl : Order.pred y = x := hxy.pred_eq
    simp only [g]
    rw [WellFounded.fix_eq]
    simp [F, hxy.lt.ne_bot]
  have h₄ : ∀ x, C x (g x) := by
    intro x
    induction x using WellFoundedLT.induction with | _ x ih
    by_cases hx : x = ⊥
    · rwa [hx, h₂]
    · have h₅ := Order.pred_covBy_of_not_isMin <| isMin_iff_eq_bot.not.mpr hx
      rw [h₃ _ _ h₅]
      exact (hs _ _ _ h₅ (ih _ h₅.lt)).1
  exact ⟨g, h₂, h₄, fun x y hxy ↦ h₃ x y hxy ▸ (hs _ _ _ hxy (h₄ x)).2⟩

namespace InverseSystem

variable {P : Type*} [PartialOrder P] [PredOrder P] {M : P → Type*}
  (f : ∀ x y, x ⋖ y → M y → M x)

open Classical in
/-- The inverse system with the maps `f x y` for `x ⋖ y`. -/
noncomputable def ofCovBy [WellFoundedLT P] (x y : P) (h : x ≤ y) (a : M y) : M x :=
  if h₁ : x = y then h₁ ▸ a
  else
    have h₂ : x < y := lt_of_le_of_ne h h₁
    have h₃ : Order.pred y ⋖ y := Order.pred_covBy_of_not_isMin h₂.not_isMin
    ofCovBy x (Order.pred y) (Order.le_pred_of_lt h₂) (f _ _ h₃ a)
termination_by (wellFounded_lt (α := P)).wrap y
decreasing_by exact h₃.lt

variable [WellFoundedLT P]

@[simp]
lemma ofCovBy_self (x : P) (a : M x) : ofCovBy f x x le_rfl a = a := by
  rw [ofCovBy]
  simp

lemma ofCovBy_of_covBy {x y z : P} (hxy : x ≤ y) (hyz : y ⋖ z) (a : M z) :
    ofCovBy f x z (hxy.trans hyz.le) a = ofCovBy f x y hxy (f y z hyz a) := by
  obtain rfl : Order.pred z = y := hyz.pred_eq
  rw [ofCovBy]
  simp [(hxy.trans_lt hyz.lt).ne]

lemma ofCovBy_covBy {x y : P} (h : x ⋖ y) (a : M y) : ofCovBy f x y h.le a = f x y h a := by
  rw [ofCovBy_of_covBy f le_rfl h, ofCovBy_self]

instance : InverseSystem (ofCovBy f · · ·) where
  map_self := ofCovBy_self f
  map_map x y z hxy hyz a := by
    induction z using WellFoundedLT.induction with | _ z ih
    rcases hyz.eq_or_lt with rfl | h
    · rw [ofCovBy_self]
    have h₁ : Order.pred z ⋖ z := Order.pred_covBy_of_not_isMin h.not_isMin
    have h₂ := Order.le_pred_of_lt h
    rw [ofCovBy_of_covBy f h₂ h₁, ofCovBy_of_covBy f (hxy.trans h₂) h₁]
    exact ih _ h₁.lt h₂ _

end InverseSystem
