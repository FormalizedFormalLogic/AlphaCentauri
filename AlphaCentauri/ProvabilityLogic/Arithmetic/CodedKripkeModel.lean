module

public import AlphaCentauri.FirstOrder.Arithmetic.IOpen.Basic
public import Foundation.FirstOrder.Arithmetic.HFS

/-!
# A Kripke model coded in arithmetic

The disjoint union of all finite transitive models whose relation lowers the index, below a
common root `0`, as `𝚺ᴬ₀`-relations on the codes.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.CodedKripkeModel

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `r` is a transitive relation on indices whose edges `⟪i, j⟫` have `j < i`. -/
structure IsFrame (r : V) : Prop where
  lt {i j : V} : ⟪i, j⟫ ∈ r → j < i
  trans {i j k : V} : ⟪i, j⟫ ∈ r → ⟪j, k⟫ ∈ r → ⟪i, k⟫ ∈ r

lemma isFrame_iff {r : V} :
    IsFrame r ↔ ∀ p ∈ r, π₂ p < π₁ p ∧ ∀ q ∈ r, π₂ p = π₁ q → ⟪π₁ p, π₂ q⟫ ∈ r := by
  constructor
  · rintro ⟨hlt, htr⟩ p hp
    have hp' : ⟪π₁ p, π₂ p⟫ ∈ r := by simpa using hp
    constructor
    · exact hlt hp'
    · intro q hq e
      have hq' : ⟪π₁ q, π₂ q⟫ ∈ r := by simpa using hq
      exact htr hp' (by rw [e]; exact hq')
  · intro h
    constructor
    · intro i j hij
      simpa using (h _ hij).1
    · intro i j k h₁ h₂
      simpa using (h _ h₁).2 _ h₂ (by simp)

/-- A world other than the root is `⟪r, v, i⟫ + 1` for a frame code `r`, a valuation `v` holding
the pairs `⟪i, a⟫` of an index and an atom forced there, and an index `i`. -/
def IsWorld (x : V) : Prop := x ≠ 0 ∧ IsFrame (π³₁ (x - 1))

/-- The root `0` sees every world, and `⟪r, v, i⟫ + 1` sees `⟪r, v, j⟫ + 1` when `⟪i, j⟫` is an
edge of `r`. -/
structure IsAccessible (x y : V) : Prop where
  isWorld : IsWorld y
  frame_eq : x ≠ 0 → π³₁ (x - 1) = π³₁ (y - 1)
  valuation_eq : x ≠ 0 → π³₂ (x - 1) = π³₂ (y - 1)
  index_mem : x ≠ 0 → ⟪π³₃ (x - 1), π³₃ (y - 1)⟫ ∈ π³₁ (x - 1)

/-- The atom `a` holds at the world `⟪r, v, i⟫ + 1` when `⟪i, a⟫ ∈ v`. -/
def IsTrue (x a : V) : Prop := x ≠ 0 ∧ ⟪π³₃ (x - 1), a⟫ ∈ π³₂ (x - 1)

section

variable {x y z : V}

lemma IsWorld.ne_zero (h : IsWorld x) : x ≠ 0 := h.1

lemma IsAccessible.ne_zero (h : IsAccessible x y) : y ≠ 0 := h.isWorld.ne_zero

lemma isAccessible_iff : IsAccessible x y ↔ IsWorld y ∧ (x ≠ 0 →
    π³₁ (x - 1) = π³₁ (y - 1) ∧ π³₂ (x - 1) = π³₂ (y - 1) ∧
      ⟪π³₃ (x - 1), π³₃ (y - 1)⟫ ∈ π³₁ (x - 1)) := by
  constructor
  · rintro ⟨hy, h₁, h₂, h₃⟩
    exact ⟨hy, fun hx ↦ ⟨h₁ hx, h₂ hx, h₃ hx⟩⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun hx ↦ (h hx).1, fun hx ↦ (h hx).2.1, fun hx ↦ (h hx).2.2⟩

@[simp]
lemma isAccessible_zero_iff : IsAccessible 0 y ↔ IsWorld y := by simp [isAccessible_iff]

@[simp]
lemma not_isAccessible_zero : ¬IsAccessible x 0 := by
  intro h
  exact h.ne_zero rfl

lemma IsAccessible.lt (hx : x ≠ 0) (h : IsAccessible x y) : y < x := by
  obtain ⟨⟨hy, hs⟩, h₁, h₂, h₃⟩ := h
  have e₁ := h₁ hx
  have e₂ := h₂ hx
  have hyx := (hs.lt (e₁ ▸ h₃ hx))
  have : y - 1 < x - 1 := by
    rw [← pair_unpair₃ (y - 1), ← pair_unpair₃ (x - 1), e₁, e₂]
    exact pair_lt_pair_right _ (pair_lt_pair_right _ hyx)
  have h := (Arithmetic.tsub_lt_iff_left (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hy))).mp this
  rwa [tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hx))] at h

lemma IsAccessible.irrefl : ¬IsAccessible x x := by
  intro h
  rcases eq_or_ne x 0 with rfl | hx
  · simp at h
  · exact (h.lt hx).false

lemma IsAccessible.trans (h₁ : IsAccessible x y) (h₂ : IsAccessible y z) : IsAccessible x z := by
  constructor
  · exact h₂.isWorld
  · intro hx
    rw [h₁.frame_eq hx, h₂.frame_eq h₁.ne_zero]
  · intro hx
    rw [h₁.valuation_eq hx, h₂.valuation_eq h₁.ne_zero]
  · intro hx
    have h := h₁.index_mem hx
    rw [h₁.frame_eq hx] at h ⊢
    exact h₁.isWorld.2.trans h (h₂.index_mem h₁.ne_zero)

end

section definability

def isFrameDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “r. ∀ p ∈' r, ∃ x <⁺ p, !pi₁Def x p ∧ ∃ y <⁺ p, !pi₂Def y p ∧ y < x ∧
    ∀ q ∈' r, ∃ y' <⁺ q, !pi₁Def y' q ∧ ∃ z <⁺ q, !pi₂Def z q ∧ (y = y' → x ∼[r] z)”

instance isFrame_defined : 𝚺ᴬ₀-Predicate[V] IsFrame via isFrameDef := .mk fun v ↦ by
  simp [isFrameDef, isFrame_iff]

def isWorldDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “w. w ≠ 0 ∧ ∃ w' <⁺ w, !subDef w' w 1 ∧ ∃ r <⁺ w', !pi₁Def r w' ∧ !isFrameDef r”

instance isWorld_defined : 𝚺ᴬ₀-Predicate[V] IsWorld via isWorldDef := .mk fun v ↦ by
  simp [isWorldDef, IsWorld]

def isAccessibleDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “w v. !isWorldDef v ∧ (w ≠ 0 → ∃ w' <⁺ w, !subDef w' w 1 ∧ ∃ v' <⁺ v, !subDef v' v 1 ∧
    ∃ r <⁺ w', !pi₁Def r w' ∧ !pi₁Def r v' ∧ ∃ w'' <⁺ w', !pi₂Def w'' w' ∧
    ∃ v'' <⁺ v', !pi₂Def v'' v' ∧ ∃ u <⁺ w'', !pi₁Def u w'' ∧ !pi₁Def u v'' ∧
    ∃ x <⁺ w'', !pi₂Def x w'' ∧ ∃ y <⁺ v'', !pi₂Def y v'' ∧ x ∼[r] y)”

instance isAccessible_defined : 𝚺ᴬ₀-Relation[V] IsAccessible via isAccessibleDef := .mk fun v ↦ by
  simp [isAccessibleDef, isAccessible_iff]

@[simp, definability]
instance isAccessible_definable (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation[V] IsAccessible :=
  isAccessible_defined.to_definable₀

def isTrueDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “w a. w ≠ 0 ∧ ∃ w' <⁺ w, !subDef w' w 1 ∧ ∃ w'' <⁺ w', !pi₂Def w'' w' ∧
    ∃ u <⁺ w'', !pi₁Def u w'' ∧ ∃ x <⁺ w'', !pi₂Def x w'' ∧ x ∼[u] a”

instance isTrue_defined : 𝚺ᴬ₀-Relation[V] IsTrue via isTrueDef := .mk fun v ↦ by
  simp [isTrueDef, IsTrue]

lemma isAccessible_absolute {x y : ℕ} : IsAccessible x y ↔ IsAccessible (x : V) (y : V) := by
  simpa using Defined.sigmaZero_absolute V isAccessible_defined isAccessible_defined ![x, y]

lemma isTrue_absolute {x a : ℕ} : IsTrue x a ↔ IsTrue (x : V) (a : V) := by
  simpa using Defined.sigmaZero_absolute V isTrue_defined isTrue_defined ![x, a]

end definability

end FFL.FirstOrder.Arithmetic.CodedKripkeModel

end
