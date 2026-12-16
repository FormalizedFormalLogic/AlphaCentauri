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

/-- A world other than the root is `⟪r, u, i⟫ + 1` for a frame code `r`, a valuation `u` holding
the pairs `⟪i, a⟫` of an index and an atom forced there, and an index `i`. -/
def IsWorld (w : V) : Prop := w ≠ 0 ∧ IsFrame (π³₁ (w - 1))

/-- The root `0` sees every world, and `⟪r, u, i⟫ + 1` sees `⟪r, u, j⟫ + 1` when `⟪i, j⟫` is an
edge of `r`. -/
structure IsAccessible (w v : V) : Prop where
  isWorld : IsWorld v
  frame_eq : w ≠ 0 → π³₁ (w - 1) = π³₁ (v - 1)
  valuation_eq : w ≠ 0 → π³₂ (w - 1) = π³₂ (v - 1)
  index_mem : w ≠ 0 → ⟪π³₃ (w - 1), π³₃ (v - 1)⟫ ∈ π³₁ (w - 1)

/-- The atom `a` holds at the world `⟪r, u, i⟫ + 1` when `⟪i, a⟫ ∈ u`. -/
def IsTrue (w a : V) : Prop := w ≠ 0 ∧ ⟪π³₃ (w - 1), a⟫ ∈ π³₂ (w - 1)

section

variable {w v u : V}

lemma IsWorld.ne_zero (h : IsWorld w) : w ≠ 0 := h.1

lemma IsAccessible.ne_zero (h : IsAccessible w v) : v ≠ 0 := h.isWorld.ne_zero

lemma isAccessible_iff : IsAccessible w v ↔ IsWorld v ∧ (w ≠ 0 →
    π³₁ (w - 1) = π³₁ (v - 1) ∧ π³₂ (w - 1) = π³₂ (v - 1) ∧
      ⟪π³₃ (w - 1), π³₃ (v - 1)⟫ ∈ π³₁ (w - 1)) := by
  constructor
  · rintro ⟨hv, h₁, h₂, h₃⟩
    exact ⟨hv, fun hw ↦ ⟨h₁ hw, h₂ hw, h₃ hw⟩⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun hw ↦ (h hw).1, fun hw ↦ (h hw).2.1, fun hw ↦ (h hw).2.2⟩

@[simp]
lemma isAccessible_zero_iff : IsAccessible 0 v ↔ IsWorld v := by simp [isAccessible_iff]

@[simp]
lemma not_isAccessible_zero : ¬IsAccessible w 0 := by
  intro h
  exact h.ne_zero rfl

lemma IsAccessible.lt (hw : w ≠ 0) (h : IsAccessible w v) : v < w := by
  obtain ⟨⟨hv, hs⟩, h₁, h₂, h₃⟩ := h
  have e₁ := h₁ hw
  have e₂ := h₂ hw
  have hyx := (hs.lt (e₁ ▸ h₃ hw))
  have : v - 1 < w - 1 := by
    rw [← pair_unpair₃ (v - 1), ← pair_unpair₃ (w - 1), e₁, e₂]
    exact pair_lt_pair_right _ (pair_lt_pair_right _ hyx)
  have h := (Arithmetic.tsub_lt_iff_left (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hv))).mp this
  rwa [tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hw))] at h

lemma IsAccessible.irrefl : ¬IsAccessible w w := by
  intro h
  rcases eq_or_ne w 0 with rfl | hw
  · simp at h
  · exact (h.lt hw).false

lemma IsAccessible.trans (h₁ : IsAccessible w v) (h₂ : IsAccessible v u) : IsAccessible w u := by
  constructor
  · exact h₂.isWorld
  · intro hw
    rw [h₁.frame_eq hw, h₂.frame_eq h₁.ne_zero]
  · intro hw
    rw [h₁.valuation_eq hw, h₂.valuation_eq h₁.ne_zero]
  · intro hw
    have h := h₁.index_mem hw
    rw [h₁.frame_eq hw] at h ⊢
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

lemma isAccessible_absolute {w v : ℕ} : IsAccessible w v ↔ IsAccessible (w : V) (v : V) := by
  simpa using Defined.sigmaZero_absolute V isAccessible_defined isAccessible_defined ![w, v]

lemma isTrue_absolute {w a : ℕ} : IsTrue w a ↔ IsTrue (w : V) (a : V) := by
  simpa using Defined.sigmaZero_absolute V isTrue_defined isTrue_defined ![w, a]

end definability

end FFL.FirstOrder.Arithmetic.CodedKripkeModel

end
