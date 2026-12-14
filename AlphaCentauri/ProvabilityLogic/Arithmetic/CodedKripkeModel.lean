module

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

/-- `s = ⟪r, u⟫` codes a transitive relation `r` on indices whose edges `⟪x, y⟫` have `y < x`;
`u` holds the pairs `⟪x, a⟫` of an index and an atom forced there. -/
def IsFrameCode (s : V) : Prop :=
  ∀ p ∈ π₁ s, π₂ p < π₁ p ∧ ∀ q ∈ π₁ s, π₂ p = π₁ q → ⟪π₁ p, π₂ q⟫ ∈ π₁ s

/-- A world other than the root is `⟪s, x⟫ + 1` for a frame code `s` and an index `x`. -/
def IsWorld (w : V) : Prop := w ≠ 0 ∧ IsFrameCode (π₁ (w - 1))

/-- The root `0` sees every world, and `⟪s, x⟫ + 1` sees `⟪s, y⟫ + 1` when `⟪x, y⟫` is an edge
of `s`. -/
def Rel (w v : V) : Prop :=
  IsWorld v ∧ (w = 0 ∨ π₁ (w - 1) = π₁ (v - 1) ∧ ⟪π₂ (w - 1), π₂ (v - 1)⟫ ∈ π₁ (π₁ (w - 1)))

/-- The atom `a` holds at the world `⟪s, x⟫ + 1` when `⟪x, a⟫` is in the valuation of `s`. -/
def ForcesAtom (w a : V) : Prop := w ≠ 0 ∧ ⟪π₂ (w - 1), a⟫ ∈ π₂ (π₁ (w - 1))

section

variable {w v u : V}

lemma IsWorld.ne_zero (h : IsWorld w) : w ≠ 0 := h.1

lemma Rel.isWorld (h : Rel w v) : IsWorld v := h.1

lemma Rel.ne_zero (h : Rel w v) : v ≠ 0 := h.1.1

@[simp]
lemma rel_zero_iff : Rel 0 v ↔ IsWorld v := by simp [Rel]

@[simp]
lemma not_rel_zero : ¬Rel w 0 := by
  intro h
  exact h.ne_zero rfl

lemma Rel.lt (hw : w ≠ 0) (h : Rel w v) : v < w := by
  obtain ⟨⟨hv, hs⟩, rfl | ⟨e, hxy⟩⟩ := h
  · contradiction
  have hyx := (hs _ (e ▸ hxy)).1
  rw [pi₁_pair, pi₂_pair] at hyx
  have : v - 1 < w - 1 := by
    rw [← pair_unpair (v - 1), ← pair_unpair (w - 1), e]
    exact pair_lt_pair_right _ hyx
  have h := (Arithmetic.tsub_lt_iff_left (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hv))).mp this
  rwa [tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hw))] at h

lemma Rel.irrefl (h : Rel w w) : False := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp at h
  · exact (h.lt hw).false

lemma Rel.trans (h₁ : Rel w v) (h₂ : Rel v u) : Rel w u := by
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using h₂.isWorld
  obtain ⟨⟨hv, hs⟩, rfl | ⟨e₁, hwv⟩⟩ := h₁
  · contradiction
  obtain ⟨hu, rfl | ⟨e₂, hvu⟩⟩ := h₂
  · contradiction
  refine ⟨hu, Or.inr ⟨e₁.trans e₂, ?_⟩⟩
  rw [e₁] at hwv ⊢
  have h := (hs _ hwv).2 _ hvu (by rw [pi₂_pair, pi₁_pair])
  rwa [pi₁_pair, pi₂_pair] at h

end

section definability

def isFrameCodeDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “s. ∃ r <⁺ s, !pi₁Def r s ∧ ∀ p ∈' r, ∃ x <⁺ p, !pi₁Def x p ∧ ∃ y <⁺ p, !pi₂Def y p ∧ y < x ∧
    ∀ q ∈' r, ∃ y' <⁺ q, !pi₁Def y' q ∧ ∃ z <⁺ q, !pi₂Def z q ∧ (y = y' → x ∼[r] z)”

instance isFrameCode_defined : 𝚺ᴬ₀-Predicate[V] IsFrameCode via isFrameCodeDef := .mk fun v ↦ by
  simp [isFrameCodeDef, IsFrameCode]

def isWorldDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “w. w ≠ 0 ∧ ∃ w' <⁺ w, !subDef w' w 1 ∧ ∃ s <⁺ w', !pi₁Def s w' ∧ !isFrameCodeDef s”

instance isWorld_defined : 𝚺ᴬ₀-Predicate[V] IsWorld via isWorldDef := .mk fun v ↦ by
  simp [isWorldDef, IsWorld]

def relDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “w v. !isWorldDef v ∧ (w = 0 ∨ ∃ w' <⁺ w, !subDef w' w 1 ∧ ∃ v' <⁺ v, !subDef v' v 1 ∧
    ∃ s <⁺ w', !pi₁Def s w' ∧ !pi₁Def s v' ∧ ∃ x <⁺ w', !pi₂Def x w' ∧ ∃ y <⁺ v', !pi₂Def y v' ∧
    ∃ r <⁺ s, !pi₁Def r s ∧ x ∼[r] y)”

instance rel_defined : 𝚺ᴬ₀-Relation[V] Rel via relDef := .mk fun v ↦ by
  simp [relDef, Rel]

def forcesAtomDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “w a. w ≠ 0 ∧ ∃ w' <⁺ w, !subDef w' w 1 ∧ ∃ s <⁺ w', !pi₁Def s w' ∧ ∃ x <⁺ w', !pi₂Def x w' ∧
    ∃ u <⁺ s, !pi₂Def u s ∧ x ∼[u] a”

instance forcesAtom_defined : 𝚺ᴬ₀-Relation[V] ForcesAtom via forcesAtomDef := .mk fun v ↦ by
  simp [forcesAtomDef, ForcesAtom]

lemma rel_absolute {w v : ℕ} : Rel w v ↔ Rel (w : V) (v : V) := by
  simpa using Defined.sigmaZero_absolute V rel_defined rel_defined ![w, v]

lemma forcesAtom_absolute {w a : ℕ} : ForcesAtom w a ↔ ForcesAtom (w : V) (a : V) := by
  simpa using Defined.sigmaZero_absolute V forcesAtom_defined forcesAtom_defined ![w, a]

end definability

end FFL.FirstOrder.Arithmetic.CodedKripkeModel

end
