module

public import Foundation.ProvabilityLogic.Kripke.Cone
public import Foundation.ProvabilityLogic.Kripke.FiniteLineModel
public import Mathlib.Data.Fintype.Order

/-!
# Linear Kripke models

## References

- [VS83]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

/-- The axiom `.3`. -/
abbrev Formula.linearityAxiom {α : Type*} (A B : Formula α) : Formula α :=
  □(⊡A 🡒 B) ⋎ □(⊡B 🡒 A)

namespace Kripke

open Formula Model Model.World

variable {κ α : Type*} [Nonempty κ] {M : Model κ α} {x y : M.World} {A B : Formula α}

namespace Model

/-- Any two worlds accessible from the same world are comparable. Two worlds with no common
predecessor may be incomparable, so that only the cones of `M` are chains. -/
class IsLinear (M : Model κ α) : Prop where
  linear {x y z : M.World} : x ≺ y → x ≺ z → y ≺ z ∨ y = z ∨ z ≺ y

instance {β : Type*} {s : Substitution β α} [M.IsLinear] : (M.subst s).IsLinear where
  linear := IsLinear.linear (M := M)

instance [M.IsLinear] : (M.cone x).IsLinear where
  linear h₁ h₂ := (IsLinear.linear (M := M) h₁ h₂).imp_right (·.imp_left Subtype.ext)

instance {n : ℕ} : (finiteLineModel n α).IsLinear where
  linear _ _ := by grind

/-- The restriction of `M` to a set of worlds. -/
def restrict (M : Model κ α) (C : Set M.World) [Nonempty C] : Model C α where
  Rel' x y := x.val ≺ y.val
  Val' x a := M x.val a

instance {C : Set M.World} [Nonempty C] [M.IsFiniteGL] : (M.restrict C).IsFiniteGL where
  trans _ _ _ h₁ h₂ := IsTrans.trans (r := M.Rel) _ _ _ h₁ h₂
  irrefl x := Std.Irrefl.irrefl (r := M.Rel) x.val
  finite := Subtype.finite

lemma isLinear_restrict {C : Set M.World} [Nonempty C] (hC : IsChain M.Rel C) :
    (M.restrict C).IsLinear where
  linear {_ y z} _ _ := by
    have := @hC y y.prop z z.prop
    grind [restrict]

end Model

namespace Model.World

lemma forces_linearityAxiom [M.IsLinear] : x ⊩ linearityAxiom A B := by
  by_contra h
  obtain ⟨⟨y, Rxy, hy⟩, z, Rxz, hz⟩ : (∃ y, x ≺ y ∧ y ⊮ ⊡A 🡒 B) ∧ ∃ z, x ≺ z ∧ z ⊮ ⊡B 🡒 A := by
    grind
  rcases IsLinear.linear Rxy Rxz with h | rfl | h <;> grind

lemma exists_rel_not_forces_boxdot [IsTrans _ M.Rel] {Δ : FormulaFinset α} (hΔ : Δ.Nonempty)
    (h : ∀ A ∈ Δ, ∀ B ∈ Δ, x ⊩ linearityAxiom A B) (hx : ∀ A ∈ Δ, x ⊮ □A) :
    ∃ y, x ≺ y ∧ ∀ A ∈ Δ, y ⊮ ⊡A := by
  have : Nonempty Δ := hΔ.to_subtype
  have hdir : Directed (· ≤ ·) fun A : Δ ↦ {y | x ≺ y ∧ y ⊩ ⊡A.val} := by
    have hle {A B : Formula α} (h : x ⊩ □(⊡A 🡒 B)) :
        {y | x ≺ y ∧ y ⊩ ⊡A} ⊆ {y | x ≺ y ∧ y ⊩ ⊡B} := by
      rintro y ⟨Rxy, hy⟩
      use Rxy
      apply forces_boxdot.mpr
      use h y Rxy hy
      intro z Ryz
      apply h z (IsTrans.trans _ _ _ Rxy Ryz)
      exact forces_boxdot.mpr ⟨(forces_boxdot.mp hy).2 z Ryz,
        fun w Rzw ↦ (forces_boxdot.mp hy).2 w (IsTrans.trans _ _ _ Ryz Rzw)⟩
    intro A B
    rcases forces_or.mp (h A A.prop B B.prop) with h | h
    · exact ⟨B, hle h, le_rfl⟩
    · exact ⟨A, le_rfl, hle h⟩
  obtain ⟨B, hB⟩ := hdir.finite_le id
  obtain ⟨y, Rxy, hy⟩ := not_forces_box.mp (hx B B.prop)
  exact ⟨y, Rxy, fun A hA hyA ↦ hy (forces_boxdot.mp (hB ⟨A, hA⟩ ⟨Rxy, hyA⟩).2).1⟩

end Model.World

/-- If every demand in `X x` can be met or passed on at a common `y` with `x ≺ y`, then every world
starts a chain in which each demand is met later on. -/
lemma Model.exists_linear_set [M.IsGL] {ι : Type*} {X Y : M.World → Set ι}
    (h : ∀ x, (X x).Nonempty → ∃ y, x ≺ y ∧ X x ⊆ X y ∪ Y y) (x : M.World) :
    ∃ C : Set M.World, x ∈ C ∧ (∀ y ∈ C, y = x ∨ x ≺ y) ∧ IsChain M.Rel C ∧
      ∀ y ∈ C, ∀ i ∈ X y, ∃ z ∈ C, y ≺ z ∧ i ∈ Y z := by
  induction x using WellFounded.induction (IsConverseWellFounded.cwf (rel := M.Rel)) with
  | _ x ih =>
    rcases (X x).eq_empty_or_nonempty with hx | hx
    · exact ⟨{x}, by simp [hx]⟩
    · obtain ⟨y, Rxy, hy⟩ := h x hx
      obtain ⟨C, hyC, hroot, hchain, hC⟩ := ih y Rxy
      have hxC : ∀ z ∈ C, x ≺ z := by
        intro z hz
        rcases hroot z hz with rfl | Ryz
        exacts [Rxy, IsTrans.trans _ _ _ Rxy Ryz]
      use insert x C
      and_intros
      · simp
      · grind
      · exact hchain.insert fun z hz _ ↦ .inl (hxC z hz)
      · rintro z (rfl | hz) i hi
        · rcases hy hi with hi | hi
          · obtain ⟨w, hw, -, hwi⟩ := hC y hyC i hi
            exact ⟨w, by simp [hw], hxC w hw, hwi⟩
          · exact ⟨y, by simp [hyC], Rxy, hi⟩
        · obtain ⟨w, hw, Rzw, hwi⟩ := hC z hz i hi
          exact ⟨w, by simp [hw], Rzw, hwi⟩

lemma RootedModel.rank_injective {M : RootedModel κ α} [Fintype M.World] [M.IsGL] [M.IsLinear] :
    Function.Injective (Model.World.rank (M := M.toModel)) := by
  intro x y h
  by_contra hxy
  have hR : x ≺ y ∨ y ≺ x := by
    rcases eq_or_ne x M.root with rfl | hx
    · exact .inl (M.root_rel y (Ne.symm hxy))
    · rcases eq_or_ne y M.root with rfl | hy
      · exact .inr (M.root_rel x hx)
      · simpa [hxy] using IsLinear.linear (M.root_rel x hx) (M.root_rel y hy)
  rcases hR with R | R <;> exact absurd (rank_lt_of_rel R) (by simp [h])

end Kripke

end FFL.ProvabilityLogic

end
