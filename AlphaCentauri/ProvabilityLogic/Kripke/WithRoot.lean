module

public import AlphaCentauri.ProvabilityLogic.Kripke.Basic
public import Foundation.ProvabilityLogic.Kripke.Rank
public import Foundation.ProvabilityLogic.Kripke.Tail
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Replacing the valuation of the root

Rooted models whose root carries another valuation, and the tails built from them.
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Kripke

open Filter Formula Model Model.World

variable {κ α : Type*} [Nonempty κ]

namespace RootedModel

open Classical in
/-- `M` in which the root carries the valuation `v`. -/
noncomputable def withRoot (M : RootedModel κ α) (v : α → Prop) : RootedModel κ α where
  toModel := M.overwrite (Function.update M.Val' M.root v)
  root := M.root
  root_rel := M.root_rel

variable {M : RootedModel κ α} {v w : α → Prop} {A B : Formula α}

lemma ne_root_of_rel [IsTrans _ M.Rel] [Std.Irrefl M.Rel] {x y : M.World} (R : x ≺ y) :
    y ≠ M.root := by
  rintro rfl
  exact not_rel_root R

@[simp]
lemma withRoot_self : M.withRoot (M M.root) = M := by
  rcases M
  simp [withRoot, overwrite, Val]

namespace withRoot

instance [IsTrans _ M.Rel] : IsTrans _ (M.withRoot v).Rel := inferInstanceAs (IsTrans _ M.Rel)

instance [Std.Irrefl M.Rel] : Std.Irrefl (M.withRoot v).Rel := inferInstanceAs (Std.Irrefl M.Rel)

instance [M.IsGL] : (M.withRoot v).IsGL where
  toIsConverseWellFounded := inferInstanceAs (IsConverseWellFounded _ M.Rel)

@[simp]
lemma val_root : (M.withRoot v) (M.withRoot v).root = v := by simp [withRoot, overwrite, Val]

lemma val_of_ne_root {x : M.World} (hx : x ≠ M.root) : (M.withRoot v) x = M x := by
  simp [withRoot, overwrite, Val, hx]

@[simp]
lemma forces_root_atom {a : α} : (M.withRoot v).root ⊩ #a ↔ v a := iff_of_eq <| congrFun val_root a

@[simp]
lemma forces_root_self : (M.withRoot (M M.root)).root ⊩ A ↔ M.root ⊩ A := by
  rw [withRoot_self]

variable [IsTrans _ M.Rel] [Std.Irrefl M.Rel]

lemma forces_iff_of_ne_root {x : M.World} (hx : x ≠ M.root) :
    x ⊩[(M.withRoot v).toModel] A ↔ x ⊩[M.toModel] A := by
  induction A generalizing x with
  | atom a => exact iff_of_eq <| congrFun (val_of_ne_root hx) a
  | falsum => rfl
  | imp A B ihA ihB => exact imp_congr (ihA hx) (ihB hx)
  | box A ih => exact forall₂_congr fun y R ↦ ih <| ne_root_of_rel R

@[simp]
lemma forces_root_box_iff : (M.withRoot v).root ⊩ □A ↔ M.root ⊩ □A :=
  forall₂_congr fun _ R ↦ forces_iff_of_ne_root <| ne_root_of_rel R

end withRoot

/-- `pointModel v` as a rooted model. -/
abbrev point (v : α → Prop) : RootedModel (Fin 1) α where
  toModel := pointModel v
  root := 0
  root_rel _ h := absurd (Subsingleton.elim _ _) h

@[simp]
lemma withRoot_point : (point w).withRoot v = point v := by
  simp [withRoot, overwrite, point, pointModel, funext_iff]

lemma isReflexiveOf_withRoot_point_iff {Δ : FormulaFinset α} :
    ((point w).withRoot v).root.IsReflexiveOf Δ ↔ ∀ B ∈ Δ, 0 ⊩[pointModel v] B := by
  rw [withRoot_point]
  simp [World.IsReflexiveOf, forces_imp, forces_box]

variable [DecidableEq α]

variable [IsTrans _ M.Rel] [Std.Irrefl M.Rel]

/-- If a point above the root forces no more boxed subformulas of `A` than it, then the root is
reflexive for them once it carries the valuation of this point. -/
lemma isReflexiveOf_withRoot_of_rel {x : M.World} (Rx : M.root ≺ x)
    (ha : ∀ a ∈ A.atoms, v a ↔ M x a) (hb : ∀ B, □B ∈ A.subfmls → x ⊩ □B → M.root ⊩ □B) :
    (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox := by
  intro B hB h
  replace hB := FormulaFinset.mem_prebox.mp hB
  have h₁ : B ∈ A.subfmls := subfmls_trans hB mem_subfmls_box
  have h₂ : (M.withRoot v).root ⊩ B ↔ x ⊩ B := forces_congr_of_atoms_of_box
    (by simpa using fun a h ↦ ha a (atoms_subset_of_mem_subfmls h₁ h))
    fun C h ↦ withRoot.forces_root_box_iff.trans
      ⟨fun h y Ry ↦ h y <| IsTrans.trans _ _ _ Rx Ry, hb C (subfmls_trans h₁ h)⟩
  exact h₂.mpr <| withRoot.forces_root_box_iff.mp h x Rx

/-- If the root of `M.withRoot (V n)` is reflexive for the boxed subformulas of `A` for every
`n : ℕ`, then the point `i` of the chain with the valuations `V` forces the same subformulas of `A`
as the root of `M.withRoot (V i)`. -/
lemma forces_toFreeTail_iff_of_isReflexiveOf {V : ℕ∞ → α → Prop}
    (h : ∀ n : ℕ, (M.withRoot (V n)).root.IsReflexiveOf A.subfmls.prebox) (hB : B ∈ A.subfmls)
    (i : ℕ∞) : Sum.inr i ⊩[((M.withRoot (V 0)).toModel.toFreeTail V).toModel] B ↔
      (M.withRoot (V i)).root ⊩ B := by
  induction B generalizing i with
  | atom a => exact (withRoot.forces_root_atom (M := M)).symm
  | falsum => rfl
  | imp B C ihB ihC => exact imp_congr (ihB (by grind) i) (ihC (by grind) i)
  | box B ih =>
    have h₁ (n : ℕ) (hr : M.root ⊩ □B) : (M.withRoot (V n)).root ⊩ B :=
      h n B (by simpa) <| withRoot.forces_root_box_iff.mpr hr
    rw [withRoot.forces_root_box_iff]
    constructor
    · intro hi x R
      exact (withRoot.forces_iff_of_ne_root <| ne_root_of_rel R).mp <|
        toFreeTail.forces_inl.mp <| hi (.inl x) trivial
    · rintro hr (x | j) R
      · apply toFreeTail.forces_inl.mpr
        by_cases hx : x = M.root
        · exact hx ▸ h₁ 0 hr
        · exact (withRoot.forces_iff_of_ne_root hx).mpr <| hr x (M.root_rel x hx)
      · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt (toFreeTail.rel_inr_inr.mp R))
        exact (ih (subfmls_trans hB mem_subfmls_box) m).mpr <| h₁ m hr

/-- If the root is reflexive for the boxed subformulas of `A` once it carries any of the valuations
`v i`, then it forces `A` as soon as `A` holds at the top of the chains in which the top carries the
valuation of the root and each `v i` occurs infinitely often. -/
lemma forces_root_of_forall_toFreeTail {ι : Type*} [Nonempty ι] [Countable ι] {v : ι → α → Prop}
    (hv : ∀ i, (M.withRoot (v i)).root.IsReflexiveOf A.subfmls.prebox)
    (h : ∀ V : ℕ∞ → α → Prop, V ⊤ = M M.root → (∀ i, ∃ᶠ n : ℕ in atTop, V n = v i) →
      Sum.inr ⊤ ⊩[((M.withRoot (V 0)).toModel.toFreeTail V).toModel] A) : M.root ⊩ A := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let V (i : ℕ∞) : α → Prop := if i = ⊤ then M M.root else v (e i.toNat.unpair.1)
  apply (withRoot.forces_root_self (M := M)).mp
  apply (forces_toFreeTail_iff_of_isReflexiveOf (V := V) (by simp [V, hv]) mem_subfmls_self ⊤).mp
  apply h V rfl
  intro i
  obtain ⟨k, rfl⟩ := he i
  apply frequently_atTop.mpr
  intro n
  exact ⟨k.pair n, k.right_le_pair n, by simp [V]⟩

end RootedModel
end FFL.ProvabilityLogic.Kripke
