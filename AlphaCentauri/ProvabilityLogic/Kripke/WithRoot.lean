module

public import Foundation.ProvabilityLogic.Kripke.Tail
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Replacing the valuation of the root

Rooted models whose root carries another valuation, and the tails built from them.
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Kripke

open Filter Formula Model Model.World

variable {κ α : Type*} [Nonempty κ]

namespace RootedModel

/-- `M` in which the root carries the valuation `v`. -/
def withRoot (M : RootedModel κ α) (v : α → Prop) : RootedModel κ α where
  Rel' := M.Rel'
  Val' x a := (x = M.root ∧ v a) ∨ (x ≠ M.root ∧ M x a)
  root := M.root
  root_rel := M.root_rel

variable {M : RootedModel κ α} {v w : α → Prop} {A B : Formula α}

namespace withRoot

instance [IsTrans _ M.Rel] : IsTrans _ (M.withRoot v).Rel := inferInstanceAs (IsTrans _ M.Rel)

instance [Std.Irrefl M.Rel] : Std.Irrefl (M.withRoot v).Rel := inferInstanceAs (Std.Irrefl M.Rel)

instance [M.IsGL] : (M.withRoot v).IsGL where
  toIsConverseWellFounded := inferInstanceAs (IsConverseWellFounded _ M.Rel)

instance [M.IsFiniteGL] : (M.withRoot v).IsFiniteGL where
  finite := IsFiniteGL.finite (M := M.toModel)

@[simp] lemma root_eq : (M.withRoot v).root = M.root := rfl

@[simp] lemma val_root {a : α} : (M.withRoot v) (M.withRoot v).root a ↔ v a := by
  simp [withRoot, Val]

@[simp] lemma forces_root_atom {a : α} : (M.withRoot v).root ⊩ #a ↔ v a := val_root

@[simp] lemma eq_self : M.withRoot (M M.root) = M := by
  have : (fun x a ↦ (x = M.root ∧ M M.root a) ∨ (x ≠ M.root ∧ M x a)) = M.Val' := by
    funext x a
    by_cases h : x = M.root
    · simp [h, Val]
    · simp [h, Val]
  exact congrArg (fun V ↦ (⟨⟨M.Rel', V⟩, M.root, M.root_rel⟩ : RootedModel κ α)) this

@[simp] lemma withRoot_withRoot : (M.withRoot v).withRoot w = M.withRoot w := by
  have : (fun x a ↦ (x = M.root ∧ w a) ∨ (x ≠ M.root ∧ (M.withRoot v) x a)) =
      (M.withRoot w).Val' := by
    funext x a
    by_cases h : x = M.root <;> simp [h, Val, withRoot]
  exact congrArg (fun V ↦ (⟨⟨M.Rel', V⟩, M.root, M.root_rel⟩ : RootedModel κ α)) this

variable [IsTrans _ M.Rel] [Std.Irrefl M.Rel]

lemma forces_iff_of_ne_root {x : M.World} (hx : x ≠ M.root) :
    x ⊩[(M.withRoot v).toModel] A ↔ x ⊩[M.toModel] A := by
  induction A generalizing x with
  | atom a =>
    simp [withRoot, Val, hx]
  | falsum => rfl
  | imp A B ihA ihB => exact imp_congr (ihA hx) (ihB hx)
  | box A ih =>
    exact forall_congr' fun y ↦ imp_congr_right fun R ↦ ih <| by
      rintro rfl
      exact not_rel_root R

@[simp] lemma forces_root_box_iff : (M.withRoot v).root ⊩ □A ↔ M.root ⊩ □A :=
  forall_congr' fun y ↦ imp_congr_right fun R ↦ forces_iff_of_ne_root <| by
    rintro rfl
    exact not_rel_root R

end withRoot

/-- With the valuation `v` at the root of `M`, the root forces `B` for every subformula `□B` of `A`
that it forces. -/
def Reflects (M : RootedModel κ α) (v : α → Prop) (A : Formula α) [DecidableEq α] : Prop :=
  ∀ B, □B ∈ A.subfmls → M.root ⊩ □B → (M.withRoot v).root ⊩ B

variable [DecidableEq α]

lemma forces_root_withRoot_iff_of_forall_box [IsTrans _ M.Rel] [Std.Irrefl M.Rel] {κ' : Type*}
    [Nonempty κ'] {N : Model κ' α} {x : N.World}
    (hv : ∀ a ∈ A.atoms, N x a ↔ v a)
    (hb : ∀ B, □B ∈ A.subfmls → (x ⊩ □B ↔ M.root ⊩ □B)) (hB : B ∈ A.subfmls) :
    (M.withRoot v).root ⊩ B ↔ x ⊩ B := by
  induction B with
  | atom a =>
    exact withRoot.val_root.trans (hv a <| atoms_subset_of_mem_subfmls hB (by simp)).symm
  | falsum => rfl
  | imp B C ihB ihC =>
    exact imp_congr (ihB (subfmls_trans hB (by grind))) (ihC (subfmls_trans hB (by grind)))
  | box B => exact withRoot.forces_root_box_iff.trans (hb B hB).symm

/-- The point of the tail with the valuation `V i` forces the same subformulas of `A` as the root
of `M` with this valuation. -/
lemma forces_toFreeTail_iff_of_reflects [IsTrans _ M.Rel] [Std.Irrefl M.Rel] {V : ℕ∞ → α → Prop}
    (h : ∀ n : ℕ, M.Reflects (V n) A) (hB : B ∈ A.subfmls) (i : ℕ∞) :
    Sum.inr i ⊩[((M.withRoot (V 0)).toModel.toFreeTail V).toModel] B ↔
      (M.withRoot (V i)).root ⊩ B := by
  induction B generalizing i with
  | atom a => exact (withRoot.val_root (M := M)).symm
  | falsum => rfl
  | imp B C ihB ihC =>
    exact imp_congr (ihB (subfmls_trans hB (by grind)) i) (ihC (subfmls_trans hB (by grind)) i)
  | box B ih =>
    rw [withRoot.forces_root_box_iff]
    constructor
    · intro hi x Rx
      exact (withRoot.forces_iff_of_ne_root (by rintro rfl; exact not_rel_root Rx)).mp <|
        toFreeTail.forces_inl.mp <| hi (.inl x) trivial
    · rintro hr (x | j) R
      · apply toFreeTail.forces_inl.mpr
        by_cases hx : x = M.root
        · exact hx ▸ h 0 B hB hr
        · exact (withRoot.forces_iff_of_ne_root hx).mpr <| hr x (M.root_rel x hx)
      · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt (toFreeTail.rel_inr_inr.mp R))
        exact (ih (subfmls_trans hB (by grind)) m).mpr <| h m B hB hr

end RootedModel

/-! ### Chains below a point -/

namespace Model.toFreeTail

variable {M : Model κ α} {V : ℕ∞ → α → Prop}

/-- Every large point of the chain forces the same formulas `□B`, `B ∈ X`, as the root. -/
lemma eventually_forces_box_iff [IsTrans _ M.Rel] (X : FormulaFinset α) : ∀ᶠ n : ℕ in atTop,
    ∀ B ∈ X, (Sum.inr (n : ℕ∞) ⊩[(M.toFreeTail V).toModel] □B ↔
      Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] □B) := by
  rw [eventually_all_finset]
  intro B _
  by_cases h : Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] □B
  · exact .of_forall fun n ↦ iff_of_true (forces_box_of_root h _) h
  · obtain ⟨y, Ry, hy⟩ := not_forces_box.mp h
    obtain ⟨k, hk⟩ := eventually_rel Ry
    filter_upwards [eventually_ge_atTop k] with n hn
    exact iff_of_false (fun h' ↦ hy (h' y (hk n hn))) h

end Model.toFreeTail

end FFL.ProvabilityLogic.Kripke

end
