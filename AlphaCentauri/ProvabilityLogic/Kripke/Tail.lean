module

public import AlphaCentauri.ProvabilityLogic.Kripke.Basic
public import Foundation.ProvabilityLogic.Kripke.Tail
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Tails of models
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Kripke.Model.toFreeTail

open Filter Model.World

variable {κ α : Type*} [Nonempty κ] {M : Model κ α} {V : ℕ∞ → α → Prop}

lemma eventually_forces_box_iff (A : Formula α) : ∀ᶠ n : ℕ in atTop,
    (Sum.inr (n : ℕ∞) ⊩[(M.toFreeTail V).toModel] □A ↔
      Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] □A) := by
  by_cases h : Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] □A
  · exact .of_forall fun n ↦ iff_of_true (forces_box_of_root h _) h
  · obtain ⟨y, Ry, hy⟩ := not_forces_box.mp h
    filter_upwards [eventually_atTop.mpr <| eventually_rel Ry] with n hn
    exact iff_of_false (fun h ↦ hy <| h y hn) h

lemma forces_axiomT_of_polarized {A : Formula α} {Γ : Polarity}
    (hV : ∃ᶠ n : ℕ in atTop, PolarizedLE Γ (V n) (V ⊤)) (hA : A.Polarized Γ) :
    Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] □A 🡒 A := by
  classical
  intro h
  obtain ⟨n, hn, hb⟩ := (hV.and_eventually <| (eventually_all_finset A.subfmls.prebox).mpr
    fun B _ ↦ eventually_forces_box_iff (M := M) (V := V) B).exists
  exact forces_of_polarized hn (by simpa using hb) hA <| h (.inr n) <| rel_inr_inr.mpr <| by simp

end FFL.ProvabilityLogic.Kripke.Model.toFreeTail
