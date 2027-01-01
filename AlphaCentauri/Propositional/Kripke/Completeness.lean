module

public import AlphaCentauri.Propositional.Entailment.PrimeSet
public import AlphaCentauri.Propositional.Kripke.Basic

/-!
# Kripke completeness of intuitionistic propositional logic

The canonical model of the prime sets of subformulas of a formula, and the finite model property.
-/

@[expose] public section

namespace FFL.Propositional

open FFL.Entailment
open Kripke Kripke.Model Kripke.Model.World

namespace Kripke

variable {α : Type*} [DecidableEq α] {A B : Formula α}

/-- The model of the prime sets of subformulas of `A`, ordered by inclusion. -/
def canonicalModel (A : Formula α) : Model (PrimeSet (𝐈𝐧𝐭 : Logic α) A.subformulas) α where
  Rel' x y := x.formulas ⊆ y.formulas
  Val' x a := #a ∈ x.formulas
  rel_refl _ := subset_rfl
  rel_trans := Finset.Subset.trans
  val_persistent h ha := h ha

namespace canonicalModel

instance : Std.Antisymm (canonicalModel A).Rel :=
  ⟨fun _ _ Rxy Ryx ↦ PrimeSet.formulas_injective (Rxy.antisymm Ryx)⟩

@[grind =]
lemma rel_iff {x y : (canonicalModel A).World} : x ≼ y ↔ x.formulas ⊆ y.formulas := Iff.rfl

@[grind =]
lemma truthlemma {x : (canonicalModel A).World} (hB : B ∈ A.subformulas) :
    x ⊩ B ↔ B ∈ x.formulas := by
  induction B generalizing x with
  | atom a => rfl
  | falsum => exact iff_of_false id PrimeSet.bot_notMem
  | and B C ihB ihC =>
    obtain ⟨hB', hC'⟩ := Formula.subformulas.mem_and hB
    rw [forces_and, ihB hB', ihC hC', ← PrimeSet.and_mem_iff hB hB' hC']
  | or B C ihB ihC =>
    obtain ⟨hB', hC'⟩ := Formula.subformulas.mem_or hB
    rw [forces_or, ihB hB', ihC hC', ← PrimeSet.or_mem_iff hB hB' hC']
  | imp B C ihB ihC =>
    obtain ⟨hB', hC'⟩ := Formula.subformulas.mem_imp hB
    apply Iff.trans _ (PrimeSet.imp_mem_iff Formula.subformulas.mem_or hB hB' hC').symm
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr (ihB hB') (ihC hC')

end canonicalModel

end Kripke

namespace Logic.Int

universe u

variable {α : Type u} {A : Formula α}

/-- Intuitionistic propositional logic is complete for Kripke models, already for those on finite
partial orders. -/
theorem provability_TFAE : [
    𝐈𝐧𝐭 ⊢ A,
    ∀ {κ : Type u} (M : Kripke.Model κ α), M ⊧ A,
    ∀ {κ : Type u} (M : Kripke.Model κ α), [Finite M.World] → [Std.Antisymm M.Rel] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 2 := fun h _ M ↦ kripke_sound M h
  tfae_have 2 → 3 := fun h _ M _ _ ↦ h M
  tfae_have 3 → 1 := by
    classical
    intro h
    by_contra hA
    obtain ⟨x, hx⟩ := PrimeSet.exists_notMem Formula.subformulas.mem_or hA
    exact hx <| (canonicalModel.truthlemma Formula.subformulas.mem_self).mp <|
      h (canonicalModel A) x
  tfae_finish

theorem provable_iff_forall_kripke :
    𝐈𝐧𝐭 ⊢ A ↔ ∀ {κ : Type u} (M : Kripke.Model κ α), M ⊧ A :=
  provability_TFAE.out 1 2

theorem provable_iff_forall_finite_kripke :
    𝐈𝐧𝐭 ⊢ A ↔
      ∀ {κ : Type u} (M : Kripke.Model κ α), [Finite M.World] → [Std.Antisymm M.Rel] → M ⊧ A :=
  provability_TFAE.out 1 3

end Logic.Int

end FFL.Propositional

end
