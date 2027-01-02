module

public import Foundation.FirstOrder.Arithmetic.Schemata
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-! # The predecessor axiom of `𝗤`

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

/-- The axiom of `𝗤` that every number other than `0` is a successor. -/
def predecessorAxiom : ArithmeticSentence := “∀ a, a = 0 ∨ ∃ b, a = b + 1”

lemma models_predecessorAxiom_iff {V : Type*} [ORingStructure V] :
    V↓[ℒₒᵣ] ⊧ predecessorAxiom ↔ ∀ a : V, a = 0 ∨ ∃ b, a = b + 1 := by
  simp [models_iff, predecessorAxiom]

private lemma not_forall_ordinal_eq_zero_or_succ :
    ¬∀ a : Ordinal.{0}, a = 0 ∨ ∃ b, a = b + 1 := by
  intro h
  obtain h | ⟨b, h⟩ := h Ordinal.omega0
  · exact Ordinal.omega0_ne_zero h
  · exact Ordinal.isSuccLimit_omega0.succ_ne b h.symm

instance : 𝗘𝗤 ℒₒᵣ ⪯ (𝗤 \ {predecessorAxiom} : ArithmeticTheory) := by
  apply WeakerThan.ofSubset
  intro σ hσ
  refine ⟨.equal σ hσ, ?_⟩
  rintro rfl
  have : Ordinal.{0}↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := inferInstance
  exact not_forall_ordinal_eq_zero_or_succ <|
    models_predecessorAxiom_iff.mp <| models_theory_iff.mp this _ hσ

/-- `𝗤` without the predecessor axiom proves it from induction for all formulas.
- [Kay91] -/
theorem provable_predecessorAxiom_of_induction :
    (𝗤 \ {predecessorAxiom} ∪ InductionScheme ℒₒᵣ (fun _ ↦ True) : ArithmeticTheory) ⊢
      predecessorAxiom := by
  have : 𝗘𝗤 ℒₒᵣ ⪯
      (𝗤 \ {predecessorAxiom} ∪ InductionScheme ℒₒᵣ (fun _ ↦ True) : ArithmeticTheory) :=
    WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ (𝗤 \ {predecessorAxiom} : ArithmeticTheory))
      (WeakerThan.ofSubset Set.subset_union_left)
  apply complete.{0} _ _
  intro V _ hV
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ ↦ True) := models_of_ss hV Set.subset_union_right
  exact models_predecessorAxiom_iff.mpr <| InductionScheme.succ_induction (C := fun _ ↦ True)
    ⟨fun _ ↦ 0, “a. a = 0 ∨ ∃ b, a = b + 1”, trivial, by simp⟩ (by simp) fun x _ ↦ .inr ⟨x, rfl⟩

/-- `𝗤` without the predecessor axiom does not prove it from the least number principle for all
formulas.
- [Kay91] -/
theorem unprovable_predecessorAxiom_of_leastNumber :
    (𝗤 \ {predecessorAxiom} ∪ LeastNumberScheme (fun _ ↦ True) : ArithmeticTheory) ⊬
      predecessorAxiom := by
  -- The model is that of the ordinals, with `a < b` for `∃ c, c + (a + 1) = b`.
  have hwf : WellFounded fun a b : Ordinal.{0} ↦ ∃ c, c + (a + 1) = b := by
    apply Subrelation.wf _ (wellFounded_lt (α := Ordinal.{0}))
    rintro a _ ⟨c, rfl⟩
    simp [← add_assoc]
  let _ : ORingStructure Ordinal.{0} := { lt a b := ∃ c, c + (a + 1) = b }
  have : Ordinal.{0}↓[ℒₒᵣ] ⊧*
      (𝗤 \ {predecessorAxiom} ∪ LeastNumberScheme (fun _ ↦ True) : ArithmeticTheory) := by
    apply Semantics.ModelsSet.union_iff.mpr
    constructor
    · constructor
      rintro σ ⟨h, hσ⟩
      cases h with
      | equal _ h =>
        have : Ordinal.{0}↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := inferInstance
        exact models_theory_iff.mp this _ h
      | zeroOrSucc => exact absurd rfl hσ
      | ltDef =>
        suffices ∀ a b : Ordinal.{0}, a < b ↔ ∃ c, c + (a + 1) = b by simpa
        exact fun _ _ ↦ Iff.rfl
      | mulSucc => simp [mul_add]
      | addSucc => simp [add_assoc]
      | _ => simp
    · apply Semantics.ModelsSet.setOf_iff.mpr
      rintro _ ⟨φ, -, rfl⟩
      suffices ∀ f : ℕ → Ordinal.{0}, (∃ x, φ.Eval ![x] f) →
          ∃ z, φ.Eval ![z] f ∧ ∀ x < z, ¬φ.Eval ![x] f by
        simpa [leastNumber, Matrix.constant_eq_singleton] using this
      intro f h
      exact ⟨_, hwf.min_mem {x | φ.Eval ![x] f} h, fun x hx hφ ↦ hwf.not_lt_min _ hφ hx⟩
  apply unprovable_of_countermodel _ (M := Ordinal.{0})
  exact (models_predecessorAxiom_iff (V := Ordinal.{0})).not.mpr not_forall_ordinal_eq_zero_or_succ

end FFL.FirstOrder.Arithmetic
