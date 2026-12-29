module

public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-! # The order induction scheme

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.Entailment

def OrderInductionScheme (Γ : ArithmeticSemiformula ℕ 1 → Prop) : Set ArithmeticSentence :=
  { ψ | ∃ φ : ArithmeticSemiformula ℕ 1, Γ φ ∧ ψ = .univCl (orderInd φ) }

/-- Order induction for the prenex `Γᴬ_[n]` formulas over `𝗣𝗔⁻`. -/
abbrev OrderInductionOnPrenexHierarchy (Γ : Polarity) (n : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ OrderInductionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n)

instance (Γ : Polarity) (n : ℕ) : 𝗣𝗔⁻ ⪯ OrderInductionOnPrenexHierarchy Γ n :=
  WeakerThan.ofSubset Set.subset_union_left

instance (Γ : Polarity) (n : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ OrderInductionOnPrenexHierarchy Γ n :=
  WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻) inferInstance

section models

variable {V : Type*} [ORingStructure V]

/-- Order induction for `φ` is the least number principle for `∼φ`. -/
lemma models_orderInd_iff_models_leastNumber (φ : ArithmeticSemiformula ℕ 1) :
    V↓[ℒₒᵣ] ⊧ .univCl (orderInd φ) ↔ V↓[ℒₒᵣ] ⊧ .univCl (leastNumber (∼φ)) := by
  suffices ∀ P : V → Prop, ((∀ x, (∀ y < x, P y) → P x) → ∀ x, P x) ↔
      ((∃ x, ¬P x) → ∃ z, ¬P z ∧ ∀ x < z, P x) by
    simp [models_iff, Semiformula.eval_univCl, orderInd, leastNumber, this]
  grind

lemma models_OrderInductionScheme_iff {C : ArithmeticSemiformula ℕ 1 → Prop} :
    V↓[ℒₒᵣ] ⊧* OrderInductionScheme C ↔ V↓[ℒₒᵣ] ⊧* LeastNumberScheme (C <| ∼·) := by
  simp only [OrderInductionScheme, LeastNumberScheme, Semantics.ModelsSet.setOf_iff]
  constructor
  · rintro h _ ⟨φ, hφ, rfl⟩
    simpa using (models_orderInd_iff_models_leastNumber (∼φ)).mp <| h _ ⟨∼φ, hφ, rfl⟩
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact (models_orderInd_iff_models_leastNumber φ).mpr <| h _ ⟨∼φ, by simpa using hφ, rfl⟩

end models

/-- Order induction for `Γᴬ_[n]` formulas is the least number principle for `Γ.altᴬ_[n]` formulas.
- [HP98] -/
theorem OrderInductionOnPrenexHierarchy_equiv_LeastNumberOnPrenexHierarchy (Γ : Polarity) (n : ℕ) :
    OrderInductionOnPrenexHierarchy Γ n ≊ 𝗟 Γ.alt n := by
  have h : ∀ (V : Type) [ORingStructure V],
      V↓[ℒₒᵣ] ⊧* OrderInductionOnPrenexHierarchy Γ n ↔ V↓[ℒₒᵣ] ⊧* 𝗟 Γ.alt n := by
    intro V _
    simp [Semantics.ModelsSet.union_iff, models_OrderInductionScheme_iff]
  exact equiv_of_models.{0, 0} (fun V _ _ ↦ (h V).mpr inferInstance)
    (fun V _ _ ↦ (h V).mp inferInstance)

/-- Order induction for `Γᴬ_[n]` formulas is equivalent to successor induction, `𝗜𝗡𝗗 Γ' n`.
- [HP98] -/
theorem OrderInductionOnPrenexHierarchy_equiv_InductionOnPrenexHierarchy (Γ Γ' : Polarity) (n : ℕ) :
    OrderInductionOnPrenexHierarchy Γ n ≊ 𝗜𝗡𝗗 Γ' n :=
  (OrderInductionOnPrenexHierarchy_equiv_LeastNumberOnPrenexHierarchy Γ n).trans
    (LeastNumberOnPrenexHierarchy_equiv_InductionOnPrenexHierarchy Γ.alt Γ' n)

end FFL.FirstOrder.Arithmetic
