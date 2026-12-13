module

public import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Induction schemata of arithmetic
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V]

namespace InductionScheme

variable {C : ArithmeticSemiformula ℕ 1 → Prop} [V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ C]

/-- Stopgap form of `InductionScheme.succ_induction` usable with `induction`, until it is
restated in Foundation. -/
@[elab_as_elim]
lemma succ_induction' {motive : V → Prop}
    (definable : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 1, C φ ∧
      ∀ x, motive x ↔ φ.Eval ![x] e)
    (zero : motive 0) (succ : ∀ x, motive x → motive (x + 1)) (x : V) : motive x :=
  succ_induction definable zero succ x

end InductionScheme

namespace InductionOnHierarchy

section

variable (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s]

/-- Stopgap form of `InductionOnHierarchy.succ_induction` usable with `induction`, until it is
restated in Foundation. -/
@[elab_as_elim]
lemma succ_induction' {motive : V → Prop} (definable : Γᴬ_[s]-Predicate motive)
    (zero : motive 0) (succ : ∀ x, motive x → motive (x + 1)) (x : V) : motive x :=
  succ_induction Γ s definable zero succ x

end

section

variable (Γ : SigmaPiDelta) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚺 s]

/-- Stopgap form of `InductionOnHierarchy.succ_induction_sigma` usable with `induction`, until it
is restated in Foundation. -/
@[elab_as_elim]
lemma succ_induction_sigma' {motive : V → Prop} (definable : Γᴬ_[s]-Predicate motive)
    (zero : motive 0) (succ : ∀ x, motive x → motive (x + 1)) (x : V) : motive x :=
  succ_induction_sigma Γ s definable zero succ x

/-- Stopgap form of `InductionOnHierarchy.order_induction_sigma` usable with `induction`, until it
is restated in Foundation. -/
@[elab_as_elim]
lemma order_induction_sigma' {motive : V → Prop} (definable : Γᴬ_[s]-Predicate motive)
    (ind : ∀ x, (∀ y < x, motive y) → motive x) (x : V) : motive x :=
  order_induction_sigma Γ s definable ind x

end

end InductionOnHierarchy

/-- Stopgap form of `ISigma1.order_induction` usable with `induction`, until it is restated in
Foundation. -/
@[elab_as_elim]
lemma ISigma1.order_induction' [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] (Γ : SigmaPiDelta) {motive : V → Prop}
    (definable : Γᴬ_[1]-Predicate motive) (ind : ∀ x, (∀ y < x, motive y) → motive x) (x : V) :
    motive x :=
  ISigma1.order_induction Γ definable ind x

notation "𝗜𝚺₂" => ISigma 2
notation "𝗜𝚷₂" => IPi 2
notation "𝗕𝚺₂" => BSigma 2
notation "𝗟𝚺₁" => LSigma 1

end FFL.FirstOrder.Arithmetic
