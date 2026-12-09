module

public import Foundation.FirstOrder.Incompleteness.Definability

/-!
# Robinson's $\mathsf{Q}$

The finiteness and $\Delta_1$ presentation of $\mathsf{Q}$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

@[simp]
lemma RobinsonQ.finite : Set.Finite 𝗤 := by
  apply (Theory.Eq.finite.union (Set.toFinite {“∀ a, a + 1 ≠ 0”, “∀ a b, a + 1 = b + 1 → a = b”,
    “∀ a, a = 0 ∨ ∃ b, a = b + 1”, “∀ a, a + 0 = a”, “∀ a b, a + (b + 1) = (a + b) + 1”,
    “∀ a, a * 0 = 0”, “∀ a b, a * (b + 1) = a * b + a”,
    “∀ a b, a < b ↔ ∃ c, c + (a + 1) = b”})).subset
  rintro _ ⟨⟩ <;> simp [*]

noncomputable instance RobinsonQ.delta1 : 𝗤.Δ₁ := Theory.Δ₁.ofFinite _ RobinsonQ.finite

end FFL.FirstOrder.Arithmetic
