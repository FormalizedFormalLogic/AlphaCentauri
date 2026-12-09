module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import Foundation.FirstOrder.Arithmetic.R0.Undecidability
public import AlphaCentauri.ToFoundation.FirstOrder.Axiomatizability
public import AlphaCentauri.ToFoundation.FirstOrder.FiniteModel

/-!
# Robinson's arithmetic $\mathsf{Q}$
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

namespace RobinsonQ

lemma finite : Set.Finite 𝗤 := by
  apply ((Theory.Eq.finite (L := ℒₒᵣ)).union <| Set.toFinite
    {“∀ a, a + 1 ≠ 0”, “∀ a b, a + 1 = b + 1 → a = b”, “∀ a, a = 0 ∨ ∃ b, a = b + 1”,
      “∀ a, a + 0 = a”, “∀ a b, a + (b + 1) = (a + b) + 1”, “∀ a, a * 0 = 0”,
      “∀ a b, a * (b + 1) = a * b + a”, “∀ a b, a < b ↔ ∃ c, c + (a + 1) = b”}).subset
  rintro σ ⟨⟩ <;> simp [*]

lemma finiteAxiomatizable : FiniteAxiomatizable 𝗤 := .of_finite finite

noncomputable instance delta1 : 𝗤.Δ₁ := Theory.Δ₁.ofFinite _ finite

lemma infinite_of_models (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗤] : Infinite V :=
  .of_injective (ORingStructure.numeral : ℕ → V) fun _ _ ↦ numeral_inj_iff.mp

/--
$\mathsf{Q}$ has no finite models.
- [Hor11, §3, Proposition 3.2]
-/
lemma not_hasFiniteModel : ¬(𝗤 : ArithmeticTheory).HasFiniteModel := by
  intro h
  obtain ⟨V, _, _, _, _, hV⟩ := h.exists_eq
  apply not_injective_infinite_finite fun n : ℕ ↦ (Semiterm.Operator.numeral ℒₒᵣ n).val (M := V) ![]
  intro n m hnm
  by_contra h
  have : 𝗤 ⊢ “↑n ≠ ↑m” := complete.{0} _ _ fun _ _ _ ↦ by simp [models_iff, h]
  simpa [models_iff, hnm] using models_of_provable hV this

end RobinsonQ

/--
$\mathsf{Q}$ is essentially undecidable.
- [Sve08, §2]
-/
instance : Entailment.EssentiallyUndecidable 𝗤 fun _ ↦ True := .of_weakerThan 𝗥₀ 𝗤

end FFL.FirstOrder.Arithmetic
