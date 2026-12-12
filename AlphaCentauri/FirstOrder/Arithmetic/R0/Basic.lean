module

public import Foundation.FirstOrder.Arithmetic.R0.Basic
public import AlphaCentauri.FirstOrder.LK.Interpretation.LocallyFinitelySatisfiable
/-!
# `𝗥₀`: finite models and finite axiomatizability
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

namespace R0

private lemma val_numeral {N : ℕ} :
    (n : ℕ) → (ORingStructure.numeral n : Fin (N + 1)).val = n % (N + 1)
  | 0 => by simp [ORingStructure.numeral]
  | 1 => by simp [ORingStructure.numeral]
  | n + 2 => by
    rw [ORingStructure.numeral, Fin.val_add, val_numeral (n + 1), Fin.val_one', ← Nat.add_mod]

lemma eventually_models {σ : ArithmeticSentence} (hσ : σ ∈ 𝗥₀) :
    ∀ᶠ N in Filter.atTop, (Fin (N + 1))↓[ℒₒᵣ] ⊧ σ := by
  cases hσ
  case equal h =>
    exact .of_forall fun N ↦ Theory.models (Fin (N + 1)) (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) h
  case Ω₁ n m =>
    apply Filter.Eventually.of_forall
    intro N
    simp [models_iff, Fin.ext_iff, Fin.val_add, val_numeral, Nat.add_mod]
  case Ω₂ n m =>
    apply Filter.Eventually.of_forall
    intro N
    simp [models_iff, Fin.ext_iff, Fin.val_mul, val_numeral, Nat.mul_mod]
  case Ω₃ n =>
    filter_upwards [Filter.eventually_ge_atTop n] with N hN
    suffices ∀ x : Fin (N + 1), ↑x < n ↔ ∃ i < n, ↑x = i % (N + 1) by
      simpa [models_iff, Fin.ext_iff, Fin.lt_def, val_numeral,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hN)]
    intro x
    constructor
    · intro hx
      use x
      simp [hx, Nat.mod_eq_of_lt x.isLt]
    · rintro ⟨i, hi, hx⟩
      rw [hx, Nat.mod_eq_of_lt (by omega)]
      exact hi

/--
`𝗥₀` is locally finitely satisfiable.
-/
theorem locallyFinitelySatisfiable : (𝗥₀ : ArithmeticTheory).LocallyFinitelySatisfiable :=
  Theory.LocallyFinitelySatisfiable.of_eventually (fun N ↦ Fin (N + 1)) fun _ hσ ↦
    eventually_models hσ

lemma provable_numeral_ne {n m : ℕ} (h : n ≠ m) : 𝗥₀ ⊢ “↑n ≠ ↑m” :=
  complete.{0} _ _ fun W _ _ ↦ by simpa [models_iff] using numeral_ne_numeral_of_ne (M := W) h

lemma not_hasFiniteModel : ¬(𝗥₀ : ArithmeticTheory).HasFiniteModel := by
  intro h
  obtain ⟨V, _, _, _, _, hV⟩ := h.exists_eq
  apply not_injective_infinite_finite fun n : ℕ ↦ (Semiterm.Operator.numeral ℒₒᵣ n).val (M := V) ![]
  intro n m hnm
  by_contra h
  simpa [models_iff, hnm] using models_of_provable hV (provable_numeral_ne h)

theorem not_finiteAxiomatizable : ¬FiniteAxiomatizable (𝗥₀ : ArithmeticTheory) :=
  locallyFinitelySatisfiable.not_finiteAxiomatizable not_hasFiniteModel

end R0

end FFL.FirstOrder.Arithmetic
