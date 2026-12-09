module

public import AlphaCentauri.Interpretability.LocallyFinitelySatisfiable
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Q

/-!
# Local finite satisfiability of $\mathsf{R}_0$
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

/--
$\mathsf{R}_0$ is locally finitely satisfiable.
- [Hor11, §3, Proposition 3.2]
- [Hor12, §1]
-/
theorem locallyFinitelySatisfiable : (𝗥₀ : ArithmeticTheory).LocallyFinitelySatisfiable := by
  apply Theory.LocallyFinitelySatisfiable.of_eventually fun N ↦ Fin (N + 1)
  rintro σ ⟨⟩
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
$\mathsf{R}_0$ does not interpret $\mathsf{Q}$.
- [Hor11, §3, Proposition 3.2]
- [Hor12, §1]
-/
theorem notInterprets_Q : 𝗥₀ ⋫ 𝗤 :=
  DirectInterpretation.notInterprets_of_not_hasFiniteModel locallyFinitelySatisfiable
    RobinsonQ.finiteAxiomatizable RobinsonQ.not_hasFiniteModel

end R0

end FFL.FirstOrder.Arithmetic
