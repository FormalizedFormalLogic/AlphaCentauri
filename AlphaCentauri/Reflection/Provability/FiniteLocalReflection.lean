module

public import AlphaCentauri.Reflection.Provability.IteratedConsistency
public import AlphaCentauri.ToFoundation.FirstOrder.Incompleteness.ProvabilityAbstraction.FiniteLocalReflection

/-!
# Finite local reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

variable {T : ArithmeticTheory} [T.Δ₁]

/-- `Con(Tₙ)` is not provable in `T` from any `n` instances of the local reflection schema of `T`,
provided that `Tₙ` is consistent.
- [AB05, Theorem 27] -/
theorem not_provable_con_iterCon_of_localReflection_instances [𝗜𝚺₁ ⪯ T] {n : ℕ}
    [Consistent (T.iterCon n)] (φ : Fin n → ArithmeticSentence) :
    T ⊬ ⋀(List.ofFn fun i ↦ T.standardProvability (φ i) 🡒 φ i) 🡒 (T.iterCon n).consistent.val := by
  intro h
  let R := ⋀(List.ofFn fun i ↦ T.standardProvability.refl (φ i))
  have h₁ :
      T ⊢ (T.iterCon n).consistent.val 🡘 ∼T.standardProvability (T.standardProvability^[n] ⊥) := by
    rw [← Function.iterate_succ_apply' (f := T.standardProvability)]
    exact WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot n)
  have h₂ : T ⊢ T.standardProvability (T.standardProvability^[n] ⊥) 🡒 ∼R := by
    change T ⊢ R 🡒 _ at h
    cl_prover [h, h₁]
  have h₃ : T ⊢ ∼R 🡒 T.standardProvability (∼R) 🡒 T.standardProvability^[n] ⊥ :=
    T.standardProvability.iterate_bot_of_strongly_refuted_localReflection φ
  have h₄ : T ⊢ T.standardProvability (T.standardProvability (T.standardProvability^[n] ⊥)) 🡒
      T.standardProvability (∼R) :=
    WeakerThan.pbl (T.standardProvability.mono h₂)
  have h₅ : T ⊢ T.standardProvability^[n] ⊥ :=
    ProvabilityAbstraction.löb_theorem (𝔅 := T.standardProvability) <|
      mdp₁ (C_trans h₂ h₃) (C_trans (WeakerThan.pbl T.standardProvability.D3) h₄)
  exact (inconsistent_iterCon_of_provable_iterate_standardProvability_bot h₅).not_con inferInstance

/-- `𝗥𝗳𝗻[fun _ ↦ True] T` is not finitely axiomatizable over `T` if every `Tₙ` is consistent.
- [AB05, Theorem 28] -/
axiom not_finiteAxiomatizable_over_localReflection [𝗜𝚺₁ ⪯ T] [∀ n, Consistent (T.iterCon n)] :
    ¬∃ F : Finset ArithmeticSentence, T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T ≊ T ∪ ↑F

/-- `𝗥𝗳𝗻[𝚺 m] T` is not finitely axiomatizable over `T` for `m ≥ 1` if every `Tₙ` is consistent.
- [AB05, Theorem 28] -/
axiom not_finiteAxiomatizable_over_localReflectionOn_Sigma [𝗜𝚺₁ ⪯ T]
    [∀ n, Consistent (T.iterCon n)] {m : ℕ} (hm : 1 ≤ m) :
    ¬∃ F : Finset ArithmeticSentence, T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m] T ≊ T ∪ ↑F

end FFL.FirstOrder.Arithmetic
