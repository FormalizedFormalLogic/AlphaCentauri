module

public import AlphaCentauri.Reflection.Provability.IteratedConsistency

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
axiom not_provable_con_iterCon_of_localReflection_instances [𝗜𝚺₁ ⪯ T] {n : ℕ}
    [Consistent (T.iterCon n)] (φ : Fin n → ArithmeticSentence) :
    T ⊬ ⋀(List.ofFn fun i ↦ T.standardProvability (φ i) 🡒 φ i) 🡒 (T.iterCon n).consistent.val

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
