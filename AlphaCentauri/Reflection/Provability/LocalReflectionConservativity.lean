module

public import AlphaCentauri.Reflection.Provability.IteratedConsistency

/-!
# Conservativity of local reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

variable {T : ArithmeticTheory} [T.Δ₁]

/-- `T` together with any `n` instances of the local reflection schema of `T` is
$\Pi_1$-conservative over `Tₙ`.
- [AB05, Theorem 29] -/
axiom provable_iterCon_of_provable_localReflection_instances [𝗜𝚺₁ ⪯ T] {n : ℕ}
    (φ : Fin n → ArithmeticSentence) {π : ArithmeticSentence} (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    T ⊢ ⋀(List.ofFn fun i ↦ T.standardProvability (φ i) 🡒 φ i) 🡒 π → T.iterCon n ⊢ π

/-- `T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T` and `⋃ₙ Tₙ` prove the same $\Pi_1$ sentences.
- [AB05, Theorem 30] -/
axiom provable_localReflection_iff_provable_iterCon [𝗜𝚺₁ ⪯ T] {π : ArithmeticSentence}
    (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    T ∪ 𝗥𝗳𝗻[fun _ ↦ True] T ⊢ π ↔ ∃ n, T.iterCon n ⊢ π

end FFL.FirstOrder.Arithmetic
