module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Realizability.Soundness

/-!
# Kleene realizability for `𝗛𝗔`

- [TvD88]
-/

@[expose] public section

namespace FFL.FirstOrder

open Arithmetic

/-- `x 𝐫 φ`, where `x` is the variable `#0`: the number `x` realizes `φ`.

- [TvD88] -/
noncomputable abbrev Semiformulaᵢ.kleeneRealizer {ξ : Type*} {n : ℕ} (φ : Semiformulaᵢ ℒₒᵣ ξ n) :
    Semiformulaᵢ ℒₒᵣ ξ (n + 1) := φ.realizer false

namespace Arithmetic.HeytingArithmetic

variable {Γ : ArithmeticTheoryᵢ} (hΓ : ∀ τ ∈ Γ, ∃ n : ℕ, 𝗛𝗔 ⊢ τ.kleeneRealizer/[↑n])

include hΓ

/-- Soundness of Kleene realizability for `𝗛𝗔` together with realized sentences.

- [TvD88] -/
theorem exists_provable_kleeneRealizer {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ∪ Γ ⊢ σ) :
    ∃ n : ℕ, 𝗛𝗔 ⊢ σ.kleeneRealizer/[↑n] :=
  exists_provable_realizer hΓ h

/-- `𝗛𝗔` together with realized sentences is consistent.

- [TvD88] -/
theorem unprovable_falsum_of_realized : 𝗛𝗔 ∪ Γ ⊬ ⊥ := by
  by_contra h
  obtain ⟨n, h⟩ := exists_provable_kleeneRealizer hΓ h
  simpa [Semiformulaᵢ.kleeneRealizer, Semiformulaᵢ.realizer] using models_nat_of_provable h

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
