module

public import AlphaCentauri.Model.Basic
public import AlphaCentauri.Schemata.ParameterFreeInduction
public import AlphaCentauri.ProvablyTotal.Basic
public import AlphaCentauri.ProvablyTotal.Parikh
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Model
public import AlphaCentauri.ToFoundation.FirstOrder.ConstantExtension
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Reflection
public import AlphaCentauri.ToFoundation.Logic.Compact
public import Foundation.FirstOrder.Tarski.Ultraproduct
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.Grzegorczyk

/-!
# Growth of provably total functions

Growth rates of provably total functions of fragments of arithmetic.

- [HP98, Theorem V.1.4]
- [Bus98A, Theorem 1.2.7.1]
- [Bek99, Theorem 8, Theorem 9]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment Semiformula
open Semantics (modelsSet_iff)

variable {k : ℕ}

/-- An `𝗜𝚺₀`-provably total function with a `𝚫₀` graph is bounded by a term,
hence grows at most polynomially.
- [HP98, Theorem V.1.4]
- [Bus98A, Theorem 1.2.7.1] -/
theorem exists_term_bound_of_provablyTotal {f φ}
  (hφ : ℬ[<, ℒₒᵣ].Closure φ.val) (h : 𝗜𝚺₀.ProvablyTotalVia f φ) :
  ∃ t : ClosedSemiterm ℒₒᵣ k, ∀ v, f v ≤ Semiterm.valb v t := by
  obtain ⟨t, ht⟩ := parikh φ.val hφ h.total;
  have h₁ : ∀ v : Fin k → ℕ, ∃ y < Semiterm.valb v t, φ.val.Evalb (y :> v) := by
    simpa [models_iff, eval_allClosure] using models_of_provable (M := ℕ) inferInstance ht
  use t;
  intro v;
  obtain ⟨y, hy, hy'⟩ := h₁ v;
  exact le_of_lt (h.graph_iff.mp hy' ▸ hy)

/-- The provably total functions of `𝗜ᶠ 𝚷 (n + 1)`, for `1 ≤ n`, are the extended
Grzegorczyk class `ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k`.
- [Bek99, Theorem 8] -/
axiom provablyTotalFunctions_IParameterFree_Pi (n k : ℕ) (hn : 1 ≤ n) :
    (𝗜ᶠ 𝚷 (n + 1)).provablyTotalFunctions k = ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k

/-- The provably total functions of `𝗜𝚺 n ∪ 𝗜ᶠ 𝚷 (n + 1)`, for `1 ≤ n`, are
the extended Grzegorczyk class `ONote.extendedGrzegorczyk (ONote.omegaTower (n + 1) 2) k`.
- [Bek99, Theorem 9] -/
axiom provablyTotalFunctions_ISigma_union_IParameterFree_Pi (n k : ℕ) (hn : 1 ≤ n) :
    (𝗜𝚺 n ∪ 𝗜ᶠ 𝚷 (n + 1)).provablyTotalFunctions k =
      ONote.extendedGrzegorczyk (ONote.omegaTower (n + 1) 2) k

/-- The provably total functions of `𝗜𝚺 n`, for `1 ≤ n`, are the extended
Grzegorczyk class `ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k`.
- [Som95, Lemma 4.2, Proposition 6.4, Corollary 6.6] -/
axiom provablyTotalFunctions_ISigma (n k : ℕ) (hn : 1 ≤ n) :
    (𝗜𝚺 n).provablyTotalFunctions k = ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k

/-- `ONote.fastGrowing (ONote.omegaTower n 1)` is not provably total in `𝗜𝚺 n`, for `1 ≤ n`.
- [Som95, Corollary 6.6] -/
theorem not_provablyTotal_fastGrowing_ISigma {n : ℕ} (hn : 1 ≤ n) :
    ¬(𝗜𝚺 n).ProvablyTotal fun v : Fin 1 → ℕ ↦ ONote.fastGrowing (ONote.omegaTower n 1) (v 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : 𝗕𝚺₁ ⪯ 𝗜𝚺 (m + 1) := BSigma_weakerThan_ISigma.trans (ISigma_weakerThan_of_le (by omega))
  rw [ArithmeticTheory.provablyTotal_iff_isProvablyTotalFunction,
    ← ArithmeticTheory.mem_provablyTotalFunctions,
    provablyTotalFunctions_ISigma _ _ hn]
  obtain ⟨s, hs⟩ := ONote.exists_fundamentalSequence_omegaTower_eq_inr m
  exact ONote.fastGrowing_not_mem_extendedGrzegorczyk (ONote.omegaTower_NF ONote.nf_one _) hs

end FFL.FirstOrder.Arithmetic
