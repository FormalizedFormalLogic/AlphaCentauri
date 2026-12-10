module

public import AlphaCentauri.Model.Basic
public import AlphaCentauri.Schemata.ParameterFreeInduction
public import AlphaCentauri.ProvablyTotal.Basic
public import AlphaCentauri.ProvablyTotal.FastGrowing
public import AlphaCentauri.ProvablyTotal.Parikh
public import AlphaCentauri.ProvablyTotal.Parsons
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Function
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

open _root_.FFL.Entailment Semiformula ArithmeticTheory
open Semantics (modelsSet_iff)

variable {k : ℕ}

/-- An $\mathsf{I}\Sigma_0$-provably total function with a $\Delta_0$ graph is bounded by a term,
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

/-- The provably total functions of $\mathsf{I}\Pi_{n+1}^-$, for $n \ge 1$, are the extended
Grzegorczyk class $\mathcal{E}^{\omega_n}$.
- [Bek99, Theorem 8] -/
axiom provablyTotalFunctions_IParameterFree_Pi (n k : ℕ) (hn : 1 ≤ n) :
    (𝗜ᶠ 𝚷 (n + 1)).provablyTotalFunctions k = ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k

/-- The provably total functions of $\mathsf{I}\Sigma_n + \mathsf{I}\Pi_{n+1}^-$, for $n \ge 1$, are
the extended Grzegorczyk class $\mathcal{E}^{\omega_{n+1}(2)}$.
- [Bek99, Theorem 9] -/
axiom provablyTotalFunctions_ISigma_union_IParameterFree_Pi (n k : ℕ) (hn : 1 ≤ n) :
    (𝗜𝚺 n ∪ 𝗜ᶠ 𝚷 (n + 1)).provablyTotalFunctions k =
      ONote.extendedGrzegorczyk (ONote.omegaTower (n + 1) 2) k

/-- For `1 ≤ n`, every function in `ONote.extendedGrzegorczyk (ONote.omegaTower n 1)` is
`𝗜𝚺 n`-provably total.
- [Som95, Proposition 5.1, Proposition 6.4] -/
lemma extendedGrzegorczyk_subset_provablyTotalFunctions_ISigma (n k : ℕ) (hn : 1 ≤ n) :
    ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k ⊆ (𝗜𝚺 n).provablyTotalFunctions k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hle : 𝗜𝚺₁ ⪯ 𝗜𝚺 (m + 1) := ISigma_weakerThan_of_le hn
  have : 𝗕𝚺₁ ⪯ 𝗜𝚺 (m + 1) := BSigma_weakerThan_ISigma.trans hle
  intro f hf
  induction hf with
  | @base k f hf =>
    rcases k with _ | _ | k
    · exact hf.elim
    · obtain ⟨β, hβ, hβo, rfl⟩ := hf
      exact provablyTotal_iff_isProvablyTotalFunction.mp
        (provablyTotal_fastGrowing_ISigma hn hβ hβo)
    · exact hf.elim
  | zero | succ | proj _ | add | sub | mul | «exp» =>
    apply provablyTotalFunctions_subset hle
    rw [provablyTotalFunctions_ISigma1]
    exact Nat.Primrec'.prim_iff.mpr (by primrec)
  | comp _ _ ihg ihh => exact ihg.comp ihh
  | boundedRec _ _ _ _ ihf ihg _ => exact ihf.primitiveRecursion ihg

/-- For `1 ≤ n`, every `𝗜𝚺 n`-provably total function is in
`ONote.extendedGrzegorczyk (ONote.omegaTower n 1)`.
- [Som95, Lemma 4.2, Proposition 6.4, Corollary 6.6] -/
axiom provablyTotalFunctions_ISigma_subset_extendedGrzegorczyk (n k : ℕ) (hn : 1 ≤ n) :
    (𝗜𝚺 n).provablyTotalFunctions k ⊆ ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k

/-- The provably total functions of `𝗜𝚺 n`, for `1 ≤ n`, are the extended Grzegorczyk class
`ONote.extendedGrzegorczyk (ONote.omegaTower n 1)`.
- [Som95, Lemma 4.2, Proposition 5.1, Proposition 6.4, Corollary 6.6] -/
theorem provablyTotalFunctions_ISigma (n k : ℕ) (hn : 1 ≤ n) :
    (𝗜𝚺 n).provablyTotalFunctions k = ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k :=
  (provablyTotalFunctions_ISigma_subset_extendedGrzegorczyk n k hn).antisymm
    (extendedGrzegorczyk_subset_provablyTotalFunctions_ISigma n k hn)

/-- $F_{\omega_n}$ is not provably total in $\mathsf{I}\Sigma_n$, for $n \ge 1$.
- [Som95, Corollary 6.6] -/
theorem not_provablyTotal_fastGrowing_ISigma {n : ℕ} (hn : 1 ≤ n) :
    ¬(𝗜𝚺 n).ProvablyTotal fun v : Fin 1 → ℕ ↦ ONote.fastGrowing (ONote.omegaTower n 1) (v 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : 𝗕𝚺₁ ⪯ 𝗜𝚺 (m + 1) := BSigma_weakerThan_ISigma.trans (ISigma_weakerThan_of_le (by omega))
  intro h
  obtain ⟨s, hs⟩ := ONote.exists_fundamentalSequence_omegaTower_eq_inr m
  apply ONote.fastGrowing_not_mem_extendedGrzegorczyk (ONote.omegaTower_NF ONote.nf_one _) hs
  apply provablyTotalFunctions_ISigma_subset_extendedGrzegorczyk _ _ hn
  exact provablyTotal_iff_isProvablyTotalFunction.mp h

end FFL.FirstOrder.Arithmetic
