module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Induction.ParameterFree
public import AlphaCentauri.FirstOrder.Arithmetic.ProvablyTotal.FastGrowing
public import AlphaCentauri.FirstOrder.Arithmetic.ProvablyTotal.Parikh
public import AlphaCentauri.FirstOrder.Arithmetic.ProvablyTotal.Parsons
public import AlphaCentauri.FirstOrder.Arithmetic.Function.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import AlphaCentauri.FirstOrder.ConstantExtension
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.Logic.Compact
public import Foundation.FirstOrder.Tarski.Ultraproduct
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.Grzegorczyk
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.Reflection
public import AlphaCentauri.FirstOrder.Arithmetic.Function.Elementary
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

/-- An `𝗜𝚺₀`-provably total function with a `𝚫ᴬ₀` graph is bounded by a term,
hence grows at most polynomially.
- [HP98, Theorem V.1.4]
- [Bus98A, Theorem 1.2.7.1] -/
theorem exists_term_bound_of_isProvablyTotal {f φ}
  (hφ : ℬ[<, ℒₒᵣ].Closure φ.val) (hf : Bounding.HierarchySymbol.DefinedFunction (V := ℕ) f φ)
  (h : 𝗜𝚺₀ ⊢ totality φ) :
  ∃ t : ClosedSemiterm ℒₒᵣ k, ∀ v, f v ≤ Semiterm.valb v t := by
  obtain ⟨t, ht⟩ := parikh φ.val hφ h;
  have h₁ : ∀ v : Fin k → ℕ, ∃ y < Semiterm.valb v t, φ.val.Evalb (y :> v) := by
    simpa [models_iff, eval_allClosure] using models_of_provable (M := ℕ) inferInstance ht
  use t;
  intro v;
  obtain ⟨y, hy, hy'⟩ := h₁ v;
  exact le_of_lt (hf.iff.mp hy' ▸ hy)

/-- The provably total functions of `𝗜ᶠ 𝚷 (n + 1)`, for `1 ≤ n`, are the extended
Grzegorczyk class of `ONote.omegaTower n 1`.
- [Bek99, Theorem 8] -/
axiom provablyTotalFunctions_IParameterFree_Pi (n : ℕ) (hn : 1 ≤ n) :
    (𝗜ᶠ 𝚷 (n + 1)).provablyTotalFunctions k = ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k

/-- The provably total functions of `𝗜𝚺 n ∪ 𝗜ᶠ 𝚷 (n + 1)`, for `1 ≤ n`, are the extended
Grzegorczyk class of `ONote.omegaTower (n + 1) 2`.
- [Bek99, Theorem 9] -/
axiom provablyTotalFunctions_ISigma_union_IParameterFree_Pi (n : ℕ) (hn : 1 ≤ n) :
    (𝗜𝚺 n ∪ 𝗜ᶠ 𝚷 (n + 1)).provablyTotalFunctions k =
      ONote.extendedGrzegorczyk (ONote.omegaTower (n + 1) 2) k

/-- For `1 ≤ n`, every function in the extended Grzegorczyk class of `ONote.omegaTower n 1` is
`𝗜𝚺 n`-provably total.
- [Som95, Corollary 6.6] -/
lemma extendedGrzegorczyk_subset_provablyTotalFunctions_ISigma (n : ℕ) (hn : 1 ≤ n) :
    ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k ⊆ (𝗜𝚺 n).provablyTotalFunctions k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hle : 𝗜𝚺₁ ⪯ 𝗜𝚺 (m + 1) := InductionOnPrenexHierarchy_weakerThan_of_le hn
  have : 𝗕𝚺₁ ⪯ 𝗜𝚺 (m + 1) := BSigma_weakerThan_ISigma.trans hle
  intro f hf
  induction hf with
  | @base k f hf =>
    rcases k with _ | _ | k
    · exact hf.elim
    · obtain ⟨β, hβ, hβo, rfl⟩ := hf
      exact isProvablyTotalFunction₁_fastGrowing_ISigma hn hβ hβo
    · exact hf.elim
  | zero | succ | proj _ | add | sub | mul | «exp» =>
    apply provablyTotalFunctions_subset hle
    rw [provablyTotalFunctions_ISigma1]
    exact Nat.Primrec'.prim_iff.mpr (by primrec)
  | comp _ _ ihg ihh => exact ihg.comp ihh
  | boundedRec _ _ _ _ ihf ihg _ => exact ihf.primitiveRecursion ihg

/-- For `1 ≤ n`, every `𝗜𝚺 n`-provably total function is in the extended Grzegorczyk class of
`ONote.omegaTower n 1`.
- [Som95, Corollary 6.6] -/
theorem provablyTotalFunctions_ISigma_subset_extendedGrzegorczyk (n : ℕ) (hn : 1 ≤ n) :
    (𝗜𝚺 n).provablyTotalFunctions k ⊆ ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k := by
  intro f hf
  have : 𝗕𝚺₁ ⪯ 𝗜𝚺 n :=
    BSigma_weakerThan_ISigma.trans (InductionOnPrenexHierarchy_weakerThan_of_le hn)
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺 n := eq_weakerThan_of_BSigma (n := 1)
  obtain ⟨φ₀, hφ₀⟩ := hf
  obtain ⟨φ, hprov⟩ := exists_prenex_of_hierarchy (𝗜𝚺 n) φ₀.sigma_prop
  set θ : ArithmeticSemisentence (k + 1 + 1) := φ.sigmaInv.val
  have hθ : ℬ[<, ℒₒᵣ].Closure θ :=
    Bounding.Hierarchy.zero_iff_bounded.mp Bounding.Prenex.val_deltaZero
  have heval : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺 n] (v : Fin (k + 1) → V),
      φ₀.val.Evalb v ↔ ∃ w, θ.Evalb (w :> v) := by
    intro V _ _ v
    have := Semiformula.eval_allClosure.mp
      (models_iff.mp (consequence_iff'.mp (Theory.Proof.sound hprov) V)) v
    simpa [θ, Bounding.Prenex.val_sigmaInv] using this
  let ρ : ArithmeticSemisentence (k + 1 + 1 + 1) :=
    Rew.subst (#0 :> #1 :> fun i ↦ #i.succ.succ.succ) ▹ θ
  let χ : ArithmeticSemisentence (k + 1) := (ρ.bexsLT #1).bexsLT #0
  have hχ : ℬ[<, ℒₒᵣ].Closure χ := by simpa [χ, ρ] using hθ
  let ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k := ⟨⟨χ, hχ⟩⟩
  have hψ : ∃ ρ', ψ.sigmaInv.val = ∃¹ ρ' := ⟨_, rfl⟩
  have hsem : ∀ (V : Type) [ORingStructure V] (v : Fin k → V) (a : V),
      V ⊧/(a :> v) ψ.sigmaInv.val ↔ ∃ y < a, ∃ w < a, θ.Evalb (w :> y :> v) := by
    intro V _ v a
    simp [ψ, χ, ρ, Bounding.Prenex.sigmaInv, Bounding.Prenex.val, Function.comp_def,
      Matrix.comp_vecCons']
  have hT : 𝗜𝚺 n ⊢ ∀¹* ψ.val := by
    apply Arithmetic.complete
    intro V _ _
    apply models_iff.mpr
    apply Semiformula.eval_allClosure.mpr
    intro v
    rw [Bounding.Prenex.models_sigmaInv]
    obtain ⟨y, hy⟩ :=
      (models_totality φ₀).mp
        (consequence_iff'.mp (Theory.Proof.sound hφ₀.provable_totality) V) v
    obtain ⟨w, hw⟩ := (heval V _).mp hy
    use y + w + 1
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := n)
    have hyw : y ≤ y + w := le_add_of_nonneg_right zero_le
    have hy' : y < y + w + 1 := lt_of_le_of_lt hyw (lt_add_one _)
    have hw' : w < y + w + 1 := lt_of_le_of_lt (le_add_self (a := w) (b := y)) (lt_add_one _)
    exact (hsem V v _).mpr ⟨y, hy', w, hw', hw⟩
  obtain ⟨o, ho, hlt, c, hb⟩ :=
    Bootstrapping.InfinitaryProof.exists_fastGrowing_bound_of_provable hn ψ hψ hT
  let B : (Fin k → ℕ) → ℕ := fun v ↦ ONote.fastGrowing o (2 ^ (2 * (c + ∑ i, v i)))
  have hB : Nat.ElementaryClosure (ONote.fastGrowingFamily (ONote.omegaTower n 1)) B :=
    Nat.ElementaryClosure.comp₁ (op := ONote.fastGrowing o) (.base ⟨o, ho, hlt, rfl⟩)
      (.fun_two_pow (.fun_mul (.const 2) (.fun_add (.const c) .sum_univ)))
  have hgraph : ∀ v y w, θ.Evalb (w :> y :> v) → y = f v := by
    intro v y w hw
    exact hφ₀.defined.iff.mp ((heval ℕ (y :> v)).mpr ⟨w, hw⟩)
  have hex : ∀ v, ∃ y < B v, ∃ w < B v, θ.Evalb (w :> y :> v) := by
    intro v
    obtain ⟨a, ha, hav⟩ := hb v
    obtain ⟨y, hy, w, hw, hθw⟩ := (hsem ℕ v a).mp hav
    have haB : a < B v := lt_of_lt_of_le ha (ONote.fastGrowing_monotone o (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _))
    use y, hy.trans haB, w, hw.trans haB, hθw
  apply Nat.ElementaryClosure.of_graph hB
    (.ite_exists_lt (.comp hB fun i ↦ .proj i.succ) (elementaryClosure_ite_evalb hθ))
  · intro v y
    simp only [Matrix.cons_val_succ, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not]
    constructor
    · rintro ⟨w, -, hw⟩
      exact hgraph v y w hw
    · rintro rfl
      obtain ⟨y, -, w, hw, hθw⟩ := hex v
      obtain rfl := hgraph v y w hθw
      use w, hw, hθw
  · intro v
    obtain ⟨y, hy, w, -, hθw⟩ := hex v
    rwa [← hgraph v y w hθw]

/-- The provably total functions of `𝗜𝚺 n`, for `1 ≤ n`, are the extended
Grzegorczyk class of `ONote.omegaTower n 1`.
- [Som95, Corollary 6.6] -/
theorem provablyTotalFunctions_ISigma (n : ℕ) (hn : 1 ≤ n) :
    (𝗜𝚺 n).provablyTotalFunctions k = ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k :=
  (provablyTotalFunctions_ISigma_subset_extendedGrzegorczyk n hn).antisymm
    (extendedGrzegorczyk_subset_provablyTotalFunctions_ISigma n hn)

/-- For `1 ≤ n`, `ONote.fastGrowing (ONote.omegaTower n 1)` is not provably total in `𝗜𝚺 n`.
- [Som95, Proposition 5.1] -/
theorem not_isProvablyTotalFunction₁_fastGrowing_ISigma {n : ℕ} (hn : 1 ≤ n) :
    ¬(𝗜𝚺 n).IsProvablyTotalFunction₁ (ONote.fastGrowing (ONote.omegaTower n 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  obtain ⟨s, hs⟩ := ONote.exists_fundamentalSequence_omegaTower_eq_inr m
  apply ONote.fastGrowing_not_mem_extendedGrzegorczyk (ONote.omegaTower_NF ONote.nf_one _) hs
  exact provablyTotalFunctions_ISigma_subset_extendedGrzegorczyk _ hn h

/-- The provably total functions of `𝗣𝗔` are the union of the extended Grzegorczyk
classes of `ONote.omegaTower n 1`.
- [BW87, Theorem 3, Theorem 5] -/
theorem provablyTotalFunctions_Peano :
    𝗣𝗔.provablyTotalFunctions k = ⋃ n, ONote.extendedGrzegorczyk (ONote.omegaTower n 1) k := by
  ext f
  constructor
  · intro hf
    have : 𝗕𝚺₁ ⪯ 𝗣𝗔 := BSigma_weakerThan_ISigma.trans inferInstance
    obtain ⟨φ, hφ⟩ := hf
    obtain ⟨s, hs⟩ := Peano.exists_provable_ISigma hφ.provable_totality
    apply Set.mem_iUnion.mpr
    use s + 1
    rw [← provablyTotalFunctions_ISigma _ (by omega)]
    have : 𝗕𝚺₁ ⪯ 𝗜𝚺 (s + 1) :=
      BSigma_weakerThan_ISigma.trans (InductionOnPrenexHierarchy_weakerThan_of_le (by omega))
    exact ⟨_, .of_provable_totality hφ.defined
      ((InductionOnPrenexHierarchy_weakerThan_of_le (by omega)).pbl hs)⟩
  · intro hf
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hf
    apply ArithmeticTheory.IsProvablyTotalFunction.mono (T := 𝗜𝚺 (n + 1)) inferInstance
    rw [← ArithmeticTheory.mem_provablyTotalFunctions, provablyTotalFunctions_ISigma _ (by omega)]
    exact ONote.extendedGrzegorczyk_mono (ONote.omegaTower_monotone 1 (Nat.le_succ n)) k hn

/-- `ONote.fastGrowingε₀` is not provably total in `𝗣𝗔`.
- [BW87, p. 180] -/
theorem not_isProvablyTotalFunction₁_fastGrowingε₀_Peano :
    ¬𝗣𝗔.IsProvablyTotalFunction₁ ONote.fastGrowingε₀ := by
  intro hf
  replace hf := provablyTotalFunctions_Peano.subset
    (ArithmeticTheory.mem_provablyTotalFunctions.mpr hf)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hf
  obtain ⟨s, hs⟩ := ONote.exists_fundamentalSequence_omegaTower_eq_inr n
  apply ONote.fastGrowingε₀_not_mem_extendedGrzegorczyk (ONote.omegaTower_NF ONote.nf_one _) hs
  exact ONote.extendedGrzegorczyk_mono (ONote.omegaTower_monotone 1 (Nat.le_succ n)) 1 hn

/-- Every `𝗣𝗔`-provably total unary function is eventually bounded by `ONote.fastGrowing o` for
some `o`.
- [BW87, Theorem 5] -/
theorem Peano.exists_eventually_le_fastGrowing_of_isProvablyTotalFunction₁ {f : ℕ → ℕ}
    (h : 𝗣𝗔.IsProvablyTotalFunction₁ f) :
    ∃ o : ONote, o.NF ∧ ∃ N, ∀ n ≥ N, f n ≤ o.fastGrowing n := by
  replace h := provablyTotalFunctions_Peano.subset
    (ArithmeticTheory.mem_provablyTotalFunctions.mpr h)
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
  obtain ⟨s, hs⟩ := ONote.exists_fundamentalSequence_omegaTower_eq_inr m
  obtain ⟨o, ho, -, N, hN⟩ := ONote.exists_eventually_le_fastGrowing_of_mem_extendedGrzegorczyk
    (ONote.omegaTower_NF ONote.nf_one _) hs
    (ONote.extendedGrzegorczyk_mono (ONote.omegaTower_monotone 1 (Nat.le_succ m)) 1 hm)
  use o, ho, N
  intro n hn
  exact hN ![n] hn

end FFL.FirstOrder.Arithmetic
