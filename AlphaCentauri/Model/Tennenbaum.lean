module

public import AlphaCentauri.Model.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Exponential.Bit
public import AlphaCentauri.ToMathlib.Computability.Halting
public import Foundation.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-!
# Tennenbaum's theorem

Nonstandard models of $\mathsf{I}\Sigma_1$, and of $\mathsf{PA}^-$ with $\Delta_0$-overspill, are
not recursive.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- In a nonstandard model of $\mathsf{I}\Sigma_1$, every pair of disjoint recursively enumerable
sets is separated by a coded set.
- [Kay91, proof of Theorem 11.8] -/
lemma exists_codedSet_separating [IsNonstandard M] {A B : Set ℕ} (hA : REPred (· ∈ A))
    (hB : REPred (· ∈ B)) (hAB : Disjoint A B) :
    ∃ s : M, A ⊆ codedSet s ∧ Disjoint (codedSet s) B := by
  have hθ {p : ℕ → Prop} (hp : REPred p) :
      ∃ θ : 𝚺ᴬ₀.Semisentence 2, ∀ n, p n ↔ ∃ m, ℕ ⊧/![m, n] θ.val := by
    have h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (codeOfREPred p) := by simp [codeOfREPred, codeOfPartrec']
    use .mkSigma h.prenex.sigmaInv.val (by simp)
    intro n
    have := ((Bounding.Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) h).choose_spec ℕ ![n]
      Empty.elim).trans (h.prenex.models_sigmaInv _)
    simpa [← codeOfREPred_spec hp] using this
  obtain ⟨θA, hθA⟩ := hθ hA
  obtain ⟨θB, hθB⟩ := hθ hB
  have habs (θ : 𝚺ᴬ₀.Semisentence 2) (m n : ℕ) :
      M ⊧/![(m : M), (n : M)] θ.val ↔ ℕ ⊧/![m, n] θ.val := by
    simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using (sigmaZero_absolute M θ ![m, n]).symm
  obtain ⟨k, hk⟩ := Classical.arbitrary (NonstandardElement M)
  have hP : 𝚺ᴬ₁.DefinablePred fun i : M ↦
      ∃ y < k, M ⊧/![y, i] θA.val ∧ ∀ z ≤ y, ¬M ⊧/![z, i] θB.val := by
    have hA : 𝚺ᴬ₁.DefinableRel fun y i : M ↦ M ⊧/![y, i] θA.val :=
      .of_zero (Bounding.definableRel_of_hierarchy θA.sigma_prop _)
    have hB : 𝚷ᴬ₁.DefinableRel fun y i : M ↦ M ⊧/![y, i] θB.val :=
      .of_zero (Bounding.definableRel_of_hierarchy θB.sigma_prop _)
    have := hB.retraction (![0, 2] : Fin 2 → Fin 3)
    definability
  obtain ⟨s, -, hs⟩ := finset_comprehension₁ hP k
  use s
  and_intros
  · intro n hn
    obtain ⟨m, hm⟩ := (hθA n).mp hn
    apply (hs n (hk n)).mpr
    use m
    and_intros
    · exact hk m
    · exact (habs θA m n).mpr hm
    · intro z hz hzB
      obtain ⟨z, rfl⟩ := eq_nat_of_le_nat hz
      exact Set.disjoint_left.mp hAB hn <| (hθB n).mpr ⟨z, (habs θB z n).mp hzB⟩
  · apply Set.disjoint_left.mpr
    intro n hn hnB
    obtain ⟨y, -, hy, hyB⟩ := (hs n (hk n)).mp hn
    obtain ⟨m, hm⟩ := (hθB n).mp hnB
    rcases le_or_gt (m : M) y with h | h
    · exact hyB m h ((habs θB m n).mpr hm)
    · obtain ⟨y, rfl⟩ := eq_nat_of_lt_nat h
      exact Set.disjoint_left.mp hAB ((hθA n).mpr ⟨y, (habs θA y n).mp hy⟩) hnB

/-- The addition of a nonstandard model of $\mathsf{I}\Sigma_1$, transported to `ℕ` along a
bijection, is not computable.
- [Ten59]
- [Kay91, Theorem 11.7] -/
theorem not_computable_add [IsNonstandard M] (e : M ≃ ℕ) :
    ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a + e.symm b)) := by
  intro hf
  obtain ⟨A, B, hA, hB, hAB, hC⟩ := ComputablePred.exists_recursivelyInseparable
  obtain ⟨s, hAs, hsB⟩ := exists_codedSet_separating (M := M) hA hB hAB
  apply hC _ hAs hsB
  have h (m x : ℕ) : (fun a ↦ e (e.symm a + e.symm x))^[m] (e 0) = e (m * e.symm x) := by
    induction m with
    | zero => simp
    | succ m ih => simp [Function.iterate_succ_apply', ih, add_mul]
  have h₁ (m : ℕ) : (fun a ↦ e (e.symm a + 1))^[m] (e 0) = e m := by simpa using h m (e 1)
  apply ComputablePred.of_iterate hf (z := e 0) (u := e 1) (c := e s)
  · intro n
    rw [mem_codedSet, natCast_mem_iff, e.exists_congr_left]
    simp [h, h₁, mul_comm]
  · intro n
    rw [mem_codedSet, natCast_not_mem_iff, e.exists_congr_left]
    simp [h, h₁, mul_comm]

/-- The multiplication of a nonstandard model of $\mathsf{I}\Sigma_1$, transported to `ℕ` along a
bijection, is not computable.
- [Ten59]
- [Kay91, Theorem 11.7] -/
theorem not_computable_mul [IsNonstandard M] (e : M ≃ ℕ) :
    ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a * e.symm b)) := by
  intro hf
  obtain ⟨A, B, hA, hB, hAB, hC⟩ := ComputablePred.exists_recursivelyInseparable
  obtain ⟨s, hAs, hsB⟩ := exists_codedSet_separating (M := M) hA hB hAB
  apply hC _ hAs hsB
  have h (m x : ℕ) : (fun a ↦ e (e.symm a * e.symm x))^[m] (e 1) = e (e.symm x ^ m) := by
    induction m with
    | zero => simp
    | succ m ih => simp [Function.iterate_succ_apply', ih, pow_succ]
  have h₁ (m : ℕ) : (fun a ↦ e (e.symm a * 2))^[m] (e 1) = e (2 ^ m) := by simpa using h m (e 2)
  apply ComputablePred.of_iterate hf (z := e 1) (u := e 2) (c := e (Exp.exp s))
  · intro n
    rw [mem_codedSet, natCast_mem_iff, exists_exp_eq_pow_mul_iff (pow_ne_zero _ two_ne_zero)
      (· < 2 ^ n) (2 ^ n + ·), e.exists_congr_left]
    simp [h, h₁]
  · intro n
    rw [mem_codedSet, natCast_not_mem_iff, exists_exp_eq_pow_mul_iff (pow_ne_zero _ two_ne_zero)
      (· < 2 ^ n) (·), e.exists_congr_left]
    simp [h, h₁]

/-- The addition of a model of $\mathsf{PA}^-$ satisfying overspill for $\Delta_0$ formulas and the
standard cut, transported to `ℕ` along a bijection, is not computable.
- [Kay91, Theorem 11.8] -/
axiom not_computable_add_of_delta0Overspill {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (hM : Delta0Overspill M) (e : M ≃ ℕ) : ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a + e.symm b))

end FFL.FirstOrder.Arithmetic
