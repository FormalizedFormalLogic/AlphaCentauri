module

public import AlphaCentauri.Model.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Exponential.Bit
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Prime
public import AlphaCentauri.ToMathlib.Computability.Halting
public import Foundation.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Arithmetic.R0.Representation
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Tennenbaum's theorem

Nonstandard models of $\mathsf{I}\Sigma_1$, and of $\mathsf{PA}^-$ with $\Delta_0$-overspill, are
not recursive.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M]

section PeanoMinus

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- In a nonstandard model of $\mathsf{PA}^-$, every pair of disjoint recursively enumerable sets is
separated by a $\Delta_0$-definable predicate.
- [Kay91, proof of Theorem 11.8] -/
lemma exists_Delta0_separating [IsNonstandard M] {A B : Set ℕ} (hA : REPred (· ∈ A))
    (hB : REPred (· ∈ B)) (hAB : Disjoint A B) :
    ∃ D : M → Prop, 𝚺ᴬ₀.DefinablePred D ∧ (∀ n ∈ A, D n) ∧ ∀ n ∈ B, ¬D n := by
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
  use fun i ↦ ∃ y < k, M ⊧/![y, i] θA.val ∧ ∀ z ≤ y, ¬M ⊧/![z, i] θB.val
  and_intros
  · have hA : 𝚺ᴬ₀.DefinableRel fun y i : M ↦ M ⊧/![y, i] θA.val :=
      Bounding.definableRel_of_hierarchy θA.sigma_prop _
    have hB : 𝚷ᴬ₀.DefinableRel fun y i : M ↦ M ⊧/![y, i] θB.val :=
      .of_zero (Bounding.definableRel_of_hierarchy θB.sigma_prop _)
    have := hB.retraction (![0, 2] : Fin 2 → Fin 3)
    definability
  · intro n hn
    obtain ⟨m, hm⟩ := (hθA n).mp hn
    use m
    and_intros
    · exact hk m
    · exact (habs θA m n).mpr hm
    · intro z hz hzB
      obtain ⟨z, rfl⟩ := eq_nat_of_le_nat hz
      exact Set.disjoint_left.mp hAB hn <| (hθB n).mpr ⟨z, (habs θB z n).mp hzB⟩
  · rintro n hnB ⟨y, -, hy, hyB⟩
    obtain ⟨m, hm⟩ := (hθB n).mp hnB
    rcases le_or_gt (m : M) y with h | h
    · exact hyB m h ((habs θB m n).mpr hm)
    · obtain ⟨y, rfl⟩ := eq_nat_of_lt_nat h
      exact Set.disjoint_left.mp hAB ((hθA n).mpr ⟨y, (habs θA y n).mp hy⟩) hnB

/-- In a model of $\mathsf{PA}^-$ with $\Delta_0$-overspill, every $\Delta_0$-definable predicate
and its complement are coded on the standard primes by divisibility.
- [Kay91, proof of Theorem 11.8] -/
lemma exists_dvd_iff_of_delta0Overspill (hM : Delta0Overspill M) {D : M → Prop}
    (hD : 𝚺ᴬ₀.DefinablePred D) :
    ∃ s s' : M, ∀ p : ℕ, p.Prime → ((p : M) ∣ s ↔ D p) ∧ ((p : M) ∣ s' ↔ ¬D p) := by
  obtain ⟨⟨a, ha⟩, -⟩ := hM (fun _ ↦ True) (by definability) fun _ ↦ trivial
  have hD' : 𝚫ᴬ₀.DefinablePred D := .of_zero hD
  obtain ⟨⟨c, hc⟩, hs⟩ := hM (fun k ↦ ∃ s ≤ a, ∃ s' ≤ a, ∀ u ≤ k, IsPrime u →
      ((u ∣ s ↔ D u) ∧ (u ∣ s' ↔ ¬D u))) (by definability) <| by
    intro k
    classical
    have h (Q : ℕ → Prop) [DecidablePred Q] (n : ℕ) (hn : n.Prime) (hnk : n ≤ k) :
        n ∣ ∏ p ∈ (Finset.range (k + 1)).filter (fun p ↦ p.Prime ∧ Q p), p ↔ Q n := by
      rw [Prime.dvd_finsetProd_iff hn.prime]
      constructor
      · rintro ⟨p, hp, hnp⟩
        obtain ⟨-, hp, hQ⟩ := Finset.mem_filter.mp hp
        rwa [(Nat.prime_dvd_prime_iff_eq hn hp).mp hnp]
      · intro hQ
        use n
        simp [Nat.lt_succ_of_le hnk, hn, hQ]
    use (↑(∏ p ∈ (Finset.range (k + 1)).filter (fun p : ℕ ↦ p.Prime ∧ D (p : M)), p) : M)
    and_intros
    · exact (ha _).le
    · use (↑(∏ p ∈ (Finset.range (k + 1)).filter (fun p : ℕ ↦ p.Prime ∧ ¬D (p : M)), p) : M)
      and_intros
      · exact (ha _).le
      · intro u hu hup
        obtain ⟨n, rfl⟩ := eq_nat_of_le_nat hu
        have hn := isPrime_natCast_iff.mp hup
        have hnk : n ≤ k := Nat.cast_le.mp hu
        rw [natCast_dvd_natCast, natCast_dvd_natCast]
        exact ⟨h _ n hn hnk, h _ n hn hnk⟩
  obtain ⟨s, -, s', -, hs⟩ := hs c le_rfl
  use s, s'
  intro p hp
  exact hs p (hc p).le (isPrime_natCast_iff.mpr hp)

/-- If the addition of `M`, transported to `ℕ` along a bijection, is computable, then so is a set of
standard primes whose members are coded by divisibility of one element and whose non-members by
divisibility of another.
- [Kay91, proof of Theorem 11.8] -/
lemma computablePred_dvd_of_computable_add (e : M ≃ ℕ)
    (hf : Computable₂ fun a b : ℕ ↦ e (e.symm a + e.symm b)) {s s' : M}
    (hs : ∀ p : ℕ, p.Prime → (¬(p : M) ∣ s ↔ (p : M) ∣ s')) :
    ComputablePred fun p : ℕ ↦ p.Prime → (p : M) ∣ s := by
  have h (m x : ℕ) : (fun a ↦ e (e.symm a + e.symm x))^[m] (e 0) = e (m * e.symm x) := by
    induction m with
    | zero => simp
    | succ m ih => simp [Function.iterate_succ_apply', ih, add_mul]
  have hdvd (x : M) (p : ℕ) :
      (∃ t, e x = (fun a ↦ e (e.symm a + e.symm t))^[p] (e 0)) ↔ (p : M) ∣ x := by
    constructor
    · rintro ⟨t, ht⟩
      use e.symm t
      exact e.injective (ht.trans (h p t))
    · rintro ⟨t, rfl⟩
      use e t
      rw [h]
      simp
  have hprime : Computable fun w : ℕ × ℕ ↦ decide w.1.Prime :=
    (Primrec.nat_prime.decide.comp .fst).to_comp
  have hiter (x : M) : Computable fun w : ℕ × ℕ ↦
      decide (e x = (fun a ↦ e (e.symm a + e.symm w.2))^[w.1] (e 0)) :=
    Primrec.eq.decide.to_comp.comp (.const (e x)) (hf.iterate (e 0))
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  and_intros
  · apply (ComputablePred.rePred_exists (p := fun p t ↦
      ¬p.Prime ∨ e s = (fun a ↦ e (e.symm a + e.symm t))^[p] (e 0)) <|
      Computable.computablePred <| (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hprime)
        (hiter s)).of_eq <| by simp).of_eq
    intro p
    by_cases hp : p.Prime
    · simpa [hp] using hdvd s p
    · simp [hp]
  · apply (ComputablePred.rePred_exists (p := fun p t ↦
      p.Prime ∧ e s' = (fun a ↦ e (e.symm a + e.symm t))^[p] (e 0)) <|
      Computable.computablePred <| (Primrec.and.to_comp.comp hprime (hiter s')).of_eq <|
        by simp).of_eq
    intro p
    by_cases hp : p.Prime
    · simpa [hp] using (hdvd s' p).trans (hs p hp).symm
    · simp [hp]

/-- The addition of a model of $\mathsf{PA}^-$ satisfying overspill for $\Delta_0$ formulas and the
standard cut, transported to `ℕ` along a bijection, is not computable.
- [Kay91, Theorem 11.8] -/
theorem not_computable_add_of_delta0Overspill (hM : Delta0Overspill M) (e : M ≃ ℕ) :
    ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a + e.symm b)) := by
  intro hf
  obtain ⟨A, B, hA, hB, hAB, hC, hp⟩ := ComputablePred.exists_recursivelyInseparable_prime
  obtain ⟨c, -⟩ := hM (fun _ ↦ True) (by definability) fun _ ↦ trivial
  have : IsNonstandard M := ⟨c⟩
  obtain ⟨D, hD, hDA, hDB⟩ := exists_Delta0_separating (M := M) hA hB hAB
  obtain ⟨s, s', hs⟩ := exists_dvd_iff_of_delta0Overspill hM hD
  apply hC {p | p.Prime → (p : M) ∣ s}
  · intro p hpA hpp
    exact (hs p hpp).1.mpr (hDA p hpA)
  · apply Set.disjoint_left.mpr
    intro p hps hpB
    have hpp := hp p (.inr hpB)
    exact hDB p hpB ((hs p hpp).1.mp (hps hpp))
  · apply computablePred_dvd_of_computable_add e hf (s' := s')
    intro p hp
    exact (hs p hp).1.not.trans (hs p hp).2.symm

/-- The multiplication of a model of $\mathsf{PA}^-$ satisfying overspill for $\Delta_0$ formulas
and the standard cut, transported to `ℕ` along a bijection, is not computable.
- [Kay91, §11.3] -/
axiom not_computable_mul_of_delta0Overspill {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (hM : Delta0Overspill M) (e : M ≃ ℕ) : ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a * e.symm b))

end PeanoMinus

section ISigma1

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- In a nonstandard model of $\mathsf{I}\Sigma_1$, every pair of disjoint recursively enumerable
sets is separated by a coded set.
- [Kay91, proof of Theorem 11.8] -/
lemma exists_codedSet_separating [IsNonstandard M] {A B : Set ℕ} (hA : REPred (· ∈ A))
    (hB : REPred (· ∈ B)) (hAB : Disjoint A B) :
    ∃ s : M, A ⊆ codedSet s ∧ Disjoint (codedSet s) B := by
  obtain ⟨D, hD, hDA, hDB⟩ := exists_Delta0_separating (M := M) hA hB hAB
  obtain ⟨k, hk⟩ := Classical.arbitrary (NonstandardElement M)
  obtain ⟨s, -, hs⟩ := finset_comprehension₁ (.of_zero hD : 𝚺ᴬ₁.DefinablePred D) k
  use s
  and_intros
  · intro n hn
    exact (hs n (hk n)).mpr (hDA n hn)
  · apply Set.disjoint_left.mpr
    intro n hn hnB
    exact hDB n hnB ((hs n (hk n)).mp hn)

/-- The addition of a nonstandard model of $\mathsf{I}\Sigma_1$, transported to `ℕ` along a
bijection, is not computable.
- [Ten59]
- [Kay91, Theorem 11.7] -/
theorem not_computable_add [IsNonstandard M] (e : M ≃ ℕ) :
    ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a + e.symm b)) :=
  not_computable_add_of_delta0Overspill delta0Overspill e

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

end ISigma1

end FFL.FirstOrder.Arithmetic
