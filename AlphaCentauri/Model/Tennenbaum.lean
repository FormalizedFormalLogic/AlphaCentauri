module

public import AlphaCentauri.Model.Basic
public import AlphaCentauri.ToMathlib.Computability.RecursivelyInseparable
public import Foundation.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-!
# Tennenbaum's theorem

Nonstandard models of $\mathsf{I}\Sigma_1$ are not recursive.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

lemma computablePred_of_iterate {C : Set ℕ} {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) {z u c : ℕ}
    (h₁ : ∀ n, n ∈ C ↔ ∃ x, ∃ r < 2 ^ n, c = f ((f · x)^[2 ^ (n + 1)] z) ((f · u)^[2 ^ n + r] z))
    (h₂ : ∀ n, n ∉ C ↔ ∃ x, ∃ r < 2 ^ n, c = f ((f · x)^[2 ^ (n + 1)] z) ((f · u)^[r] z)) :
    ComputablePred (· ∈ C) := by
  have hit : Computable₂ fun m x ↦ (f · x)^[m] z := by
    apply (Computable.nat_rec Computable.fst (Computable.const z)
      (hf.comp (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst)).to₂).of_eq
    rintro ⟨m, x⟩
    induction m with
    | zero => rfl
    | succ m ih => simp_all [Function.iterate_succ_apply']
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hre (g : ℕ → ℕ → ℕ) (hg : Computable₂ g) :
      REPred fun n ↦ ∃ x, ∃ r < 2 ^ n, c = f ((f · x)^[2 ^ (n + 1)] z) ((f · u)^[g n r] z) := by
    have hx : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp .snd)
    have hr : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .snd)
    have hn (k : ℕ) : Primrec fun p : ℕ × ℕ ↦ 2 ^ (p.1 + k) :=
      hpow.comp (.const 2) (Primrec.nat_add.comp .fst (.const k))
    apply (ComputablePred.rePred_exists (p := fun n w ↦ w.unpair.2 < 2 ^ n ∧
      c = f ((f · w.unpair.1)^[2 ^ (n + 1)] z) ((f · u)^[g n w.unpair.2] z)) _).of_eq
    · intro n
      constructor
      · rintro ⟨w, hw⟩
        use w.unpair.1, w.unpair.2
      · rintro ⟨x, r, h⟩
        use Nat.pair x r
        simpa using h
    · apply Computable.computablePred
      apply (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.comp hr (hn 0)).to_comp
        (Primrec.eq.decide.to_comp.comp (.const c) (hf.comp (hit.comp (hn 1).to_comp hx.to_comp)
          (hit.comp (hg.comp .fst hr.to_comp) (.const u))))).of_eq
      simp
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  and_intros
  · exact (hre (fun n r ↦ 2 ^ n + r)
      (Primrec.nat_add.comp (hpow.comp (.const 2) .fst) .snd).to_comp).of_eq fun n ↦ (h₁ n).symm
  · exact (hre (fun _ r ↦ r) Computable.snd).of_eq fun n ↦ (h₂ n).symm

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {s t : M} {n : ℕ}

lemma exp_natCast (i : ℕ) : Exp.exp (i : M) = ((2 ^ i : ℕ) : M) := by
  rw [← nat_cast_exp, exp_nat_eq_two_pow]

lemma natCast_mem_iff :
    (n : M) ∈ s ↔ ∃ q : M, ∃ r < (2 ^ n : ℕ), s = q * ((2 ^ (n + 1) : ℕ) : M) + ↑(2 ^ n + r) := by
  rw [mem_iff_mul_exp_add_exp_add, ← Nat.cast_succ, exp_natCast, exp_natCast]
  constructor
  · rintro ⟨q, r, hr, rfl⟩
    obtain ⟨r, rfl⟩ := eq_nat_of_lt_nat (n := 2 ^ n) (by simpa using hr)
    use q, r
    and_intros
    · exact_mod_cast hr
    · simp [add_assoc]
  · rintro ⟨q, r, hr, rfl⟩
    use q, r
    and_intros
    · exact_mod_cast hr
    · simp [add_assoc]

lemma natCast_not_mem_iff :
    (n : M) ∉ s ↔ ∃ q : M, ∃ r < (2 ^ n : ℕ), s = q * ((2 ^ (n + 1) : ℕ) : M) + r := by
  rw [not_mem_iff_mul_exp_add, ← Nat.cast_succ, exp_natCast, exp_natCast]
  constructor
  · rintro ⟨q, r, hr, rfl⟩
    obtain ⟨r, rfl⟩ := eq_nat_of_lt_nat (n := 2 ^ n) (by simpa using hr)
    use q, r
    and_intros
    · exact_mod_cast hr
    · rfl
  · rintro ⟨q, r, hr, rfl⟩
    use q, r
    and_intros
    · exact_mod_cast hr
    · rfl

lemma exists_exp_eq_pow_mul_iff {N : ℕ} (hN : N ≠ 0) (P : ℕ → Prop) (g : ℕ → ℕ) :
    (∃ q : M, ∃ r, P r ∧ t = q * N + g r) ↔
      ∃ x : M, ∃ r, P r ∧ Exp.exp t = x ^ N * ((2 ^ g r : ℕ) : M) := by
  have h (q : M) (k : ℕ) : Exp.exp (q * k) = Exp.exp q ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp [mul_add, exp_add, ih, pow_succ]
  constructor
  · rintro ⟨q, r, hr, rfl⟩
    use Exp.exp q, r
    and_intros
    · exact hr
    · rw [exp_add, h, exp_natCast]
  · rintro ⟨x, r, hr, hx⟩
    have h₂ : Pow2 x := (exp_pow2 t).of_dvd (hx ▸ dvd_mul_of_dvd_left (dvd_pow_self x hN) _)
    use log x, r
    and_intros
    · exact hr
    · apply exp_inj
      rw [exp_add, h, exp_natCast, exp_of_exponential (exponential_of_pow2 h₂), hx]

/-- In a nonstandard model of $\mathsf{I}\Sigma_1$, every pair of disjoint recursively enumerable
sets is separated by a coded set.
- [Kay91, Theorem 11.8] -/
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
- [Kay91, Theorem 11.7, Theorem 11.8] -/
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
  apply computablePred_of_iterate hf (z := e 0) (u := e 1) (c := e s)
  · intro n
    rw [mem_codedSet, natCast_mem_iff, e.exists_congr_left]
    simp [h, h₁, mul_comm]
  · intro n
    rw [mem_codedSet, natCast_not_mem_iff, e.exists_congr_left]
    simp [h, h₁, mul_comm]

/-- The multiplication of a nonstandard model of $\mathsf{I}\Sigma_1$, transported to `ℕ` along a
bijection, is not computable.
- [Kay91, Theorem 11.7, Theorem 11.8] -/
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
  apply computablePred_of_iterate hf (z := e 1) (u := e 2) (c := e (Exp.exp s))
  · intro n
    rw [mem_codedSet, natCast_mem_iff, exists_exp_eq_pow_mul_iff (pow_ne_zero _ two_ne_zero)
      (· < 2 ^ n) (2 ^ n + ·), e.exists_congr_left]
    simp [h, h₁]
  · intro n
    rw [mem_codedSet, natCast_not_mem_iff, exists_exp_eq_pow_mul_iff (pow_ne_zero _ two_ne_zero)
      (· < 2 ^ n) (·), e.exists_congr_left]
    simp [h, h₁]

end FFL.FirstOrder.Arithmetic
