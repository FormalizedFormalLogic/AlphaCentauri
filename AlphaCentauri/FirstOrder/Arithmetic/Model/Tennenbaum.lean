module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.Prime
public import AlphaCentauri.ToMathlib.Computability.Halting
public import Foundation.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Arithmetic.R0.Representation
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Tennenbaum's theorem

Nonstandard models of `𝗜𝚺₁`, and of `𝗣𝗔⁻` with `𝚺ᴬ₀`-overspill, are not recursive.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M]

section PeanoMinus

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- In a nonstandard model of `𝗣𝗔⁻`, every pair of disjoint recursively enumerable sets is separated
by a `𝚺ᴬ₀`-definable predicate.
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

/-- In a model of `𝗣𝗔⁻` with `𝚺ᴬ₀`-overspill, if a `𝚺ᴬ₀`-definable relation `R` codes, through
standard elements, the standard primes dividing each standard number, then it codes every
`𝚺ᴬ₀`-definable predicate and its complement on the standard primes through elements below any given
nonstandard element.
- [Kay91, proof of Theorem 11.8] -/
lemma exists_iff_of_delta0Overspill (hM : Delta0Overspill M) {R : M → M → Prop}
    (hR : 𝚺ᴬ₀.DefinableRel R) {D : M → Prop} (hD : 𝚺ᴬ₀.DefinablePred D) (a : NonstandardElement M)
    (hcode : ∀ N : ℕ, ∃ n : ℕ, ∀ p : ℕ, p.Prime → (R p n ↔ p ∣ N)) :
    ∃ s ≤ (a : M), ∃ s' ≤ (a : M), ∀ p : ℕ, p.Prime → (R p s ↔ D p) ∧ (R p s' ↔ ¬D p) := by
  have hD' : 𝚫ᴬ₀.DefinablePred D := .of_zero hD
  have hR' : 𝚫ᴬ₀.DefinableRel R := .of_zero hR
  obtain ⟨⟨c, hc⟩, hs⟩ := hM (fun k ↦ ∃ s ≤ (a : M), ∃ s' ≤ (a : M), ∀ u ≤ k, IsPrime u →
      ((R u s ↔ D u) ∧ (R u s' ↔ ¬D u))) (by definability) <| by
    intro k
    classical
    have h (Q : ℕ → Prop) [DecidablePred Q] : ∃ n : ℕ, ∀ p ≤ k, p.Prime → (R p n ↔ Q p) := by
      obtain ⟨n, hn⟩ := hcode (∏ p ∈ (Finset.range (k + 1)).filter (fun p ↦ p.Prime ∧ Q p), p)
      use n
      intro p hpk hp
      rw [hn p hp, Prime.dvd_finsetProd_iff hp.prime]
      constructor
      · rintro ⟨q, hq, hpq⟩
        obtain ⟨-, hq, hQ⟩ := Finset.mem_filter.mp hq
        rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq]
      · intro hQ
        use p
        simp [Nat.lt_succ_of_le hpk, hp, hQ]
    obtain ⟨n, hn⟩ := h fun p ↦ D p
    obtain ⟨n', hn'⟩ := h fun p ↦ ¬D p
    use n
    and_intros
    · exact (a.2 n).le
    · use n'
      and_intros
      · exact (a.2 n').le
      · intro u hu hup
        obtain ⟨p, rfl⟩ := eq_nat_of_le_nat hu
        have hp := isPrime_natCast_iff.mp hup
        have hpk : p ≤ k := Nat.cast_le.mp hu
        exact ⟨hn p hpk hp, hn' p hpk hp⟩
  obtain ⟨s, hs, s', hs', h⟩ := hs c le_rfl
  use s
  and_intros
  · exact hs
  · use s'
    and_intros
    · exact hs'
    · intro p hp
      exact h p (hc p).le (isPrime_natCast_iff.mpr hp)

/-- In a model of `𝗣𝗔⁻` with `𝚺ᴬ₀`-overspill, a binary operation `f` transported to `ℕ` along a
bijection is not computable if some `𝚺ᴬ₀`-definable relation `R` agrees, below a nonstandard
element and at the standard primes `p`, with being of the form `(f · t)^[p] z`, and codes the
standard primes dividing each standard number as in `exists_iff_of_delta0Overspill`.
- [Kay91, proof of Theorem 11.8] -/
lemma not_computable_of_delta0Overspill (hM : Delta0Overspill M) (e : M ≃ ℕ) (f : M → M → M)
    (z : M) {R : M → M → Prop} (hR : 𝚺ᴬ₀.DefinableRel R) (r : NonstandardElement M)
    (hf : ∀ s ≤ (r : M), ∀ p : ℕ, p.Prime → (R p s ↔ ∃ t, s = (f · t)^[p] z))
    (hcode : ∀ N : ℕ, ∃ n : ℕ, ∀ p : ℕ, p.Prime → (R p n ↔ p ∣ N)) :
    ¬Computable₂ fun a b : ℕ ↦ e (f (e.symm a) (e.symm b)) := by
  intro hg
  obtain ⟨A, B, hA, hB, hAB, hC, hp⟩ := ComputablePred.exists_recursivelyInseparable_prime
  have : IsNonstandard M := ⟨r⟩
  obtain ⟨D, hD, hDA, hDB⟩ := exists_Delta0_separating (M := M) hA hB hAB
  obtain ⟨s, hs, s', hs', h⟩ := exists_iff_of_delta0Overspill hM hR hD r hcode
  have hiter (s : M) (hs : s ≤ r) (p : ℕ) (hp : p.Prime) :
      R p s ↔ ∃ t, e s = (fun x ↦ e (f (e.symm x) (e.symm t)))^[p] (e z) := by
    rw [hf s hs p hp, e.exists_congr_left]
    apply exists_congr
    intro t
    rw [← (Function.Semiconj.iterate_right (f := e) (ga := (f · (e.symm t)))
      (gb := fun x ↦ e (f (e.symm x) (e.symm t))) (fun x ↦ by simp) p z), e.apply_eq_iff_eq]
  apply hC {p | p.Prime → R p s}
  · intro p hpA hpp
    exact (h p hpp).1.mpr (hDA p hpA)
  · apply Set.disjoint_left.mpr
    intro p hps hpB
    have hpp := hp p (.inr hpB)
    exact hDB p hpB ((h p hpp).1.mp (hps hpp))
  · apply (ComputablePred.of_iterate hg (c' := e s') _).of_eq
    · intro p
      apply forall_congr'
      intro hp
      exact (hiter s hs p hp).symm
    · intro p hp
      rw [← hiter s hs p hp, ← hiter s' hs' p hp, (h p hp).1, (h p hp).2]

/-- The addition of a model of `𝗣𝗔⁻` satisfying overspill for `𝚺ᴬ₀` formulas and the standard cut,
transported to `ℕ` along a bijection, is not computable.
- [Kay91, Theorem 11.8] -/
theorem not_computable_add_of_delta0Overspill (hM : Delta0Overspill M) (e : M ≃ ℕ) :
    ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a + e.symm b)) := by
  obtain ⟨r, -⟩ := hM (fun _ ↦ True) (by definability) fun _ ↦ trivial
  apply not_computable_of_delta0Overspill hM e (· + ·) 0 (R := fun u s ↦ u ∣ s) (by definability) r
  · rintro s - p -
    simp [add_right_iterate, Dvd.dvd]
  · intro N
    use N
    rintro p -
    exact natCast_dvd_natCast

/-- Some `𝚺ᴬ₀`-definable relation `Ψ s x u y` on a model of `𝗣𝗔⁻` agrees with `y = x ^ u` for all
standard `y` and all standard `x, u ≤ n` when `s` is a suitable standard number depending on `n`. -/
lemma exists_Delta0_approximating_pow : ∃ Ψ : M → M → M → M → Prop, 𝚺ᴬ₀.DefinableRel₄ Ψ ∧
    ∀ n : ℕ, ∃ S : ℕ, ∀ x ≤ n, ∀ u ≤ n, ∀ y : ℕ, Ψ S x u y ↔ y = x ^ u := by
  obtain ⟨T, hT, hTn⟩ : ∃ T : M → M → M → M → Prop, 𝚺ᴬ₀.DefinableRel₄ T ∧
      ∀ x u y : ℕ, y = x ^ u ↔ ∃ w : ℕ, T w y x u := by
    obtain ⟨θ, hθ⟩ : ∃ θ : 𝚺ᴬ₀.Semisentence 4,
        ∀ x u y : ℕ, y = x ^ u ↔ ∃ w, ℕ ⊧/![w, y, x, u] θ.val := by
      have hF : Nat.Partrec' fun v : List.Vector ℕ 2 ↦ Part.some (v.get 0 ^ v.get 1) :=
        Nat.Partrec'.of_part <| Primrec.to_comp (by primrec)
      have h := codeOfPartrec'_sigma1 fun v : List.Vector ℕ 2 ↦ Part.some (v.get 0 ^ v.get 1)
      use .mkSigma h.prenex.sigmaInv.val (by simp)
      intro x u y
      have := (codeOfPartrec'_spec hF (y := y) (v := ![x, u])).symm.trans
        (((Bounding.Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) h).choose_spec ℕ
          (y :> ![x, u]) Empty.elim).trans (h.prenex.models_sigmaInv _))
      simpa using this
    use fun w y x u ↦ M ⊧/![w, y, x, u] θ.val
    and_intros
    · apply (Bounding.definable_of_hierarchy θ.sigma_prop Empty.elim).of_iff
      intro v
      dsimp only
      rw [← Matrix.fun_eq_vec_four]
    · intro x u y
      rw [hθ x u y]
      apply exists_congr
      intro w
      simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using sigmaZero_absolute M θ ![w, y, x, u]
  use fun s x u y ↦ ∃ w ≤ s, T w y x u
  and_intros
  · definability
  · intro n
    have hS : ∀ᶠ S : ℕ in Filter.atTop, ∀ x ≤ n, ∀ u ≤ n, ∃ w ≤ S, T w (x ^ u : ℕ) x u := by
      apply (Set.finite_le_nat n).eventually_all.mpr
      intro x hx
      apply (Set.finite_le_nat n).eventually_all.mpr
      intro u hu
      obtain ⟨w, hw⟩ := (hTn x u _).mp rfl
      apply Filter.eventually_atTop.mpr
      use w
      intro S hS
      use w
    obtain ⟨S, hS⟩ := hS.exists
    use S
    intro x hx u hu y
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨w, rfl⟩ := eq_nat_of_le_nat hw
      exact (hTn x u y).mpr ⟨w, h⟩
    · rintro rfl
      obtain ⟨w, hw, h⟩ := hS x hx u hu
      use w
      and_intros
      · exact_mod_cast hw
      · exact h

/-- In a model of `𝗣𝗔⁻` with `𝚺ᴬ₀`-overspill, some `𝚺ᴬ₀`-definable relation agrees with `y = x ^ p`
for every standard `p` and all `x` and `y` below some nonstandard element. -/
lemma exists_Delta0_pow_of_delta0Overspill (hM : Delta0Overspill M) :
    ∃ r : NonstandardElement M, ∃ P : M → M → M → Prop, 𝚺ᴬ₀.DefinableRel₃ P ∧
      ∀ p : ℕ, ∀ x ≤ (r : M), ∀ y ≤ (r : M), P x p y ↔ y = x ^ p := by
  obtain ⟨Ψ, hΨ, hΨn⟩ := exists_Delta0_approximating_pow (M := M)
  have hstep (s b : M) (m : ℕ) (hb : 1 ≤ b) (h : ∀ x ≤ b, ∀ y ≤ b, Ψ s x m y ↔ y = x ^ m)
      (x : M) (hx : x ≤ b) (y : M) (hy : y ≤ b) :
      (∃ z ≤ b, Ψ s x m z ∧ z * x = y) ↔ y = x ^ (m + 1) := by
    constructor
    · rintro ⟨z, hz, hzx, rfl⟩
      rw [(h x hx z hz).mp hzx, pow_succ]
    · rintro rfl
      have : x ^ m ≤ b := by
        rcases eq_zero_or_pos x with rfl | hx
        · exact (pow_le_one₀ le_rfl zero_le_one).trans hb
        · exact (le_mul_of_one_le_right zero_le (pos_iff_one_le.mp hx)).trans hy
      use x ^ m
      and_intros
      · exact this
      · exact (h x hx _ this).mpr rfl
      · exact (pow_succ x m).symm
  obtain ⟨⟨a, ha⟩, -⟩ := hM (fun _ ↦ True) (by definability) fun _ ↦ trivial
  obtain ⟨⟨r, hr⟩, hρ⟩ := hM (fun r ↦ ∃ s ≤ a, ∀ m < r, ∀ x ≤ r, ∀ y ≤ r,
      (Ψ s x 0 y ↔ y = 1) ∧ (Ψ s x (m + 1) y ↔ ∃ z ≤ r, Ψ s x m z ∧ z * x = y))
      (by definability) <| by
    intro n
    obtain ⟨S, hS⟩ := hΨn n
    have h (u : ℕ) (hu : u ≤ n) : ∀ x ≤ (n : M), ∀ y ≤ (n : M), Ψ S x u y ↔ y = x ^ u := by
      intro x hx y hy
      obtain ⟨x, rfl⟩ := eq_nat_of_le_nat hx
      obtain ⟨y, rfl⟩ := eq_nat_of_le_nat hy
      rw [hS x (Nat.cast_le.mp hx) u hu y, ← Nat.cast_pow, Nat.cast_inj]
    use S
    and_intros
    · exact (ha S).le
    · intro m hm x hx y hy
      obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hm
      have hm : m < n := Nat.cast_lt.mp hm
      and_intros
      · simpa using h 0 (Nat.zero_le n) x hx y hy
      · rw [← Nat.cast_succ, h (m + 1) hm x hx y hy,
          hstep S n m (by exact_mod_cast hm.pos) (h m hm.le) x hx y hy]
  obtain ⟨s, -, hs⟩ := hρ r le_rfl
  use ⟨r, hr⟩, Ψ s
  and_intros
  · definability
  · intro p
    induction p with
    | zero =>
      intro x hx y hy
      simpa using (hs 0 (hr 0) x hx y hy).1
    | succ p ih =>
      intro x hx y hy
      rw [Nat.cast_succ, (hs p (hr p) x hx y hy).2,
        hstep s r p (by exact_mod_cast (hr 1).le) ih x hx y hy]

/-- The multiplication of a model of `𝗣𝗔⁻` satisfying overspill for `𝚺ᴬ₀` formulas and the standard
cut, transported to `ℕ` along a bijection, is not computable.
- [Kay91, §11.3] -/
theorem not_computable_mul_of_delta0Overspill (hM : Delta0Overspill M) (e : M ≃ ℕ) :
    ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a * e.symm b)) := by
  obtain ⟨r, P, hP, hPr⟩ := exists_Delta0_pow_of_delta0Overspill hM
  have hle (t : M) {p : ℕ} (hp : p ≠ 0) : t ≤ t ^ p := by
    rcases eq_zero_or_pos t with rfl | ht
    · simp
    · exact le_self_pow₀ (pos_iff_one_le.mp ht) hp
  have hpow (s : M) (hs : s ≤ r) {p : ℕ} (hp : p ≠ 0) : (∃ x ≤ s, P x p s) ↔ ∃ t, s = t ^ p := by
    constructor
    · rintro ⟨x, hx, h⟩
      use x
      exact (hPr p x (hx.trans hs) s hs).mp h
    · rintro ⟨t, rfl⟩
      use t
      and_intros
      · exact hle t hp
      · exact (hPr p t ((hle t hp).trans hs) _ hs).mpr rfl
  apply not_computable_of_delta0Overspill hM e (· * ·) 1 (R := fun u s ↦ ∃ x ≤ s, P x u s)
    (by definability) r
  · intro s hs p hp
    rw [hpow s hs hp.ne_zero]
    simp [mul_right_iterate]
  · intro N
    use 2 ^ N
    intro p hp
    rw [hpow _ (r.2 _).le hp.ne_zero]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨t, rfl⟩ := eq_nat_of_le_nat (ht ▸ hle t hp.ne_zero)
      replace ht : 2 ^ N = t ^ p := by exact_mod_cast ht
      obtain ⟨j, -, hj⟩ :=
        (dvd_prime_pow Nat.prime_two.prime N).mp (ht ▸ dvd_pow_self t hp.ne_zero)
      rw [associated_iff_eq.mp hj, ← pow_mul] at ht
      exact Dvd.intro_left j (Nat.pow_right_injective le_rfl ht).symm
    · rintro ⟨c, rfl⟩
      use 2 ^ c
      push_cast
      rw [← pow_mul, mul_comm]

end PeanoMinus

section ISigma1

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The addition of a nonstandard model of `𝗜𝚺₁`, transported to `ℕ` along a bijection, is not
computable.
- [Ten59]
- [Kay91, Theorem 11.7] -/
theorem not_computable_add [IsNonstandard M] (e : M ≃ ℕ) :
    ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a + e.symm b)) :=
  not_computable_add_of_delta0Overspill delta0Overspill e

/-- The multiplication of a nonstandard model of `𝗜𝚺₁`, transported to `ℕ` along a bijection, is
not computable.
- [Ten59]
- [Kay91, Theorem 11.7] -/
theorem not_computable_mul [IsNonstandard M] (e : M ≃ ℕ) :
    ¬Computable₂ (fun a b : ℕ ↦ e (e.symm a * e.symm b)) :=
  not_computable_mul_of_delta0Overspill delta0Overspill e

end ISigma1

end FFL.FirstOrder.Arithmetic
