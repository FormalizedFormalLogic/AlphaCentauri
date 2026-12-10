module

public import Foundation.FirstOrder.Arithmetic.Exponential.Bit

/-!
# Binary digits of standard positions

Membership of a numeral in a model of $\mathsf{I}\Sigma_1$ in terms of division by numerals and by
powers.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {s t : V} {n : ℕ}

lemma exp_natCast (i : ℕ) : Exp.exp (i : V) = ((2 ^ i : ℕ) : V) := by
  rw [← nat_cast_exp, exp_nat_eq_two_pow]

lemma natCast_mem_iff :
    (n : V) ∈ s ↔ ∃ q : V, ∃ r < (2 ^ n : ℕ), s = q * ((2 ^ (n + 1) : ℕ) : V) + ↑(2 ^ n + r) := by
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
    (n : V) ∉ s ↔ ∃ q : V, ∃ r < (2 ^ n : ℕ), s = q * ((2 ^ (n + 1) : ℕ) : V) + r := by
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
    (∃ q : V, ∃ r, P r ∧ t = q * N + g r) ↔
      ∃ x : V, ∃ r, P r ∧ Exp.exp t = x ^ N * ((2 ^ g r : ℕ) : V) := by
  have h (q : V) (k : ℕ) : Exp.exp (q * k) = Exp.exp q ^ k := by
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

end FFL.FirstOrder.Arithmetic
