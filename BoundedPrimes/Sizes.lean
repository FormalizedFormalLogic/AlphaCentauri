import BoundedPrimes.Growth
import BoundedPrimes.SumSchema

/-!
Quantitative choice of all the short-sum witnesses for a list of length
at most (log X)^a with entries below X^(c+1). The conservative lower bound
on log X is a standard numeral depending on a and c alone.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def rounds (a : ℕ) : ℕ := 4 * a + 7

def cutoff (a c : ℕ) : ℕ :=
  let p := rounds a + 1
  (p * (2 * p + 4) + 2) ^ 2 + 2 * (c + 1)

noncomputable def radix (X : V) : V := √(log X)

noncomputable def wordLength (X : V) (c : ℕ) : V := (log X + 1) * ((c + 1 : ℕ) : V)

/-- w, S and K are the three power witnesses needed by the summation graph. -/
def Sizes (X w S K : V) : Prop :=
  Exponential (log X) w ∧ Exponential (radix X) S ∧
  Exponential (radix X * radix X) K

variable {a c : ℕ} {X w S K N : V}

theorem sizes_exist (pos : 0 < X) : ∃ w ≤ X, ∃ S ≤ X, ∃ K ≤ X, Sizes X w S K := by
  obtain ⟨w, hw, he, _⟩ := log_pos pos
  obtain ⟨S, ⟨hs, hs'⟩, _⟩ := power_initial_segment he (sqrt_le_self (log X))
  obtain ⟨K, ⟨hk, hk'⟩, _⟩ := power_initial_segment he (sqrt_spec_le (log X))
  exact ⟨w, hw, S, hs.trans hw, K, hk.trans hw, he, hs', hk'⟩

lemma Sizes.unique {v T L : V} (s : Sizes X w S K) (s' : Sizes X v T L) :
    w = v ∧ S = T ∧ K = L :=
  ⟨s.1.uniq s'.1, s.2.1.uniq s'.2.1, s.2.2.uniq s'.2.2⟩

lemma radix_big (big : (cutoff a c : V) ≤ log X) :
    1 < radix X ∧
    ((rounds a + 1 : ℕ) : V) * (2 * ((rounds a + 1 : ℕ) : V) + 4) ≤ radix X ∧
    2 * ((c + 1 : ℕ) : V) ≤ log X := by
  let p := ((rounds a + 1 : ℕ) : V)
  have he : (p * (2 * p + 4) + 2) ^ 2 + 2 * ((c + 1 : ℕ) : V) ≤ log X := by
    simpa [cutoff, p] using big
  have hh : p * (2 * p + 4) + 2 ≤ radix X := by
    exact lt_succ_iff_le.mp (Arithmetic.sq_lt_sq.mp
      (lt_of_le_of_lt (le_trans le_self_add he) (sqrt_lt_sq (log X))))
  exact ⟨lt_of_lt_of_le one_lt_two (le_trans le_add_self hh),
    le_trans le_self_add hh, le_trans le_add_self he⟩

lemma length_fits (big : (cutoff a c : V) ≤ log X) :
    (log X) ^ a ≤ (radix X) ^ (rounds a + 1) ∧
    wordLength X c ≤ (radix X) ^ (rounds a + 1) := by
  obtain ⟨hr, _, hc⟩ := radix_big big
  have h1 : 1 ≤ log X := le_trans hr.le (sqrt_le_self _)
  have bound : (log X) ^ (a + 2) ≤ (radix X) ^ (rounds a + 1) := by
    have e : rounds a + 1 = 4 * (a + 2) := by unfold rounds; omega
    rw [e]
    exact log_length_bound hr (sqrt_lt_sq _) _
  have small : log X + 1 ≤ 2 * log X := by
    rw [two_mul]
    exact add_le_add_right h1 _
  constructor
  · exact (pow_le_pow_right₀ h1 (Nat.le_add_right a 2)).trans bound
  · apply le_trans _ bound
    calc
      wordLength X c ≤ 2 * log X * ((c + 1 : ℕ) : V) := Arithmetic.mul_le_mul_right small
      _ = log X * (2 * ((c + 1 : ℕ) : V)) := by rw [mul_comm 2 (log X), mul_assoc]
      _ ≤ log X * log X := Arithmetic.mul_le_mul_left hc
      _ = log X ^ 2 := (sq _).symm
      _ ≤ log X ^ (a + 2) := pow_le_pow_right₀ h1 (Nat.le_add_left _ _)

/-- Both short machines use a state width and block length of floor(sqrt H).
The packed single-block record is thus below X squared. -/
theorem sum_sizes (big : (cutoff a c : V) ≤ log X) (hn : N ≤ (log X) ^ a)
    (s : Sizes X w S K) :
    Short (radix X) S K (radix X) (rounds a) N ∧
    Width (radix X) S K (radix X) (rounds a) (wordLength X c) ((2 * w) ^ (c + 1)) ∧
    X ^ (c + 1) ≤ (2 * w) ^ (c + 1) := by
  obtain ⟨hr, hp, _⟩ := radix_big big
  obtain ⟨h₁, h₂⟩ := length_fits big
  have pos := zero_lt_one.trans hr
  have lt := polynomial_lt_power s.2.1 (rounds a + 1) (Nat.succ_ne_zero _) hp
  exact ⟨⟨pos, s.2.1, s.2.2, hn.trans h₁, lt_of_le_of_lt (hn.trans h₁) lt⟩,
    ⟨pos, s.2.1, s.2.2, h₂, power_scale s.1.succ (c + 1)⟩,
    pow_le_pow_left₀ (Arithmetic.zero_le X) (lt_exponential_log_self s.1).le _⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
