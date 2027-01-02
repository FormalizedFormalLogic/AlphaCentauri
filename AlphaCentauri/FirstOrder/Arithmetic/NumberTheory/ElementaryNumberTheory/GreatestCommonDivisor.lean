module

public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.FermatLastTheorem.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.Prime

/-!
# Common divisors as linear combinations in `𝗜𝚺₀`

Bézout's theorem and inverses modulo a coprime number, over `𝗜𝚺₀`.

- [HP98]
- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {a b c d x y : V}

/-- Any `x` and nonzero `y` have a common divisor `z` with `s * y = t * x + z`, where `t < y`.
- [HP98] -/
lemma exists_dvd_dvd_mul_eq_mul_add (x : V) (hy : y ≠ 0) :
    ∃ z, z ∣ x ∧ z ∣ y ∧ ∃ t < y, ∃ s, s * y = t * x + z := by
  replace hy : 0 < y := pos_iff_ne_zero.mpr hy
  obtain ⟨z, ⟨hz, t, ht, h⟩, hmin⟩ := ISigma0.least_number
    (P := fun z ↦ 0 < z ∧ ∃ t < y, y ∣ t * x + z) (by definability) (x := y) ⟨hy, 0, hy, by simp⟩
  obtain ⟨y', rfl⟩ := eq_succ_of_pos hy
  have key {w u : V} (hw : y' + 1 ∣ u * x + w) : z ∣ w := by
    by_contra hzw
    -- `w % z ≡ w - (w / z) * z`, and `-1 ≡ y'` modulo `y' + 1`
    let u' := u + y' * (w / z) * t
    have h₀ : 0 < w % z := pos_iff_ne_zero.mpr <| mod_eq_zero_iff_dvd.not.mpr hzw
    refine hmin (w % z) (mod_lt w hz) ⟨h₀, u' % (y' + 1), mod_lt _ hy, ?_⟩
    apply dvd_of_dvd_add (b := (y' + 1) * (u' / (y' + 1) * x + w / z * z)) (dvd_mul_right _ _)
    have h₁ := div_add_mod u' (y' + 1)
    have h₂ := div_add_mod w z
    have h₃ : (y' + 1) * (u' / (y' + 1) * x + w / z * z) + (u' % (y' + 1) * x + w % z) =
        u * x + w + y' * (w / z) * (t * x + z) := by
      grind
    rw [h₃]
    exact dvd_add hw (h.mul_left _)
  obtain ⟨s, hs⟩ := h
  exact ⟨z, key (u := y') ⟨x, by ring⟩, key (u := 0) (by simp), t, ht, s, by rw [hs, mul_comm]⟩

/-- `x` has an inverse modulo `y` iff `x` and `y` are coprime.
- [Kay91] -/
theorem exists_mul_mod_eq_one_iff (hy : 1 < y) :
    (∃ z < y, z * x % y = 1) ↔ ∀ d, d ∣ x → d ∣ y → d = 1 := by
  have hy₀ : 0 < y := zero_lt_one.trans hy
  constructor
  · rintro ⟨z, -, h⟩ d hdx hdy
    apply dvd_one_iff.mp
    apply dvd_of_dvd_add (hdy.mul_right (z * x / y))
    rw [← h, div_add_mod]
    exact hdx.mul_left z
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      exact hy.ne' (h y (dvd_zero y) dvd_rfl)
    obtain ⟨z, hzy, hzx, t, -, s, hs⟩ := exists_dvd_dvd_mul_eq_mul_add y hx
    obtain rfl := h z hzx hzy
    use s % y, mod_lt s hy₀
    calc s % y * x % y = s * x % y := by
          rw [mod_mul hy₀, mod_mul (a := s) hy₀, mod_eq_self_of_lt (mod_lt s hy₀)]
      _ = 1 := by simp [hs, hy₀, hy]

lemma eq_one_of_dvd_mul_of_dvd (ha : ∀ d, d ∣ a → d ∣ c → d = 1) (hb : ∀ d, d ∣ b → d ∣ c → d = 1)
    (hd : d ∣ a * b) (hc : d ∣ c) : d = 1 := by
  rcases eq_zero_or_pos d with rfl | hpos
  · rcases mul_eq_zero.mp (zero_dvd_iff.mp hd) with rfl | rfl
    · exact ha 0 dvd_rfl hc
    · exact hb 0 dvd_rfl hc
  by_contra! h
  obtain ⟨p, hp, hpd⟩ := exists_isPrime_dvd <| (one_le_of_zero_lt d hpos).lt_of_ne' h
  rcases hp.dvd_mul (hpd.trans hd) with h | h
  · exact hp.1.ne' <| ha p h (hpd.trans hc)
  · exact hp.1.ne' <| hb p h (hpd.trans hc)

/-- Bézout's theorem over `𝗜𝚺₀`.
- [HP98] -/
theorem provable_bezout_ISigma0 : 𝗜𝚺₀ ⊢ bezout := by
  apply complete
  intro (V : Type) _ _
  suffices ∀ x y : V, y ≠ 0 → ∃ z s t, s * y = t * x + z ∧ z ∣ x ∧ z ∣ y by
    simpa [models_iff, bezout]
  intro x y hy
  obtain ⟨z, hzx, hzy, t, -, s, h⟩ := exists_dvd_dvd_mul_eq_mul_add x hy
  exact ⟨z, s, t, h, hzx, hzy⟩

end FFL.FirstOrder.Arithmetic
