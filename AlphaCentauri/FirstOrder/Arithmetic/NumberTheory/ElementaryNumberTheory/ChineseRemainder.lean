module

public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.ElementaryNumberTheory.GreatestCommonDivisor
public import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-!
# The Chinese remainder theorem in `𝗜𝚺₁`

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic

lemma mod_eq_mod_of_dvd {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻] {a b x y : V}
    (h : a ∣ b) (hxy : x % b = y % b) : x % a = y % a := by
  rcases eq_zero_or_pos a with rfl | ha
  · obtain rfl := zero_dvd_iff.mp h
    exact hxy
  · rw [← div_add_mod x b, ← div_add_mod y b, hxy, mod_add_remove_left_of_dvd (h.mul_right _) ha,
      mod_add_remove_left_of_dvd (h.mul_right _) ha]

/-- The Chinese remainder theorem for two moduli. -/
lemma exists_mod_eq_and_mod_eq {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {a b : V}
    (h : ∀ d, d ∣ a → d ∣ b → d = 1) (x y : V) : ∃ z, z % a = x % a ∧ z % b = y % b := by
  rcases eq_zero_or_pos b with rfl | hb
  · obtain rfl := h a dvd_rfl (dvd_zero a)
    exact ⟨y, by simp⟩
  obtain ⟨z, hza, hzb, t, -, s, hs⟩ := exists_dvd_dvd_mul_eq_mul_add a hb.ne'
  obtain rfl := h z hza hzb
  obtain ⟨b, rfl⟩ := eq_succ_of_pos hb
  use x + a * (t * (x + b * y))
  constructor
  · rcases eq_zero_or_pos a with rfl | ha
    · simp
    · exact mod_add_mul' _ _ ha
  · calc (x + a * (t * (x + b * y))) % (b + 1)
      _ = (x + a * (t * (x + b * y)) + (b + 1) * y) % (b + 1) := (mod_add_mul' _ _ hb).symm
      _ = (y + (t * a + 1) * (x + b * y)) % (b + 1) := by ring_nf
      _ = (y + (b + 1) * (s * (x + b * y))) % (b + 1) := by rw [← hs, mul_comm s, mul_assoc]
      _ = y % (b + 1) := mod_add_mul' _ _ hb

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {l m : V}

/-- If the first `l` entries of the coded sequence `m` are pairwise coprime, then some `a` is
congruent to the `i`-th entry of `x` modulo the `i`-th entry of `m` for every `i < l`.
- [Kay91] -/
theorem exists_forall_mod_eq
    (h : ∀ i < l, ∀ j < l, i ≠ j → ∀ d, d ∣ znth m i → d ∣ znth m j → d = 1) (x : V) :
    ∃ a, ∀ i < l, a % znth m i = znth x i % znth m i := by
  suffices ∀ k ≤ l, ∃ a M, (∀ i < k, znth m i ∣ M ∧ a % znth m i = znth x i % znth m i) ∧
      ∀ j < l, k ≤ j → ∀ d ≤ M + znth m j, d ∣ M → d ∣ znth m j → d = 1 by
    obtain ⟨a, _, h, -⟩ := this l le_rfl
    exact ⟨a, fun i hi ↦ (h i hi).2⟩
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    exact ⟨0, 1, by simp, fun j _ _ d _ hd _ ↦ dvd_one_iff.mp hd⟩
  case succ k ih =>
    intro hk
    replace hk : k < l := succ_le_iff_lt.mp hk
    obtain ⟨a, M, h₁, h₂⟩ := ih hk.le
    replace h₂ : ∀ j < l, k ≤ j → ∀ d, d ∣ M → d ∣ znth m j → d = 1 := by
      intro j hj hkj d hdM hdm
      rcases eq_zero_or_pos (M + znth m j) with h₀ | h₀
      · obtain ⟨hM, hm⟩ := add_eq_zero.mp h₀
        exact absurd (h₂ j hj hkj 0 (by simp) (by simp [hM]) (by simp [hm])) zero_ne_one
      · exact h₂ j hj hkj d (le_of_dvd h₀ <| dvd_add hdM hdm) hdM hdm
    obtain ⟨z, hzM, hz⟩ := exists_mod_eq_and_mod_eq (h₂ k hk le_rfl) a (znth x k)
    use z, M * znth m k
    constructor
    · intro i hi
      rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
      · exact ⟨(h₁ i hi).1.mul_right _, (mod_eq_mod_of_dvd (h₁ i hi).1 hzM).trans (h₁ i hi).2⟩
      · exact ⟨dvd_mul_left _ _, hz⟩
    · intro j hj hkj d _
      replace hkj : k < j := succ_le_iff_lt.mp hkj
      exact eq_one_of_dvd_mul_of_dvd (h₂ j hj hkj.le) (h k hk j hj hkj.ne)

/-- The Chinese remainder theorem. -/
alias chineseRemainder := exists_forall_mod_eq

end FFL.FirstOrder.Arithmetic
