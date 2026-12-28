module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Omega1.Nuon
public import Mathlib.Analysis.Real.Cardinality

/-!
# The number of cuts of a model of arithmetic

The number of proper cuts, and of proper closed cuts, of a countable nonstandard model.

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Cardinal

universe u

section IOpen

variable {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻] {a : M}

/-- The elements `x` with `x ≤ (m / n) * a` for some rational `m / n < t`. -/
private def scaledCut (ha : IsNonstandardElement a) (t : ℝ) : Cut M where
  carrier := {x | ∃ m n : ℕ, (m : ℝ) < t * n ∧ (n : M) * x ≤ m * a}
  succ_mem := by
    rintro x ⟨m, n, hmn, hx⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t * n - m))
    have h₁ : 1 < k * (t * n - m) := (div_lt_iff₀ (sub_pos.mpr hmn)).mp hk
    use k * m + 1, k * n
    and_intros
    · push_cast
      linarith
    · calc
        ((k * n : ℕ) : M) * (x + 1) = k * (n * x) + (k * n : ℕ) := by
          push_cast
          ring
        _ ≤ k * (m * a) + a := by
          gcongr
          exact (ha _).le
        _ = ((k * m + 1 : ℕ) : M) * a := by
          push_cast
          ring
  mem_of_lt := by
    rintro x y hxy ⟨m, n, hmn, hy⟩
    exact ⟨m, n, hmn, le_trans (by gcongr) hy⟩

private lemma exists_mem_scaledCut (ha : IsNonstandardElement a) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) : ∃ x ∈ (scaledCut ha t).carrier, x ∉ (scaledCut ha s).carrier := by
  obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
  have hq : 0 < q := by exact_mod_cast hs.trans_lt hsq
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr hq).le
  have hpq : (p : ℝ) = q * q.den := by
    have := Rat.mul_den_eq_num q
    rw [hp] at this
    exact_mod_cast this.symm
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hd' : (0 : M) < q.den := by exact_mod_cast q.den_pos
  use p * a / q.den
  and_intros
  · exact ⟨p, q.den, hpq ▸ mul_lt_mul_of_pos_right hqt hd, mul_div_le _ _⟩
  · rintro ⟨m, n, hmn, h⟩
    have h₁ : q.den * m + 1 ≤ n * p := by
      have : (q.den * m : ℝ) < n * p := calc
        (q.den * m : ℝ) < q.den * (s * n) := by gcongr
        _ ≤ q.den * (q * n) := by gcongr
        _ = n * p := by
          rw [hpq]
          ring
      exact_mod_cast this
    have h₂ : (n : M) * (p * a) < n * p * a := calc
      (n : M) * (p * a) ≤ n * (q.den * (p * a / q.den + 1)) :=
        mul_le_mul_of_nonneg_left (lt_mul_div _ hd').le zero_le
      _ = q.den * (n * (p * a / q.den)) + (q.den * n : ℕ) := by
        push_cast
        ring
      _ < q.den * (m * a) + a := add_lt_add_of_le_of_lt (by gcongr) (ha _)
      _ = ((q.den * m + 1 : ℕ) : M) * a := by
        push_cast
        ring
      _ ≤ ((n * p : ℕ) : M) * a := by gcongr
      _ = n * p * a := by rw [Nat.cast_mul]
    exact h₂.ne (mul_assoc _ _ _).symm

/-- At least continuum many cuts omit a given nonstandard element. -/
lemma continuum_le_mk_cut_not_mem (ha : IsNonstandardElement a) :
    𝔠 ≤ #{I : Cut M // 0 ∈ I.carrier ∧ a ∉ I.carrier} := by
  have h₁ (t : Set.Ioo (0 : ℝ) 1) :
      0 ∈ (scaledCut ha t).carrier ∧ a ∉ (scaledCut ha t).carrier := by
    obtain ⟨t, ht₀, ht₁⟩ := t
    and_intros
    · exact ⟨0, 1, by simpa using ht₀, by simp⟩
    · rintro ⟨m, n, hmn, h⟩
      have h₂ : n ≤ m := by
        simpa using le_of_mul_le_mul_right h (by simpa using ha 0)
      have h₃ : (n : ℝ) ≤ m := by exact_mod_cast h₂
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h₂ : Function.Injective fun t : Set.Ioo (0 : ℝ) 1 ↦
      (⟨scaledCut ha t, h₁ t⟩ : {I : Cut M // 0 ∈ I.carrier ∧ a ∉ I.carrier}) := by
    apply Function.Injective.of_lt_imp_ne
    intro s t hst h
    obtain ⟨x, hx, hx'⟩ := exists_mem_scaledCut ha s.property.1.le hst
    have h₃ : scaledCut ha s = scaledCut ha t := congrArg Subtype.val h
    exact hx' (h₃ ▸ hx)
  simpa [mk_Ioo_real] using lift_mk_le_lift_mk_of_injective h₂

variable (M) in
/-- A countable nonstandard model of `𝗜𝗢𝗽𝗲𝗻` has continuum many proper cuts.
- [Kay91] -/
theorem mk_properCut [Countable M] [IsNonstandard M] : #{I : Cut M // I.Proper} = 𝔠 := by
  apply le_antisymm
  · calc
      _ ≤ #(Set M) := mk_le_of_injective (f := fun I ↦ I.val.carrier) fun I J h ↦
        Subtype.ext <| Cut.ext h
      _ ≤ 𝔠 := by
        rw [mk_set, ← two_power_aleph0]
        exact power_le_power_left two_ne_zero mk_le_aleph0
  · obtain ⟨a, ha⟩ := Classical.arbitrary (NonstandardElement M)
    exact (continuum_le_mk_cut_not_mem ha).trans <| mk_subtype_mono fun I hI ↦ ⟨hI.1, a, hI.2⟩

end IOpen

section ISigma0

variable {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma Cut.length_length_mem_of_le {I : Cut M} {x y z : M} (hx : ‖‖x‖‖ ∈ I.carrier)
    (hy : ‖‖y‖‖ ∈ I.carrier) (hz : ‖z‖ ≤ 2 * ‖max x y‖) : ‖‖z‖‖ ∈ I.carrier := by
  have h₁ : ‖‖max x y‖‖ ∈ I.carrier := by
    rcases max_choice x y with h | h <;> rwa [h]
  rcases (Arithmetic.zero_le (max x y)).eq_or_lt with h₂ | h₂
  · exact I.mem_of_le (length_monotone (by simpa [← h₂] using hz)) h₁
  · apply I.mem_of_le _ (I.succ_mem h₁)
    rw [← length_two_mul_of_pos (length_pos_iff.mpr h₂)]
    exact length_monotone hz

private lemma length_add_le_two_mul (x y : M) : ‖x + y‖ ≤ 2 * ‖max x y‖ := by
  have h₁ : x + y ≤ 2 * max x y := by
    rw [two_mul]
    exact add_le_add (le_max_left x y) (le_max_right x y)
  rcases (Arithmetic.zero_le (max x y)).eq_or_lt with h₂ | h₂
  · simpa [← h₂] using h₁
  · calc
      ‖x + y‖ ≤ ‖2 * max x y‖ := length_monotone h₁
      _ = ‖max x y‖ + 1 := length_two_mul_of_pos h₂
      _ ≤ 2 * ‖max x y‖ := by
        rw [two_mul]
        exact add_le_add le_rfl (pos_iff_one_le.mp (length_pos_iff.mpr h₂))

private lemma length_mul_le_two_mul (x y : M) : ‖x * y‖ ≤ 2 * ‖max x y‖ := calc
  ‖x * y‖ ≤ ‖x‖ + ‖y‖ := length_mul_le x y
  _ ≤ 2 * ‖max x y‖ := by
    rw [two_mul]
    exact add_le_add (length_monotone (le_max_left x y)) (length_monotone (le_max_right x y))

/-- The elements `x` with `‖‖x‖‖` in a cut, as a closed cut. -/
def Cut.comapLengthLength (I : Cut M) (h₀ : 0 ∈ I.carrier) : ClosedCut M where
  carrier := {x | ‖‖x‖‖ ∈ I.carrier}
  succ_mem := by
    intro x hx
    exact length_length_mem_of_le hx (by simpa using I.succ_mem h₀) (length_add_le_two_mul x 1)
  mem_of_lt hxy hy := I.mem_of_le (length_monotone (length_monotone hxy.le)) hy
  zero_mem := by simpa using h₀
  one_mem := by simpa using I.succ_mem h₀
  add_mem := by
    intro x y hx hy
    exact length_length_mem_of_le hx hy (length_add_le_two_mul x y)
  mul_mem := by
    intro x y hx hy
    exact length_length_mem_of_le hx hy (length_mul_le_two_mul x y)

@[simp]
lemma Cut.mem_comapLengthLength {I : Cut M} {h₀ : 0 ∈ I.carrier} {x : M} :
    x ∈ (I.comapLengthLength h₀).carrier ↔ ‖‖x‖‖ ∈ I.carrier := Iff.rfl

@[simp]
lemma isNonstandardElement_length {a : M} :
    IsNonstandardElement ‖a‖ ↔ IsNonstandardElement a := by
  constructor
  · exact fun h n ↦ (h n).trans_le (length_le a)
  · intro h n
    by_contra! hn
    obtain ⟨k, rfl⟩ := exists_natCast_of_length_le n hn
    exact lt_irrefl _ (h k)

variable (M) in
/-- A countable nonstandard model of `𝗜𝚺₀` has continuum many proper cuts closed under addition and
multiplication.
- [Kay91] -/
theorem mk_properClosedCut [Countable M] [IsNonstandard M] :
    #{I : ClosedCut M // I.Proper} = 𝔠 := by
  apply le_antisymm
  · rw [← mk_properCut M]
    apply mk_le_of_injective (f := fun I ↦ ⟨I.val.toCut, I.property⟩)
    intro I J h
    exact Subtype.ext <| ClosedCut.ext <| congrArg (fun K ↦ K.val.carrier) h
  · obtain ⟨a, ha⟩ := Classical.arbitrary (NonstandardElement M)
    apply (continuum_le_mk_cut_not_mem (a := ‖‖a‖‖) (by simpa using ha)).trans
    apply mk_le_of_injective (f := fun I ↦ ⟨I.val.comapLengthLength I.property.1,
      ClosedCut.zero_mem _, a, I.property.2⟩)
    intro I J h
    have h₁ (y : M) : ‖‖y‖‖ ∈ I.val.carrier ↔ ‖‖y‖‖ ∈ J.val.carrier :=
      Set.ext_iff.mp (congrArg (fun K ↦ K.val.carrier) h) y
    apply Subtype.ext
    apply Cut.ext
    ext x
    by_cases hx : x ≤ ‖‖a‖‖
    · obtain ⟨z, hz, rfl⟩ := exists_length_eq_of_le hx
      obtain ⟨y, -, rfl⟩ := exists_length_eq_of_le hz
      exact h₁ y
    · push Not at hx
      exact iff_of_false (fun h ↦ I.property.2 <| I.val.mem_of_lt hx h)
        (fun h ↦ J.property.2 <| J.val.mem_of_lt hx h)

end ISigma0

end FFL.FirstOrder.Arithmetic
