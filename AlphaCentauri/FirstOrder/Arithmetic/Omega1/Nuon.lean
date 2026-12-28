module

public import Foundation.FirstOrder.Arithmetic.EA.Basic
public import Foundation.FirstOrder.Arithmetic.Omega1.Nuon

/-!
# Block-coded sequences

Block-coded sequences in models of `𝗜𝚺₀ ∪ 𝝮₁`.
-/

@[expose] public section

/-! ## Pairs below `a ^ 2`, bounded exponentials and bits -/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable section

variable {V : Type*} [ORingStructure V]
  {a b c i j k k' m p q u u' v v' x y z B I P Q S S' T L L' β : V}

lemma add_mul_lt_mul_of_lt [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hu : u < a) (hv : v < b) : u + a * v < a * b := calc
  u + a * v < a + a * v := by simpa using hu
  _ = a * (v + 1) := by rw [mul_add, mul_one, add_comm]
  _ ≤ a * b := mul_le_mul_left (succ_le_iff_lt.mpr hv)

section

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

lemma add_mul_eq_add_mul_iff (hu : u < a) (hu' : u' < a) :
    u + a * v = u' + a * v' ↔ u = u' ∧ v = v' := by
  have hmod : ∀ {u v : V}, u < a → (u + a * v) % a = u := by
    intro u v hu
    rw [add_comm, mul_comm, mod_mul_add_of_lt _ _ hu]
  have hdiv : ∀ {u v : V}, u < a → (u + a * v) / a = v := by
    intro u v hu
    rw [add_comm, mul_comm, div_mul_add _ _ hu]
  constructor
  · intro h
    constructor
    · rw [← hmod (v := v) hu, ← hmod (v := v') hu', h]
    · rw [← hdiv (v := v) hu, ← hdiv (v := v') hu', h]
  · rintro ⟨rfl, rfl⟩
    rfl

lemma bexp_succ (h : x + 1 < ‖b‖) : bexp b (x + 1) = 2 * bexp b x :=
  bexp_eq_of_exp h (exp_bexp_of_lt (lt_of_le_of_lt le_self_add h)).succ

lemma fbit_zero_eq_mod_two (x : V) : fbit x 0 = x % 2 := by
  rcases (Arithmetic.zero_le x).eq_or_lt with rfl | hx
  · simp
  · simp [fbit, bexp_pos_zero hx]

lemma fbit_succ_eq_fbit_div_two (x i : V) : fbit x (i + 1) = fbit (x / 2) i := by
  rcases mod_two x with h | h <;>
  · conv_lhs => rw [← div_add_mod x 2, h]
    simp

lemma fbit_ext (h : ∀ i, fbit x i = fbit y i) : x = y := by
  have key : ∀ z, z ≤ x + y → ∀ u ≤ z, ∀ w ≤ z, (∀ i ≤ x + y, fbit u i = fbit w i) → u = w := by
    intro z
    induction z using ISigma0.order_induction
    · definability
    case _ z IH =>
      intro hz u hu w hw hb
      rcases (Arithmetic.zero_le z).eq_or_lt with rfl | hz0
      · rw [nonpos_iff_eq_zero.mp hu, nonpos_iff_eq_zero.mp hw]
      have hhalf : ∀ i ≤ x + y, fbit (u / 2) i = fbit (w / 2) i := by
        intro i hi
        rcases hi.lt_or_eq with hi | rfl
        · rw [← fbit_succ_eq_fbit_div_two, ← fbit_succ_eq_fbit_div_two]
          exact hb (i + 1) (succ_le_iff_lt.mpr hi)
        · have hle : ∀ {v : V}, v ≤ z → ‖v / 2‖ ≤ x + y := fun {v} hv ↦
            (length_le _).trans <| (div_le v 2).trans <| hv.trans hz
          rw [fbit_eq_zero_of_le (hle hu), fbit_eq_zero_of_le (hle hw)]
      have hlt : z / 2 < z := div_lt_of_pos_of_one_lt hz0 one_lt_two
      have := IH (z / 2) hlt (hlt.le.trans hz) (u / 2) (div_monotone hu 2) (w / 2)
        (div_monotone hw 2) hhalf
      have hmod : u % 2 = w % 2 := by
        rw [← fbit_zero_eq_mod_two, ← fbit_zero_eq_mod_two]
        exact hb 0 (Arithmetic.zero_le _)
      rw [← div_add_mod u 2, ← div_add_mod w 2, this, hmod]
  exact key (x + y) le_rfl x le_self_add y le_add_self fun i _ ↦ h i

lemma length_mul_le (u v : V) : ‖u * v‖ ≤ ‖u‖ + ‖v‖ := by
  rcases (Arithmetic.zero_le u).eq_or_lt with rfl | hu
  · simp
  rcases (Arithmetic.zero_le v).eq_or_lt with rfl | hv
  · simp
  obtain ⟨a, -, ha, hua⟩ := log_pos hu
  obtain ⟨b, -, hb, hvb⟩ := log_pos hv
  have H := (ha.add_mul hb).add_mul Exponential.exponential_two_four
  have hlt : u * v < a * b * 4 := calc
    u * v < 2 * a * (2 * b) := mul_lt_mul'' hua hvb (Arithmetic.zero_le _) (Arithmetic.zero_le _)
    _ = a * b * (2 * 2) := (mul_mul_mul_comm ..).trans (mul_comm ..)
    _ = a * b * 4 := by simp [← two_add_two_eq_four, two_mul]
  have := (H.lt_iff_log_lt (mul_pos hu hv)).mp hlt
  rw [← one_add_one_eq_two, ← add_assoc, ← le_iff_lt_succ] at this
  rw [length_of_pos hu, length_of_pos hv, length_of_pos (mul_pos hu hv)]
  calc
    log (u * v) + 1 ≤ log u + log v + 1 + 1 := by simpa using this
    _ = log u + 1 + (log v + 1) := by simp [add_assoc, add_left_comm, add_comm]

lemma length_add_length_le (hu : 0 < u) (hv : 0 < v) : ‖u‖ + ‖v‖ ≤ ‖u * v‖ + 1 := by
  obtain ⟨a, hau, ha, -⟩ := log_pos hu
  obtain ⟨b, hbv, hb, -⟩ := log_pos hv
  have := (le_iff_le_log_of_exp (ha.add_mul hb) (mul_pos hu hv)).mp
    (mul_le_mul hau hbv (Arithmetic.zero_le _) (Arithmetic.zero_le _))
  rw [length_of_pos hu, length_of_pos hv, length_of_pos (mul_pos hu hv)]
  simpa [add_assoc, add_left_comm, add_comm] using this

lemma exists_length_eq_of_le (h : x ≤ ‖a‖) : ∃ y ≤ a, ‖y‖ = x := by
  rcases zero_or_succ x with rfl | ⟨x, rfl⟩
  · exact ⟨0, by simp⟩
  · exact ⟨bexp a x, bexp_le_self a x, len_bexp (succ_le_iff_lt.mp h)⟩

lemma exists_natCast_of_length_le (j : ℕ) (h : ‖x‖ ≤ j) : ∃ k : ℕ, x = k := by
  induction j generalizing x with
  | zero =>
    use 0
    simpa using h
  | succ j ih =>
    rcases (Arithmetic.zero_le x).eq_or_lt with rfl | hx
    · use 0
      simp
    have hx₂ : 2 * (x / 2) + x % 2 = x := div_add_mod x 2
    rcases (Arithmetic.zero_le (x / 2)).eq_or_lt with h₀ | h₀
    · rw [← h₀, mul_zero, zero_add] at hx₂
      have : x ≤ 1 := lt_two_iff_le_one.mp (hx₂ ▸ mod_lt x two_pos)
      use 1
      simpa using le_antisymm this (pos_iff_one_le.mp hx)
    have hlen : ‖x‖ = ‖x / 2‖ + 1 := by
      rcases mod_two x with h₁ | h₁
      · rw [h₁, add_zero] at hx₂
        rw [← length_two_mul_of_pos h₀, hx₂]
      · rw [h₁] at hx₂
        rw [← length_two_mul_add_one (x / 2), hx₂]
    obtain ⟨k, hk⟩ := ih (x := x / 2) (by
      rw [hlen, Nat.cast_succ] at h
      exact (add_le_add_iff_right 1).mp h)
    rcases mod_two x with h₁ | h₁
    · use 2 * k
      rw [h₁, add_zero, hk] at hx₂
      simpa using hx₂.symm
    · use 2 * k + 1
      rw [h₁, hk] at hx₂
      simpa using hx₂.symm

end

/-! ## Block-coded sequences

Over a model of `𝗜𝚺₀ ∪ 𝝮₁`, `S` codes a sequence of length `i` whose entries are the blocks of width
`‖a‖` of `S` below `2 ^ (i * ‖a‖)`, read off by `Nuon.ext`.
-/

lemma exists_exponential_mul_length [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (i a : V) : ∃ b, Exponential (i * ‖a‖) b :=
  ElementaryArithmetic.exponential_total _

section

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ ∪ 𝝮₁]

private lemma mod_mul_eq_mod_add (S : V) (hp : 0 < p) (hβ : 0 < β) :
    S % (p * β) = S % p + (S / p % β) * p := by
  have e₁ : p * (S / p) + S % p = S := div_add_mod S p
  have e₂ : β * (S / p / β) + S / p % β = S / p := div_add_mod (S / p) β
  have h₁ : S = (S / p / β) * (p * β) + ((S / p % β) * p + S % p) := calc
    S = p * (S / p) + S % p                         := e₁.symm
    _ = p * (β * (S / p / β) + S / p % β) + S % p   := by rw [e₂]
    _ = (S / p / β) * (p * β) + ((S / p % β) * p + S % p) := by grind
  have hr : S % p < p := mod_lt S hp
  have ht : S / p % β < β := mod_lt (S / p) hβ
  have h₂ : (S / p % β) * p + S % p < p * β := calc
    (S / p % β) * p + S % p < (S / p % β) * p + p := by simpa using hr
    _                       = (S / p % β + 1) * p := by grind
    _                       ≤ β * p               := mul_le_mul_right (succ_le_iff_lt.mpr ht)
    _                       = p * β               := mul_comm β p
  calc
    S % (p * β) = ((S / p / β) * (p * β) + ((S / p % β) * p + S % p)) % (p * β) := by rw [← h₁]
    _           = (S / p % β) * p + S % p := mod_mul_add_of_lt _ _ h₂
    _           = S % p + (S / p % β) * p := add_comm _ _

private lemma mod_add_div_mul_eq (S q : V) : S % q + S / q * q = S := by
  rw [mul_comm (S / q) q, add_comm]
  exact div_add_mod S q

private lemma bexp_succ_mul_length (h : (k + 1) * ‖a‖ < ‖b‖) :
    bexp b ((k + 1) * ‖a‖) = bexp b (k * ‖a‖) * (a ⨳ 1) := by
  have hsum : k * ‖a‖ + ‖a‖ < ‖b‖ := by simpa [add_mul] using h
  rw [show (k + 1) * ‖a‖ = k * ‖a‖ + ‖a‖ by simp [add_mul], bexp_add hsum]
  congr 1
  exact bexp_eq_of_exp (lt_of_le_of_lt le_add_self hsum) (exponential_smash_one a)

private lemma mod_add_mul_lt (hP : 0 < P) (hv : v < c) (hQ : Q = P * c) : S % P + v * P < Q := by
  calc S % P + v * P < P + v * P := add_lt_add_left (mod_lt S hP) _
    _ = (v + 1) * P := by grind
    _ ≤ c * P := mul_le_mul_right (succ_le_iff_lt.mpr hv)
    _ = Q := by rw [hQ, mul_comm]

private lemma add_div_mul_lt (hQ : Q ∣ B) (hS : S < B) (hT : T < Q) : T + S / Q * Q < B := by
  obtain ⟨D, hD⟩ := hQ
  have hcD : S / Q < D := by
    by_contra h
    have h₁ : Q * D ≤ Q * (S / Q) := mul_le_mul_left (not_lt.mp h)
    have h₂ : Q * (S / Q) ≤ S := le_self_add.trans_eq (div_add_mod S Q)
    exact absurd hS (not_lt.mpr (hD ▸ h₁.trans h₂))
  calc T + S / Q * Q < Q + S / Q * Q := add_lt_add_left hT _
    _ = (S / Q + 1) * Q := by grind
    _ ≤ D * Q := mul_le_mul_right (succ_le_iff_lt.mpr hcD)
    _ = B := (mul_comm _ _).trans hD.symm

namespace Nuon

lemma ext_ext (hb : Exponential (i * ‖a‖) b) (hS : S < b) (hS' : S' < b)
    (h : ∀ j < i, Nuon.ext a S j = Nuon.ext a S' j) : S = S' := by
  have hib : i * ‖a‖ < ‖b‖ := by simp [hb.length_eq]
  have key : ∀ k ≤ i, S % bexp b (k * ‖a‖) = S' % bexp b (k * ‖a‖) := by
    intro k
    induction k using ISigma0.succ_induction
    · definability
    case zero => intro _; simp [bexp_pos_zero hb.range_pos]
    case succ k IH =>
      intro hk
      have hk' : k < i := succ_le_iff_lt.mp hk
      have hk₁ : (k + 1) * ‖a‖ < ‖b‖ := lt_of_le_of_lt (mul_le_mul_right hk) hib
      have hkb : k * ‖a‖ < ‖b‖ := lt_of_le_of_lt (mul_le_mul_right le_self_add) hk₁
      have hβ := bexp_succ_mul_length (a := a) hk₁
      have hp : 0 < bexp b (k * ‖a‖) := bexp_pos hkb
      have IHk : S % bexp b (k * ‖a‖) = S' % bexp b (k * ‖a‖) := IH (le_trans (by simp) hk)
      rw [hβ, mod_mul_eq_mod_add S hp (smash_pos a 1), mod_mul_eq_mod_add S' hp (smash_pos a 1),
        ext_eq_of_gt hkb, ext_eq_of_gt hkb, IHk, h k hk']
  have := key i le_rfl
  rwa [bexp_eq_of_exp hib hb, mod_eq_self_of_lt hS, mod_eq_self_of_lt hS'] at this

end Nuon

lemma exists_update (hS : S < I ⨳ a) (hj : j < ‖I‖) (hv : v < a ⨳ 1) :
    ∃ S' < I ⨳ a, Nuon.ext a S' j = v ∧ ∀ l ≤ ‖I‖, l ≠ j → Nuon.ext a S' l = Nuon.ext a S l := by
  have hj1 : j + 1 ≤ ‖I‖ := succ_le_iff_lt.mpr hj
  have hjI : j ≤ ‖I‖ := le_of_lt hj
  have hPlen : j * ‖a‖ < ‖I ⨳ a‖ := Nuon.mul_len_lt_len_smash hjI
  have hQlen : (j + 1) * ‖a‖ < ‖I ⨳ a‖ := Nuon.mul_len_lt_len_smash hj1
  have hBlen : ‖I‖ * ‖a‖ < ‖I ⨳ a‖ := Nuon.mul_len_lt_len_smash le_rfl
  have hβ := bexp_succ_mul_length (a := a) hQlen
  have hPpos : 0 < bexp (I ⨳ a) (j * ‖a‖) := bexp_pos hPlen
  have hQpos : 0 < bexp (I ⨳ a) ((j + 1) * ‖a‖) := bexp_pos hQlen
  have hdvd : bexp (I ⨳ a) ((j + 1) * ‖a‖) ∣ I ⨳ a := by
    have := Pow2.dvd_of_le (bexp_pow2 hQlen) (bexp_pow2 hBlen)
      ((bexp_monotone_le hQlen hBlen).mpr (mul_le_mul_right hj1))
    rwa [bexp_eq_smash] at this
  have hT := mod_add_mul_lt (S := S) hPpos hv hβ
  have hTlen : ‖S % bexp (I ⨳ a) (j * ‖a‖) + v * bexp (I ⨳ a) (j * ‖a‖)‖ ≤ (j + 1) * ‖a‖ :=
    (exp_bexp_of_lt hQlen).lt_iff_len_le.mp hT
  have hSQlen : ‖S % bexp (I ⨳ a) ((j + 1) * ‖a‖)‖ ≤ (j + 1) * ‖a‖ :=
    (exp_bexp_of_lt hQlen).lt_iff_len_le.mp (mod_lt _ hQpos)
  use S % bexp (I ⨳ a) (j * ‖a‖) + v * bexp (I ⨳ a) (j * ‖a‖) +
    S / bexp (I ⨳ a) ((j + 1) * ‖a‖) * bexp (I ⨳ a) ((j + 1) * ‖a‖),
    add_div_mul_lt hdvd hS hT
  and_intros
  · rw [Nuon.ext_add₁_bexp (i := j + 1) hj1 (by simp)]
    exact Nuon.ext_append_last I a S hjI (lt_smash_one_iff.mp hv)
  · intro l hl hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nuon.ext_add₁_bexp (i := j + 1) hj1 (lt_trans hlt (by simp))]
      exact Nuon.ext_append_lt I a S hjI hlt
    · obtain ⟨k, rfl⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr hgt)
      have h1 := Nuon.ext_add₂_bexp (I := I) (L := a) (i := j + 1) (j := k)
        (S₁ := S % bexp (I ⨳ a) (j * ‖a‖) + v * bexp (I ⨳ a) (j * ‖a‖))
        (S₂ := S / bexp (I ⨳ a) ((j + 1) * ‖a‖)) hl hTlen
      have h2 := Nuon.ext_add₂_bexp (I := I) (L := a) (i := j + 1) (j := k)
        (S₁ := S % bexp (I ⨳ a) ((j + 1) * ‖a‖))
        (S₂ := S / bexp (I ⨳ a) ((j + 1) * ‖a‖)) hl hSQlen
      rw [mod_add_div_mul_eq] at h2
      exact h1.trans h2.symm

lemma exists_swap (hS : S < I ⨳ a) (hj : j < ‖I‖) (hk : k < ‖I‖) :
    ∃ S' < I ⨳ a, Nuon.ext a S' j = Nuon.ext a S k ∧ Nuon.ext a S' k = Nuon.ext a S j ∧
      ∀ l ≤ ‖I‖, l ≠ j → l ≠ k → Nuon.ext a S' l = Nuon.ext a S l := by
  have hv : ∀ l, Nuon.ext a S l < a ⨳ 1 := fun l => mod_lt _ (smash_pos a 1)
  obtain ⟨S₁, hS₁, h₁j, h₁l⟩ := exists_update hS hj (hv k)
  obtain ⟨S₂, hS₂, h₂k, h₂l⟩ := exists_update hS₁ hk (hv j)
  use S₂
  and_intros
  · exact hS₂
  · rcases eq_or_ne j k with rfl | hjk
    · exact h₂k
    · exact (h₂l j (le_of_lt hj) hjk).trans h₁j
  · exact h₂k
  · intro l hl hlj hlk
    exact (h₂l l hl hlk).trans (h₁l l hl hlj)

lemma ext_mod_smash (hj : j < ‖I‖) : Nuon.ext a (S % (I ⨳ a)) j = Nuon.ext a S j := by
  have h := Nuon.ext_add₁_bexp (I := I) (L := a) (i := ‖I‖) (j := j)
    (S₁ := S % (I ⨳ a)) (S₂ := S / (I ⨳ a)) le_rfl hj
  rw [bexp_eq_smash, mod_add_div_mul_eq] at h
  exact h.symm

lemma ext_div_pow2 (hm : k + m ≤ ‖I‖) (hq : Exponential (k * ‖a‖) q) :
    Nuon.ext a (S / q) m = Nuon.ext a S (k + m) := by
  have hk : k ≤ ‖I‖ := le_self_add.trans hm
  have hqb : bexp (I ⨳ a) (k * ‖a‖) = q := bexp_eq_of_exp (Nuon.mul_len_lt_len_smash hk) hq
  have hS₁ : ‖S % q‖ ≤ k * ‖a‖ := hq.lt_iff_len_le.mp (mod_lt S hq.range_pos)
  have h := Nuon.ext_add₂_bexp (I := I) (L := a) (i := k) (j := m) (S₁ := S % q)
    (S₂ := S / q) hm hS₁
  rw [hqb, mod_add_div_mul_eq] at h
  exact h.symm

lemma ext_mod_pow2 (hk : k ≤ ‖I‖) (hm : m < k) (hq : Exponential (k * ‖a‖) q) :
    Nuon.ext a (S % q) m = Nuon.ext a S m := by
  have hqb : bexp (I ⨳ a) (k * ‖a‖) = q := bexp_eq_of_exp (Nuon.mul_len_lt_len_smash hk) hq
  have h := Nuon.ext_add₁_bexp (I := I) (L := a) (i := k) (j := m) (S₁ := S % q)
    (S₂ := S / q) hk hm
  rw [hqb, mod_add_div_mul_eq] at h
  exact h.symm

end

end

end FFL.FirstOrder.Arithmetic
