import BoundedPrimes.Relativized.Polynomials
import BoundedPrimes.Relativized.Hardness

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section GridSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {H L b f s w : V}

def GridSide (H s : V) : Prop := 1 < s ∧ s ≤ H ∧ H ≤ s^10 ∧ (s-1)^10 < H

noncomputable def curveDegree (s : V) := 64*(s-1)

theorem grid_exists (high : 1 < H) : ∃ s, GridSide H s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun x : V => H ≤ x^10) := by
    have e (x : V) : x^10 = ((x*x)*(x*x)*x)*((x*x)*(x*x)*x) := by
      rw [show (10 : ℕ) = 5+5 from rfl, pow_add, pow_succ x 4, pow_four_eq_sq_sq, sq, sq]
    simp only [e]
    definability
  have test : H ≤ H^10 := by simpa using pow_le_pow_right₀ high.le (by decide : 1 ≤ 10)
  obtain ⟨s, hs, least⟩ := Relativized.least_number d (x := H) test
  have gt : 1 < s := by
    by_contra! h
    exact high.not_ge (hs.trans (by simpa using pow_le_pow_left₀ (Arithmetic.zero_le _) h 10))
  have sub := sub_add_self_of_le gt.le
  exact ⟨s, gt, le_of_not_gt (fun e => least H e test), hs,
    lt_of_not_ge (least _ (succ_le_iff_lt.mp sub.le))⟩

lemma grid_capacity (grid : GridSide H s) (fit : (f+1)^2 < H) (size : b = H*f) :
    (b+1)*b < s^32 := by
  obtain ⟨hs, _, low, _⟩ := grid
  have high := lt_of_le_of_lt (one_le_pow₀ (show 1 ≤ f+1 from le_add_self)) fit
  have le : b+1 ≤ H*(f+1) := by
    rw [size, mul_add, mul_one]
    exact add_le_add_right high.le _
  calc
    _ ≤ (H*(f+1))^2 := by rw [sq]; exact times_le le (le_trans le_self_add le)
    _ = H^2*(f+1)^2 := mul_pow _ _ _
    _ < H^2*H := mul_lt_mul_of_pos_left fit (pow_pos (zero_lt_one.trans high) 2)
    _ = H^3 := (pow_succ H 2).symm
    _ ≤ (s^10)^3 := pow_le_pow_left₀ (Arithmetic.zero_le _) low 3
    _ ≤ s^32 := by rw [← pow_mul]; exact pow_le_pow_right₀ hs.le (by decide)

theorem grid_vector_bits (grid : GridSide H s) (base : 64 ≤ L) (poly : L^124 ≤ 2*H)
    (pw : Pow2 w) (width : w ≤ L^2) :
    1 ≤ w*(curveDegree s+1) ∧ (w*(curveDegree s+1))^3 ≤ H := by
  have pos := pos_iff_one_le.mp pw.pos
  have two : (2 : V) ≤ 64 := by simpa using (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 64)
  have vs : 1 ≤ s-1 := by
    apply (add_le_add_iff_right (1 : V)).mp
    rw [sub_add_self_of_le grid.1.le, one_add_one_eq_two]
    exact one_lt_iff_two_le.mp grid.1
  have v4 := (pow_le_pow_right₀ vs (by decide : 4 ≤ 10)).trans grid.2.2.2.le
  have rad := v4.trans (le_mul_of_one_le_left (Arithmetic.zero_le _) one_lt_two.le)
  have large := cubic_seed (two.trans base) poly width base rad
  have posd : 1 ≤ 64*(s-1) := one_le_mul_of_one_le_of_one_le (one_lt_two.le.trans two) vs
  have coeff : curveDegree s+1 ≤ 64*(2*(s-1))*w^3 := by
    refine le_trans ?_ (le_mul_of_one_le_right (Arithmetic.zero_le _) (one_le_pow₀ pos))
    rw [two_mul, mul_add]
    exact add_le_add_right posd _
  exact ⟨one_le_mul_of_one_le_of_one_le pos le_add_self,
    (pow_le_pow_left₀ (Arithmetic.zero_le _) (Arithmetic.mul_le_mul_left coeff) 3).trans large⟩

end GridSizes

section DecoderScale

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w p K s : V} {d C : ℕ}

def fieldExponent (d : ℕ) := 2*d+20
def fieldUpper (d : ℕ) := 2*(2*fieldExponent d)
def decoderCount (d : ℕ) := 12 + fieldUpper d * 65
def decoderWidth (d : ℕ) := 33*(2*fieldExponent d)
def decoderFloor (d : ℕ) := 64+124*(2*124+4)+2*fieldExponent d
def decoderThreshold (C d : ℕ) := fieldThreshold (fieldExponent d) +
  2^decoderFloor d + ((messageFactor C+1)^2+1) + cutoff (decoderCount d) 1

structure DecoderScale (X : V) (C d : ℕ) (s w p K : V) : Prop where
  high : 1 < log X
  room : CountRoom X (decoderCount d)
  grid : GridSide (log X) s
  capacity : (messageLength X C+1)*messageLength X C < s^32
  width : Pow2 w
  low : (fieldExponent d : V)*ceilingLog (log X) ≤ w
  upper : w ≤ ((2*fieldExponent d : ℕ) : V)*ceilingLog (log X)
  alphabet : Exponential w p
  lower : (log X)^(fieldExponent d) ≤ p
  short : p^65 ≤ (log X)^(decoderCount d)
  bits : 1 ≤ w*(curveDegree s+1)
  cube : (w*(curveDegree s+1))^3 ≤ log X
  power : Exponential (w*(curveDegree s+1)) K
  small : K ≤ X

theorem decoder_scale (C d : ℕ) (large : (decoderThreshold C d : V) ≤ log X) :
    ∃ s w p K, DecoderScale X C d s w p K ∧ Nonempty (WordField p) := by
  have large' : (fieldThreshold (fieldExponent d) : V)+((2^decoderFloor d : ℕ) : V)+
      (((messageFactor C : V)+1)^2+1)+(cutoff (decoderCount d) 1 : V) ≤ log X := by
    simpa only [decoderThreshold, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using large
  have big := le_trans le_self_add large'
  have first := le_trans le_self_add big
  have size := le_trans le_self_add first
  have h : (2 : V) ≤ log X := le_trans (show (2 : V) ≤ (fieldThreshold (fieldExponent d) : V)
    from by simp [fieldThreshold]) size
  have high := one_lt_two.trans_le h
  have room : CountRoom X (decoderCount d) :=
    ⟨high.trans_le (log_le_self _), le_trans le_add_self large'⟩
  obtain ⟨U, hu, lo, cap⟩ := ceiling_spec high
  have fl := ((standard_power (decoderFloor d)).monotone_le_iff hu).mpr
    (le_trans le_add_self (first.trans lo))
  have floor : (64 : V)+124*(2*124+4)+((2*fieldExponent d : ℕ) : V) ≤ ceilingLog (log X) := by
    simpa only [decoderFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using fl
  have left := le_trans le_self_add floor
  have poly := (polynomial_lt_power hu 124 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  obtain ⟨w, p, pw, low, upper, hp, lower, bound, field⟩ :=
    decoder_field (fieldExponent d) (by unfold fieldExponent; omega) size
  have width : w ≤ ceilingLog (log X)^2 := by
    rw [sq]
    exact upper.trans (Arithmetic.mul_le_mul_right (le_trans le_add_self floor))
  obtain ⟨s, grid⟩ := grid_exists high
  have capacity := grid_capacity (b := messageLength X C) grid
    (succ_le_iff_lt.mp (le_trans le_add_self big)) rfl
  obtain ⟨bits, cube⟩ := grid_vector_bits grid (le_trans le_self_add left) poly pw width
  obtain ⟨_, le, he, _⟩ := log_pos room.pos
  obtain ⟨K, ⟨lk, hk⟩, _⟩ := power_initial_segment he (cube_lengths bits cube).1
  have short : p^65 ≤ (log X)^(decoderCount d) := by
    apply le_trans (pow_le_pow_left₀ (Arithmetic.zero_le _) bound 65)
    rw [← pow_mul]
    exact pow_le_pow_right₀ high.le (Nat.le_add_left _ _)
  exact ⟨s, w, p, K, ⟨high, room, grid, capacity, pw, low, upper, hp, lower, short,
    bits, cube, hk, lk.trans le⟩, field⟩

end DecoderScale

section DecoderBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w p K s a b : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K)
include S

lemma field_short : p ≤ (log X)^(decoderCount d) := by
  have one := pos_iff_one_le.mp S.alphabet.range_pos
  exact le_trans (by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 65)) S.short

lemma grid_small : s < p := by
  have lt : log X < (log X)^(fieldExponent d) := by
    simpa using pow_lt_pow_right₀ S.high (show 1 < fieldExponent d by unfold fieldExponent; omega)
  exact lt_of_le_of_lt S.grid.2.1 (lt.trans_le S.lower)

lemma degree_small : curveDegree s < log X := by
  have le := (cube_lengths S.bits S.cube).1
  exact succ_le_iff_lt.mp (le_trans
    (le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp S.width.pos)) le)

lemma degree_short : curveDegree s ≤ (log X)^(decoderCount d) :=
  S.degree_small.le.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ S.high.le
      (show 1 ≤ decoderCount d by unfold decoderCount; omega))

lemma key_small : p^65 < X := short_lt S.room.pos S.room.cutoff_le S.short

lemma sample_short : 0 < p^64 ∧ p^64 ≤ (log X)^(decoderCount d) :=
  ⟨pow_pos S.alphabet.range_pos 64,
    (pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos) (by decide : 64 ≤ 65)).trans S.short⟩

theorem input_width :
    ceilingLog (log X) ≤ w*33 ∧ w*33 ≤ (decoderWidth d : V)*ceilingLog (log X) ∧
    Exponential (w*33) (p^33) := by
  have a : (1 : V) ≤ (fieldExponent d : V) := by
    simpa using (Nat.cast_le (α := V)).mpr (show 1 ≤ fieldExponent d by unfold fieldExponent; omega)
  have l := le_trans (le_mul_of_one_le_left (Arithmetic.zero_le _) a) S.low
  have h : (1 : V) ≤ 33 := by simp
  refine ⟨l.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) h), ?_, ?_⟩
  · rw [mul_comm, decoderWidth, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact Arithmetic.mul_le_mul_left S.upper
  · simpa only [Nat.cast_ofNat] using power_scale S.alphabet 33

theorem agreement (F : WordField p) (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ r ≤ curveDegree s, CountOf p (F.Common w K (curveDegree s+1) a b) r :=
  F.polynomial_agreement S.alphabet S.power S.room S.field_short S.degree_short ha hb ne

end DecoderScale

/-- Only the standard lower bound on log X is assumed. -/
theorem decoder_polynomials (C d : ℕ) (large : (decoderThreshold C d : V) ≤ log X) :
    ∃ s w p K, DecoderScale X C d s w p K ∧
      ∃ F : WordField p, ∀ a < K, ∀ b < K, a ≠ b →
        ∃ r ≤ curveDegree s, CountOf p (F.Common w K (curveDegree s+1) a b) r := by
  obtain ⟨s, w, p, K, scale, ⟨F⟩⟩ := decoder_scale C d large
  exact ⟨s, w, p, K, scale, F, fun _ ha _ hb => scale.agreement F ha hb⟩

end DecoderBounds

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
