import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Fields
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Hardness

/-! # Curves

Grids, character sums and curves for the relativized argument. -/

/-! ## Grid -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section GridSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {H L b f s w : V}

def GridSide (H s : V) : Prop := 1 < s ∧ s ≤ H ∧ H ≤ s ^ 10 ∧ (s - 1) ^ 10 < H

noncomputable def curveDegree (s : V) := 64 * (s - 1)

theorem grid_exists (high : 1 < H) : ∃ s, GridSide H s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun x : V => H ≤ x ^ 10) := by
    have e (x : V) : x ^ 10 = ((x * x) * (x * x) * x) * ((x * x) * (x * x) * x) := by
      rw [show (10 : ℕ) = 5 + 5 from rfl, pow_add, pow_succ x 4, pow_four_eq_sq_sq, sq, sq]
    simp only [e]
    definability
  have test : H ≤ H ^ 10 := by simpa using pow_le_pow_right₀ high.le (by decide : 1 ≤ 10)
  obtain ⟨s, hs, least⟩ := Relativized.least_number d (x := H) test
  have gt : 1 < s := by
    by_contra! h
    exact high.not_ge (hs.trans (by simpa using pow_le_pow_left₀ (Arithmetic.zero_le _) h 10))
  have sub := sub_add_self_of_le gt.le
  exact ⟨s, gt, le_of_not_gt (fun e => least H e test), hs,
    lt_of_not_ge (least _ (succ_le_iff_lt.mp sub.le))⟩

lemma grid_capacity (grid : GridSide H s) (fit : (f + 1) ^ 2 < H) (size : b = H * f) :
    (b + 1) * b < s ^ 32 := by
  obtain ⟨hs, _, low, _⟩ := grid
  have high := lt_of_le_of_lt (one_le_pow₀ (show 1 ≤ f + 1 from le_add_self)) fit
  have le : b + 1 ≤ H * (f + 1) := by
    rw [size, mul_add, mul_one]
    exact add_le_add_right high.le _
  calc
    _ ≤ (H * (f + 1)) ^ 2 := by rw [sq]; exact times_le le (le_trans le_self_add le)
    _ = H ^ 2 * (f + 1) ^ 2 := mul_pow _ _ _
    _ < H ^ 2 * H := mul_lt_mul_of_pos_left fit (pow_pos (zero_lt_one.trans high) 2)
    _ = H ^ 3 := (pow_succ H 2).symm
    _ ≤ (s ^ 10) ^ 3 := pow_le_pow_left₀ (Arithmetic.zero_le _) low 3
    _ ≤ s ^ 32 := by rw [← pow_mul]; exact pow_le_pow_right₀ hs.le (by decide)

theorem grid_vector_bits (grid : GridSide H s) (base : 64 ≤ L) (poly : L ^ 124 ≤ 2 * H)
    (pw : Pow2 w) (width : w ≤ L ^ 2) :
    1 ≤ w * (curveDegree s + 1) ∧ (w * (curveDegree s + 1)) ^ 3 ≤ H := by
  have pos := pos_iff_one_le.mp pw.pos
  have two : (2 : V) ≤ 64 := by simpa using (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 64)
  have vs : 1 ≤ s - 1 := by
    apply (add_le_add_iff_right (1 : V)).mp
    rw [sub_add_self_of_le grid.1.le, one_add_one_eq_two]
    exact one_lt_iff_two_le.mp grid.1
  have v4 := (pow_le_pow_right₀ vs (by decide : 4 ≤ 10)).trans grid.2.2.2.le
  have rad := v4.trans (le_mul_of_one_le_left (Arithmetic.zero_le _) one_lt_two.le)
  have large := cubic_seed (two.trans base) poly width base rad
  have posd : 1 ≤ 64 * (s - 1) := one_le_mul_of_one_le_of_one_le (one_lt_two.le.trans two) vs
  have coeff : curveDegree s + 1 ≤ 64 * (2 * (s - 1)) * w ^ 3 := by
    refine le_trans ?_ (le_mul_of_one_le_right (Arithmetic.zero_le _) (one_le_pow₀ pos))
    rw [two_mul, mul_add]
    exact add_le_add_right posd _
  exact ⟨one_le_mul_of_one_le_of_one_le pos le_add_self,
    (pow_le_pow_left₀ (Arithmetic.zero_le _) (Arithmetic.mul_le_mul_left coeff) 3).trans large⟩

end GridSizes

section DecoderScale

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w p K s : V} {d C : ℕ}

def fieldExponent (d : ℕ) := 2 * d + 20
def fieldUpper (d : ℕ) := 2 * (2 * fieldExponent d)
def decoderCount (d : ℕ) := 12 + fieldUpper d * 65
def decoderWidth (d : ℕ) := 33 * (2 * fieldExponent d)
def decoderFloor (d : ℕ) := 64 + 124 * (2 * 124 + 4) + 2 * fieldExponent d
def decoderThreshold (C d : ℕ) := fieldThreshold (fieldExponent d) +
  2 ^ decoderFloor d + ((messageFactor C + 1) ^ 2 + 1) + cutoff (decoderCount d) 1

structure DecoderScale (X : V) (C d : ℕ) (s w p K : V) : Prop where
  high : 1 < log X
  room : CountRoom X (decoderCount d)
  grid : GridSide (log X) s
  capacity : (messageLength X C + 1) * messageLength X C < s ^ 32
  width : Pow2 w
  low : (fieldExponent d : V) * ceilingLog (log X) ≤ w
  upper : w ≤ ((2 * fieldExponent d : ℕ) : V) * ceilingLog (log X)
  alphabet : Exponential w p
  lower : (log X) ^ (fieldExponent d) ≤ p
  short : p ^ 65 ≤ (log X) ^ (decoderCount d)
  bits : 1 ≤ w * (curveDegree s + 1)
  cube : (w * (curveDegree s + 1)) ^ 3 ≤ log X
  power : Exponential (w * (curveDegree s + 1)) K
  small : K ≤ X

theorem decoder_scale (C d : ℕ) (large : (decoderThreshold C d : V) ≤ log X) :
    ∃ s w p K, DecoderScale X C d s w p K ∧ Nonempty (WordField p) := by
  have large' : (fieldThreshold (fieldExponent d) : V) + ((2 ^ decoderFloor d : ℕ) : V)+
      (((messageFactor C : V) + 1) ^ 2 + 1) + (cutoff (decoderCount d) 1 : V) ≤ log X := by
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
  have floor : (64 : V) + 124 * (2 * 124 + 4) + ((2 * fieldExponent d : ℕ) : V) ≤
      ceilingLog (log X) := by
    simpa only [decoderFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using fl
  have left := le_trans le_self_add floor
  have poly := (polynomial_lt_power hu 124 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  obtain ⟨w, p, pw, low, upper, hp, lower, bound, field⟩ :=
    decoder_field (fieldExponent d) (by unfold fieldExponent; omega) size
  have width : w ≤ ceilingLog (log X) ^ 2 := by
    rw [sq]
    exact upper.trans (Arithmetic.mul_le_mul_right (le_trans le_add_self floor))
  obtain ⟨s, grid⟩ := grid_exists high
  have capacity := grid_capacity (b := messageLength X C) grid
    (succ_le_iff_lt.mp (le_trans le_add_self big)) rfl
  obtain ⟨bits, cube⟩ := grid_vector_bits grid (le_trans le_self_add left) poly pw width
  obtain ⟨_, le, he, _⟩ := log_pos room.pos
  obtain ⟨K, ⟨lk, hk⟩, _⟩ := power_initial_segment he (cube_lengths bits cube).1
  have short : p ^ 65 ≤ (log X) ^ (decoderCount d) := by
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

lemma field_short : p ≤ (log X) ^ (decoderCount d) := by
  have one := pos_iff_one_le.mp S.alphabet.range_pos
  exact le_trans (by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 65)) S.short

lemma grid_small : s < p := by
  have lt : log X < (log X) ^ (fieldExponent d) := by
    simpa using pow_lt_pow_right₀ S.high (show 1 < fieldExponent d by unfold fieldExponent; omega)
  exact lt_of_le_of_lt S.grid.2.1 (lt.trans_le S.lower)

lemma degree_small : curveDegree s < log X := by
  have le := (cube_lengths S.bits S.cube).1
  exact succ_le_iff_lt.mp (le_trans
    (le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp S.width.pos)) le)

lemma degree_short : curveDegree s ≤ (log X) ^ (decoderCount d) :=
  S.degree_small.le.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ S.high.le
      (show 1 ≤ decoderCount d by unfold decoderCount; omega))

lemma key_small : p ^ 65 < X := short_lt S.room.pos S.room.cutoff_le S.short

lemma sample_short : 0 < p ^ 64 ∧ p ^ 64 ≤ (log X) ^ (decoderCount d) :=
  ⟨pow_pos S.alphabet.range_pos 64,
    (pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos) (by decide : 64 ≤
        65)).trans S.short⟩

theorem input_width :
    ceilingLog (log X) ≤ w * 33 ∧ w * 33 ≤ (decoderWidth d : V) * ceilingLog (log X) ∧
    Exponential (w * 33) (p ^ 33) := by
  have a : (1 : V) ≤ (fieldExponent d : V) := by
    simpa using (Nat.cast_le (α := V)).mpr (show 1 ≤ fieldExponent d by unfold fieldExponent; omega)
  have l := le_trans (le_mul_of_one_le_left (Arithmetic.zero_le _) a) S.low
  have h : (1 : V) ≤ 33 := by simp
  refine ⟨l.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) h), ?_, ?_⟩
  · rw [mul_comm, decoderWidth, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact Arithmetic.mul_le_mul_left S.upper
  · simpa only [Nat.cast_ofNat] using power_scale S.alphabet 33

theorem agreement (F : WordField p) (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ r ≤ curveDegree s, CountOf p (F.Common w K (curveDegree s + 1) a b) r :=
  F.polynomial_agreement S.alphabet S.power S.room S.field_short S.degree_short ha hb ne

end DecoderScale

/-- Only the standard lower bound on log X is assumed. -/
theorem decoder_polynomials (C d : ℕ) (large : (decoderThreshold C d : V) ≤ log X) :
    ∃ s w p K, DecoderScale X C d s w p K ∧
      ∃ F : WordField p, ∀ a < K, ∀ b < K, a ≠ b →
        ∃ r ≤ curveDegree s, CountOf p (F.Common w K (curveDegree s + 1) a b) r := by
  obtain ⟨s, w, p, K, scale, ⟨F⟩⟩ := decoder_scale C d large
  exact ⟨s, w, p, K, scale, F, fun _ ha _ hb => scale.agreement F ha hb⟩

end DecoderBounds

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Character sums -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section Character

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p u u' v x y : V}

namespace WordField

variable (F : WordField p)

theorem solve_mul (hx : x < p) (ne : x ≠ 0) (hy : y < p) :
    ∃! v, v < p ∧ F.mul x v = y := by
  let X : FieldWord p := ⟨x, hx⟩
  let Y : FieldWord p := ⟨y, hy⟩
  obtain ⟨r, hr⟩ := F.algebra.exists_mul_eq_one X (fun e => ne (congrArg Subtype.val e))
  let v := F.closed.times r Y
  have e : F.closed.times X v = Y := by
    unfold v
    rw [← F.algebra.mul_assoc, hr, F.algebra.mul_comm, F.algebra.mul_one]
  have ok : F.mul x v = y := congrArg Subtype.val e
  exact ⟨_, ⟨v.2, ok⟩, fun _ h => F.cancel hx h.1 v.2 ne (h.2.trans ok.symm)⟩

noncomputable def charBit (u v : V) := digit 0 (F.mul u v)

theorem char_defined : Graph₂ F.charBit := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold charBit
  definability

instance char_bounded : Bounded₂ F.charBit := F.char_defined.1
instance char_formula : Relativized.level.DefinableFunction₂ F.charBit := F.char_defined.2

lemma char_linear (hu : u < p) (hu' : u' < p) (hv : v < p) :
    F.charBit (fieldAdd p u u') v = 1 ↔ F.charBit u v ≠ F.charBit u' v := by
  have hp := exponential_of_pow2 F.pow
  have pos : 0 < log p := lt_of_not_ge fun h => by
    rw [le_antisymm h (Arithmetic.zero_le _)] at hp
    exact F.closed.size.ne (Exponential.uniq (by simp : Exponential (0 : V) 1) hp)
  have e : F.mul (fieldAdd p u u') v = fieldAdd p (F.mul u v) (F.mul u' v) :=
    congrArg Subtype.val (F.algebra.add_mul ⟨u, hu⟩ ⟨u', hu'⟩ ⟨v, hv⟩)
  unfold charBit
  rw [e]
  exact (field_add_spec hp (F.closed.mul_lt _ hu _ hv) _).2 0 pos

lemma char_equal (hu : u < p) (hu' : u' < p) (hv : v < p) :
    F.charBit u v = F.charBit u' v ↔ F.mul (fieldAdd p u u') v % 2 = 0 := by
  have e := F.char_linear hu hu' hv
  unfold charBit at *
  rw [digit_eq (by simp : Exponential (0 : V) 1), div_one] at e
  have small : F.mul (fieldAdd p u u') v % 2 ≤ 1 := by
    apply lt_succ_iff_le.mp
    rw [one_add_one_eq_two]
    exact mod_lt _ zero_lt_two
  rcases le_one_iff_eq_zero_or_one.mp small with z | z <;> simp [z] at e ⊢ <;> exact e

end WordField

end Character

section CharacterBalance

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p u u' X : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

theorem character_balance (room : CountRoom X d) (short : p ≤ (log X) ^ d)
    (hu : u < p) (hu' : u' < p) (ne : u ≠ u') :
    CountOf p (fun v => F.charBit u v = F.charBit u' v) (p / 2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let a := fieldAdd p u u'
  have ha := F.closed.add_lt u hu u' hu'
  have nz : a ≠ 0 := fun h =>
    F.algebra.add_ne_zero (a := ⟨u, hu⟩) (b := ⟨u', hu'⟩)
      (fun e => ne (congrArg Subtype.val e)) (Subtype.ext h)
  let G := fun i v => F.mul a v = 2 * i
  have dg : Relativized.level.DefinableRel G := by unfold G; definability
  have half := F.pow.two_mul_div_two F.closed.size.ne'
  apply count_image (G := G) room ((div_le p 2).trans short) short
  · intro i hi
    exact F.solve_mul ha nz ((mul_lt_mul_of_pos_left hi zero_lt_two).trans_eq half)
  · intro i _ v hv h
    apply (F.char_equal hu hu' hv).mpr
    change F.mul a v % 2 = 0
    rw [show F.mul a v = 2 * i from h, mod_mul_self_right]
  · intro v hv e
    have z : F.mul a v % 2 = 0 := (F.char_equal hu hu' hv).mp e
    have eq := div_add_mod (F.mul a v) 2
    rw [z, add_zero] at eq
    refine ⟨F.mul a v / 2, ⟨?_, eq.symm⟩, ?_⟩
    · apply (mul_lt_mul_iff_right₀ zero_lt_two).mp
      rw [eq, half]
      exact F.closed.mul_lt _ ha _ hv
    · rintro i ⟨_, hi⟩
      change F.mul a v = 2 * i at hi
      rw [hi, div_mul_right _ zero_lt_two]

end WordField

end CharacterBalance

section PolynomialCharacter

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K n a b t X r : V} {d : ℕ}

lemma count_tail {P : V → Prop} [Relativized.level.DefinablePred P] (room : CountRoom X d)
    (short : p ≤ (log X) ^ d) (pos : 1 ≤ p) (h : CountOf p P r) :
    ∃ k ≤ r, CountOf (p - 1) (fun t => P (1 + t)) k := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dt : Relativized.level.DefinablePred (fun t => P (1 + t)) := by definability
  obtain ⟨k, hk, _⟩ := count_exists (P := fun t => P (1 + t)) room ((sub_le_self p 1).trans short)
  obtain ⟨j, hj, _⟩ := count_exists (P := P) room (pos.trans short)
  have whole : CountOf (1 + (p - 1)) P r := by rwa [add_comm, sub_add_self_of_le pos]
  have e := sum_append whole hj hk
  exact ⟨k, e.symm ▸ (show k ≤ j + k from le_add_self), hk⟩

namespace WordField

variable (F : WordField p)

def SameChar (w K n a b t v : V) : Prop :=
  ∃ x < p, ∃ y < p, F.Evaluates w K n a t x ∧ F.Evaluates w K n b t y ∧
    F.charBit x v = F.charBit y v

instance same_char_defined (w K n : V) : Relativized.level.DefinableRel₄ (F.SameChar w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SameChar
  definability

theorem character_row (hp : Exponential w p) (hK : Exponential (w * n) K)
    (room : CountRoom X d) (short : p ≤ (log X) ^ d) (ht : t < p) (a b : V) :
    CountOf p (F.SameChar w K n a b t) (p / 2 + p / 2 * truthBit (F.Common w K n a b t)) := by
  obtain ⟨x, ⟨hx, ex⟩, ux⟩ := F.evaluate_unique hp hK le_rfl ht a
  obtain ⟨y, ⟨hy, ey⟩, uy⟩ := F.evaluate_unique hp hK le_rfl ht b
  have eq (v : V) : F.SameChar w K n a b t v ↔ F.charBit x v = F.charBit y v := by
    constructor
    · rintro ⟨i, hi, j, hj, ei, ej, e⟩
      rwa [ux i ⟨hi, ei⟩, uy j ⟨hj, ej⟩] at e
    · exact fun e => ⟨x, hx, y, hy, ex, ey, e⟩
  have common : F.Common w K n a b t ↔ x = y := by
    constructor
    · rintro ⟨i, hi, ei, ej⟩
      exact (ux i ⟨hi, ei⟩).symm.trans (uy i ⟨hi, ej⟩)
    · rintro rfl
      exact ⟨x, hx, ex, ey⟩
  by_cases ne : x = y
  · have all : Sums p (fun _ => 1) p := by simpa using sum_constant p 1
    have size : p / 2 + p / 2 * truthBit (F.Common w K n a b t) = p := by
      rw [show (truthBit (F.Common w K n a b t) : V) = 1 from by simp [truthBit, common, ne],
        mul_one, ← two_mul, F.pow.two_mul_div_two F.closed.size.ne']
    rw [size]
    exact all.congr (fun v _ => by simp [truthBit, eq, ne])
  · have size : p / 2 + p / 2 * truthBit (F.Common w K n a b t) = p / 2 := by simp
      [truthBit, common, ne]
    rw [size]
    exact Sums.congr (F.character_balance room short hx hy ne) (fun v _ => by rw [eq])

end WordField

end PolynomialCharacter

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Curves -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section CurveEquations

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p t a b y x z : V}

namespace WordField

variable (F : WordField p)

noncomputable def curve (y t a b : V) :=
  fieldAdd p y (F.mul t (fieldAdd p a (F.mul t b)))

instance curve_defined (y t : V) :
    Relativized.level.DefinableFunction₂ (fun a b => F.curve y t a b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold curve
  definability

lemma curve_lt (hy : y < p) (ht : t < p) (ha : a < p) (hb : b < p) :
    F.curve y t a b < p :=
  F.closed.add_lt _ hy _ (F.closed.mul_lt _ ht _
    (F.closed.add_lt _ ha _ (F.closed.mul_lt _ ht _ hb)))

include F in
lemma add_right_iff (hx : x < p) (hy : y < p) (hz : z < p) :
    fieldAdd p x y = z ↔ x = fieldAdd p z y := by
  let X : FieldWord p := ⟨x, hx⟩
  let Y : FieldWord p := ⟨y, hy⟩
  let Z : FieldWord p := ⟨z, hz⟩
  have e : F.closed.plus X Y = Z ↔ X = F.closed.plus Z Y := by
    constructor
    · intro h
      rw [← h, F.algebra.add_comm X Y, F.algebra.add_comm, F.algebra.add_add_cancel_left]
    · intro h
      rw [h, F.algebra.add_comm Z Y, F.algebra.add_comm, F.algebra.add_add_cancel_left]
  exact ⟨fun h => congrArg Subtype.val (e.mp (Subtype.ext h)),
    fun h => congrArg Subtype.val (e.mpr (Subtype.ext h))⟩

theorem curve_line (hy : y < p) (ht : t < p) (nt : t ≠ 0) (hx : x < p) :
    ∃ z < p, ∀ a < p, ∀ b < p, F.curve y t a b = x ↔ fieldAdd p a (F.mul t b) = z := by
  obtain ⟨z, ⟨hz, eq⟩, un⟩ := F.solve_mul ht nt (F.closed.add_lt _ hx _ hy)
  refine ⟨z, hz, ?_⟩
  intro a ha b hb
  have l := F.closed.add_lt _ ha _ (F.closed.mul_lt _ ht _ hb)
  have r := F.closed.mul_lt _ ht _ l
  have e : fieldAdd p y (F.mul t (fieldAdd p a (F.mul t b))) =
      fieldAdd p (F.mul t (fieldAdd p a (F.mul t b))) y :=
    congrArg Subtype.val (F.algebra.add_comm ⟨y, hy⟩ ⟨_, r⟩)
  rw [curve, e, F.add_right_iff r hy hx]
  exact ⟨fun h => un _ ⟨l, h⟩, fun h => by rw [h, eq]⟩

theorem curve_one_point (hy : y < p) (ht : t < p) (nt : t ≠ 0) (hb : b < p) (hx : x < p) :
    ∃! a, a < p ∧ F.curve y t a b = x := by
  obtain ⟨z, hz, hit⟩ := F.curve_line hy ht nt hx
  have l := F.closed.mul_lt _ ht _ hb
  have r := F.closed.add_lt _ hz _ l
  exact ⟨_, ⟨r, (hit _ r _ hb).mpr ((F.add_right_iff r l hz).mpr rfl)⟩,
    fun _ e => (F.add_right_iff e.1 l hz).mp ((hit _ e.1 _ hb).mp e.2)⟩

end WordField

end CurveEquations

section TwoPoints

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p t t' a b y x x' z z' : V}

namespace WordField

variable (F : WordField p)

lemma eliminate_first (ht : t < p) (ht' : t' < p) (ha : a < p) (hb : b < p)
    (hz : z < p) (hz' : z' < p) (first : fieldAdd p a (F.mul t b) = z) :
    fieldAdd p a (F.mul t' b) = z' ↔ F.mul (fieldAdd p t t') b = fieldAdd p z' z := by
  let T : FieldWord p := ⟨t, ht⟩
  let U : FieldWord p := ⟨t', ht'⟩
  let B : FieldWord p := ⟨b, hb⟩
  let Z : FieldWord p := ⟨z, hz⟩
  have eq : F.closed.plus (F.closed.plus Z (F.closed.times T B)) (F.closed.times U B) =
      F.closed.plus (F.closed.times (F.closed.plus T U) B) Z := by
    rw [F.algebra.add_assoc, F.algebra.add_mul, F.algebra.add_comm Z]
  have e : fieldAdd p (fieldAdd p z (F.mul t b)) (F.mul t' b) =
      fieldAdd p (F.mul (fieldAdd p t t') b) z := congrArg Subtype.val eq
  rw [(F.add_right_iff ha (F.closed.mul_lt _ ht _ hb) hz).mp first, e]
  exact F.add_right_iff (F.closed.mul_lt _ (F.closed.add_lt _ ht _ ht') _ hb) hz hz'

theorem curve_two_points (hy : y < p) (ht : t < p) (ht' : t' < p) (nt : t ≠ 0)
    (nt' : t' ≠ 0) (ne : t ≠ t') (hx : x < p) (hx' : x' < p) :
    ∃ a < p, ∃ b < p, F.curve y t a b = x ∧ F.curve y t' a b = x' ∧
      ∀ u < p, ∀ v < p, F.curve y t u v = x → F.curve y t' u v = x' → u = a ∧ v = b := by
  obtain ⟨z, hz, eq⟩ := F.curve_line hy ht nt hx
  obtain ⟨z', hz', eq'⟩ := F.curve_line hy ht' nt' hx'
  have nz : fieldAdd p t t' ≠ 0 := fun h =>
    F.algebra.add_ne_zero (a := ⟨t, ht⟩) (b := ⟨t', ht'⟩)
      (fun e => ne (congrArg Subtype.val e)) (Subtype.ext h)
  obtain ⟨b, ⟨hb, eb⟩, ub⟩ := F.solve_mul (F.closed.add_lt _ ht _ ht') nz
    (F.closed.add_lt _ hz' _ hz)
  obtain ⟨a, ⟨ha, ea⟩, ua⟩ := F.curve_one_point hy ht nt hb hx
  have second (u v : V) (hu : u < p) (hv : v < p) (e : F.curve y t u v = x) :
      F.curve y t' u v = x' ↔ F.mul (fieldAdd p t t') v = fieldAdd p z' z :=
    (eq' u hu v hv).trans (F.eliminate_first ht ht' hu hv hz hz' ((eq u hu v hv).mp e))
  refine ⟨a, ha, b, hb, ea, (second _ _ ha hb ea).mpr eb, ?_⟩
  intro u hu v hv e e'
  have same := ub v ⟨hv, (second u v hu hv e).mp e'⟩
  subst v
  exact ⟨ua u ⟨hu, e⟩, rfl⟩

end WordField

end TwoPoints

section PackPair

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P : V}

theorem slot_pair {R : V → V → V → Prop} [Relativized.level.DefinableRel₃ R]
    (hp : Exponential w p) (hP : Exponential (w * m) P)
    (total : ∀ i < m, ∃ a < p, ∃ b < p, R i a b) :
    ∃ a < P, ∃ b < P, ∀ i < m, R i (slot w p a i) (slot w p b i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i a => ∃ b < p, R i a b
  have dg : Relativized.level.DefinableRel G := by unfold G; definability
  obtain ⟨a, ha, hit⟩ := slot_pack (F := G) hp hP total
  let J := fun i b => R i (slot w p a i) b
  have dj : Relativized.level.DefinableRel J := by unfold J; definability
  obtain ⟨b, hb, both⟩ := slot_pack (F := J) hp hP hit
  exact ⟨a, ha, b, hb, both⟩

theorem pair_unique {R : V → V → Prop}
    (h : ∃ a < P, ∃ b < P, R a b ∧ ∀ u < P, ∀ v < P, R u v → u = a ∧ v = b) :
    ∃! q, q < P * P ∧ R (q % P) (q / P) := by
  obtain ⟨a, ha, b, hb, e, un⟩ := h
  have pos := lt_of_le_of_lt (Arithmetic.zero_le _) ha
  refine ⟨a + P * b, ⟨pack_lt ha hb, ?_⟩, ?_⟩
  · rw [add_comm, div_mul_add' _ _ ha, mul_comm P, mod_mul_add_of_lt _ _ ha]
    exact e
  · rintro q ⟨hq, eq⟩
    obtain ⟨rfl, rfl⟩ := un _ (mod_lt q pos) _ (div_lt_of_lt_mul hq) eq
    rw [add_comm, div_add_mod]

end PackPair

section VectorCurve

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P y t t' a b x x' : V}

namespace WordField

variable (F : WordField p)

def OnCurve (w m y t a b x : V) : Prop :=
  ∀ i < m, F.curve (slot w p y i) t (slot w p a i) (slot w p b i) = slot w p x i

instance on_curve_defined (w m y : V) : Relativized.level.DefinableRel₄ (F.OnCurve w m y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OnCurve curve
  definability

theorem curve_value (hp : Exponential w p) (hP : Exponential (w * m) P) (ht : t < p)
    (y a b : V) : ∃! x, x < P ∧ F.OnCurve w m y t a b x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i z => F.curve (slot w p y i) t (slot w p a i) (slot w p b i) = z
  have dg : Relativized.level.DefinableRel G := by unfold G curve; definability
  obtain ⟨x, hx, e⟩ := slot_pack (F := G) hp hP (fun i _ =>
    ⟨_, F.curve_lt (slot_lt hp y i) ht (slot_lt hp a i) (slot_lt hp b i), rfl⟩)
  exact ⟨x, ⟨hx, e⟩, fun _ h => slot_ext hp hP h.1 hx
    (fun i hi => (h.2 i hi).symm.trans (e i hi))⟩

theorem vector_one_point (hp : Exponential w p) (hP : Exponential (w * m) P)
    (ht : t < p) (nt : t ≠ 0) (y b x : V) : ∃! a, a < P ∧ F.OnCurve w m y t a b x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i z => F.curve (slot w p y i) t z (slot w p b i) = slot w p x i
  have dg : Relativized.level.DefinableRel G := by unfold G curve; definability
  have unique (i : V) : ∃! a, a < p ∧ G i a :=
    F.curve_one_point (slot_lt hp y i) ht nt (slot_lt hp b i) (slot_lt hp x i)
  obtain ⟨a, ha, e⟩ := slot_pack (F := G) hp hP (fun i _ => (unique i).exists)
  exact ⟨a, ⟨ha, e⟩, fun u h => slot_ext hp hP h.1 ha (fun i hi =>
    (unique i).unique ⟨slot_lt hp u i, h.2 i hi⟩ ⟨slot_lt hp a i, e i hi⟩)⟩

theorem vector_two_points (hp : Exponential w p) (hP : Exponential (w * m) P)
    (ht : t < p) (ht' : t' < p) (nt : t ≠ 0) (nt' : t' ≠ 0) (ne : t ≠ t') (y x x' : V) :
    ∃! q, q < P * P ∧ F.OnCurve w m y t (q % P) (q / P) x ∧ F.OnCurve w m y t' (q % P)
        (q / P) x' := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun i a b => F.curve (slot w p y i) t a b = slot w p x i ∧
    F.curve (slot w p y i) t' a b = slot w p x' i
  have dr : Relativized.level.DefinableRel₃ R := by unfold R curve; definability
  have solve (i : V) := F.curve_two_points (slot_lt hp y i) ht ht' nt nt' ne
    (slot_lt hp x i) (slot_lt hp x' i)
  have ex (i : V) (_ : i < m) : ∃ a < p, ∃ b < p, R i a b := by
    obtain ⟨a, ha, b, hb, l, r, _⟩ := solve i
    exact ⟨a, ha, b, hb, l, r⟩
  obtain ⟨a, ha, b, hb, e⟩ := slot_pair hp hP ex
  apply pair_unique (R := fun u v => F.OnCurve w m y t u v x ∧ F.OnCurve w m y t' u v x')
  refine ⟨a, ha, b, hb, ⟨fun i hi => (e i hi).1, fun i hi => (e i hi).2⟩, ?_⟩
  rintro u hu v hv ⟨l, r⟩
  have eq (i : V) (hi : i < m) :
      slot w p u i = slot w p a i ∧ slot w p v i = slot w p b i := by
    obtain ⟨_, _, _, _, _, _, un⟩ := solve i
    have first := un _ (slot_lt hp u i) _ (slot_lt hp v i) (l i hi) (r i hi)
    have other := un _ (slot_lt hp a i) _ (slot_lt hp b i) (e i hi).1 (e i hi).2
    exact ⟨first.1.trans other.1.symm, first.2.trans other.2.symm⟩
  exact ⟨slot_ext hp hP hu ha (fun i hi => (eq i hi).1),
    slot_ext hp hP hv hb (fun i hi => (eq i hi).2)⟩

end WordField

end VectorCurve

section CurvePermutation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P y t t' X D r : V} {d : ℕ}

structure PermutationGraph (D : V) (G : V → V → Prop) : Prop where
  formula : Relativized.level.DefinableRel G
  forward : ∀ i < D, ∃! j, j < D ∧ G i j
  backward : ∀ j < D, ∃! i, i < D ∧ G i j

theorem PermutationGraph.transfer {G : V → V → Prop} {U T : V → Prop}
    (h : PermutationGraph D G) (room : CountRoom X d) (short : D ≤ (log X) ^ d)
    (du : Relativized.level.DefinablePred U) (s : CountOf D U r)
    (matchval : ∀ i < D, ∀ j < D, G i j → (U i ↔ T j)) : CountOf D T r := by
  have := h.formula
  have := (bit_defined U).1
  have := (bit_defined U).2
  exact sum_reindex (P := G) (c := 0) s room.pos room.cutoff_le short short
    (fun i _ => room.bit (U i)) h.forward h.backward (fun i hi j hj e => by
      rw [matchval i hi j hj e])

lemma pair_outputs {R T : V → Prop} (r : ∃! a, a < P ∧ R a) (s : ∃! b, b < P ∧ T b) :
    ∃! z, z < P * P ∧ R (z % P) ∧ T (z / P) := by
  obtain ⟨a, ⟨ha, ea⟩, ua⟩ := r
  obtain ⟨b, ⟨hb, eb⟩, ub⟩ := s
  apply pair_unique (R := fun u v => R u ∧ T v)
  exact ⟨a, ha, b, hb, ⟨ea, eb⟩, fun u hu v hv h => ⟨ua u ⟨hu, h.1⟩, ub v ⟨hv, h.2⟩⟩⟩

namespace WordField

variable (F : WordField p)

def CurvePair (w m P y t t' q z : V) : Prop :=
  F.OnCurve w m y t (q % P) (q / P) (z % P) ∧ F.OnCurve w m y t' (q % P) (q / P) (z / P)

def Anchor (w m P y t q z : V) : Prop :=
  F.OnCurve w m y t (q % P) (q / P) (z % P) ∧ q / P = z / P

theorem curve_permutation (hp : Exponential w p) (hP : Exponential (w * m) P)
    (ht : t < p) (ht' : t' < p) (nt : t ≠ 0) (nt' : t' ≠ 0) (ne : t ≠ t') (y : V) :
    PermutationGraph (P * P) (F.CurvePair w m P y t t') := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  refine ⟨?_, fun q _ => pair_outputs (F.curve_value hp hP ht y (q % P) (q / P))
    (F.curve_value hp hP ht' y (q % P) (q / P)),
    fun z _ => F.vector_two_points hp hP ht ht' nt nt' ne y (z % P) (z / P)⟩
  unfold CurvePair
  definability

theorem anchor_permutation (hp : Exponential w p) (hP : Exponential (w * m) P)
    (ht : t < p) (nt : t ≠ 0) (y : V) :
    PermutationGraph (P * P) (F.Anchor w m P y t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor
  · unfold Anchor
    definability
  · intro q hq
    exact pair_outputs (T := fun b => q / P = b) (F.curve_value hp hP ht y (q % P) (q / P))
      ⟨q / P, ⟨div_lt_of_lt_mul hq, rfl⟩, fun _ e => e.2.symm⟩
  · intro z hz
    obtain ⟨a, ⟨ha, ea⟩, ua⟩ := F.vector_one_point hp hP ht nt y (z / P) (z % P)
    apply pair_unique (R := fun u v => F.OnCurve w m y t u v (z % P) ∧ v = z / P)
    refine ⟨a, ha, z / P, div_lt_of_lt_mul hz, ⟨ea, rfl⟩, ?_⟩
    rintro u hu v _ ⟨e, rfl⟩
    exact ⟨ua u ⟨hu, e⟩, rfl⟩

end WordField

end CurvePermutation

section CurveScale

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P y t c q z : V}

namespace WordField

variable (F : WordField p)

def Scale (w m c a b : V) : Prop :=
  ∀ i < m, F.mul c (slot w p a i) = slot w p b i

lemma scale_forward (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hc : c < p) (a : V) : ∃! b, b < P ∧ F.Scale w m c a b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i b => F.mul c (slot w p a i) = b
  have d : Relativized.level.DefinableRel G := by unfold G; definability
  obtain ⟨b, hb, eq⟩ := slot_pack (F := G) hp hP (fun i _ =>
    ⟨_, F.closed.mul_lt _ hc _ (slot_lt hp a i), rfl⟩)
  exact ⟨b, ⟨hb, eq⟩, fun _ e => slot_ext hp hP e.1 hb
    (fun i hi => (e.2 i hi).symm.trans (eq i hi))⟩

lemma scale_backward (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hc : c < p) (nc : c ≠ 0) (b : V) : ∃! a, a < P ∧ F.Scale w m c a b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i a => F.mul c a = slot w p b i
  have d : Relativized.level.DefinableRel G := by unfold G; definability
  obtain ⟨a, ha, eq⟩ := slot_pack (F := G) hp hP (fun i _ =>
    (F.solve_mul hc nc (slot_lt hp b i)).exists)
  exact ⟨a, ⟨ha, eq⟩, fun u e => slot_ext hp hP e.1 ha
    (fun i hi => F.cancel hc (slot_lt hp u i) (slot_lt hp a i) nc
        ((e.2 i hi).trans (eq i hi).symm))⟩

def Rescale (w m P c q z : V) : Prop :=
  F.Scale w m c (q % P) (z % P) ∧ F.Scale w m (F.mul c c) (q / P) (z / P)

lemma mul_ne_zero {a b : V} (ha : a < p) (hb : b < p) (na : a ≠ 0) (nb : b ≠ 0) :
    F.mul a b ≠ 0 := by
  have mz : F.mul a 0 = 0 := congrArg Subtype.val (F.algebra.mul_zero ⟨a, ha⟩)
  exact fun h => nb (F.cancel ha hb F.pow.pos na (h.trans mz.symm))

theorem rescale_permutation (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hc : c < p) (nc : c ≠ 0) : PermutationGraph (P * P) (F.Rescale w m P c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have h := F.closed.mul_lt _ hc _ hc
  have ne := F.mul_ne_zero hc hc nc nc
  refine ⟨?_, fun q _ => pair_outputs (F.scale_forward hp hP hc (q % P))
    (F.scale_forward hp hP h (q / P)), fun z _ => pair_outputs
    (F.scale_backward hp hP hc nc (z % P)) (F.scale_backward hp hP h ne (z / P))⟩
  unfold Rescale Scale
  definability

lemma curve_rescale {a b : V} (hy : y < p) (ht : t < p) (hc : c < p) (ha : a < p)
    (hb : b < p) :
    F.curve y t (F.mul c a) (F.mul (F.mul c c) b) = F.curve y (F.mul c t) a b := by
  let A : FieldWord p := ⟨a, ha⟩
  let B : FieldWord p := ⟨b, hb⟩
  let T : FieldWord p := ⟨t, ht⟩
  let C : FieldWord p := ⟨c, hc⟩
  let M := F.closed.times
  let S := F.closed.plus
  have am : Std.Associative M := ⟨F.algebra.mul_assoc⟩
  have cm : Std.Commutative M := ⟨F.algebra.mul_comm⟩
  have e : M T (S (M C A) (M T (M (M C C) B))) = M (M C T) (S A (M (M C T) B)) := by
    unfold M S
    rw [F.algebra.mul_add, F.algebra.mul_add]
    exact congrArg₂ S (show M T (M C A) = M (M C T) A by ac_rfl)
      (show M T (M T (M (M C C) B)) = M (M C T) (M (M C T) B) by ac_rfl)
  exact congrArg Subtype.val (congrArg (S ⟨y, hy⟩) e)

theorem rescale_on_curve (hp : Exponential w p) (ht : t < p) (hc : c < p)
    (e : F.Rescale w m P c q z) (y x : V) :
    F.OnCurve w m y t (z % P) (z / P) x ↔ F.OnCurve w m y (F.mul c t) (q % P) (q / P) x := by
  unfold OnCurve
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [← e.1 i hi, ← e.2 i hi, F.curve_rescale (slot_lt hp y i) ht hc
    (slot_lt hp (q % P) i) (slot_lt hp (q / P) i)]

end WordField

end CurveScale

section FieldWeights

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K n c r i : V}

namespace WordField

variable (F : WordField p)

def Weights (w n c r : V) : Prop :=
  slot w p r 0 = 1 ∧ ∀ i < n, slot w p r (i + 1) = F.mul c (slot w p r i)

theorem weights_exist (hp : Exponential w p) (hK : Exponential (w * n) K)
    (hc : c < p) : ∃ r < K * p, F.Weights w n c r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun (_ : V) a b => b = F.mul c a
  have d : Relativized.level.DefinableRel₃ R := by unfold R; definability
  have step : Transition R p := fun _ a ha =>
    ⟨_, ⟨F.closed.mul_lt _ hc _ ha, rfl⟩, fun _ e => e.2⟩
  obtain ⟨r, lr, start, run⟩ := block_run_exists step hp hK 0 F.closed.size le_rfl K le_rfl hK
  refine ⟨r, lr, ?_, ?_⟩
  · rw [slot_eq (k := w) (i := 0) (u := 1) (by simp), div_one, start]
  · intro j hj
    obtain ⟨v, le, hv⟩ := place_exists hK hj.le
    rw [slot_eq hv, slot_eq (next_place hv hp)]
    exact run j hj v le hv

lemma weights_nonzero (hp : Exponential w p) (hc : c < p) (nc : c ≠ 0)
    (h : F.Weights w n c r) : i ≤ n → slot w p r i ≠ 0 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  induction i using Relativized.succ_induction
  · definability
  case zero => intro _; rw [h.1]; exact one_ne_zero
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    rw [h.2 i lt]
    exact F.mul_ne_zero hc (slot_lt hp r i) nc (ih lt.le)

lemma reverse_step (h : F.Weights w n c r) (hi : i < n) :
    slot w p r (n - i) = F.mul c (slot w p r (n - (i + 1))) := by
  have pos : 1 ≤ n - i := by
    apply (add_le_add_iff_right i).mp
    rw [sub_add_self_of_le hi.le, add_comm]
    exact succ_le_iff_lt.mpr hi
  rw [← Arithmetic.sub_sub]
  have e := sub_add_self_of_le pos
  exact (congrArg (slot w p r) e.symm).trans
    (h.2 _ (succ_le_iff_lt.mp (e.le.trans (sub_le_self n i))))

def Substitute (w n r a b : V) : Prop :=
  ∀ i < n, slot w p b i = F.mul (slot w p r (n - (i + 1))) (slot w p a i)

instance substitute_defined (w n r : V) : Relativized.level.DefinableRel (F.Substitute w n r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Substitute
  definability

theorem substitution_permutation (hp : Exponential w p) (hK : Exponential (w * n) K)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r) :
    PermutationGraph K (F.Substitute w n r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  refine ⟨inferInstance, ?_, ?_⟩
  · intro a _
    let G := fun i b => b = F.mul (slot w p r (n - (i + 1))) (slot w p a i)
    have dg : Relativized.level.DefinableRel G := by unfold G; definability
    obtain ⟨b, hb, e⟩ := slot_pack (F := G) hp hK (fun i _ =>
      ⟨_, F.closed.mul_lt _ (slot_lt hp r _) _ (slot_lt hp a i), rfl⟩)
    exact ⟨b, ⟨hb, e⟩, fun _ z => slot_ext hp hK z.1 hb
      (fun i hi => (z.2 i hi).trans (e i hi).symm)⟩
  · intro b _
    let G := fun i a => slot w p b i = F.mul (slot w p r (n - (i + 1))) a
    have dg : Relativized.level.DefinableRel G := by unfold G; definability
    have nonzero (i : V) := F.weights_nonzero hp hc nc h (sub_le_self n (i + 1))
    have total (i : V) (_ : i < n) : ∃ a < p, G i a := by
      obtain ⟨a, ⟨ha, eq⟩, _⟩ := F.solve_mul (slot_lt hp r _) (nonzero i) (slot_lt hp b i)
      exact ⟨a, ha, eq.symm⟩
    obtain ⟨a, ha, e⟩ := slot_pack hp hK total
    exact ⟨a, ⟨ha, e⟩, fun u z => slot_ext hp hK z.1 ha
      (fun i hi => F.cancel (slot_lt hp r _) (slot_lt hp u i) (slot_lt hp a i)
        (nonzero i) ((z.2 i hi).symm.trans (e i hi)))⟩

end WordField

end FieldWeights

section PolynomialScale

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K n c r a b t u v : V}

namespace WordField

variable (F : WordField p)

lemma weighted_step {d x y : V} (hd : d < p) (hc : c < p) (ht : t < p)
    (hx : x < p) (hy : y < p) :
    fieldAdd p (F.mul d x) (F.mul t (F.mul (F.mul c d) y)) =
      F.mul d (fieldAdd p x (F.mul (F.mul c t) y)) := by
  let D : FieldWord p := ⟨d, hd⟩
  let C : FieldWord p := ⟨c, hc⟩
  let T : FieldWord p := ⟨t, ht⟩
  let X : FieldWord p := ⟨x, hx⟩
  let Y : FieldWord p := ⟨y, hy⟩
  let M := F.closed.times
  let S := F.closed.plus
  have am : Std.Associative M := ⟨F.algebra.mul_assoc⟩
  have cm : Std.Commutative M := ⟨F.algebra.mul_comm⟩
  have e : M T (M (M C D) Y) = M D (M (M C T) Y) := by ac_rfl
  exact congrArg Subtype.val ((congrArg (S (M D X)) e).trans
    (F.algebra.mul_add D X (M (M C T) Y)).symm)

theorem weighted_trace (hp : Exponential w p) (hc : c < p) (ht : t < p)
    (h : F.Weights w n c r) (sub : F.Substitute w n r a b)
    (hu : F.Horner w n a (F.mul c t) u) (hv : F.Horner w n b t v) :
    ∀ i ≤ n, slot w p v i = F.mul (slot w p r (n - i)) (slot w p u i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro _
    rw [hu.1, hv.1]
    exact (congrArg Subtype.val (F.algebra.mul_zero ⟨_, slot_lt hp r (n - 0)⟩)).symm
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    rw [hu.2 i lt, hv.2 i lt, sub i lt, ih lt.le, F.reverse_step h lt]
    exact F.weighted_step (slot_lt hp r _) hc ht (slot_lt hp a i) (slot_lt hp u i)

theorem substitute_evaluation (hp : Exponential w p) (hK : Exponential (w * n) K)
    (hc : c < p) (ht : t < p) (h : F.Weights w n c r) (sub : F.Substitute w n r a b) (y : V) :
    F.Evaluates w K n b t y ↔ F.Evaluates w K n a (F.mul c t) y := by
  obtain ⟨u, lu, hu⟩ := F.horner_exists hp hK le_rfl (F.closed.mul_lt _ hc _ ht) a
  obtain ⟨v, lv, hv⟩ := F.horner_exists hp hK le_rfl ht b
  have eq := F.weighted_trace hp hc ht h sub hu hv n le_rfl
  rw [sub_self, h.1] at eq
  let X : FieldWord p := ⟨_, slot_lt hp u n⟩
  have e : slot w p v n = slot w p u n := eq.trans (congrArg Subtype.val
    ((F.algebra.mul_comm F.closed.unit X).trans (F.algebra.mul_one X)))
  constructor
  · rintro ⟨z, _, hz, rfl⟩
    exact ⟨u, lu, hu, e.symm.trans (F.horner_unique hv hz n le_rfl)⟩
  · rintro ⟨z, _, hz, rfl⟩
    exact ⟨v, lv, hv, e.trans (F.horner_unique hu hz n le_rfl)⟩

end WordField

end PolynomialScale

section ParameterChange

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p t v i c : V}

noncomputable def testSize (p : V) := p * (p - 1)
noncomputable def testPoint (p i : V) := i / p + 1

lemma test_point_lt (hp : 1 < p) (hi : i < testSize p) : testPoint p i < p := by
  have lt : i / p < p - 1 := div_lt_of_lt_mul (by rwa [mul_comm])
  exact (add_lt_add_left lt 1).trans_eq (sub_add_self_of_le hp.le)

lemma test_point_pos (p i : V) : 0 < testPoint p i := pos_iff_one_le.mpr le_add_self

lemma test_pair (hp : 1 < p) (ht : t < p) (nt : t ≠ 0) (hv : v < p) :
    ∃! j, j < testSize p ∧ testPoint p j = t ∧ j % p = v := by
  have pos := zero_lt_one.trans hp
  have one := pos_iff_one_le.mp (lt_of_le_of_ne (Arithmetic.zero_le t) nt.symm)
  have e := sub_add_self_of_le one
  have lt : t - 1 < p - 1 := (add_lt_add_iff_right (1 : V)).mp
    (by rwa [e, sub_add_self_of_le hp.le])
  refine ⟨v + p * (t - 1), ⟨pack_lt hv lt, ?_, ?_⟩, ?_⟩
  · rw [testPoint, div_add_mul_self' _ _ pos, div_eq_zero_of_lt _ hv, zero_add, e]
  · rw [add_comm, mul_comm p, mod_mul_add_of_lt _ _ hv]
  · rintro j ⟨_, eq, rfl⟩
    have d : j / p = t - 1 := add_right_cancel (eq.trans e.symm)
    rw [← d, add_comm, div_add_mod]

namespace WordField

variable (F : WordField p)

def Change (c i j : V) : Prop :=
  testPoint p j = F.mul c (testPoint p i) ∧ j % p = i % p

theorem change_permutation (hc : c < p) (nc : c ≠ 0) :
    PermutationGraph (testSize p) (F.Change c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hp := F.closed.size
  constructor
  · unfold Change testPoint
    definability
  · intro i hi
    have ht := test_point_lt hp hi
    exact test_pair hp (F.closed.mul_lt _ hc _ ht)
      (F.mul_ne_zero hc ht nc (test_point_pos p i).ne') (mod_lt i F.pow.pos)
  · intro j hj
    obtain ⟨t, ⟨ht, et⟩, ut⟩ := F.solve_mul hc nc (test_point_lt hp hj)
    have nt : t ≠ 0 := by
      intro h
      rw [h] at et
      exact (test_point_pos p j).ne' (et.symm.trans (congrArg Subtype.val
        (F.algebra.mul_zero ⟨c, hc⟩)))
    obtain ⟨i, ⟨hi, ei, vi⟩, ui⟩ := test_pair hp ht nt (mod_lt j F.pow.pos)
    refine ⟨i, ⟨hi, by rw [ei, et], vi.symm⟩, ?_⟩
    rintro u ⟨hu, eu, vu⟩
    exact ui u ⟨hu, ut _ ⟨test_point_lt hp hu, eu.symm⟩, vu.symm⟩

end WordField

end ParameterChange

section CurveScore

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n a b y q z r c X D i j : V} {d : ℕ}
variable {G H : V → Prop}

namespace WordField

variable (F : WordField p)

def Event (G H : V → Prop) (w m P K n y q a i : V) : Prop :=
  ∃ x < P, ∃ u < p,
    F.OnCurve w m y (testPoint p i) (q % P) (q / P) x ∧
    F.Evaluates w K n a (testPoint p i) u ∧
    ((F.charBit u (i % p) ≠ 1 ∧ G (x + P * (i % p))) ∨ (F.charBit u (i % p) = 1 ∧ H
        (x + P * (i % p))))

instance event_defined [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    (w m P K n y : V) :
    Relativized.level.DefinableRel₃ (F.Event G H w m P K n y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Event testPoint
  definability

def Score (G H : V → Prop) (w m P K n D y q a : V) : Prop :=
  ∃ u v, CountOf (testSize p) (F.Event G H w m P K n y q a) u ∧
    CountOf (testSize p) (F.Event H G w m P K n y q a) v ∧ D * v + testSize p ≤ D * u

lemma event_change (hp : Exponential w p) (hK : Exponential (w * n) K)
    (hc : c < p) (h : F.Weights w n c r) (sub : F.Substitute w n r a b)
    (scale : F.Rescale w m P c q z) (hi : i < testSize p) (map : F.Change c i j)
    (G H : V → Prop) (y : V) :
    F.Event G H w m P K n y z b i ↔ F.Event G H w m P K n y q a j := by
  have ht := test_point_lt F.closed.size hi
  unfold Event
  simp only [map.1, map.2, F.rescale_on_curve hp ht hc scale, F.substitute_evaluation
      hp hK hc ht h sub]

theorem event_count_change (hp : Exponential w p) (hK : Exponential (w * n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r) (sub : F.Substitute w n r a b)
    (scale : F.Rescale w m P c q z)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] (y u :
        V) :
    CountOf (testSize p) (F.Event G H w m P K n y z b) u ↔
      CountOf (testSize p) (F.Event G H w m P K n y q a) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : Relativized.level.DefinablePred (fun i => F.Event G H w m P K n y z b i) := by
      definability
  obtain ⟨v, hv, _⟩ := count_exists (P := fun i => F.Event G H w m P K n y z b i) room short
  have eq := (F.change_permutation hc nc).transfer (T := F.Event G H w m P K n y q a)
    room short de hv (fun _ hi _ _ e => F.event_change hp hK hc h sub scale hi e G H y)
  exact ⟨fun hu => (CountOf.unique hv hu) ▸ eq, fun hu => (CountOf.unique eq hu) ▸ hv⟩

theorem score_change (hp : Exponential w p) (hK : Exponential (w * n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r) (sub : F.Substitute w n r a b)
    (scale : F.Rescale w m P c q z)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] (y D :
        V) :
    F.Score G H w m P K n D y z b ↔ F.Score G H w m P K n D y q a := by
  unfold Score
  simp only [F.event_count_change hp hK room short hc nc h sub scale G H y,
    F.event_count_change hp hK room short hc nc h sub scale H G y]

end WordField

end CurveScore

section CompetitorChange

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n a b y q z r c X D : V} {d : ℕ}
variable {G H : V → Prop}

namespace WordField

variable (F : WordField p)

def Competitor (G H : V → Prop) (w m P K n D y q a t : V) : Prop :=
  ∃ e < K, e ≠ a ∧ F.Score G H w m P K n D y q e ∧ F.Common w K n a e t

theorem competitor_change (hp : Exponential w p) (hK : Exponential (w * n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r)
    (ha : a < K) (hb : b < K) (sub : F.Substitute w n r a b)
    (scale : F.Rescale w m P c q z)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] (y D :
        V) :
    F.Competitor G H w m P K n D y z b 1 ↔ F.Competitor G H w m P K n D y q a c := by
  have perm := F.substitution_permutation hp hK hc nc h
  have one : F.mul c 1 = c := congrArg Subtype.val (F.algebra.mul_one ⟨c, hc⟩)
  have change {u v : V} (e : F.Substitute w n r u v) :
      F.Common w K n b v 1 ↔ F.Common w K n a u c := by
    unfold Common
    simp only [F.substitute_evaluation hp hK hc F.closed.size h sub,
      F.substitute_evaluation hp hK hc F.closed.size h e, one]
  constructor
  · rintro ⟨v, hv, ne, pass, hit⟩
    obtain ⟨u, ⟨hu, e⟩, _⟩ := perm.backward v hv
    refine ⟨u, hu, ?_, (F.score_change hp hK room short hc nc h e scale G H y D).mp pass,
      (change e).mp hit⟩
    rintro rfl
    exact ne ((perm.forward u hu).unique ⟨hv, e⟩ ⟨hb, sub⟩)
  · rintro ⟨u, hu, ne, pass, hit⟩
    obtain ⟨v, ⟨hv, e⟩, _⟩ := perm.forward u hu
    refine ⟨v, hv, ?_, (F.score_change hp hK room short hc nc h e scale G H y D).mpr pass,
      (change e).mpr hit⟩
    rintro rfl
    exact ne ((perm.backward v hv).unique ⟨hu, e⟩ ⟨ha, sub⟩)

end WordField

end CompetitorChange

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
