module

public import Foundation.FirstOrder.Arithmetic.Exponential.Exp
public import Foundation.FirstOrder.Arithmetic.Exponential.Log
public import AlphaCentauri.FirstOrder.Arithmetic.Exponential.BitRelation
/-! # Short iteration

Binary paths, blocks, packing and iteration of relations over words in a model of `𝗜𝚺₀`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

section Paths

/-- Below a power `B` of height `b`, the power of height `j ≤ b` exists and is unique. -/
lemma power_initial_segment {b B j : V} (hB : Exponential b B) (hj : j ≤ b) :
    ∃! w, w ≤ B ∧ Exponential j w := by
  suffices ∃ w ≤ B, Exponential j w by
    obtain ⟨w, hw, h⟩ := this
    use w
    exact ⟨⟨hw, h⟩, fun _ h' ↦ h'.right.uniq h⟩
  revert hj
  induction j using ISigma0.succ_induction
  · definability
  case zero =>
    intro h
    use 1
    exact ⟨Exponential.monotone_le Exponential.exponential_zero_one hB h, by simp⟩
  case succ j ih =>
    intro h
    obtain ⟨w, _, hw⟩ := ih (succ_le_iff_lt.mp h).le
    use 2 * w
    exact ⟨hw.succ.monotone_le hB h, hw.succ⟩

/-- The `i`-th binary digit of `x`, counting from the least significant digit. -/
noncomputable def digit (i x : V) : V := by
  classical
  exact if BitRelation i x then 1 else 0

def digitDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “d i x. (!bitDef i x ∧ d = 1) ∨ (¬!bitDef i x ∧ d = 0)”

instance digit_defined : 𝚺ᴬ₀-Function₂ (digit : V → V → V) via digitDef := .mk fun v ↦ by
  simp [digitDef, Semiformula.eval_substs, digit, bitRelation_defined.iff]
  split <;> simp_all

instance digit_definable : 𝚺ᴬ₀-Function₂ (digit : V → V → V) :=
  digit_defined.to_definable

lemma digit_le_one (i x : V) : digit i x ≤ 1 := by
  unfold digit
  split <;> simp

instance digit_bounded : Bounded₂ (digit : V → V → V) :=
  ⟨&(1 : V), fun v ↦ by simpa using digit_le_one (v 0) (v 1)⟩

lemma digit_eq {i w : V} (hw : Exponential i w) (x : V) : digit i x = (x / w) % 2 := by
  unfold digit
  split
  next h =>
    exact (LenBit.iff_rem.mp (hw.bitRelation_iff.mp h)).symm
  next h =>
    exact (not_lenbit_iff_rem.mp (hw.bitRelation_iff.not.mp h)).symm

/-- The bottom `j` binary digits of `x`, most significant first. -/
noncomputable def path (j x t : V) : V := digit (j - (t + 1)) x

instance path_definable (j x : V) : 𝚺ᴬ₀.DefinableFunction₁ (path j x) := by
  unfold path
  definability

instance path_bounded (j x : V) : Bounded₁ (path j x) :=
  ⟨&(1 : V), fun v ↦ by simpa [path] using digit_le_one (j - (v 0 + 1)) x⟩

lemma path_head {j w : V} (hw : Exponential j w) (x : V) : path (j + 1) x 0 = (x / w) % 2 := by
  simpa [path] using digit_eq hw x

lemma path_shift (j x t : V) : path (j + 1) x (t + 1) = path j x t := by
  unfold path
  rw [add_comm (t + 1) 1, ← Arithmetic.sub_sub, add_sub_self]

end Paths

section Growth

variable {m w l S g : V}

/-- Multiplying the exponent by a standard natural number. -/
lemma power_scale (hw : Exponential m w) (a : ℕ) : Exponential (m * (a : V)) (w ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
    exact ih.add_mul hw

/-- For `4 < a`, a square fits within the corresponding binary power. -/
lemma square_le_power (hw : Exponential m w) (hm : 4 ≤ m) : m ^ 2 ≤ w := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ i ≤ m, 4 ≤ i → ∀ u ≤ w, Exponential i u → i ^ 2 ≤ u from
    this m le_rfl hm w le_rfl hw
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ l
    exact False.elim (not_lt_of_ge l (by simp))
  case succ i ih =>
    intro hi l u hu he
    rcases lt_or_eq_of_le l with lt | eq
    · have h4 : 4 ≤ i := lt_succ_iff_le.mp lt
      have h2 : (2 : V) < i := lt_of_lt_of_le Exponential.two_lt_four h4
      obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp he
      have bound := ih (succ_le_iff_lt.mp hi).le h4 v (le_trans le_two_mul_left hu) hv
      calc
        (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) := by
          rw [sq, add_mul_self_eq, mul_one, mul_one, add_assoc, sq]
        _ ≤ i ^ 2 + i ^ 2 := add_le_add_right (lt_iff_succ_le.mp (two_mul_lt_sq h2)) _
        _ = 2 * (i ^ 2) := (two_mul _).symm
        _ ≤ 2 * v := Arithmetic.mul_le_mul_left bound
    · rw [← eq] at he ⊢
      have h16 : Exponential (4 : V) (4 ^ 2) := by
        simpa [two_mul_two_eq_four] using
          (Exponential.bit_zero (V := V) Exponential.exponential_two_four)
      exact (h16.uniq he).le

/-- `l ^ a < S` when `Exponential l S` and `a * (2 * a + 4) ≤ l`. -/
lemma polynomial_lt_power (hs : Exponential l S) (a : ℕ) (ha : a ≠ 0)
    (big : (a : V) * (2 * (a : V) + 4) ≤ l) : l ^ a < S := by
  have pos : 0 < (a : V) := by
    cases a with
    | zero => exact (ha rfl).elim
    | succ a => rw [Nat.cast_succ]; exact lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)
  let m := l / (a : V)
  have lower : 2 * (a : V) + 4 ≤ m := by
    have e := div_monotone big (a : V)
    rwa [div_mul_right _ pos] at e
  have h4 : 4 ≤ m := le_trans le_add_self lower
  have hm : 1 ≤ m := le_trans (by simp : (1 : V) ≤ 4) h4
  have h2 : 2 * (a : V) ≤ m := le_trans le_self_add lower
  have hm' : m + 1 ≤ 2 * m := by rw [two_mul]; exact add_le_add_right hm _
  have small : l < m ^ 2 := calc
    l < (a : V) * (m + 1) := lt_mul_div l pos
    _ ≤ (a : V) * (2 * m) := Arithmetic.mul_le_mul_left hm'
    _ = 2 * (a : V) * m := by rw [← mul_assoc, mul_comm (a : V) 2]
    _ ≤ m * m := Arithmetic.mul_le_mul_right h2
    _ = m ^ 2 := (sq _).symm
  obtain ⟨w, ⟨_, hw⟩, _⟩ := power_initial_segment hs (show m ≤ l from div_le _ _)
  have lt := lt_of_lt_of_le small (square_le_power hw h4)
  exact lt_of_lt_of_le (pow_lt_pow_left₀ lt (Arithmetic.zero_le _) ha)
    ((power_scale hw a).monotone_le hs (div_mul_le l (a : V)))

/-- A block width of the square root of `g` is enough for any fixed power of `g`. -/
lemma log_length_bound (hh : 1 < l) (small : g < (l + 1) ^ 2) (a : ℕ) : g ^ a ≤ l ^ (4 * a) := by
  have e : l + 1 ≤ l ^ 2 := lt_iff_succ_le.mp (lt_square_of_lt hh)
  have e' : g ≤ l ^ 4 := by
    rw [pow_four_eq_sq_sq]
    exact small.le.trans (Arithmetic.sq_le_sq.mpr e)
  rw [pow_mul]
  exact pow_le_pow_left₀ (Arithmetic.zero_le g) e' a

end Growth

section Block

/-- `R t x y` is total and functional on states below `S`, for each time `t`. -/
def Transition (R : V → V → V → Prop) (S : V) : Prop :=
  ∀ t, ∀ x < S, ∃! y, y < S ∧ R t x y

/-- `R' a j x y`: `y` is the output after `j` steps of `R` starting in `x` at time `a`. -/
structure Iteration (R : V → V → V → Prop) (S n : V) (R' : V → V → V → V → Prop) : Prop where
  total : ∀ a, ∀ j ≤ n, ∀ x < S, ∃! y, y < S ∧ R' a j x y
  zero : ∀ a, ∀ x < S, R' a 0 x x
  step : ∀ a, ∀ j < n, ∀ x < S, ∀ y < S, ∀ z < S, R' a j x y → R (a + j) y z → R' a (j + 1) x z

variable {R : V → V → V → Prop}
variable {k S K n a x y c d i j t u w : V}

/-- The place value of the slot after the first `j` slots of a packed record. -/
lemma next_place (hw : Exponential (k * j) w) (hs : Exponential k S) :
    Exponential (k * (j + 1)) (w * S) := by
  simpa [mul_add] using hw.add_mul hs

lemma place_exists (hK : Exponential (k * n) K) (hj : j ≤ n) : ∃ w ≤ K, Exponential (k * j) w :=
  (power_initial_segment hK (Arithmetic.mul_le_mul_left hj)).exists

/-- Adding a multiple of the next place value preserves a slot. -/
lemma slot_stable (hw : 0 < w) (hs : 0 < S) (h : w * S ∣ d) (c : V) :
    (c + d) / w % S = c / w % S := by
  obtain ⟨q, rfl⟩ := h
  rw [mul_assoc, div_add_mul_self' _ _ hw, mod_add_mul' _ _ hs]

lemma place_dvd (hs : Exponential k S) (hu : Exponential (k * i) u)
    (hw : Exponential (k * j) w) (hi : i < j) : u * S ∣ w :=
  (Pow2.le_iff_dvd (next_place hu hs).range_pow2 hw.range_pow2).mp
    ((next_place hu hs).monotone_le hw (Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hi)))

lemma pack_lt (hc : c < w) (hy : y < S) : c + w * y < w * S := by
  calc
    c + w * y < w + w * y := add_lt_add_left hc _
    _ = w * (y + 1) := by rw [mul_add, mul_one, add_comm]
    _ ≤ w * S := Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hy)

/-- `c` packs the `j` steps of `R` from `x` at time `a`, one state per slot of width `S`. -/
def BlockRun (R : V → V → V → Prop) (k S K a x j c : V) : Prop :=
  c % S = x ∧ ∀ t < j, ∀ u ≤ K, Exponential (k * t) u →
    R (a + t) (c / u % S) (c / (u * S) % S)

def Block (R : V → V → V → Prop) (k S K a j x y : V) : Prop :=
  ∃ w ≤ K, Exponential (k * j) w ∧
    ∃ c < w * S, BlockRun R k S K a x j c ∧ c / w % S = y

lemma BlockRun.cut (h : BlockRun R k S K a x j c) (hi : i ≤ j) : BlockRun R k S K a x i c :=
  ⟨h.left, fun t ht ↦ h.right t (lt_of_lt_of_le ht hi)⟩

/-- Appending a state to a packed record extends `BlockRun`. -/
lemma BlockRun.append (h : BlockRun R k S K a x j c)
    (hs : Exponential k S) (hw : Exponential (k * j) w) (hc : c < w * S)
    (hy : y < S) (hr : R (a + j) (c / w % S) y) :
    BlockRun R k S K a x (j + 1) (c + w * S * y) := by
  have hn := next_place hw hs
  have stable : ∀ t ≤ j, ∀ u, Exponential (k * t) u →
      (c + w * S * y) / u % S = c / u % S := by
    intro t ht u hu
    exact slot_stable hu.range_pos hs.range_pos
      (dvd_mul_of_dvd_left (place_dvd hs hu hn (le_iff_lt_succ.mp ht)) _) c
  constructor
  · have e := stable 0 (Arithmetic.zero_le j) 1 (by simp)
    simpa [h.left] using e
  intro t ht u hu he
  rw [stable t (lt_succ_iff_le.mp ht) u he]
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with lt | rfl
  · rw [stable (t + 1) (lt_iff_succ_le.mp lt) _ (next_place he hs)]
    exact h.right t lt u hu he
  · rw [he.uniq hw, div_add_mul_self' _ _ hn.range_pos, div_eq_zero_of_lt _ hc,
      zero_add, mod_eq_self_of_lt hy]
    exact hr

variable [𝚺ᴬ₀.DefinableRel₃ R]

instance block_definable (k S K : V) : 𝚺ᴬ₀.DefinableRel₄ (Block R k S K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Block BlockRun
  definability

/-- A packed record of the first `j` steps exists. -/
lemma block_run_exists (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) (a : V) (hx : x < S) (hj : j ≤ n) :
    ∀ w ≤ K, Exponential (k * j) w → ∃ c < w * S, BlockRun R k S K a x j c := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hj
  induction j using ISigma0.succ_induction
  · unfold BlockRun
    definability
  case zero =>
    intro _ w _ hw
    rw [mul_zero] at hw
    use x
    apply And.intro (by simpa [hw.zero_uniq] using hx)
    apply And.intro (mod_eq_self_of_lt hx)
    intro t ht
    exact False.elim (not_lt_of_ge (Arithmetic.zero_le t) ht)
  case succ j ih =>
    intro hj w _ hw
    have hj' := (succ_le_iff_lt.mp hj).le
    obtain ⟨u, hu, he⟩ := place_exists hK hj'
    obtain ⟨c, hc, hr⟩ := ih hj' u hu he
    obtain ⟨y, ⟨hy, hstep⟩, _⟩ := r (a + j) _ (mod_lt (c / u) hs.range_pos)
    rw [hw.uniq (next_place he hs)]
    exact ⟨_, pack_lt hc hy, hr.append hs he hc hy hstep⟩

/- Equality of the outputs of two valid records, without using induction on
arbitrary predicates of model elements. -/
omit [𝚺ᴬ₀.DefinableRel₃ R] in
lemma block_run_agrees (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) (hj : j ≤ n)
    (hc : BlockRun R k S K a x j c) (hd : BlockRun R k S K a x j d)
    (hi : i ≤ j) :
    ∀ w ≤ K, Exponential (k * i) w → c / w % S = d / w % S := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ w _ hw
    rw [mul_zero] at hw
    simp [hw.zero_uniq, hc.left, hd.left]
  case succ i ih =>
    intro hi w _ hw
    have hij := succ_le_iff_lt.mp hi
    obtain ⟨u, hu, he⟩ := place_exists hK (hij.le.trans hj)
    have h₁ := hc.right i hij u hu he
    have h₂ := hd.right i hij u hu he
    rw [ih hij.le u hu he] at h₁
    rw [hw.uniq (next_place he hs)]
    exact (r (a + i) _ (mod_lt (d / u) hs.range_pos)).unique
      ⟨mod_lt _ hs.range_pos, h₁⟩ ⟨mod_lt _ hs.range_pos, h₂⟩

/-- A single packed block iterates a time-dependent transition for every length up to `n`. -/
lemma one_block (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) : Iteration R S n (Block R k S K) := by
  constructor
  · intro a j hj x hx
    obtain ⟨w, hw, he⟩ := place_exists hK hj
    obtain ⟨c, hc, hr⟩ := block_run_exists r hs hK a hx hj w hw he
    use c / w % S
    apply And.intro ⟨mod_lt _ hs.range_pos, w, hw, he, c, hc, hr, rfl⟩
    rintro y ⟨_, v, _, hv, d, _, hd, rfl⟩
    rw [hv.uniq he]
    exact block_run_agrees r hs hK hj hd hr le_rfl w hw he
  · intro a x hx
    have h1 := pos_iff_one_le.mp hK.range_pos
    use 1
    refine ⟨h1, by simp, x, by simpa using hx, ⟨mod_eq_self_of_lt hx, ?_⟩, ?_⟩
    · intro i hi
      exact False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)
    · simp [hx]
  · rintro a j hj x hx y _ z hz ⟨w, hw, he, c, _, hr, rfl⟩ hstep
    have hn := next_place he hs
    have hw' := hn.monotone_le hK (Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hj))
    obtain ⟨d, hd, hd'⟩ := block_run_exists r hs hK a hx (lt_iff_succ_le.mp hj) _ hw' hn
    have e := block_run_agrees r hs hK hj.le hr
      (hd'.cut (le_of_lt (lt_add_one j))) le_rfl w hw he
    rw [e] at hstep
    use w * S
    apply And.intro hw'
    apply And.intro hn
    use d
    apply And.intro hd
    apply And.intro hd'
    exact (r (a + j) _ (mod_lt (d / w) hs.range_pos)).unique
      ⟨mod_lt _ hs.range_pos, hd'.right j (lt_add_one j) w hw he⟩ ⟨hz, hstep⟩

end Block

section Packing

variable {k n K S j c d : V}

/-- A bounded relation selects one word at each location. -/
lemma pack_words {R : V → V → Prop} [𝚺ᴬ₀.DefinableRel R]
    (hs : Exponential k S) (hK : Exponential (k * n) K)
    (total : ∀ i < n, ∃ y < S, R i y) :
    ∃ c < K, ∀ i < n, ∀ u ≤ K, Exponential (k * i) u → R i (c / u % S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ j ≤ n, ∀ w ≤ K, Exponential (k * j) w →
      ∃ c < w, ∀ i < j, ∀ u ≤ K, Exponential (k * i) u → R i (c / u % S) from
    this n le_rfl K le_rfl hK
  intro j
  induction j using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ w _ hw
    use 0
    exact ⟨hw.range_pos, fun i hi ↦ False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)⟩
  case succ j ih =>
    intro hj w _ hw
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨v, hv, he⟩ := place_exists hK hj'.le
    obtain ⟨c, hc, h⟩ := ih hj'.le v hv he
    obtain ⟨y, hy, hf⟩ := total j hj'
    rw [hw.uniq (next_place he hs)]
    use c + v * y
    apply And.intro (pack_lt hc hy)
    intro i hi u hu hu'
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
    · rw [slot_stable hu'.range_pos hs.range_pos
        (dvd_mul_of_dvd_left (place_dvd hs hu' he lt) y) c]
      exact h i lt u hu hu'
    · rw [hu'.uniq he, div_add_mul_self' _ _ he.range_pos,
        div_eq_zero_of_lt _ hc, zero_add, mod_eq_self_of_lt hy]
      exact hf

lemma mod_next_place (c : V) {u : V} (hu : 0 < u) (hs : 0 < S) :
    c % (u * S) = c % u + u * (c / u % S) := by
  have split : c = u * S * (c / u / S) + (c % u + u * (c / u % S)) := by
    calc
      c = u * (S * (c / u / S) + (c / u % S)) + (c % u) := by rw [div_add_mod, div_add_mod]
      _ = _ := by rw [mul_add, ← mul_assoc, add_assoc, add_comm (u * (c / u % S))]
  have low := pack_lt (mod_lt c hu) (mod_lt (c / u) hs)
  exact (congrArg (fun x ↦ x % (u * S)) split).trans
    ((mod_mul_add' _ _ (mul_pos hu hs)).trans (mod_eq_self_of_lt low))

/-- Equal slots up to `n` give equal codes. -/
lemma packed_ext (hs : Exponential k S) (hK : Exponential (k * n) K)
    (hc : c < K) (hd : d < K)
    (same : ∀ i < n, ∀ u ≤ K, Exponential (k * i) u → c / u % S = d / u % S) :
    c = d := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ j ≤ n, ∀ w ≤ K, Exponential (k * j) w → c % w = d % w by
    simpa [hc, hd] using this n le_rfl K le_rfl hK
  intro j
  induction j using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ w _ hw
    rw [mul_zero] at hw
    simp [hw.zero_uniq]
  case succ j ih =>
    intro hj w _ hw
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨v, hv, he⟩ := place_exists hK hj'.le
    rw [hw.uniq (next_place he hs), mod_next_place c he.range_pos hs.range_pos,
      mod_next_place d he.range_pos hs.range_pos, ih hj'.le v hv he, same j hj' v hv he]

/-- Every bounded predicate on positions determines a unique word. -/
lemma bit_comprehension {P : V → Prop} [𝚺ᴬ₀.DefinablePred P]
    (hK : Exponential n K) :
    ∃! c, c < K ∧ ∀ i < n, (digit i c = 1 ↔ P i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨c, hc, h⟩ := exists_code_of_exponential (P := P) inferInstance hK
  have hbit (i x : V) : digit i x = 1 ↔ BitRelation i x := by
    unfold digit
    split <;> simp_all
  use c
  and_intros
  · exact hc
  · intro i hi
    rw [hbit, h i hi]
  rintro d ⟨hdk, hbits⟩
  have hK' : Exponential (1 * n) K := by simpa using hK
  apply packed_ext Exponential.exponential_one_two hK' hdk hc
  intro i hi u hu he
  have he' : Exponential i u := by simpa using he
  rw [← digit_eq he', ← digit_eq he']
  have e : digit i d = 1 ↔ digit i c = 1 := (hbits i hi).trans (hbit i c |>.trans (h i hi)).symm
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i d) with h₀ | h₁ <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i c) with g₀ | g₁
  · rw [h₀, g₀]
  · exact absurd (e.mpr g₁) (by simp [h₀])
  · exact absurd (e.mp h₁) (by simp [g₀])
  · rw [h₁, g₁]

end Packing

section Word

variable {k Q n K i j z y u : V}

def ShiftValue (z i y : V) : Prop :=
  (∃ u ≤ z, Exponential i u ∧ y = z / u) ∨ ((¬∃ u ≤ z, Exponential i u) ∧ y = 0)

lemma shift_total (z i : V) : ∃! y, ShiftValue z i y := by
  by_cases h : ∃ u ≤ z, Exponential i u
  · obtain ⟨v, l, hv⟩ := h
    use z / v
    apply And.intro (.inl ⟨v, l, hv, rfl⟩)
    rintro y (⟨u, _, hu, rfl⟩ | ⟨ne, _⟩)
    · rw [hu.uniq hv]
    · exact (ne ⟨v, l, hv⟩).elim
  · use 0
    apply And.intro (.inr ⟨h, rfl⟩)
    rintro y (⟨u, l, he, _⟩ | ⟨_, eq⟩)
    · exact (h ⟨u, l, he⟩).elim
    · exact eq

noncomputable def dropBits (z i : V) := Classical.choose! (shift_total z i)

lemma drop_graph (z i y : V) : y = dropBits z i ↔ ShiftValue z i y :=
  Classical.choose!_eq_iff_right _

instance drop_definable : 𝚺ᴬ₀.DefinableFunction₂ (dropBits : V → V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel₃ (fun y z i : V ↦ ShiftValue z i y) := by
    unfold ShiftValue
    definability
  exact d.of_iff (fun _ ↦ drop_graph _ _ _)

instance drop_bounded : Bounded₂ (dropBits : V → V → V) := by
  use #0
  intro v
  have h := (drop_graph (v 0) (v 1) _).mp rfl
  rcases h with ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> simp [eq]

lemma drop_eq (he : Exponential i u) (z : V) : dropBits z i = z / u := by
  symm
  apply (drop_graph _ _ _).mpr
  rcases le_or_gt u z with l | lt
  · exact .inl ⟨_, l, he, rfl⟩
  · exact .inr ⟨fun ⟨v, h, hv⟩ ↦ lt.not_ge (by rwa [he.uniq hv]), div_eq_zero_of_lt _ lt⟩

noncomputable def slot (k Q z i : V) : V := dropBits z (k * i) % Q

lemma slot_defined (k Q : V) : DefinableBoundedFunction₂ (slot k Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold slot
  definability

instance slot_definable (k Q : V) : 𝚺ᴬ₀.DefinableFunction₂ (slot k Q) := (slot_defined k Q).right
instance slot_bounded (k Q : V) : Bounded₂ (slot k Q) := (slot_defined k Q).left

lemma slot_lt (hQ : Exponential k Q) (z i : V) : slot k Q z i < Q :=
  mod_lt _ hQ.range_pos

lemma slot_eq (hu : Exponential (k * i) u) (Q z : V) : slot k Q z i = z / u % Q := by
  rw [slot, drop_eq hu]

lemma slot_ext (hQ : Exponential k Q) (hK : Exponential (k * n) K)
    (hz : z < K) (hy : y < K) (same : ∀ i < n, slot k Q z i = slot k Q y i) : z = y := by
  apply packed_ext hQ hK hz hy
  intro i hi u _ hu
  rw [← slot_eq hu, ← slot_eq hu, same i hi]

lemma slot_pack {R : V → V → Prop} [𝚺ᴬ₀.DefinableRel R]
    (hQ : Exponential k Q) (hK : Exponential (k * n) K)
    (total : ∀ i < n, ∃ y < Q, R i y) :
    ∃ z < K, ∀ i < n, R i (slot k Q z i) := by
  obtain ⟨z, hz, h⟩ := pack_words hQ hK total
  use z
  apply And.intro hz
  intro i hi
  obtain ⟨u, hu, he⟩ := place_exists hK hi.le
  rw [slot_eq he]
  exact h i hi u hu he

lemma slot_append (hQ : Exponential k Q) (hK : Exponential (k * n) K)
    (hz : z < K) (hy : y < Q) :
    z + K * y < K * Q ∧ slot k Q (z + K * y) n = y ∧
      ∀ i < n, slot k Q (z + K * y) i = slot k Q z i := by
  and_intros
  · exact pack_lt hz hy
  · rw [slot_eq hK, div_add_mul_self' _ _ hK.range_pos, div_eq_zero_of_lt _ hz,
      zero_add, mod_eq_self_of_lt hy]
  · intro i hi
    obtain ⟨u, _, he⟩ := place_exists hK hi.le
    rw [slot_eq he, slot_eq he, slot_stable he.range_pos hQ.range_pos
      (dvd_mul_of_dvd_left (place_dvd hQ he hK hi) y) z]

end Word

section Iteration

variable {R : V → V → V → Prop} {R' : V → V → V → V → Prop}
variable {k S K n l : V}

/-- One step at the next level runs a complete inner block of `n` steps. -/
def Jump (R' : V → V → V → V → Prop) (n a t x y : V) : Prop :=
  R' (a + n * t) n x y

instance jump_definable [𝚺ᴬ₀.DefinableRel₄ R'] (n a : V) : 𝚺ᴬ₀.DefinableRel₃ (Jump R' n a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Jump
  definability

/-- The states at the boundaries of whole blocks. -/
def Boundary (R' : V → V → V → V → Prop) (k S K n a q x v : V) : Prop :=
  Block (Jump R' n a) k S K 0 q x v

instance boundary_definable [𝚺ᴬ₀.DefinableRel₄ R'] (k S K n : V) :
    𝚺ᴬ₀.DefinableRel₄ (Boundary R' k S K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Boundary Block BlockRun Jump
  definability

/-- Running `j / n` complete blocks and `j % n` further steps. -/
def ComposeBlocks (R' : V → V → V → V → Prop) (k S K n a j x y : V) : Prop :=
  ∃ v < S, Boundary R' k S K n a (j / n) x v ∧
    R' (a + n * (j / n)) (j % n) v y

instance compose_definable [𝚺ᴬ₀.DefinableRel₄ R'] (k S K n : V) :
    𝚺ᴬ₀.DefinableRel₄ (ComposeBlocks R' k S K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ComposeBlocks
  definability

lemma Iteration.jumps [𝚺ᴬ₀.DefinableRel₄ R'] (it : Iteration R S n R')
    (hs : Exponential k S) (hK : Exponential (k * l) K) (a : V) :
    Iteration (Jump R' n a) S l (Block (Jump R' n a) k S K) :=
  one_block (fun t ↦ it.total (a + n * t) n le_rfl) hs hK

/-- Composition multiplies the number of available steps by `l`. -/
lemma compose_iteration [𝚺ᴬ₀.DefinableRel₄ R'] (it : Iteration R S n R')
    (hn : 0 < n) (hs : Exponential k S) (hK : Exponential (k * l) K) :
    Iteration R S (n * l) (ComposeBlocks R' k S K n) := by
  constructor
  · intro a j hj x hx
    have hq : j / n ≤ l := by simpa [hn] using div_monotone hj n
    have hr := (mod_lt j hn).le
    obtain ⟨v, ⟨hv, hv'⟩, uv⟩ := (it.jumps hs hK a).total 0 _ hq x hx
    obtain ⟨y, ⟨hy, hy'⟩, uy⟩ := it.total (a + n * (j / n)) _ hr v hv
    use y
    apply And.intro ⟨hy, v, hv, hv', hy'⟩
    rintro z ⟨hz, w, hw, hw', hz'⟩
    rw [uv w ⟨hw, hw'⟩] at hz'
    exact uy z ⟨hz, hz'⟩
  · intro a x hx
    use x
    and_intros
    · exact hx
    · simpa [Boundary] using (it.jumps hs hK a).zero 0 x hx
    · simpa using it.zero a x hx
  · rintro a j hj x hx y hy z hz ⟨v, hv, hv', hy'⟩ hz'
    have hq : j / n < l := div_lt_of_lt_mul (by rwa [mul_comm])
    have hr := mod_lt j hn
    have he : a + n * (j / n) + j % n = a + j := by rw [add_assoc, div_add_mod]
    have last := it.step (a + n * (j / n)) (j % n) hr v hv y hy z hz hy' (he.symm ▸ hz')
    have hj' : j + 1 = n * (j / n) + (j % n + 1) := by rw [← add_assoc, div_add_mod]
    rcases lt_or_eq_of_le (lt_iff_succ_le.mp hr) with lt | eq
    · unfold ComposeBlocks
      rw [hj', div_mul_add' _ _ lt, mod_mul_add' _ _ hn, mod_eq_self_of_lt lt]
      use v
    · rw [eq] at last
      have jump : Jump R' n a (0 + j / n) v z := by simpa [Jump] using last
      have out := (it.jumps hs hK a).step 0 (j / n) hq x hx v hv z hz hv' jump
      have hnext : j + 1 = n * (j / n + 1) := by rw [hj', eq, mul_add, mul_one]
      unfold ComposeBlocks
      rw [hnext, div_mul_right _ hn, mod_mul_self_right]
      use z
      exact ⟨hz, out, it.zero _ z hz⟩

/-- Iteration of `R` to a standard depth `d` by composing blocks. -/
def iterGraph (R : V → V → V → Prop) (k S K l : V) : ℕ → V → V → V → V → Prop
  | 0 => Block R k S K
  | d + 1 => ComposeBlocks (iterGraph R k S K l d) k S K (l ^ (d + 1))

lemma iterGraph_definable [𝚺ᴬ₀.DefinableRel₃ R] (k S K l : V) (d : ℕ) :
    𝚺ᴬ₀.DefinableRel₄ (iterGraph R k S K l d) := by
  induction d with
  | zero => rw [iterGraph]; infer_instance
  | succ d ih =>
    rw [iterGraph]
    exact compose_definable _ _ _ _

/-- The same short power `K` works at every fixed standard depth `d`. -/
lemma short_iteration [𝚺ᴬ₀.DefinableRel₃ R] (r : Transition R S)
    (hh : 0 < l) (hs : Exponential k S) (hK : Exponential (k * l) K) (d : ℕ) :
    Iteration R S (l ^ (d + 1)) (iterGraph R k S K l d) := by
  induction d with
  | zero =>
    rw [iterGraph, pow_one]
    exact one_block r hs hK
  | succ d ih =>
    have := iterGraph_definable (R := R) k S K l d
    rw [iterGraph, pow_succ l (d + 1)]
    exact compose_iteration ih (pow_pos hh _) hs hK

end Iteration

section IterationFormula

/-- The term `#0 ^ d` for a standard `d`. -/
def powerTerm (d : ℕ) : ArithmeticSemiterm ℕ 1 :=
  (Semiterm.Operator.npow ℒₒᵣ d).operator ![#0]

lemma val_powerTerm (d : ℕ) (v : Fin 1 → V) (e : ℕ → V) : (powerTerm d).val v e = v 0 ^ d := by
  simp [powerTerm]

def slotFormula : ArithmeticSemiformula ℕ 4 :=
  “y c u S. ∃ q <⁺ c, !divDef q c u ∧ !remDef y q S”

lemma eval_slotFormula (v : Fin 4 → V) (e : ℕ → V) :
    slotFormula.Eval v e ↔ v 0 = v 1 / v 2 % v 3 := by
  simp [slotFormula, Semiformula.eval_substs]

def blockFormula (δ : ArithmeticSemiformula ℕ 8) : ArithmeticSemiformula ℕ 8 :=
  “k S K l a j x y. ∃ w <⁺ K, !exponentialDef (k * j) w ∧
    ∃ c < w * S, (!remDef x c S ∧
      ∀ t < j, ∀ u <⁺ K, !exponentialDef (k * t) u →
        ∃ r <⁺ c, ∃ s <⁺ c, !slotFormula r c u S ∧ !slotFormula s c (u * S) S ∧
          !δ k S K l a t r s) ∧ !slotFormula y c w S”

lemma block_bounded {δ : ArithmeticSemiformula ℕ 8}
    (hd : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 δ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (blockFormula δ) := by
  simp [blockFormula, slotFormula, hd]

lemma eval_blockFormula (δ : ArithmeticSemiformula ℕ 8) (v : Fin 8 → V) (e : ℕ → V) :
    (blockFormula δ).Eval v e ↔
      Block (fun t r s ↦ δ.Eval ![v 0, v 1, v 2, v 3, v 4, t, r, s] e)
        (v 0) (v 1) (v 2) 0 (v 5) (v 6) (v 7) := by
  have bound : ∀ c u S : V, c / u % S ≤ c :=
    fun c u S ↦ (mod_le (c / u) S).trans (div_le c u)
  simp [blockFormula, Block, BlockRun, eval_slotFormula, Semiformula.eval_substs,
    Matrix.comp_vecCons'', eq_comm (a := v 6), eq_comm (a := v 7), bound]

def basicStep (φ : ArithmeticSemiformula ℕ 3) : ArithmeticSemiformula ℕ 8 :=
  “k S K l a t r s. !φ (a + t) r s”

def jumpFormula (ψ : ArithmeticSemiformula ℕ 8) (d : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “k S K l a t r s. !ψ k S K l (a + !(powerTerm d) l * t) (!(powerTerm d) l) r s”

def joinFormula (ψ : ArithmeticSemiformula ℕ 8) (d : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “k S K l a j x y. ∃ q <⁺ j, ∃ r <⁺ j, !divDef q j (!(powerTerm d) l) ∧
    !remDef r j (!(powerTerm d) l) ∧ ∃ v < S,
      !(blockFormula (jumpFormula ψ d)) k S K l a q x v ∧
      !ψ k S K l (a + !(powerTerm d) l * q) r v y”

lemma join_bounded {ψ : ArithmeticSemiformula ℕ 8}
    (hi : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (joinFormula ψ d) := by
  have hj : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (jumpFormula ψ d) := by simp [jumpFormula, hi]
  simp [joinFormula, hi, block_bounded hj]

def iterationFormula (φ : ArithmeticSemiformula ℕ 3) : ℕ → ArithmeticSemiformula ℕ 8
  | 0 => blockFormula (basicStep φ)
  | d + 1 => joinFormula (iterationFormula φ d) (d + 1)

lemma iteration_bounded {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (iterationFormula φ d) := by
  induction d with
  | zero =>
    rw [iterationFormula]
    apply block_bounded
    simp [basicStep, hφ]
  | succ d ih =>
    rw [iterationFormula]
    exact join_bounded ih _

/-- The iteration formula evaluates to `iterGraph`. -/
lemma eval_iterationFormula (φ : ArithmeticSemiformula ℕ 3) (d : ℕ)
    (v : Fin 8 → V) (e : ℕ → V) :
    (iterationFormula φ d).Eval v e ↔
      iterGraph (fun t x y ↦ φ.Eval ![t, x, y] e)
        (v 0) (v 1) (v 2) (v 3) d (v 4) (v 5) (v 6) (v 7) := by
  induction d generalizing v with
  | zero =>
    rw [iterationFormula, iterGraph, eval_blockFormula]
    simp [basicStep, Block, BlockRun, Semiformula.eval_substs]
  | succ d ih =>
    rw [iterationFormula, iterGraph]
    simp [joinFormula, ComposeBlocks, Boundary, eval_blockFormula, jumpFormula,
      Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', ih]
    rfl

end IterationFormula

end FFL.FirstOrder.Arithmetic
