import BoundedPrimes.Paths

/-!
One block of the iteration argument in §1.1. The hypotheses exhibit only
the two powers S = 2^k and K = 2^(k*n). A packed record is below K*S.
The initial time is a parameter. States are allowed to depend on the time.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- A transition is total and deterministic within the state space.
Arguments of R are time, old state, new state. -/
def Transition (R : V → V → V → Prop) (S : V) : Prop :=
  ∀ t, ∀ x < S, ∃! y, y < S ∧ R t x y

/-- A graph for iteration from arbitrary starting times. The fourth argument
is the output after j steps starting in x at time a. -/
structure Iteration (R : V → V → V → Prop) (S n : V) (I : V → V → V → V → Prop) : Prop where
  total : ∀ a, ∀ j ≤ n, ∀ x < S, ∃! y, y < S ∧ I a j x y
  zero : ∀ a, ∀ x < S, I a 0 x x
  step : ∀ a, ∀ j < n, ∀ x < S, ∀ y < S, ∀ z < S, I a j x y → R (a + j) y z → I a (j + 1) x z

variable {R : V → V → V → Prop}
variable {k S K n a x y c d i j t u w : V}

/-- The place value of a state in a packed record. -/
lemma next_place (hw : Exponential (k * j) w) (hs : Exponential k S) :
    Exponential (k * (j + 1)) (w * S) := by
  simpa [mul_add] using hw.add_mul hs

lemma place_exists (hK : Exponential (k * n) K) (hj : j ≤ n) :
    ∃ w ≤ K, Exponential (k * j) w :=
  (power_initial_segment hK (Arithmetic.mul_le_mul_left hj)).exists

/-- Adding a multiple of the next place value preserves this slot. -/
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

/-- No variable-length record type occurs in this formula. -/
def BlockRun (R : V → V → V → Prop) (k S K a x j c : V) : Prop :=
  c % S = x ∧ ∀ t < j, ∀ u ≤ K, Exponential (k * t) u →
    R (a + t) (c / u % S) (c / (u * S) % S)

def Block (R : V → V → V → Prop) (k S K a j x y : V) : Prop :=
  ∃ w ≤ K, Exponential (k * j) w ∧
    ∃ c < w * S, BlockRun R k S K a x j c ∧ c / w % S = y

lemma BlockRun.cut (h : BlockRun R k S K a x j c) (hi : i ≤ j) :
    BlockRun R k S K a x i c :=
  ⟨h.1, fun t ht => h.2 t (lt_of_lt_of_le ht hi)⟩

/-- Append a state and verify every earlier transition is undisturbed. -/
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
    simpa [h.1] using e
  intro t ht u hu he
  rw [stable t (lt_succ_iff_le.mp ht) u he]
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with lt | rfl
  · rw [stable (t + 1) (lt_iff_succ_le.mp lt) _ (next_place he hs)]
    exact h.2 t lt u hu he
  · rw [he.uniq hw, div_add_mul_self' _ _ hn.range_pos, div_eq_zero_of_lt _ hc,
      zero_add, mod_eq_self_of_lt hy]
    exact hr

variable [𝚺ᴬ₀.DefinableRel₃ R]

instance block_definable (k S K : V) : 𝚺ᴬ₀.DefinableRel₄ (Block R k S K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Block BlockRun
  definability

/-- Record construction by bounded induction on the internal time j. -/
theorem block_run_exists (r : Transition R S) (hs : Exponential k S)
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
    refine ⟨x, by simpa [hw.zero_uniq] using hx, mod_eq_self_of_lt hx, ?_⟩
    exact fun t ht => False.elim (not_lt_of_ge (Arithmetic.zero_le t) ht)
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
    simp [hw.zero_uniq, hc.1, hd.1]
  case succ i ih =>
    intro hi w _ hw
    have hij := succ_le_iff_lt.mp hi
    obtain ⟨u, hu, he⟩ := place_exists hK (hij.le.trans hj)
    have h₁ := hc.2 i hij u hu he
    have h₂ := hd.2 i hij u hu he
    rw [ih hij.le u hu he] at h₁
    rw [hw.uniq (next_place he hs)]
    exact (r (a + i) _ (mod_lt (d / u) hs.range_pos)).unique
      ⟨mod_lt _ hs.range_pos, h₁⟩ ⟨mod_lt _ hs.range_pos, h₂⟩

/-- A single packed block evaluates a time-dependent transition for every
length up to n. The graph itself is bounded by the explicit power witnesses. -/
theorem one_block (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) : Iteration R S n (Block R k S K) := by
  constructor
  · intro a j hj x hx
    obtain ⟨w, hw, he⟩ := place_exists hK hj
    obtain ⟨c, hc, hr⟩ := block_run_exists r hs hK a hx hj w hw he
    refine ⟨c / w % S, ⟨mod_lt _ hs.range_pos, w, hw, he, c, hc, hr, rfl⟩, ?_⟩
    rintro y ⟨_, v, _, hv, d, _, hd, rfl⟩
    rw [hv.uniq he]
    exact block_run_agrees r hs hK hj hd hr le_rfl w hw he
  · intro a x hx
    have h1 := pos_iff_one_le.mp hK.range_pos
    refine ⟨1, h1, by simp, x, by simpa using hx, ⟨mod_eq_self_of_lt hx, ?_⟩, ?_⟩
    · exact fun i hi => False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)
    · simp [hx]
  · rintro a j hj x hx y _ z hz ⟨w, hw, he, c, _, hr, rfl⟩ hstep
    have hn := next_place he hs
    have hw' := hn.monotone_le hK (Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hj))
    obtain ⟨d, hd, hd'⟩ := block_run_exists r hs hK a hx (lt_iff_succ_le.mp hj) _ hw' hn
    have e := block_run_agrees r hs hK hj.le hr
      (hd'.cut (le_of_lt (lt_add_one j))) le_rfl w hw he
    rw [e] at hstep
    refine ⟨_, hw', hn, d, hd, hd', ?_⟩
    exact (r (a + j) _ (mod_lt (d / w) hs.range_pos)).unique
      ⟨mod_lt _ hs.range_pos, hd'.2 j (lt_add_one j) w hw he⟩ ⟨hz, hstep⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
