import BoundedPrimes.Relativized.Rules
import BoundedPrimes.Iteration

/-!
Short iteration for a bounded oracle transition (§2.1). Reuse the arithmetic
encoding of blocks and its uniqueness proof. Only construction of a record
requires induction in a formula that contains the transition.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {R : V → V → V → Prop} {I : V → V → V → V → Prop}
variable {k S K n h x j : V}

section

variable [level.DefinableRel₃ R]

instance block_definable (k S K : V) : level.DefinableRel₄ (Block R k S K) := by
  unfold Block BlockRun
  definability

/-- Record construction by bounded induction on the internal time j. -/
theorem block_run_exists (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) (a : V) (hx : x < S) (hj : j ≤ n) :
    ∀ w ≤ K, Exponential (k * j) w → ∃ c < w * S, BlockRun R k S K a x j c := by
  revert hj
  induction j using succ_induction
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

end

instance jump_definable [level.DefinableRel₄ I] (n a : V) :
    level.DefinableRel₃ (Jump I n a) := by
  unfold Jump
  definability

instance boundary_definable [level.DefinableRel₄ I] (k S K n : V) :
    level.DefinableRel₄ (Boundary I k S K n) := by
  unfold Boundary Block BlockRun Jump
  definability

instance compose_definable [level.DefinableRel₄ I] (k S K n : V) :
    level.DefinableRel₄ (ComposeBlocks I k S K n) := by
  unfold ComposeBlocks
  definability

lemma jumps [level.DefinableRel₄ I] (it : Iteration R S n I)
    (hs : Exponential k S) (hK : Exponential (k * h) K) (a : V) :
    Iteration (Jump I n a) S h (Block (Jump I n a) k S K) :=
  one_block (fun t => it.total (a + n * t) n le_rfl) hs hK

/-- Composition multiplies the number of available steps by h.
The power witness for storing a single block of h transitions suffices. -/
theorem compose_iteration [level.DefinableRel₄ I] (it : Iteration R S n I)
    (hn : 0 < n) (hs : Exponential k S) (hK : Exponential (k * h) K) :
    Iteration R S (n * h) (ComposeBlocks I k S K n) := by
  constructor
  · intro a j hj x hx
    have hq : j / n ≤ h := by simpa [hn] using div_monotone hj n
    have hr := (mod_lt j hn).le
    obtain ⟨v, ⟨hv, hv'⟩, uv⟩ := (jumps it hs hK a).total 0 _ hq x hx
    obtain ⟨y, ⟨hy, hy'⟩, uy⟩ := it.total (a + n * (j / n)) _ hr v hv
    refine ⟨y, ⟨hy, v, hv, hv', hy'⟩, ?_⟩
    rintro z ⟨hz, w, hw, hw', hz'⟩
    rw [uv w ⟨hw, hw'⟩] at hz'
    exact uy z ⟨hz, hz'⟩
  · intro a x hx
    refine ⟨x, hx, ?_, ?_⟩
    · simpa [Boundary] using (jumps it hs hK a).zero 0 x hx
    · simpa using it.zero a x hx
  · rintro a j hj x hx y hy z hz ⟨v, hv, hv', hy'⟩ hz'
    have hq : j / n < h := div_lt_of_lt_mul (by rwa [mul_comm])
    have hr := mod_lt j hn
    have he : a + n * (j / n) + j % n = a + j := by rw [add_assoc, div_add_mod]
    have last := it.step (a + n * (j / n)) (j % n) hr v hv y hy z hz hy' (he.symm ▸ hz')
    have hj' : j + 1 = n * (j / n) + (j % n + 1) := by rw [← add_assoc, div_add_mod]
    rcases lt_or_eq_of_le (lt_iff_succ_le.mp hr) with lt | eq
    · unfold ComposeBlocks
      rw [hj', div_mul_add' _ _ lt, mod_mul_add' _ _ hn, mod_eq_self_of_lt lt]
      exact ⟨v, hv, hv', last⟩
    · rw [eq] at last
      have jump : Jump I n a (0 + j / n) v z := by simpa [Jump] using last
      have out := (jumps it hs hK a).step 0 (j / n) hq x hx v hv z hz hv' jump
      have hnext : j + 1 = n * (j / n + 1) := by rw [hj', eq, mul_add, mul_one]
      unfold ComposeBlocks
      rw [hnext, div_mul_right _ hn, mod_mul_self_right]
      exact ⟨z, hz, out, it.zero _ z hz⟩

omit [V↓[lang] ⊧* scheme] in
theorem iterGraph_definable [level.DefinableRel₃ R] (k S K h : V) (d : ℕ) :
    level.DefinableRel₄ (iterGraph R k S K h d) := by
  induction d with
  | zero => rw [iterGraph]; infer_instance
  | succ d ih =>
    rw [iterGraph]
    exact compose_definable _ _ _ _

/-- The same short power K works at every fixed standard depth d. -/
theorem short_iteration [level.DefinableRel₃ R] (r : Transition R S)
    (hh : 0 < h) (hs : Exponential k S) (hK : Exponential (k * h) K) (d : ℕ) :
    Iteration R S (h ^ (d + 1)) (iterGraph R k S K h d) := by
  induction d with
  | zero =>
    rw [iterGraph, pow_one]
    exact one_block r hs hK
  | succ d ih =>
    have := iterGraph_definable (R := R) k S K h d
    rw [iterGraph, pow_succ h (d + 1)]
    exact compose_iteration ih (pow_pos hh _) hs hK

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
