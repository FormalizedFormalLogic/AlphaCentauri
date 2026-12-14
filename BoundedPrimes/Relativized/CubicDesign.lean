import BoundedPrimes.Relativized.Designs

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section Cubic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {x r s t u a b c d a' b' c' d' : V}

def lin (a b x : V) := a + x*b
def quad (a b c x : V) := a + x*lin b c x
def cubic (a b c d x : V) := a + x*quad b c d x

lemma factor_step {y z q : V} (lt : r < x) (h : y = z+(x-r)*q) (a : V) :
    a + x*y = (a+r*z)+(x-r)*(z+x*q) := by
  rw [h, mul_add, mul_add (x-r), ← add_assoc (a+r*z), add_assoc a (r*z),
    ← add_mul, add_tsub_self_of_le lt.le, mul_left_comm x (x-r), add_assoc]

lemma lin_factor (lt : r < x) (a b : V) :
    lin a b x = lin a b r + (x-r)*b := by
  rw [lin, lin, add_assoc, ← add_mul, add_tsub_self_of_le lt.le]

lemma quad_factor (lt : r < x) (a b c : V) :
    quad a b c x = quad a b c r + (x-r)*lin (lin b c r) c x :=
  factor_step lt (lin_factor lt b c) a

lemma cubic_factor (lt : r < x) (a b c d : V) :
    cubic a b c d x = cubic a b c d r + (x-r)*quad (quad b c d r) (lin c d r) d x :=
  factor_step lt (quad_factor lt b c d) a

lemma cancel_slope {y z y' z' : V} (lt : r < x) (atR : y = y')
    (atX : y+(x-r)*z = y'+(x-r)*z') : z = z' := by
  have ne : x-r ≠ 0 := fun h => lt.not_ge (sub_eq_zero_iff_le.mp h)
  rw [atR] at atX
  exact mul_left_cancel₀ ne (add_left_cancel atX)

lemma lin_unique (lt : r < s) (h : lin a b r = lin a' b' r)
    (k : lin a b s = lin a' b' s) : a = a' ∧ b = b' := by
  rw [lin_factor lt, lin_factor lt a' b'] at k
  have eq := cancel_slope lt h k
  rw [lin, lin, eq] at h
  exact ⟨add_right_cancel h, eq⟩

lemma quad_unique (l : r < s) (m : s < t) (h : quad a b c r = quad a' b' c' r)
    (k : quad a b c s = quad a' b' c' s) (p : quad a b c t = quad a' b' c' t) :
    a = a' ∧ b = b' ∧ c = c' := by
  rw [quad_factor l, quad_factor l a' b' c'] at k
  rw [quad_factor (l.trans m), quad_factor (l.trans m) a' b' c'] at p
  obtain ⟨eq, ec⟩ := lin_unique m (cancel_slope l h k) (cancel_slope (l.trans m) h p)
  rw [quad, quad, eq] at h
  rw [lin, lin, ec] at eq
  exact ⟨add_right_cancel h, add_right_cancel eq, ec⟩

theorem cubic_unique (l : r < s) (m : s < t) (n : t < u)
    (h : cubic a b c d r = cubic a' b' c' d' r)
    (k : cubic a b c d s = cubic a' b' c' d' s)
    (p : cubic a b c d t = cubic a' b' c' d' t)
    (q : cubic a b c d u = cubic a' b' c' d' u) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [cubic_factor l, cubic_factor l a' b' c' d'] at k
  rw [cubic_factor (l.trans m), cubic_factor (l.trans m) a' b' c' d'] at p
  have e := (l.trans m).trans n
  rw [cubic_factor e, cubic_factor e a' b' c' d'] at q
  obtain ⟨eq, ef, ed⟩ := quad_unique m n (cancel_slope l h k)
    (cancel_slope (l.trans m) h p) (cancel_slope e h q)
  rw [cubic, cubic, eq] at h
  rw [quad, quad, ef] at eq
  rw [lin, lin, ed] at ef
  exact ⟨add_right_cancel h, add_right_cancel eq, add_right_cancel ef, ed⟩

end Cubic

section FourHits

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w M u m i j : V} {a : ℕ} {R : V → V} {P : V → Prop}

lemma MaskRank.reflect (rank : MaskRank w m R) (hi : i < w) (lt : R i < R j) :
    i < j := by
  by_contra! h
  have run : Running w (fun k => digit k m) R := rank
  exact lt.not_ge (run.mono h hi.le)

theorem four_hits [Relativized.level.DefinablePred P] (room : CountRoom X a)
    (hm : Exponential w M) (short : w ≤ (log X)^a)
    (cnt : CountOf w P u) (big : 4 ≤ u) :
    ∃ r s t v, r < s ∧ s < t ∧ t < v ∧ v < w ∧ P r ∧ P s ∧ P t ∧ P v := by
  obtain ⟨m, ⟨lm, spec⟩, _⟩ := bit_comprehension (P := P) hm
  obtain ⟨F, _, _, ranks⟩ := mask_ranks room short M
  have rank := ranks _ lm
  have run : Running w (fun i => digit i m) (F m) := rank
  have eq : F m w = u := by
    apply Sums.unique _ cnt
    apply run.sums.congr
    intro i hi
    by_cases hit : P i
    · simp [truthBit, hit, (spec i hi).mpr hit]
    · have z := (le_one_iff_eq_zero_or_one.mp (digit_le_one i m)).resolve_right
        (mt (spec i hi).mp hit)
      simp [truthBit, hit, z]
  rw [← eq] at big
  have l : (2 : V)+1 < F m w := by
    apply succ_le_iff_lt.mp
    rw [add_assoc, one_add_one_eq_two, ← two_mul, two_mul_two_eq_four]
    exact big
  obtain ⟨v, hv, pv, ev⟩ := rank.surjective l
  obtain ⟨t, ht, pt, et⟩ := rank.surjective ((lt_add_one _).trans l)
  have l' := one_lt_two.trans ((lt_add_one _).trans l)
  obtain ⟨s, hs, ps, es⟩ := rank.surjective l'
  obtain ⟨r, hr, pr, er⟩ := rank.surjective (zero_lt_one.trans l')
  exact ⟨r, s, t, v, rank.reflect hr (by rw [er, es]; exact zero_lt_one),
    rank.reflect hs (by rw [es, et]; exact one_lt_two),
    rank.reflect ht (by rw [et, ev]; exact lt_add_one _), hv,
    (spec _ hr).mp pr, (spec _ hs).mp ps, (spec _ ht).mp pt, (spec _ hv).mp pv⟩

end FourHits

section IntegerDesign

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w M n B j l x : V} {a : ℕ}

noncomputable def cubicRow (B j x : V) := cubic (j%B) (j/B%B) (j/B/B%B) (j/B/B/B) x

lemma from_digits {u v : V} (lo : u%B = v%B) (hi : u/B = v/B) : u = v := by
  calc
    u = B*(u/B)+u%B := (div_add_mod _ _).symm
    _ = v := by rw [hi, lo, div_add_mod]

theorem cubic_row_unique {r s t v : V} (l₀ : r < s) (l₁ : s < t) (l₂ : t < v)
    (er : cubicRow B j r = cubicRow B l r)
    (es : cubicRow B j s = cubicRow B l s)
    (et : cubicRow B j t = cubicRow B l t)
    (ev : cubicRow B j v = cubicRow B l v) : j = l := by
  obtain ⟨e, f, g, h⟩ := cubic_unique l₀ l₁ l₂ er es et ev
  exact from_digits e (from_digits f (from_digits g h))

lemma horner_bound {b y : V} (hx : x < w) (hb : b < B) (k : ℕ)
    (hy : y < B*w^k) : b + x*y < B*w^(k+1) := by
  have one : 1 ≤ w := pos_iff_one_le.mp (lt_of_le_of_lt (Arithmetic.zero_le _) hx)
  have lim : B ≤ B*w^k := le_mul_self_of_pos_right (pow_pos (pos_iff_one_le.mpr one) k)
  rw [pow_succ, ← mul_assoc]
  apply lt_of_le_of_lt (add_le_add_right (Arithmetic.mul_le_mul_left hy.le) b)
  rw [mul_comm x]
  exact pack_lt (lt_of_lt_of_le hb lim) hx

theorem cubic_range (pos : 0 < B) (hj : j < B^4) (hx : x < w) :
    cubicRow B j x < B*w^3 := by
  have drop (u : V) (k : ℕ) (h : u < B^(k+1)) : u/B < B^k :=
    div_lt_of_lt_mul (by rwa [← pow_succ])
  have top : j/B/B/B < B*w^0 := by
    simpa using drop _ 1 (drop _ 2 (drop _ 3 hj))
  exact horner_bound hx (mod_lt j pos) 2
    (horner_bound hx (mod_lt _ pos) 1 (horner_bound hx (mod_lt _ pos) 0 top))

theorem integer_design (room : CountRoom X a) (hm : Exponential w M)
    (short : w ≤ (log X)^a) (pos : 0 < B) (cap : n ≤ B^4) :
    Design n w (w*(B*w^3)) 4 (graphSet (B*w^3) (cubicRow B)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (cubicRow B) := by
    unfold cubicRow cubic quad lin
    definability
  have := d.1
  have := d.2
  apply graph_design (fun _ hj _ hi => cubic_range pos (lt_of_lt_of_le hj cap) hi)
  intro j _ l hl
  let P := fun i => cubicRow B j i = cubicRow B l i
  have df : Relativized.level.DefinablePred P := by unfold P; definability
  obtain ⟨u, cnt, _⟩ := count_exists (P := P) room short
  refine ⟨u, lt_of_not_ge ?_, cnt⟩
  intro big
  obtain ⟨_, _, _, _, h, k, v, _, er, es, et, ev⟩ := four_hits room hm short cnt big
  exact hl.ne' (cubic_row_unique h k v er es et ev)

end IntegerDesign

section CubicSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w M n C B L U H v : V} {a : ℕ}

lemma times_le {x y u v : V} (h : x ≤ u) (k : y ≤ v) : x*y ≤ u*v :=
  (Arithmetic.mul_le_mul_right h).trans (Arithmetic.mul_le_mul_left k)

lemma cubic_radix (hu : Exponential L U) (low : H ≤ U) (cap : U ≤ 2*H)
    (hc : 1 ≤ C) (nle : n ≤ C*H) :
    ∃ v, 0 < v ∧ v^4 ≤ 2*H ∧ n ≤ (C*(2*v))^4 := by
  obtain ⟨v, ⟨_, hv⟩, _⟩ := power_initial_segment hu (div_le L 4)
  have small := (power_scale hv 4).monotone_le hu (by
    simpa only [Nat.cast_ofNat] using div_mul_le L 4)
  have large := hu.monotone_le (power_scale hv.succ 4) (by
    simpa only [Nat.cast_ofNat, mul_comm] using (lt_mul_div L zero_lt_four).le)
  refine ⟨v, hv.range_pos, small.trans cap, ?_⟩
  rw [mul_pow]
  exact nle.trans (times_le (by simpa using
    (pow_le_pow_right₀ hc (by decide : 1 ≤ 4))) (low.trans large))

lemma cubic_length (base : 2 ≤ L) (cl : C ≤ L) (width : w ≤ L^2) :
    w*(C*(2*v)*w^3) ≤ L^10*v := by
  calc
    _ ≤ L^2*(L*(L*v)*(L^2)^3) :=
      times_le width (times_le (times_le cl (times_le base le_rfl))
        (pow_le_pow_left₀ (Arithmetic.zero_le _) width 3))
    _ = _ := by
      rw [← pow_mul, show L^10 = (L^2*(L*L))*L^(2*3) by
        rw [← sq L, ← pow_add, ← pow_add]]
      ac_rfl

lemma cubic_seed (base : 2 ≤ L) (poly : L^124 ≤ 2*H)
    (width : w ≤ L^2) (cl : C ≤ L) (radix : v^4 ≤ 2*H) :
    (w*(C*(2*v)*w^3))^3 ≤ H := by
  have p : L^123 ≤ H := by
    apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
    apply le_trans (Arithmetic.mul_le_mul_right base)
    rwa [mul_comm, ← pow_succ]
  have bound : (L^10*v)^12 ≤ H^4 := calc
    _ = L^120*(v^4)^3 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ L^120*(L*H)^3 := Arithmetic.mul_le_mul_left
      (pow_le_pow_left₀ (Arithmetic.zero_le _) (radix.trans (Arithmetic.mul_le_mul_right base)) 3)
    _ = L^123*H^3 := by rw [mul_pow, ← mul_assoc, ← pow_add]
    _ ≤ H*H^3 := Arithmetic.mul_le_mul_right p
    _ = H^4 := by rw [pow_succ H 3, mul_comm]
  apply Arithmetic.sq_le_sq.mp
  apply Arithmetic.sq_le_sq.mp
  rw [← pow_four_eq_sq_sq, ← pow_four_eq_sq_sq, ← pow_mul]
  exact (pow_le_pow_left₀ (Arithmetic.zero_le _) (cubic_length base cl width) 12).trans bound

theorem second_design (room : CountRoom X a) (hm : Exponential w M)
    (short : M ≤ (log X)^a) (high : 1 < log X)
    (large : (124 : V)*(2*124+4) ≤ ceilingLog (log X))
    (base : 2 ≤ ceilingLog (log X))
    (hc : 1 ≤ C) (cl : C ≤ ceilingLog (log X))
    (width : w ≤ ceilingLog (log X)^2) (nle : n ≤ C*log X) (pos : 1 ≤ w) :
    ∃ B, 0 < B ∧ n ≤ B^4 ∧ 1 ≤ w*(B*w^3) ∧ (w*(B*w^3))^3 ≤ log X ∧
      Design n w (w*(B*w^3)) 4 (graphSet (B*w^3) (cubicRow B)) := by
  obtain ⟨U, hu, low, cap⟩ := ceiling_spec high
  have poly := (polynomial_lt_power hu 124 (by decide) (by
    simpa only [Nat.cast_ofNat] using large)).le.trans cap
  obtain ⟨v, pv, radix, bound⟩ := cubic_radix hu low cap hc nle
  have pb := mul_pos (pos_iff_one_le.mpr hc) (mul_pos zero_lt_two pv)
  have pw := pos_iff_one_le.mpr pos
  exact ⟨_, pb, bound, pos_iff_one_le.mp (mul_pos pw (mul_pos pb (pow_pos pw 3))),
    cubic_seed base poly width cl radix,
    integer_design room hm (hm.lt.le.trans short) pb bound⟩

end CubicSizes

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
