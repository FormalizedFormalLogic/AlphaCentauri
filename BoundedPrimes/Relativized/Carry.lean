import BoundedPrimes.Relativized.Iteration
import BoundedPrimes.Relativized.Packing
import BoundedPrimes.CarryLaw

/-! Digit reconstruction and carry comparison with oracle-defined columns.
The low word is obtained by expanded bounded comprehension. Agreement is
proved by bounded induction on the bit number. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {A D : V → V → Prop} {S k K h b B j x z : V} {d : ℕ}

section

variable [level.DefinableRel A]

instance carryStep_definable (S : V) : level.DefinableRel₃ (CarryStep A S) := by
  unfold CarryStep
  definability

instance carry_definable (k S K h : V) (d : ℕ) :
    level.DefinableRel (Carry A k S K h d) := by
  have := iterGraph_definable (R := CarryStep A S) k S K h d
  unfold Carry
  definability

theorem carry_total (r : Width k S K h d b B) (ha : SmallColumns A S)
    (hj : j ≤ b) : ∃! x, Carry A k S K h d j x :=
  (short_iteration (carry_transition ha) r.positive r.states r.record d).total
    0 j (hj.trans r.steps) 0 r.states.range_pos

theorem carry_zero (r : Width k S K h d b B) (ha : SmallColumns A S) :
    Carry A k S K h d 0 0 :=
  ⟨r.states.range_pos,
    (short_iteration (carry_transition ha) r.positive r.states r.record d).zero
      0 0 r.states.range_pos⟩

theorem carry_next (r : Width k S K h d b B) (ha : SmallColumns A S)
    (hj : j < b) (hx : Carry A k S K h d j x) (hz : z < S) (hcol : A j z) :
    Carry A k S K h d (j + 1) ((x + z) / 2) := by
  have step := (short_iteration (carry_transition ha) r.positive r.states r.record d).step
    0 j (lt_of_lt_of_le hj r.steps) 0 r.states.range_pos x hx.1 _ (half_lt hx.1 hz) hx.2
  rw [zero_add] at step
  exact ⟨half_lt hx.1 hz, step ⟨z, hz, hcol, rfl⟩⟩

theorem low_word_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ l < B, LowWord A (Carry A k S K h d) S b l := by
  let P := fun j => ∃ x < S, Carry A k S K h d j x ∧ ∃ z < S, A j z ∧ (x + z) % 2 = 1
  have hd : level.DefinablePred P := by
    unfold P
    definability
  obtain ⟨l, ⟨hl, bits⟩, _⟩ := bit_comprehension (P := P) r.word
  refine ⟨l, hl, ?_⟩
  intro j hj x hx hc z hz hcol
  have he : digit j l = 1 ↔ (x + z) % 2 = 1 := by
    rw [bits j hj]
    constructor
    · rintro ⟨u, _, hu, w, hw, hw', e⟩
      rw [(carry_total r ha hj.le).unique hu hc, (ha j).unique ⟨hw, hw'⟩ ⟨hz, hcol⟩] at e
      exact e
    · exact fun e => ⟨x, hx, hc, z, hz, hcol, e⟩
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j l) with e | e
  · exact e.trans (mod_two_not_one_iff.mp (fun h => zero_ne_one (e.symm.trans (he.mpr h)))).symm
  · exact e.trans (he.mp e).symm

theorem readout_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ y < B * S, Readout A k S K h d b B y := by
  obtain ⟨l, hl, low⟩ := low_word_exists r ha
  obtain ⟨x, hx⟩ := (carry_total r ha le_rfl).exists
  exact ⟨_, pack_lt hl hx.1, l, hl, low, x, hx.1, hx, rfl⟩

end

variable [level.DefinableRel A] [level.DefinableRel D]

/-- Change from column counts A to D by adding the digits of v. -/
theorem readout_add (r : Width k S K h d b B)
    (ha : SmallColumns A S) (hd : SmallColumns D S)
    {v y y' : V} (hv : v < B)
    (inc : ∀ j < b, ∀ z < S, A j z → z + digit j v < S ∧ D j (z + digit j v))
    (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout D k S K h d b B y') : y' = y + v := by
  obtain ⟨l, hl, low, c, _, hc, rfl⟩ := h₁
  obtain ⟨l', hl', low', c', _, hc', rfl⟩ := h₂
  suffices ∀ j ≤ b, ∀ w ≤ B, Exponential j w →
      ∃ x < S, Carry A k S K h d j x ∧
        ∃ x' < S, Carry D k S K h d j x' ∧
          l' % w + w * x' = l % w + w * x + v % w by
    obtain ⟨x, _, hx, x', _, hx', eq⟩ := this b le_rfl B le_rfl r.word
    rw [(carry_total r ha le_rfl).unique hx hc, (carry_total r hd le_rfl).unique hx' hc',
      mod_eq_self_of_lt hl, mod_eq_self_of_lt hl', mod_eq_self_of_lt hv] at eq
    exact eq
  intro j
  induction j using succ_induction
  · definability
  case zero =>
    intro _ w _ hw
    exact ⟨0, r.states.range_pos, carry_zero r ha, 0, r.states.range_pos, carry_zero r hd,
      by simp [hw.zero_uniq]⟩
  case succ j ih =>
    intro hj w _ hw
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨u, ⟨hu, he⟩, _⟩ := power_initial_segment r.word hj'.le
    obtain ⟨x, hx, hcx, x', hx', hcx', eq⟩ := ih hj'.le u hu he
    obtain ⟨z, ⟨hz, hcol⟩, _⟩ := ha j
    obtain ⟨hz', hcol'⟩ := inc j hj' z hz hcol
    have step := carry_next r ha hj' hcx hz hcol
    have step' := carry_next r hd hj' hcx' hz' hcol'
    refine ⟨_, step.1, step, _, step'.1, step', ?_⟩
    rw [hw.uniq he.succ,
      column_value_next he (low' j hj' x' hx' hcx' _ hz' hcol'),
      column_value_next he (low j hj' x hx hcx _ hz hcol),
      eq, low_next he v, mul_add]
    ac_rfl

theorem readout_unique (r : Width k S K h d b B) (ha : SmallColumns A S)
    {y y' : V} (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout A k S K h d b B y') : y = y' := by
  have inc : ∀ j < b, ∀ z < S, A j z → z + digit j 0 < S ∧ A j (z + digit j 0) := by
    intro j _ z hz hf
    simpa [digit_zero] using And.intro hz hf
  simpa using readout_add r ha ha r.word.range_pos inc h₂ h₁

theorem readout_zero (r : Width k S K h d b B) (ha : SmallColumns A S)
    (zero : ∀ j, A j 0) : Readout A k S K h d b B 0 := by
  have always : ∀ j ≤ b, Carry A k S K h d j 0 := by
    intro j
    induction j using succ_induction
    · definability
    case zero => exact fun _ => carry_zero r ha
    case succ j ih =>
      intro h
      have lt := succ_le_iff_lt.mp h
      simpa using carry_next r ha lt (ih lt.le) r.states.range_pos (zero j)
  refine ⟨0, r.word.range_pos, ?_, 0, r.states.range_pos, always b le_rfl, by simp⟩
  intro j hj x _ hcx z hz hcol
  rw [(carry_total r ha hj.le).unique hcx (always j hj.le),
    (ha j).unique ⟨hz, hcol⟩ ⟨r.states.range_pos, zero j⟩]
  simp [digit_zero]

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
