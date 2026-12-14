import BoundedPrimes.Carry

/-!
Comparison of two carry computations, the main invariant of §1.1.
At position j the low j bits together with the carry represent precisely
the contribution of the first j columns. The induction compares two such
quantities for lists that differ by one extra summand.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {A D : V → V → Prop} {S k K h b B j w z x l : V} {d : ℕ}

lemma low_next (hw : Exponential j w) (l : V) :
    l % (2 * w) = l % w + w * digit j l := by
  rw [digit_eq hw, mul_comm 2 w, mod_next_place _ hw.range_pos (by simp : (0 : V) < 2)]

/-- Advancing the low part and carry adds exactly w times the column count. -/
theorem column_value_next (hw : Exponential j w) (bit : digit j l = (x + z) % 2) :
    l % (2 * w) + 2 * w * ((x + z) / 2) = l % w + w * x + w * z := by
  rw [low_next hw, bit, mul_comm 2 w, mul_assoc, add_assoc, ← mul_add,
    add_comm ((x + z) % 2), div_add_mod, mul_add, add_assoc]

variable [𝚺ᴬ₀.DefinableRel A] [𝚺ᴬ₀.DefinableRel D]

/-- Change from column counts A to D by adding the digits of v. -/
theorem readout_add (r : Width k S K h d b B)
    (ha : SmallColumns A S) (hd : SmallColumns D S)
    {v y y' : V} (hv : v < B)
    (inc : ∀ j < b, ∀ z < S, A j z → z + digit j v < S ∧ D j (z + digit j v))
    (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout D k S K h d b B y') : y' = y + v := by
  obtain ⟨l, hl, low, c, _, hc, rfl⟩ := h₁
  obtain ⟨l', hl', low', c', _, hc', rfl⟩ := h₂
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ j ≤ b, ∀ w ≤ B, Exponential j w →
      ∃ x < S, Carry A k S K h d j x ∧
        ∃ x' < S, Carry D k S K h d j x' ∧
          l' % w + w * x' = l % w + w * x + v % w by
    obtain ⟨x, _, hx, x', _, hx', eq⟩ := this b le_rfl B le_rfl r.word
    rw [(carry_total r ha le_rfl).unique hx hc, (carry_total r hd le_rfl).unique hx' hc',
      mod_eq_self_of_lt hl, mod_eq_self_of_lt hl', mod_eq_self_of_lt hv] at eq
    exact eq
  intro j
  induction j using ISigma0.succ_induction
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

lemma digit_zero (j : V) : digit j 0 = 0 := by
  unfold digit
  split
  next h =>
    obtain ⟨w, hw, he, _⟩ := h
    exact (not_lt_of_ge hw he.range_pos).elim
  next => rfl

theorem readout_unique (r : Width k S K h d b B) (ha : SmallColumns A S)
    {y y' : V} (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout A k S K h d b B y') : y = y' := by
  have inc : ∀ j < b, ∀ z < S, A j z → z + digit j 0 < S ∧ A j (z + digit j 0) := by
    intro j _ z hz hf
    simpa [digit_zero] using And.intro hz hf
  simpa using readout_add r ha ha r.word.range_pos inc h₂ h₁

theorem readout_zero (r : Width k S K h d b B) (ha : SmallColumns A S)
    (zero : ∀ j, A j 0) : Readout A k S K h d b B 0 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have always : ∀ j ≤ b, Carry A k S K h d j 0 := by
    intro j
    induction j using ISigma0.succ_induction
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

end FFL.FirstOrder.Arithmetic.BoundedPrimes
