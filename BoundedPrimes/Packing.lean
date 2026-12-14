import BoundedPrimes.Block

/-!
Packing an array when a power witness for its full width is supplied (§1.1).
In particular, this allows recovering a single word by prescribing its bits.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {k n K S j c d : V}

/-- One word may be chosen at each location by any bounded relation. -/
theorem pack_words {F : V → V → Prop} [𝚺ᴬ₀.DefinableRel F]
    (hs : Exponential k S) (hK : Exponential (k * n) K)
    (total : ∀ i < n, ∃ y < S, F i y) :
    ∃ c < K, ∀ i < n, ∀ u ≤ K, Exponential (k * i) u → F i (c / u % S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ j ≤ n, ∀ w ≤ K, Exponential (k * j) w →
      ∃ c < w, ∀ i < j, ∀ u ≤ K, Exponential (k * i) u → F i (c / u % S) from
    this n le_rfl K le_rfl hK
  intro j
  induction j using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ w _ hw
    exact ⟨0, hw.range_pos, fun i hi => False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)⟩
  case succ j ih =>
    intro hj w _ hw
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨v, hv, he⟩ := place_exists hK hj'.le
    obtain ⟨c, hc, h⟩ := ih hj'.le v hv he
    obtain ⟨y, hy, hf⟩ := total j hj'
    rw [hw.uniq (next_place he hs)]
    refine ⟨_, pack_lt hc hy, ?_⟩
    intro i hi u hu hu'
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
    · rw [slot_stable hu'.range_pos hs.range_pos
        (dvd_mul_of_dvd_left (place_dvd hs hu' he lt) y) c]
      exact h i lt u hu hu'
    · rw [hu'.uniq he, div_add_mul_self' _ _ he.range_pos,
        div_eq_zero_of_lt _ hc, zero_add, mod_eq_self_of_lt hy]
      exact hf

/-- The arithmetic recurrence for a low part of a word plus the next digit. -/
theorem mod_next_place (c : V) {u : V} (hu : 0 < u) (hs : 0 < S) :
    c % (u * S) = c % u + u * (c / u % S) := by
  have split : c = u * S * (c / u / S) + (c % u + u * (c / u % S)) := by
    calc
      c = u * (S * (c / u / S) + (c / u % S)) + (c % u) := by rw [div_add_mod, div_add_mod]
      _ = _ := by rw [mul_add, ← mul_assoc, add_assoc, add_comm (u * (c / u % S))]
  have low := pack_lt (mod_lt c hu) (mod_lt (c / u) hs)
  exact (congrArg (fun x => x % (u * S)) split).trans
    ((mod_mul_add' _ _ (mul_pos hu hs)).trans (mod_eq_self_of_lt low))

/-- Slot equality implies code equality even at nonstandard length. -/
theorem packed_ext (hs : Exponential k S) (hK : Exponential (k * n) K)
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

/-- Every bounded predicate on the positions of an available word gives one
and only one word. The exponent n is an element of the model. -/
theorem bit_comprehension {P : V → Prop} [𝚺ᴬ₀.DefinablePred P]
    (hK : Exponential n K) :
    ∃! c, c < K ∧ ∀ i < n, (digit i c = 1 ↔ P i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hK' : Exponential (1 * n) K := by simpa using hK
  let F : V → V → Prop := fun i y => y = 1 ↔ P i
  have hd : 𝚺ᴬ₀.DefinableRel F := by
    unfold F
    definability
  have total : ∀ i < n, ∃ y < 2, F i y := by
    intro i _
    by_cases h : P i
    · exact ⟨1, one_lt_two, by simp [F, h]⟩
    · exact ⟨0, by simp, by simp [F, h]⟩
  obtain ⟨c, hc, h⟩ := pack_words Exponential.exponential_one_two hK' total
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨u, hu, he⟩ := place_exists hK' hi.le
    rw [digit_eq (show Exponential i u by simpa using he)]
    exact h i hi u hu he
  rintro d ⟨hdk, hbits⟩
  apply packed_ext Exponential.exponential_one_two hK' hdk hc
  intro i hi u hu he
  have e := (hbits i hi).trans (show c / u % 2 = 1 ↔ P i from h i hi u hu he).symm
  rw [digit_eq (show Exponential i u by simpa using he)] at e
  rcases mod_two (d / u) with h₀ | h₁
  · exact h₀.trans (mod_two_not_one_iff.mp (fun h' => zero_ne_one (h₀.symm.trans (e.mpr h')))).symm
  · exact h₁.trans (e.mp h₁).symm

end FFL.FirstOrder.Arithmetic.BoundedPrimes
