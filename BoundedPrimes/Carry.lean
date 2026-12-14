import BoundedPrimes.Column
import BoundedPrimes.Packing

/-!
Binary carry propagation for §1.1. The input A provides a small count at
each position. Only the carry is a state of the second short iteration.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def SmallColumns (A : V → V → Prop) (S : V) : Prop :=
  ∀ j, ∃! z, z < S ∧ A j z

def CarryStep (A : V → V → Prop) (S j x y : V) : Prop :=
  ∃ z < S, A j z ∧ y = (x + z) / 2

def Carry (A : V → V → Prop) (k S K h : V) (d : ℕ) (j x : V) : Prop :=
  x < S ∧ iterGraph (CarryStep A S) k S K h d 0 j 0 x

/-- Only the length b of the word needs to be within the time bound.
It can exceed the number of states. -/
structure Width (k S K h : V) (d : ℕ) (b B : V) : Prop where
  positive : 0 < h
  states : Exponential k S
  record : Exponential (k * h) K
  steps : b ≤ h ^ (d + 1)
  word : Exponential b B

variable {A : V → V → Prop} {S k K h b B j x z : V} {d : ℕ}

lemma half_lt (hx : x < S) (hz : z < S) : (x + z) / 2 < S := by
  apply div_lt_of_lt_mul
  rw [mul_two]
  exact lt_trans (add_lt_add_left hx z) (add_lt_add_right hz S)

theorem carry_transition (ha : SmallColumns A S) : Transition (CarryStep A S) S := by
  intro j x hx
  obtain ⟨z, ⟨hz, h⟩, uniq⟩ := ha j
  refine ⟨_, ⟨half_lt hx hz, z, hz, h, rfl⟩, ?_⟩
  rintro y ⟨_, w, hw, hw', rfl⟩
  rw [uniq w ⟨hw, hw'⟩]

variable [𝚺ᴬ₀.DefinableRel A]

instance carryStep_definable (S : V) : 𝚺ᴬ₀.DefinableRel₃ (CarryStep A S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CarryStep
  definability

instance carry_definable (k S K h : V) (d : ℕ) :
    𝚺ᴬ₀.DefinableRel (Carry A k S K h d) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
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

/-- The low word has the parity of the local carry plus column count. -/
def LowWord (A C : V → V → Prop) (S b l : V) : Prop :=
  ∀ j < b, ∀ x < S, C j x → ∀ z < S, A j z → digit j l = (x + z) % 2

theorem low_word_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ l < B, LowWord A (Carry A k S K h d) S b l := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun j => ∃ x < S, Carry A k S K h d j x ∧ ∃ z < S, A j z ∧ (x + z) % 2 = 1
  have hd : 𝚺ᴬ₀.DefinablePred P := by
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

/-- Full output includes the final carry above the low word. -/
def Readout (A : V → V → Prop) (k S K h : V) (d : ℕ) (b B y : V) : Prop :=
  ∃ l < B, LowWord A (Carry A k S K h d) S b l ∧
    ∃ x < S, Carry A k S K h d b x ∧ y = l + B * x

theorem readout_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ y < B * S, Readout A k S K h d b B y := by
  obtain ⟨l, hl, low⟩ := low_word_exists r ha
  obtain ⟨x, hx⟩ := (carry_total r ha le_rfl).exists
  exact ⟨_, pack_lt hl hx.1, l, hl, low, x, hx.1, hx, rfl⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
