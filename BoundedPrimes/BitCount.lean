import BoundedPrimes.Iteration

/-!
Short indicator counts in §1.1. The machine is defined on the entire
state space. Below the specified length the upper endpoint is never hit.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def CountStep (P : V → Prop) (S t x y : V) : Prop :=
  (P t ∧ x + 1 < S ∧ y = x + 1) ∨ (¬(P t ∧ x + 1 < S) ∧ y = x)

variable {P : V → Prop} {S k K h N n x : V} {d : ℕ}

instance countStep_definable [𝚺ᴬ₀.DefinablePred P] (S : V) :
    𝚺ᴬ₀.DefinableRel₃ (CountStep P S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CountStep
  definability

theorem count_transition (P : V → Prop) (S : V) : Transition (CountStep P S) S := by
  intro t x hx
  by_cases hit : P t ∧ x + 1 < S
  · exact ⟨x + 1, ⟨hit.2, Or.inl ⟨hit.1, hit.2, rfl⟩⟩,
      fun _ hy => hy.2.elim (fun h => h.2.2) (fun h => (h.1 hit).elim)⟩
  · exact ⟨x, ⟨hx, Or.inr ⟨hit, rfl⟩⟩,
      fun _ hy => hy.2.elim (fun h => (hit ⟨h.1, h.2.1⟩).elim) (fun h => h.2)⟩

/-- All iterates start at time zero with state zero. -/
def BitCount (P : V → Prop) (k S K h : V) (d : ℕ) (n y : V) : Prop :=
  y < S ∧ iterGraph (CountStep P S) k S K h d 0 n 0 y

instance bitCount_definable [𝚺ᴬ₀.DefinablePred P] (k S K h : V) (d : ℕ) :
    𝚺ᴬ₀.DefinableRel (BitCount P k S K h d) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := iterGraph_definable (R := CountStep P S) k S K h d
  unfold BitCount
  definability

/-- The state capacity and the short power suffice for n through N. -/
structure Short (k S K h : V) (d : ℕ) (N : V) : Prop where
  positive : 0 < h
  states : Exponential k S
  record : Exponential (k * h) K
  steps : N ≤ h ^ (d + 1)
  room : N < S

variable [𝚺ᴬ₀.DefinablePred P]

theorem count_total (s : Short k S K h d N) (hn : n ≤ N) :
    ∃! y, BitCount P k S K h d n y :=
  (short_iteration (count_transition P S) s.positive s.states s.record d).total
    0 n (hn.trans s.steps) 0 s.states.range_pos

theorem count_zero (s : Short k S K h d N) : BitCount P k S K h d 0 0 :=
  ⟨s.states.range_pos,
    (short_iteration (count_transition P S) s.positive s.states s.record d).zero
      0 0 s.states.range_pos⟩

lemma count_next (s : Short k S K h d N) (hn : n < N)
    (hx : BitCount P k S K h d n x) (hxn : x ≤ n) :
    (P n → BitCount P k S K h d (n + 1) (x + 1)) ∧
    (¬P n → BitCount P k S K h d (n + 1) x) := by
  have ht := lt_of_lt_of_le hn s.steps
  have room := lt_of_le_of_lt (lt_iff_succ_le.mp (lt_of_le_of_lt hxn hn)) s.room
  have step := (short_iteration (count_transition P S) s.positive s.states s.record d).step
    0 n ht 0 s.states.range_pos x hx.1
  rw [zero_add] at step
  exact ⟨fun p => ⟨room, step _ room hx.2 (Or.inl ⟨p, room, rfl⟩)⟩,
    fun p => ⟨hx.1, step _ hx.1 hx.2 (Or.inr ⟨fun h => p h.1, rfl⟩)⟩⟩

theorem count_bound (s : Short k S K h d N) (hn : n ≤ N)
    (hx : BitCount P k S K h d n x) : x ≤ n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∃ y ≤ n, BitCount P k S K h d n y by
    obtain ⟨y, hy, hit⟩ := this
    exact ((count_total s hn).unique hx hit).le.trans hy
  clear hx
  revert hn
  induction n using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => ⟨0, le_rfl, count_zero s⟩
  case succ n ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨y, hy, hit⟩ := ih lt.le
    have e := count_next s lt hit hy
    by_cases p : P n
    · exact ⟨y + 1, add_le_add_left hy _, e.1 p⟩
    · exact ⟨y, hy.trans (lt_add_one n).le, e.2 p⟩

theorem count_recurrence (s : Short k S K h d N) (hn : n < N)
    (hx : BitCount P k S K h d n x) :
    (P n → BitCount P k S K h d (n + 1) (x + 1)) ∧
    (¬P n → BitCount P k S K h d (n + 1) x) :=
  count_next s hn hx (count_bound s hn.le hx)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
