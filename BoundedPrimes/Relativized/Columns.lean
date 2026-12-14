import BoundedPrimes.Relativized.Iteration
import BoundedPrimes.Column

/-! Exact indicator counts and the addition of a single summand to the
column counts in §2.1. All prefix lengths belong to the expanded model. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

section

variable {P : V → Prop} {S k K h N n x : V} {d : ℕ}

instance countStep_definable [level.DefinablePred P] (S : V) :
    level.DefinableRel₃ (CountStep P S) := by
  unfold CountStep
  definability

instance bitCount_definable [level.DefinablePred P] (k S K h : V) (d : ℕ) :
    level.DefinableRel (BitCount P k S K h d) := by
  have := iterGraph_definable (R := CountStep P S) k S K h d
  unfold BitCount
  definability

variable [level.DefinablePred P]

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
  suffices ∃ y ≤ n, BitCount P k S K h d n y by
    obtain ⟨y, hy, hit⟩ := this
    exact ((count_total s hn).unique hx hit).le.trans hy
  clear hx
  revert hn
  induction n using succ_induction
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

end

variable {F : V → V → Prop} {k S K h B N j m x y : V} {d : ℕ}

instance onBit_definable [level.DefinableRel F] (B j : V) :
    level.DefinablePred (OnBit F B j) := by
  unfold OnBit
  definability

theorem column_total [level.DefinableRel F] (s : Short k S K h d N)
    (hm : m ≤ N) (j : V) : ∃! y, Column F k S K h B d j m y :=
  count_total s hm

theorem column_next [level.DefinableRel F] (s : Short k S K h d N)
    (rows : Entries F N B) (hm : m < N) (hx : x < B) (hf : F m x)
    (hy : Column F k S K h B d j m y) :
    Column F k S K h B d j (m + 1) (y + digit j x) := by
  have next := count_recurrence s hm hy
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j x) with e | e
  · have off : ¬ OnBit F B j m := by
      rintro ⟨v, hv, hfv, he⟩
      rw [(rows m hm).unique ⟨hv, hfv⟩ ⟨hx, hf⟩, e] at he
      exact zero_ne_one he
    rw [e, add_zero]
    exact next.2 off
  · rw [e]
    exact next.1 ⟨x, hx, hf, e⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
