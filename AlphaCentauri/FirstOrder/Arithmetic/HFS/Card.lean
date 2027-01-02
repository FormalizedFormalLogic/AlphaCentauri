module

public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic

/-!
# The number of elements of a coded set

How `card` behaves under the operations on coded sets, and the pigeonhole principle for coded sets.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m n s t x z : V}

lemma cardBelow_eq_card (h : ∀ i ∈ s, i < n) : cardBelow s n = card s := by
  have key (k m : V) (hm : ∀ i ∈ s, i < m) : cardBelow s (m + k) = cardBelow s m := by
    induction k using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ k ih =>
      have hk : m + k ∉ s := fun hk ↦ not_lt.mpr le_self_add (hm _ hk)
      simp [← add_assoc, cardBelow_succ, hk, ih]
  rcases le_total n s with hn | hn
  · obtain ⟨k, hk⟩ := exists_add_of_le hn
    rw [card, congrArg (cardBelow s) hk, key k n h]
  · obtain ⟨k, rfl⟩ := exists_add_of_le hn
    exact key k s fun _ ↦ lt_of_mem

lemma cardBelow_insert_of_le (h : n ≤ x) : cardBelow (insert x s) n = cardBelow s n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    have hx : n < x := lt_iff_succ_le.mpr h
    by_cases hn : n ∈ s <;> simp [cardBelow_succ, ih hx.le, hx.ne, hn]

lemma cardBelow_insert_of_lt (hx : x ∉ s) (h : x < n) :
    cardBelow (insert x s) n = cardBelow s n + 1 := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp at h
  case succ n ih =>
    rcases (lt_succ_iff_le.mp h).eq_or_lt with rfl | h
    · simp [cardBelow_succ, hx, cardBelow_insert_of_le]
    · by_cases hn : n ∈ s <;> simp [cardBelow_succ, ih h, h.ne', hn]

lemma card_insert (hx : x ∉ s) : card (insert x s) = card s + 1 := by
  rw [card, cardBelow_insert_of_lt hx (lt_of_mem (by simp)), cardBelow_eq_card]
  intro i hi
  exact lt_of_mem (by simp [hi])

lemma card_insert_le (x s : V) : card (insert x s) ≤ card s + 1 := by
  by_cases hx : x ∈ s
  · simp [insert_eq_self_of_mem hx]
  · exact (card_insert hx).le

lemma card_bitRemove_add_one (hx : x ∈ s) : card (bitRemove x s) + 1 = card s := by
  rw [← card_insert (not_mem_bitRemove_self x s), insert_remove hx]

@[simp]
lemma card_under (n : V) : card (under n) = n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => rw [under_succ, card_insert (by simp), ih]

lemma card_le_card (h : s ⊆ t) : card s ≤ card t := by
  have key (n : V) : cardBelow s n ≤ cardBelow t n := by
    induction n using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ n ih =>
      rw [cardBelow_succ, cardBelow_succ]
      split_ifs with hs ht
      · simpa using ih
      · exact absurd (h hs) ht
      · exact le_trans ih le_self_add
      · exact ih
  rw [← cardBelow_eq_card (s := s) (n := t) fun i hi ↦ lt_of_mem (h hi)]
  exact key t

lemma card_union_le (s t : V) : card (s ∪ t) ≤ card s + card t := by
  induction s using insert_induction_sigmaOne
  · definability
  case hempty => simp
  case hinsert a s ha ih =>
    have h₁ : insert a s ∪ t = insert a (s ∪ t) := mem_ext <| by simp [or_assoc]
    calc
      card (insert a s ∪ t) ≤ card (s ∪ t) + 1 := h₁ ▸ card_insert_le a (s ∪ t)
      _ ≤ card s + card t + 1 := by simpa using ih
      _ = card (insert a s) + card t := by rw [card_insert ha, add_right_comm]

lemma exists_subset_card_eq (h : n ≤ card s) : ∃ t ⊆ s, card t = n := by
  suffices ∃ t ≤ s, t ⊆ s ∧ card t = n by
    obtain ⟨t, -, ht⟩ := this
    exact ⟨t, ht⟩
  induction s using insert_induction_sigmaOne
  · definability
  case hempty => exact ⟨∅, by simp, by simp, by simpa [eq_comm] using h⟩
  case hinsert a s ha ih =>
    rcases h.eq_or_lt with rfl | h
    · exact ⟨insert a s, by simp⟩
    · obtain ⟨t, -, hts, ht⟩ := ih <| lt_succ_iff_le.mp <| card_insert ha ▸ h
      have h₁ : t ⊆ insert a s := subset_trans hts (by simp)
      exact ⟨t, le_of_subset h₁, h₁, ht⟩

/-- The pigeonhole principle: if `f` relates every element of `s` to a number below `z`, and
`z * m < card s`, then more than `m` elements of `s` are related to the same number. -/
lemma exists_lt_card_of_mul_lt_card {f : V} (hf : ∀ b ∈ s, ∃ c < z, ⟪b, c⟫ ∈ f)
    (h : z * m < card s) : ∃ c < z, ∃ t ⊆ s, m < card t ∧ ∀ b ∈ t, ⟪b, c⟫ ∈ f := by
  suffices ∀ s, (∀ b ∈ s, ∃ c < z, ⟪b, c⟫ ∈ f) → z * m < card s →
      ∃ c < z, ∃ t ≤ s, t ⊆ s ∧ m < card t ∧ ∀ b ∈ t, ⟪b, c⟫ ∈ f by
    obtain ⟨c, hc, t, -, ht⟩ := this s hf h
    exact ⟨c, hc, t, ht⟩
  clear hf h
  induction z using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro s hs h
    obtain ⟨b, hb⟩ : ∃ b, b ∈ s := nonempty_iff.mp <| by
      rintro rfl
      simp at h
    simpa using hs b hb
  case succ z ih =>
    intro s hs h
    obtain ⟨t, ht⟩ := (finite_comprehension₁! (Γ := 𝚺) (P := fun b ↦ b ∈ s ∧ ⟪b, z⟫ ∈ f)
      (by definability) ⟨s, fun _ hb ↦ lt_of_mem hb.1⟩).exists
    obtain ⟨r, hr⟩ := (finite_comprehension₁! (Γ := 𝚺) (P := fun b ↦ b ∈ s ∧ ⟪b, z⟫ ∉ f)
      (by definability) ⟨s, fun _ hb ↦ lt_of_mem hb.1⟩).exists
    have hts : t ⊆ s := fun b hb ↦ ((ht b).mp hb).1
    have hrs : r ⊆ s := fun b hb ↦ ((hr b).mp hb).1
    by_cases hm : m < card t
    · exact ⟨z, by simp, t, le_of_subset hts, hts, hm, fun b hb ↦ ((ht b).mp hb).2⟩
    · have h₁ : s = r ∪ t := mem_ext <| by grind [mem_cup_iff]
      have h₂ : z * m < card r := by
        apply lt_of_add_lt_add_right (a := m)
        calc
          z * m + m = (z + 1) * m := by grind
          _ < card (r ∪ t) := h₁ ▸ h
          _ ≤ card r + card t := card_union_le r t
          _ ≤ card r + m := by simpa using hm
      have h₃ : ∀ b ∈ r, ∃ c < z, ⟪b, c⟫ ∈ f := by
        intro b hb
        obtain ⟨hbs, hbz⟩ := (hr b).mp hb
        obtain ⟨c, hc, hbc⟩ := hs b hbs
        exact ⟨c, (lt_succ_iff_le.mp hc).lt_of_ne fun h ↦ hbz (h ▸ hbc), hbc⟩
      obtain ⟨c, hc, q, -, hqr, hq⟩ := ih r h₃ h₂
      have hqs : q ⊆ s := subset_trans hqr hrs
      exact ⟨c, lt_trans hc (by simp), q, le_of_subset hqs, hqs, hq⟩

end FFL.FirstOrder.Arithmetic
