module

public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic

/-!
# Coded finite sets and lists

The graph of the image of a coded finite set, from which its definability follows also when the
function has parameters, a bound for the length of a coded finite set, and the length and the entries
of the concatenation `vecAppend v w` of coded lists.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a i m v w : V}

lemma length_le_iff_forall_mem_lt : ‖a‖ ≤ m ↔ ∀ x ∈ a, x < m := by
  constructor
  · exact fun h x hx ↦ (lt_length_of_mem hx).trans_le h
  · intro h
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · replace ha := pos_iff_ne_zero.mpr ha
      rw [length_of_pos ha]
      exact succ_le_iff_lt.mpr <| h _ <| log_mem_of_pos ha

@[simp, grind =]
lemma len_vecAppend (v w : V) : len (vecAppend v w) = len v + len w := by
  induction v using adjoin_ISigma1.sigma1_succ_induction with
  | hP => definability
  | nil => simp
  | adjoin x v ih => simp [ih, add_right_comm]

@[simp, grind =]
lemma nth_vecAppend_len_add (v w i : V) : (vecAppend v w).[len v + i] = w.[i] := by
  induction v using adjoin_ISigma1.sigma1_succ_induction with
  | hP => definability
  | nil => simp
  | adjoin x v ih => simp [add_right_comm, ih]

@[grind =]
lemma nth_vecAppend_of_lt (hi : i < len v) : (vecAppend v w).[i] = v.[i] := by
  revert hi
  induction v using adjoin_ISigma1.pi1_succ_induction generalizing i with
  | hP => definability
  | nil => simp
  | adjoin x v ih =>
    intro hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp
    · simpa using ih (by simpa using hi)

lemma eq_hfsImage_iff {f : V → V} [𝚺ᴬ₁-Function₁ f] {s t : V} :
    t = hfsImage f s ↔ (∀ y ∈ t, ∃ x ∈ s, y = f x) ∧ ∀ x ∈ s, f x ∈ t := by
  rw [mem_ext_iff]
  simp only [mem_hfsImage_iff]
  grind

end FFL.FirstOrder.Arithmetic
