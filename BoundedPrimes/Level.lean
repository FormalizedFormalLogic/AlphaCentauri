import BoundedPrimes.PolySum

/-!
The width of a level is the leading power of two in any of its
positive node indices. At index zero use width one.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {z w B : V}

theorem level_exists (z : V) : ∃! w, Exponential (log z) w := by
  rcases (Arithmetic.zero_le z).eq_or_lt with h | h
  · rw [← h, log_zero]
    exact ⟨1, by simp, fun _ hw => Exponential.zero_uniq hw⟩
  obtain ⟨w, _, hw, _⟩ := log_pos h
  exact ⟨w, hw, fun _ hu => hu.uniq hw⟩

noncomputable def level (z : V) : V := Classical.choose! (level_exists z)

lemma level_graph (w z : V) : w = level z ↔ Exponential (log z) w :=
  Classical.choose!_eq_iff_right _

lemma level_pow (z : V) : Exponential (log z) (level z) := (level_graph _ z).mp rfl

lemma level_spec (hz : 0 < z) : level z ≤ z ∧ z < 2*level z := by
  obtain ⟨w, l, hw, h⟩ := log_pos hz
  rw [← (level_graph w z).mpr hw]
  exact ⟨l, h⟩

instance level_bounded : Bounded₁ (level : V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₁ (fun x : V => x+1) := by definability
  obtain ⟨t, ht⟩ := d.1
  refine ⟨t, ?_⟩
  intro v
  apply le_trans _ (ht v)
  change level (v 0) ≤ v 0 + 1
  rcases (Arithmetic.zero_le (v 0)).eq_or_lt with h | h
  · have l : (1 : V) = level 0 := (level_graph _ _).mpr (by simp)
    rw [← h, ← l, zero_add]
  · exact le_trans (level_spec h).1 (show v 0 ≤ v 0 + 1 from le_self_add)

instance level_definable : 𝚺ᴬ₀.DefinableFunction₁ (level : V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun w z : V => Exponential (log z) w) := by definability
  exact d.of_iff (fun _ => level_graph _ _)

lemma level_eq (hw : Pow2 w) (l : w ≤ z) (h : z < 2*w) : level z = w := by
  symm
  apply (level_graph _ _).mpr
  rw [log_eq_of_pos (lt_of_lt_of_le hw.pos l) (exponential_of_pow2 hw) l h]
  exact exponential_of_pow2 hw

lemma level_left (hz : 0 < z) : level (2*z) = 2*level z := by
  symm
  apply (level_graph _ _).mpr
  rw [log_two_mul_of_pos hz]
  exact (level_pow z).succ

lemma level_right (hz : 0 < z) : level (2*z+1) = 2*level z := by
  symm
  apply (level_graph _ _).mpr
  rw [log_two_mul_add_one_of_pos hz]
  exact (level_pow z).succ

lemma level_div (hB : Pow2 B) (hz : 0 < z) (l : z < 2*B) :
    level z * (B / level z) = B := by
  have hw := (level_pow z).range_pow2
  have ge := (level_spec hz).1
  exact mul_div_self_of_dvd.mpr
    (hw.dvd_of_le hB ((hw.le_iff_lt_two hB).mpr (lt_of_le_of_lt ge l)))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
