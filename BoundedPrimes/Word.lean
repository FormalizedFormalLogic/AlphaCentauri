import BoundedPrimes.Packing

/-!
Access a word in a packed array. Shift by i bits by seeking 2^i only
up to the input. If there is no such power, the result is zero.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {k Q n K i j z y u : V}

def ShiftValue (z i y : V) : Prop :=
  (∃ u ≤ z, Exponential i u ∧ y = z/u) ∨ ((¬∃ u ≤ z, Exponential i u) ∧ y = 0)

lemma shift_total (z i : V) : ∃! y, ShiftValue z i y := by
  by_cases h : ∃ u ≤ z, Exponential i u
  · obtain ⟨v, l, hv⟩ := h
    refine ⟨z/v, .inl ⟨v, l, hv, rfl⟩, ?_⟩
    rintro y (⟨u, _, hu, rfl⟩ | ⟨ne, _⟩)
    · rw [hu.uniq hv]
    · exact (ne ⟨v, l, hv⟩).elim
  · refine ⟨0, .inr ⟨h, rfl⟩, ?_⟩
    rintro y (⟨u, l, he, _⟩ | ⟨_, eq⟩)
    · exact (h ⟨u, l, he⟩).elim
    · exact eq

noncomputable def dropBits (z i : V) := Classical.choose! (shift_total z i)

lemma drop_graph (z i y : V) : y = dropBits z i ↔ ShiftValue z i y :=
  Classical.choose!_eq_iff_right _

instance drop_definable : 𝚺ᴬ₀.DefinableFunction₂ (dropBits : V → V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel₃ (fun y z i : V => ShiftValue z i y) := by
    unfold ShiftValue
    definability
  exact d.of_iff (fun _ => drop_graph _ _ _)

instance drop_bounded : Bounded₂ (dropBits : V → V → V) := by
  refine ⟨#0, ?_⟩
  intro v
  have h := (drop_graph (v 0) (v 1) _).mp rfl
  rcases h with ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> simp [eq]

theorem drop_eq (he : Exponential i u) (z : V) : dropBits z i = z/u := by
  symm
  apply (drop_graph _ _ _).mpr
  rcases le_or_gt u z with l | lt
  · exact .inl ⟨_, l, he, rfl⟩
  · exact .inr ⟨fun ⟨v, h, hv⟩ => lt.not_ge (by rwa [he.uniq hv]), div_eq_zero_of_lt _ lt⟩

noncomputable def slot (k Q z i : V) : V := dropBits z (k*i) % Q

theorem slot_defined (k Q : V) : DefinableBoundedFunction₂ (slot k Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold slot
  definability

instance slot_definable (k Q : V) : 𝚺ᴬ₀.DefinableFunction₂ (slot k Q) := (slot_defined k Q).2
instance slot_bounded (k Q : V) : Bounded₂ (slot k Q) := (slot_defined k Q).1

lemma slot_lt (hQ : Exponential k Q) (z i : V) : slot k Q z i < Q :=
  mod_lt _ hQ.range_pos

lemma slot_eq (hu : Exponential (k*i) u) (Q z : V) : slot k Q z i = z/u % Q := by
  rw [slot, drop_eq hu]

theorem slot_ext (hQ : Exponential k Q) (hK : Exponential (k*n) K)
    (hz : z < K) (hy : y < K) (same : ∀ i < n, slot k Q z i = slot k Q y i) : z = y := by
  apply packed_ext hQ hK hz hy
  intro i hi u _ hu
  rw [← slot_eq hu, ← slot_eq hu, same i hi]

theorem slot_pack {F : V → V → Prop} [𝚺ᴬ₀.DefinableRel F]
    (hQ : Exponential k Q) (hK : Exponential (k*n) K)
    (total : ∀ i < n, ∃ y < Q, F i y) :
    ∃ z < K, ∀ i < n, F i (slot k Q z i) := by
  obtain ⟨z, hz, h⟩ := pack_words hQ hK total
  refine ⟨z, hz, ?_⟩
  intro i hi
  obtain ⟨u, hu, he⟩ := place_exists hK hi.le
  rw [slot_eq he]
  exact h i hi u hu he

theorem slot_append (hQ : Exponential k Q) (hK : Exponential (k*n) K)
    (hz : z < K) (hy : y < Q) :
    z + K*y < K*Q ∧ slot k Q (z+K*y) n = y ∧
      ∀ i < n, slot k Q (z+K*y) i = slot k Q z i := by
  refine ⟨pack_lt hz hy, ?_, ?_⟩
  · rw [slot_eq hK, div_add_mul_self' _ _ hK.range_pos, div_eq_zero_of_lt _ hz,
      zero_add, mod_eq_self_of_lt hy]
  · intro i hi
    obtain ⟨u, _, he⟩ := place_exists hK hi.le
    rw [slot_eq he, slot_eq he, slot_stable he.range_pos hQ.range_pos
      (dvd_mul_of_dvd_left (place_dvd hQ he hK hi) y) z]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
