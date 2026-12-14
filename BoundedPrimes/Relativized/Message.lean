import BoundedPrimes.Relativized.Update

/-! The canonical missing message in §5.2. The decoder graph has three
arguments and can use the oracle. The least-number arguments use exactly
the induction scheme of the expanded theory. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {F : V → V → V → Prop} {B b : V}

/-- This search uses only bounded least-number principles in the model. -/
theorem first_gap_exists [level.DefinableRel₃ F] (h : Misses F B b) :
    ∃ c < B, ∃ i ≤ b, ∃ w < B, FirstGap F B b c i w := by
  have hd : level.DefinablePred (fun a => ∃ k ≤ b, ∃ z < B, Gap F B b a k z) := by
    unfold Gap
    definability
  obtain ⟨a, ha, hit⟩ := h
  obtain ⟨c, hc, hminc⟩ := least_number hd (x := a) hit
  have hcb : c < B := lt_of_le_of_lt (le_of_not_gt fun h => hminc a h hit) ha
  have he : level.DefinablePred (fun k => ∃ z < B, Gap F B b c k z) := by
    unfold Gap
    definability
  obtain ⟨k, hk, hit'⟩ := hc
  obtain ⟨i, hi, hmini⟩ := least_number he (x := k) hit'
  have hib : i ≤ b := le_trans (le_of_not_gt fun h => hmini k h hit') hk
  have hf : level.DefinablePred (Gap F B b c i) := by
    unfold Gap
    definability
  obtain ⟨z, hz, hit''⟩ := hi
  obtain ⟨w, hw, hminw⟩ := least_number hf (x := z) hit''
  have hwb : w < B := lt_of_le_of_lt (le_of_not_gt fun h => hminw z h hit'') hz
  exact ⟨c, hcb, i, hib, w, hwb, hw, hminc, hmini, hminw⟩


/-- The chosen message exists word by word, is unique, and cannot be decoded. -/
theorem message_missing [level.DefinableRel₃ F] (hb : 0 < b) (hB : Exponential b B)
    (hF : DecoderGraph F B b) : IsMissingTable F (Message F B b) B b := by
  obtain ⟨c, hc, i, hi, w, hw, h⟩ := first_gap_exists (graph_misses hb hB hF)
  have spec := message_iff hc hi hw h
  constructor
  · intro j hj
    by_cases hji : j = i
    · refine ⟨w, hw, (spec w j).mpr (Or.inl ⟨hji, rfl⟩), ?_⟩
      intro z hz
      exact ((spec z j).mp hz).elim (fun p => p.2) (fun p => (p.1 hji).elim)
    · obtain ⟨y, hy, hv, uniq⟩ := hF c hc j hj
      refine ⟨y, hy, (spec y j).mpr (Or.inr ⟨hji, hy, hv⟩), ?_⟩
      intro z hz
      exact ((spec z j).mp hz).elim (fun p => (hji p.1).elim)
        (fun p => uniq z p.2.1 p.2.2)
  · rintro ⟨d, hd, decode⟩
    apply h.1
    refine ⟨d, hd, decode i hi w hw ((spec w i).mpr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro k hk hki y hy hf
    exact decode k hk y hy ((spec y k).mpr (Or.inr ⟨hki, hy, hf⟩))


end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
