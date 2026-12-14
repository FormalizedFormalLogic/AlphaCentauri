import BoundedPrimes.Schema

/-!
The choice of message in §6.3. We minimize successively over the three
coordinates. No code for the whole table, or for a search history, is needed.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {F : V → V → V → Prop} {B b c i w : V}

/-- A gap in the possible edits. The bounds on c, i, w are imposed separately. -/
def Gap (F : V → V → V → Prop) (B b c i w : V) : Prop :=
  ¬∃ d < B, F w d i ∧ ∀ k ≤ b, k ≠ i → ∀ y < B, F y c k → F y d k

/-- Among valid triples this picks the first one in lexicographic order. -/
def FirstGap (F : V → V → V → Prop) (B b c i w : V) : Prop :=
  Gap F B b c i w ∧
  (∀ a < c, ¬∃ k ≤ b, ∃ z < B, Gap F B b a k z) ∧
  (∀ k < i, ¬∃ z < B, Gap F B b c k z) ∧
  ∀ z < w, ¬Gap F B b c i z

/-- This search uses only bounded least-number principles in the model. -/
theorem first_gap_exists [𝚺ᴬ₀.DefinableRel₃ F] (h : Misses F B b) :
    ∃ c < B, ∃ i ≤ b, ∃ w < B, FirstGap F B b c i w := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hd : 𝚺ᴬ₀.DefinablePred (fun a => ∃ k ≤ b, ∃ z < B, Gap F B b a k z) := by
    unfold Gap
    definability
  obtain ⟨a, ha, hit⟩ := h
  obtain ⟨c, hc, hminc⟩ := ISigma0.least_number hd (x := a) hit
  have hcb : c < B := lt_of_le_of_lt (le_of_not_gt fun h => hminc a h hit) ha
  have he : 𝚺ᴬ₀.DefinablePred (fun k => ∃ z < B, Gap F B b c k z) := by
    unfold Gap
    definability
  obtain ⟨k, hk, hit'⟩ := hc
  obtain ⟨i, hi, hmini⟩ := ISigma0.least_number he (x := k) hit'
  have hib : i ≤ b := le_trans (le_of_not_gt fun h => hmini k h hit') hk
  have hf : 𝚺ᴬ₀.DefinablePred (Gap F B b c i) := by
    unfold Gap
    definability
  obtain ⟨z, hz, hit''⟩ := hi
  obtain ⟨w, hw, hminw⟩ := ISigma0.least_number hf (x := z) hit''
  have hwb : w < B := lt_of_le_of_lt (le_of_not_gt fun h => hminw z h hit'') hz
  exact ⟨c, hcb, i, hib, w, hwb, hw, hminc, hmini, hminw⟩

theorem first_gap_unique {a k z : V}
    (hi : i ≤ b) (hw : w < B) (h : FirstGap F B b c i w)
    (hk : k ≤ b) (hz : z < B) (h' : FirstGap F B b a k z) :
    c = a ∧ i = k ∧ w = z := by
  have e : c = a := le_antisymm
    (le_of_not_gt fun lt => h.2.1 a lt ⟨k, hk, z, hz, h'.1⟩)
    (le_of_not_gt fun lt => h'.2.1 c lt ⟨i, hi, w, hw, h.1⟩)
  subst a
  have e : i = k := le_antisymm
    (le_of_not_gt fun lt => h.2.2.1 k lt ⟨z, hz, h'.1⟩)
    (le_of_not_gt fun lt => h'.2.2.1 i lt ⟨w, hw, h.1⟩)
  subst k
  exact ⟨rfl, rfl, le_antisymm
    (le_of_not_gt fun lt => h.2.2.2 z lt h'.1)
    (le_of_not_gt fun lt => h'.2.2.2 w lt h.1)⟩

/-- The output relation for (11). Restricting unchanged entries to [B]
allows the input graph to be unconstrained for out-of-range arguments. -/
def Message (F : V → V → V → Prop) (B b y j : V) : Prop :=
  ∃ c < B, ∃ i ≤ b, ∃ w < B, FirstGap F B b c i w ∧
    ((j = i ∧ y = w) ∨ (j ≠ i ∧ y < B ∧ F y c j))

lemma message_iff (hc : c < B) (hi : i ≤ b) (hw : w < B)
    (h : FirstGap F B b c i w) (y j : V) :
    Message F B b y j ↔ (j = i ∧ y = w) ∨ (j ≠ i ∧ y < B ∧ F y c j) := by
  constructor
  · rintro ⟨a, _, k, hk, z, hz, h', e⟩
    obtain ⟨rfl, rfl, rfl⟩ := first_gap_unique hi hw h hk hz h'
    exact e
  · exact fun e => ⟨c, hc, i, hi, w, hw, h, e⟩

def IsMissingTable (F : V → V → V → Prop) (M : V → V → Prop) (B b : V) : Prop :=
  (∀ j ≤ b, ∃ y < B, M y j ∧ ∀ z, M z j → z = y) ∧
  ¬∃ d < B, ∀ j ≤ b, ∀ y < B, M y j → F y d j

/-- The chosen message exists word by word, is unique, and cannot be decoded. -/
theorem message_missing [𝚺ᴬ₀.DefinableRel₃ F] (hb : 0 < b) (hB : Exponential b B)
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

end FFL.FirstOrder.Arithmetic.BoundedPrimes
