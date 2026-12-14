import BoundedPrimes.Target

/-!
The transcript construction in §4. Heights and times live in the model.
The row decoder and the path are bounded definable functions with parameters.
The hypothesis is the update closure to be contradicted later.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- Every single entry can be changed while preserving the other entries up to b. -/
def Updates (D : V → V → V) (B b : V) : Prop :=
  ∀ c < B, ∀ i ≤ b, ∀ w < B, ∃ d < B,
    D d i = w ∧ ∀ j ≤ b, j ≠ i → D d j = D c j

/-- A row that records the states along the first j moves. -/
def Trace (D : V → V → V) (path : V → V) (u j c : V) : Prop :=
  D c 0 = u ∧ ∀ t < j, D c (t + 1) = D (D c t) (path t)

variable {D : V → V → V} [Bounded₂ D] [𝚺ᴬ₀.DefinableFunction₂ D]
variable {path : V → V}
variable {B b u j : V}

/-- The update hypothesis itself supplies the code. No long sequence type is used. -/
theorem trace_exists [Bounded₁ path] [𝚺ᴬ₀.DefinableFunction₁ path]
    (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B)
    (pathBound : ∀ t < b, path t ≤ b) (hu : u < B) (hj : j ≤ b) :
    ∃ c < B, Trace D path u j c := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hj
  induction j using ISigma0.succ_induction
  · unfold Trace
    definability
  case zero =>
    intro _
    obtain ⟨c, hc, hstart, _⟩ := upd u hu 0 (Arithmetic.zero_le _) u hu
    exact ⟨c, hc, hstart, fun t ht => False.elim ((not_lt_of_ge (Arithmetic.zero_le t)) ht)⟩
  case succ j ih =>
    intro hj
    have hjb : j < b := succ_le_iff_lt.mp hj
    obtain ⟨c, hc, hstart, hstep⟩ := ih hjb.le
    have hw := rangeD (D c j) (rangeD c hc j hjb.le) (path j) (pathBound j hjb)
    obtain ⟨d, hd, hnew, keep⟩ := upd c hc (j + 1) hj _ hw
    have same : ∀ i ≤ j, D d i = D c i := by
      intro i hi
      exact keep i (hi.trans hjb.le) (le_iff_lt_succ.mp hi).ne
    refine ⟨d, hd, (same 0 (Arithmetic.zero_le _)).trans hstart, ?_⟩
    intro t ht
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with hlt | rfl
    · rw [same (t + 1) (lt_iff_succ_le.mp hlt), same t hlt.le, hstep t hlt]
    · rw [same t le_rfl, hnew]

/-- Although row codes can differ, the two runs agree at every time through j. -/
theorem trace_agrees {c d : V} (hc : Trace D path u j c) (hd : Trace D path u j d)
    (i : V) (hi : i ≤ j) : D c i = D d i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => hc.1.trans hd.1.symm
  case succ i ih =>
    intro h
    have hij := succ_le_iff_lt.mp h
    rw [hc.2 i hij, hd.2 i hij, ih hij.le]

/-- Splitting off one move compares two traces. A shifted row need not be a row. -/
theorem trace_shift {c d : V} {tail : V → V}
    (shift : ∀ t < j, path (t + 1) = tail t)
    (hc : Trace D path u (j + 1) c) (hd : Trace D tail (D u (path 0)) j d)
    (i : V) (hi : i ≤ j) : D c (i + 1) = D d i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    rw [hc.2 0 (le_iff_lt_succ.mp (Arithmetic.zero_le j)), hc.1, hd.1]
  case succ i ih =>
    intro h
    have hij := succ_le_iff_lt.mp h
    rw [hc.2 (i + 1) (le_iff_lt_succ.mp h), hd.2 i hij, shift i hij, ih hij.le]

omit [Bounded₂ D] [𝚺ᴬ₀.DefinableFunction₂ D] in
/-- Two updates encode a pair of prospective child roots in one row. -/
theorem pair_of_updates (upd : Updates D B b) (hb : 1 ≤ b) {v : V}
    (hu : u < B) (hv : v < B) : ∃ c < B, D c 0 = u ∧ D c 1 = v := by
  obtain ⟨c, hc, hstart, _⟩ := upd u hu 0 (Arithmetic.zero_le b) u hu
  obtain ⟨d, hd, hnext, keep⟩ := upd c hc 1 hb v hv
  exact ⟨d, hd, (keep 0 (Arithmetic.zero_le b) zero_ne_one).trans hstart, hnext⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
