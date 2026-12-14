import BoundedPrimes.Paths
import BoundedPrimes.Transcript

/-!
The missed-update lemma (5). Use the quotient x / w as the prefix above the
last j bits, with w = 2^j. Leaves can be specified by any total bounded
relation. For the diagonal we only ask to differ from the diagonal output.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {D : V → V → V} [Bounded₂ D] [𝚺ᴬ₀.DefinableFunction₂ D]
variable {B b j w : V}

/-- Every path has a row recording its entire evaluation. -/
theorem path_trace (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) (hb : 1 ≤ b)
    {u : V} (hu : u < B) (hj : j ≤ b) (x : V) :
    ∃ c < B, Trace D (path j x) u j c :=
  trace_exists upd rangeD (fun t _ => (digit_le_one (j - (t + 1)) x).trans hb) hu hj

/-- All traces from u satisfy the leaf condition on the block with prefix p. -/
def Represents (D : V → V → V) (R : V → V → Prop) (B j w p u : V) : Prop :=
  ∀ x < B, x / w = p → ∀ c < B, Trace D (path j x) u j c → R x (D c j)

/-- Division by a doubled width and the first path digit determine the child. -/
theorem child_prefix (hw : Exponential j w) (x : V) :
    x / w = 2 * (x / (2 * w)) + path (j + 1) x 0 := by
  rw [path_head hw, mul_comm 2 w, Arithmetic.div_mul]
  exact (div_add_mod (x / w) 2).symm

variable {R : V → V → Prop}

/- Only the prefix quantifier needs a bound in the induction. Outside that
bound no word has the specified prefix. -/
omit [Bounded₂ D] [𝚺ᴬ₀.DefinableFunction₂ D] in
lemma extend_prefix (hB : 0 < B)
    (h : ∀ p < B, ∃ u < B, Represents D R B j w p u) (p : V) :
    ∃ u < B, Represents D R B j w p u := by
  by_cases hp : p < B
  · exact h p hp
  refine ⟨0, hB, ?_⟩
  intro x hx he
  exact False.elim (hp (he ▸ lt_of_le_of_lt (div_le x w) hx : p < B))

/-- The nonstandard induction step combines two roots by two updates. -/
lemma prefix_step (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) (hb : 1 ≤ b)
    (hB : 0 < B) (hj : j ≤ b) (hw : Exponential j w)
    (ih : ∀ p < B, ∃ u < B, Represents D R B j w p u) (p : V) :
    ∃ u < B, Represents D R B (j + 1) (2 * w) p u := by
  obtain ⟨l, hl, left⟩ := extend_prefix hB ih (2 * p)
  obtain ⟨r, hr, right⟩ := extend_prefix hB ih (2 * p + 1)
  obtain ⟨u, hu, h0, h1⟩ := pair_of_updates upd hb hl hr
  refine ⟨u, hu, ?_⟩
  intro x hx hp c hc tr
  have headBound : path (j + 1) x 0 ≤ 1 := digit_le_one _ _
  have hv := rangeD u hu _ (headBound.trans hb)
  obtain ⟨d, hd, rest⟩ := path_trace upd rangeD hb hv hj x
  rw [trace_shift (fun t _ => path_shift j x t) tr rest j le_rfl]
  have hq := child_prefix hw x
  rw [hp] at hq
  rcases le_one_iff_eq_zero_or_one.mp headBound with h | h
  · rw [h, add_zero] at hq
    rw [h, h0] at rest
    exact left x hx hq d hd rest
  · rw [h] at hq
    rw [h, h1] at rest
    exact right x hx hq d hd rest

/-- Bounded prefix induction. Both height and prefix can be nonstandard. -/
theorem represent_prefix [𝚺ᴬ₀.DefinableRel R] (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) (hb : 1 ≤ b)
    (hB : Exponential b B) (total : ∀ x < B, ∃ y < B, R x y)
    (hj : j ≤ b) :
    ∀ w ≤ B, Exponential j w → ∀ p < B, ∃ u < B, Represents D R B j w p u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hj
  induction j using ISigma0.succ_induction
  · unfold Represents Trace path
    definability
  case zero =>
    intro _ w _ hw p hp
    obtain ⟨u, hu, hR⟩ := total p hp
    refine ⟨u, hu, ?_⟩
    intro x _ he c _ tr
    rw [hw.zero_uniq, div_one] at he
    rw [tr.1, he]
    exact hR
  case succ j ih =>
    intro hj w _ hw p _
    obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp hw
    have hj' := (succ_le_iff_lt.mp hj).le
    exact prefix_step upd rangeD hb hB.range_pos hj' hv (ih hj' v (hv.monotone_le hB hj') hv) p

/-- A table avoiding the output at every diagonal argument. Its entries
are given by a bounded formula with parameters. -/
def Avoids (D : V → V → V) (B b x y : V) : Prop :=
  ∀ c < B, Trace D (path b x) x b c → y ≠ D c b

instance avoids_definable (B b : V) : 𝚺ᴬ₀.DefinableRel (Avoids D B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Avoids Trace path
  definability

/-- Only two output values are needed for diagonalization. -/
theorem avoids_total (hB : 1 < B) (b x : V) : ∃ y < B, Avoids D B b x y := by
  by_cases h : Avoids D B b x 0
  · exact ⟨0, zero_lt_one.trans hB, h⟩
  unfold Avoids at h
  push Not at h
  obtain ⟨c, _, hc, hzero⟩ := h
  refine ⟨1, hB, ?_⟩
  intro d _ hd
  rw [← trace_agrees hc hd b le_rfl, ← hzero]
  exact one_ne_zero

/-- No bounded-definable decoder on b-bit words admits all single updates. -/
theorem not_updates (hb : 1 ≤ b) (hB : Exponential b B)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) : ¬Updates D B b := by
  intro upd
  have h := represent_prefix (R := Avoids D B b) upd rangeD hb hB
    (fun x _ => avoids_total (lt_of_le_of_lt hb hB.lt) b x) le_rfl
  obtain ⟨u, hu, rep⟩ := h B le_rfl hB 0 hB.range_pos
  obtain ⟨c, hc, tr⟩ := path_trace upd rangeD hb hu le_rfl u
  exact rep u hu (div_eq_zero_of_lt B hu) c hc tr c hc tr rfl

/-- Equation (5) with explicit witnesses. -/
theorem missed_update (hb : 1 ≤ b) (hB : Exponential b B)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) :
    ∃ c < B, ∃ i ≤ b, ∃ w < B, ¬∃ d < B,
      D d i = w ∧ ∀ k ≤ b, k ≠ i → D d k = D c k := by
  by_contra! h
  exact not_updates hb hB rangeD h

end FFL.FirstOrder.Arithmetic.BoundedPrimes
