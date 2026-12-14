import BoundedPrimes.Relativized.Rules
import BoundedPrimes.Message

/-!
Lemma 3 of the relativized draft. Reuse the arithmetic path operations and
the predicates on rows. Every induction involving the decoder now uses
the expanded scheme. In particular there is no arithmetic definability
hypothesis on the decoder or on the table used for diagonalization.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {D : V → V → V} [Bounded₂ D] [level.DefinableFunction₂ D]
section
variable {path : V → V}
variable {B b u j : V}

/-- The update hypothesis itself supplies the code. No long sequence type is used. -/
theorem trace_exists [Bounded₁ path] [level.DefinableFunction₁ path]
    (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B)
    (pathBound : ∀ t < b, path t ≤ b) (hu : u < B) (hj : j ≤ b) :
    ∃ c < B, Trace D path u j c := by
  revert hj
  induction j using succ_induction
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
  revert hi
  induction i using succ_induction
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
  revert hi
  induction i using succ_induction
  · definability
  case zero =>
    intro _
    rw [hc.2 0 (le_iff_lt_succ.mp (Arithmetic.zero_le j)), hc.1, hd.1]
  case succ i ih =>
    intro h
    have hij := succ_le_iff_lt.mp h
    rw [hc.2 (i + 1) (le_iff_lt_succ.mp h), hd.2 i hij, shift i hij, ih hij.le]


end

variable {B b j w : V}

/-- Every path has a row recording its entire evaluation. -/
theorem path_trace (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) (hb : 1 ≤ b)
    {u : V} (hu : u < B) (hj : j ≤ b) (x : V) :
    ∃ c < B, Trace D (path j x) u j c :=
  trace_exists upd rangeD (fun t _ => (digit_le_one (j - (t + 1)) x).trans hb) hu hj


variable {R : V → V → Prop}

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
theorem represent_prefix [level.DefinableRel R] (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) (hb : 1 ≤ b)
    (hB : Exponential b B) (total : ∀ x < B, ∃ y < B, R x y)
    (hj : j ≤ b) :
    ∀ w ≤ B, Exponential j w → ∀ p < B, ∃ u < B, Represents D R B j w p u := by
  revert hj
  induction j using succ_induction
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

instance avoids_definable (B b : V) : level.DefinableRel (Avoids D B b) := by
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

/-- Equation (3) with explicit witnesses. -/
theorem missed_update (hb : 1 ≤ b) (hB : Exponential b B)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) :
    ∃ c < B, ∃ i ≤ b, ∃ w < B, ¬∃ d < B,
      D d i = w ∧ ∀ k ≤ b, k ≠ i → D d k = D c k := by
  by_contra! h
  exact not_updates hb hB rangeD h


variable {F : V → V → V → Prop}

instance decoder_definable [level.DefinableRel₃ F] (hF : DecoderGraph F B b) :
    level.DefinableFunction₂ (decoder hF) := by
  have hd : level.DefinableRel₃ (Completed F B b) := by
    unfold Completed
    definability
  exact hd.of_iff (fun v => decoder_graph hF (v 0) (v 1) (v 2))


/-- No polynomial bound on the decoder outside the rectangle is assumed. -/
theorem graph_misses [level.DefinableRel₃ F] (hb : 0 < b) (hB : Exponential b B)
    (hF : DecoderGraph F B b) : Misses F B b := by
  have rangeD : ∀ c < B, ∀ i ≤ b, decoder hF c i < B :=
    fun _ hc _ hi => (decoder_spec hF hc hi).1
  obtain ⟨c, hc, i, hi, w, hw, hmiss⟩ :=
    missed_update (pos_iff_one_le.mp hb) hB rangeD
  refine ⟨c, hc, i, hi, w, hw, ?_⟩
  rintro ⟨d, hd, he, keep⟩
  apply hmiss
  refine ⟨d, hd, ((decoder_graph hF w d i).mpr (Or.inl ⟨hd, hi, hw, he⟩)).symm, ?_⟩
  intro k hk hki
  obtain ⟨hy, hfy⟩ := decoder_spec hF hc hk
  exact ((decoder_graph hF _ d k).mpr (Or.inl ⟨hd, hk, hy, keep k hk hki _ hy hfy⟩)).symm


end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
