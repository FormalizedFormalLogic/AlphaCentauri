import Foundation.FirstOrder.Arithmetic.Schemata
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortIteration
import Foundation.FirstOrder.Arithmetic.Schema.DeltaInduction

/-! # Missing message

Targets, divisors, transcripts and schemata for messages over a model of `𝗜𝚺₀`. -/

/-! ## Target -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Primality here is the bounded divisor predicate from Foundation. -/
def unboundedPrimes : ArithmeticSentence :=
  “∀ x, ∃ p, x < p ∧ !isPrime.val p”

/-- This is the project's goal. A definition alone does not prove it. -/
def Target : Prop := 𝗜𝚺₀ ⊢ unboundedPrimes

/-- The semantic form includes arbitrary models, also nonstandard ones. -/
def AllModels : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], ∀ x : V, ∃ p : V, x < p ∧ IsPrime p

theorem models_unboundedPrimes_iff (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
    V↓[ℒₒᵣ] ⊧ unboundedPrimes ↔ ∀ x : V, ∃ p : V, x < p ∧ IsPrime p := by
  simp [models_iff, unboundedPrimes, isPrime, IsPrime, Semiformula.eval_substs,
    le_iff_lt_succ]

/-- Reduces the syntactic goal to the model argument in the draft. -/
theorem target_iff_allModels : Target ↔ AllModels := by
  constructor
  · intro h V _ hV
    exact (models_unboundedPrimes_iff V).mp (Theory.Proof.sound h hV)
  · intro h
    exact Arithmetic.complete.{0} 𝗜𝚺₀ unboundedPrimes fun V _ _ =>
      (models_unboundedPrimes_iff V).mpr (h V)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Divisor -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- Least nontrivial divisors are prime. Only the bounded least-number principle is used. -/
theorem exists_prime_divisor {n : V} (hn : 1 < n) :
    ∃ p ≤ n, IsPrime p ∧ p ∣ n := by
  have hd : 𝚺ᴬ₀.DefinablePred (fun d : V => 1 < d ∧ d ∣ n) := by definability
  obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ := ISigma0.least_number hd (x := n) ⟨hn, dvd_refl n⟩
  have hpprime : IsPrime p := by
    refine ⟨hp, ?_⟩
    intro d hdp hdvd
    rcases lt_or_eq_of_le hdp with hlt | heq
    · have hsmall : d ≤ 1 := le_of_not_gt fun h => hmin d hlt ⟨h, dvd_trans hdvd hpn⟩
      rcases le_one_iff_eq_zero_or_one.mp hsmall with hz | ho
      · have : p = 0 := by simpa [hz] using hdvd
        simp [this] at hp
      · exact Or.inl ho
    · exact Or.inr heq
  exact ⟨p, Arithmetic.le_of_dvd (lt_trans zero_lt_one hn) hpn, hpprime, hpn⟩

/-- An actual first-order consequence, separate from unbounded primes. -/
def primeDivisorSentence : ArithmeticSentence :=
  “∀ n, 1 < n → ∃ p <⁺ n, !isPrime.val p ∧ p ∣ n”

theorem primeDivisor_provable : 𝗜𝚺₀ ⊢ primeDivisorSentence := by
  apply Arithmetic.complete.{0}
  intro V _ _
  simpa [models_iff, primeDivisorSentence, isPrime, IsPrime, Semiformula.eval_substs,
    le_iff_lt_succ] using (fun (n : V) (hn : 1 < n) => exists_prime_divisor hn)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Transcript -/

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

/-! ## Update -/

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

/-! ## Schema -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

open _root_.FFL.Entailment

/-- Foundation proves equivalence of its two presentations of bounded induction. -/
theorem idelta0_iff_isigma0 (σ : ArithmeticSentence) :
    (𝗜𝚫₀ ⊢ σ) ↔ (𝗜𝚺₀ ⊢ σ) :=
  Equiv.iff.mp IDeltaZero_equiv_ISigmaZero σ

theorem idelta0_iff_target : (𝗜𝚫₀ ⊢ unboundedPrimes) ↔ Target :=
  idelta0_iff_isigma0 unboundedPrimes

theorem idelta0_iff_allModels : (𝗜𝚫₀ ⊢ unboundedPrimes) ↔ AllModels :=
  idelta0_iff_target.trans target_iff_allModels

theorem primeDivisor_idelta0 : 𝗜𝚫₀ ⊢ primeDivisorSentence :=
  (idelta0_iff_isigma0 _).mpr primeDivisor_provable

/-- The decoder graph needs to be total and single-valued only within its bounds. -/
def DecoderGraph (F : V → V → V → Prop) (B b : V) : Prop :=
  ∀ c < B, ∀ i ≤ b, ∃ y < B, F y c i ∧ ∀ z < B, F z c i → z = y

/-- The relational version of a missed update. -/
def Misses (F : V → V → V → Prop) (B b : V) : Prop :=
  ∃ c < B, ∃ i ≤ b, ∃ w < B, ¬∃ d < B,
    F w d i ∧ ∀ k ≤ b, k ≠ i → ∀ y < B, F y c k → F y d k

/-- A graph with three argument places and any number of free parameters. -/
def updateFormula (φ : ArithmeticSemiformula ℕ 3) : ArithmeticFormula ℕ :=
  “∀ b, ∀ B, 0 < b → !exponentialDef b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    ∃ c < B, ∃ i <⁺ b, ∃ w < B, ¬∃ d < B,
      !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def updateSentence (φ : ArithmeticSemiformula ℕ 3) : ArithmeticSentence :=
  .univCl (updateFormula φ)

theorem models_updateSentence_iff (φ : ArithmeticSemiformula ℕ 3) :
    V↓[ℒₒᵣ] ⊧ updateSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i => φ.Eval ![y, c, i] e) B b →
      Misses (fun y c i => φ.Eval ![y, c, i] e) B b := by
  simp [models_iff, Semiformula.eval_univCl, updateSentence, updateFormula, DecoderGraph,
    Misses, Semiformula.eval_substs, le_iff_lt_succ]

variable {F : V → V → V → Prop} {B b : V}

/-- Totalize a relational decoder with default zero outside the rectangle. -/
def Completed (F : V → V → V → Prop) (B b y c i : V) : Prop :=
  (c < B ∧ i ≤ b ∧ y < B ∧ F y c i) ∨ (¬(c < B ∧ i ≤ b) ∧ y = 0)

lemma completed_unique (hF : DecoderGraph F B b) (c i : V) :
    ∃! y, Completed F B b y c i := by
  by_cases h : c < B ∧ i ≤ b
  · obtain ⟨y, hy, hf, hu⟩ := hF c h.1 i h.2
    exact ⟨y, Or.inl ⟨h.1, h.2, hy, hf⟩, fun z hz => by
      rcases hz with ⟨_, _, hzb, hzf⟩ | ⟨hn, _⟩
      · exact hu z hzb hzf
      · exact (hn h).elim⟩
  · refine ⟨0, Or.inr ⟨h, rfl⟩, ?_⟩
    rintro z (⟨hc, hi, _, _⟩ | ⟨_, hz⟩)
    · exact (h ⟨hc, hi⟩).elim
    · exact hz

noncomputable def decoder (hF : DecoderGraph F B b) (c i : V) : V :=
  Classical.choose! (completed_unique hF c i)

lemma decoder_graph (hF : DecoderGraph F B b) (y c i : V) :
    y = decoder hF c i ↔ Completed F B b y c i :=
  Classical.choose!_eq_iff_right _

instance decoder_bounded (hF : DecoderGraph F B b) : Bounded₂ (decoder hF) := by
  refine ⟨&B, ?_⟩
  intro v
  have h := (decoder_graph hF _ (v 0) (v 1)).mp rfl
  rcases h with ⟨_, _, hy, _⟩ | ⟨_, hy⟩
  · simpa using hy.le
  · simp [hy]

instance decoder_definable [𝚺ᴬ₀.DefinableRel₃ F] (hF : DecoderGraph F B b) :
    𝚺ᴬ₀.DefinableFunction₂ (decoder hF) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hd : 𝚺ᴬ₀.DefinableRel₃ (Completed F B b) := by
    unfold Completed
    definability
  exact hd.of_iff (fun v => decoder_graph hF (v 0) (v 1) (v 2))

lemma decoder_spec (hF : DecoderGraph F B b) {c i : V} (hc : c < B) (hi : i ≤ b) :
    decoder hF c i < B ∧ F (decoder hF c i) c i := by
  rcases (decoder_graph hF _ c i).mp rfl with ⟨_, _, h⟩ | ⟨h, _⟩
  · exact h
  · exact (h ⟨hc, hi⟩).elim

/-- No polynomial bound on the decoder outside the rectangle is assumed. -/
theorem graph_misses [𝚺ᴬ₀.DefinableRel₃ F] (hb : 0 < b) (hB : Exponential b B)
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

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma graph_definable {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (e : ℕ → V) :
    𝚺ᴬ₀.DefinableRel₃ (fun y c i => φ.Eval ![y, c, i] e) := by
  apply (Bounding.definable_of_hierarchy hφ e).of_iff
  intro v
  simp [← Matrix.fun_eq_vec_three]

/-- Every fixed bounded graph formula yields a derivation of (5).
Parameters are universally closed. The quantifier over formulas is external. -/
theorem update_provable {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚺₀ ⊢ updateSentence φ := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_updateSentence_iff φ).mpr
  intro e b B hb hB hF
  have := graph_definable hφ e
  exact graph_misses hb hB hF

/-- The same schema in Foundation's literal IΔ₀ notation. -/
theorem update_idelta0 {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ updateSentence φ :=
  (idelta0_iff_isigma0 _).mpr (update_provable hφ)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Message -/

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

/-! ## MessageSchema -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable (φ : ArithmeticSemiformula ℕ 3)

def gapFormula : ArithmeticSemiformula ℕ 5 :=
  “B b c i w. ¬∃ d < B,
    !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def firstGapFormula : ArithmeticSemiformula ℕ 5 :=
  “B b c i w. !(gapFormula φ) B b c i w ∧
    (∀ a < c, ¬∃ k <⁺ b, ∃ z < B, !(gapFormula φ) B b a k z) ∧
    (∀ k < i, ¬∃ z < B, !(gapFormula φ) B b c k z) ∧
    ∀ z < w, ¬!(gapFormula φ) B b c i z”

def messageFormula : ArithmeticSemiformula ℕ 4 :=
  “B b y j. ∃ c < B, ∃ i <⁺ b, ∃ w < B, !(firstGapFormula φ) B b c i w ∧
    ((j = i ∧ y = w) ∨ (j ≠ i ∧ y < B ∧ !φ y c j))”

/-- The transformation preserves boundedness of formulas. -/
theorem message_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (messageFormula φ) := by
  simp [messageFormula, firstGapFormula, gapFormula, Bounding.Hierarchy.pi_zero_iff_sigma_zero, hφ]

lemma eval_gapFormula (v : Fin 5 → V) (e : ℕ → V) :
    (gapFormula φ).Eval v e ↔
      Gap (fun y c i => φ.Eval ![y, c, i] e) (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [gapFormula, Gap, Semiformula.eval_substs, le_iff_lt_succ]

lemma eval_firstGapFormula (v : Fin 5 → V) (e : ℕ → V) :
    (firstGapFormula φ).Eval v e ↔
      FirstGap (fun y c i => φ.Eval ![y, c, i] e) (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [firstGapFormula, FirstGap, eval_gapFormula, Semiformula.eval_substs, le_iff_lt_succ]

theorem eval_messageFormula (v : Fin 4 → V) (e : ℕ → V) :
    (messageFormula φ).Eval v e ↔
      Message (fun y c i => φ.Eval ![y, c, i] e) (v 0) (v 1) (v 2) (v 3) := by
  simp [messageFormula, Message, eval_firstGapFormula, Semiformula.eval_substs, le_iff_lt_succ]

def missingTableFormula (M : ArithmeticSemiformula ℕ 4) : ArithmeticFormula ℕ :=
  “∀ b, ∀ B, 0 < b → !exponentialDef b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    (∀ j <⁺ b, ∃ y < B, !M B b y j ∧ ∀ z, !M B b z j → z = y) ∧
    ¬∃ d < B, ∀ j <⁺ b, ∀ y < B, !M B b y j → !φ y d j”

def messageSentence : ArithmeticSentence :=
  .univCl (missingTableFormula φ (messageFormula φ))

theorem models_messageSentence_iff :
    V↓[ℒₒᵣ] ⊧ messageSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i => φ.Eval ![y, c, i] e) B b →
      IsMissingTable (fun y c i => φ.Eval ![y, c, i] e)
        (Message (fun y c i => φ.Eval ![y, c, i] e) B b) B b := by
  simp [models_iff, Semiformula.eval_univCl, messageSentence, missingTableFormula,
    DecoderGraph, IsMissingTable, Semiformula.eval_substs, eval_messageFormula, le_iff_lt_succ]

/-- Every fixed bounded decoder gives a bounded message graph that the theory
proves to be total and single-valued on the indices, and missed by every code. -/
theorem message_provable (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚺₀ ⊢ messageSentence φ := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_messageSentence_iff φ).mpr
  intro e b B hb hB hF
  have := graph_definable hφ e
  exact message_missing hb hB hF

theorem message_idelta0 (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ messageSentence φ :=
  (idelta0_iff_isigma0 _).mpr (message_provable φ hφ)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
