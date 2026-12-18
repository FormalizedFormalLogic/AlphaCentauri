module

public import Foundation.FirstOrder.Arithmetic.Schemata
public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.ShortIteration
/-! # Missing message

Transcripts and the missing message over a model of `𝗜𝚺₀`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

section Transcript

/-- Any entry up to `b` of a code below `B` can be changed to any value below `B`, keeping the
other entries up to `b`. -/
def Updates (f : V → V → V) (B b : V) : Prop :=
  ∀ c < B, ∀ i ≤ b, ∀ w < B, ∃ d < B,
    f d i = w ∧ ∀ j ≤ b, j ≠ i → f d j = f c j

/-- `c` records the states along the first `j` moves of `path` from `u`. -/
def Trace (f : V → V → V) (path : V → V) (u j c : V) : Prop :=
  f c 0 = u ∧ ∀ t < j, f c (t + 1) = f (f c t) (path t)

variable {f : V → V → V} [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f]
variable {path : V → V}
variable {B b u j : V}

/-- A trace exists. -/
lemma trace_exists [Bounded₁ path] [𝚺ᴬ₀.DefinableFunction₁ path]
    (upd : Updates f B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B)
    (pathBound : ∀ t < b, path t ≤ b) (hu : u < B) (hj : j ≤ b) :
    ∃ c < B, Trace f path u j c := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hj
  induction j using ISigma0.succ_induction
  · unfold Trace
    definability
  case zero =>
    intro _
    obtain ⟨c, hc, hstart, _⟩ := upd u hu 0 (Arithmetic.zero_le _) u hu
    exact ⟨c, hc, hstart, fun t ht ↦ False.elim ((not_lt_of_ge (Arithmetic.zero_le t)) ht)⟩
  case succ j ih =>
    intro hj
    have hjb : j < b := succ_le_iff_lt.mp hj
    obtain ⟨c, hc, hstart, hstep⟩ := ih hjb.le
    have hw := rangeD (f c j) (rangeD c hc j hjb.le) (path j) (pathBound j hjb)
    obtain ⟨d, hd, hnew, keep⟩ := upd c hc (j + 1) hj _ hw
    have same : ∀ i ≤ j, f d i = f c i := by
      intro i hi
      exact keep i (hi.trans hjb.le) (le_iff_lt_succ.mp hi).ne
    refine ⟨d, hd, (same 0 (Arithmetic.zero_le _)).trans hstart, ?_⟩
    intro t ht
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with hlt | rfl
    · rw [same (t + 1) (lt_iff_succ_le.mp hlt), same t hlt.le, hstep t hlt]
    · rw [same t le_rfl, hnew]

/-- Two traces of the same run agree up to `j`. -/
lemma trace_agrees {c d : V} (hc : Trace f path u j c) (hd : Trace f path u j d)
    (i : V) (hi : i ≤ j) : f c i = f d i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    exact hc.left.trans hd.left.symm
  case succ i ih =>
    intro h
    have hij := succ_le_iff_lt.mp h
    rw [hc.right i hij, hd.right i hij, ih hij.le]

/-- Dropping the first move of a trace gives a trace of the shifted path. -/
lemma trace_shift {c d : V} {tail : V → V}
    (shift : ∀ t < j, path (t + 1) = tail t)
    (hc : Trace f path u (j + 1) c) (hd : Trace f tail (f u (path 0)) j d)
    (i : V) (hi : i ≤ j) : f c (i + 1) = f d i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    rw [hc.right 0 (le_iff_lt_succ.mp (Arithmetic.zero_le j)), hc.left, hd.left]
  case succ i ih =>
    intro h
    have hij := succ_le_iff_lt.mp h
    rw [hc.right (i + 1) (le_iff_lt_succ.mp h), hd.right i hij, shift i hij, ih hij.le]

omit [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f] in
/-- Some code has prescribed entries `0` and `1`. -/
lemma pair_of_updates (upd : Updates f B b) (hb : 1 ≤ b) {v : V}
    (hu : u < B) (hv : v < B) : ∃ c < B, f c 0 = u ∧ f c 1 = v := by
  obtain ⟨c, hc, hstart, _⟩ := upd u hu 0 (Arithmetic.zero_le b) u hu
  obtain ⟨d, hd, hnext, keep⟩ := upd c hc 1 hb v hv
  exact ⟨d, hd, (keep 0 (Arithmetic.zero_le b) zero_ne_one).trans hstart, hnext⟩

end Transcript

section Update

variable {f : V → V → V} [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f]
variable {B b j w : V}

/-- Every path has a trace. -/
lemma path_trace (upd : Updates f B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B) (hb : 1 ≤ b)
    {u : V} (hu : u < B) (hj : j ≤ b) (x : V) :
    ∃ c < B, Trace f (path j x) u j c :=
  trace_exists upd rangeD (fun t _ ↦ (digit_le_one (j - (t + 1)) x).trans hb) hu hj

/-- All traces from `u` satisfy the leaf condition `S` on the block with prefix `p`. -/
def Represents (f : V → V → V) (S : V → V → Prop) (B j w p u : V) : Prop :=
  ∀ x < B, x / w = p → ∀ c < B, Trace f (path j x) u j c → S x (f c j)

lemma child_prefix (hw : Exponential j w) (x : V) :
    x / w = 2 * (x / (2 * w)) + path (j + 1) x 0 := by
  rw [path_head hw, mul_comm 2 w, Arithmetic.div_mul]
  exact (div_add_mod (x / w) 2).symm

variable {S : V → V → Prop}

/- Only the prefix quantifier needs a bound in the induction. Outside that
bound no word has the specified prefix. -/
omit [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f] in
lemma extend_prefix (hB : 0 < B)
    (h : ∀ p < B, ∃ u < B, Represents f S B j w p u) (p : V) :
    ∃ u < B, Represents f S B j w p u := by
  by_cases hp : p < B
  · exact h p hp
  refine ⟨0, hB, ?_⟩
  intro x hx he
  exact False.elim (hp (he ▸ lt_of_le_of_lt (div_le x w) hx : p < B))

/-- A prefix is represented at height `j + 1` if all prefixes are represented at height `j`. -/
lemma prefix_step (upd : Updates f B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B) (hb : 1 ≤ b)
    (hB : 0 < B) (hj : j ≤ b) (hw : Exponential j w)
    (ih : ∀ p < B, ∃ u < B, Represents f S B j w p u) (p : V) :
    ∃ u < B, Represents f S B (j + 1) (2 * w) p u := by
  obtain ⟨l, hl, left⟩ := extend_prefix hB ih (2 * p)
  obtain ⟨r, hr, right⟩ := extend_prefix hB ih (2 * p + 1)
  obtain ⟨u, hu, h0, h1⟩ := pair_of_updates upd hb hl hr
  refine ⟨u, hu, ?_⟩
  intro x hx hp c hc tr
  have headBound : path (j + 1) x 0 ≤ 1 := digit_le_one _ _
  have hv := rangeD u hu _ (headBound.trans hb)
  obtain ⟨d, hd, rest⟩ := path_trace upd rangeD hb hv hj x
  rw [trace_shift (fun t _ ↦ path_shift j x t) tr rest j le_rfl]
  have hq := child_prefix hw x
  rw [hp] at hq
  rcases le_one_iff_eq_zero_or_one.mp headBound with h | h
  · rw [h, add_zero] at hq
    rw [h, h0] at rest
    exact left x hx hq d hd rest
  · rw [h] at hq
    rw [h, h1] at rest
    exact right x hx hq d hd rest

/-- Every prefix is represented at every height `j ≤ b`. -/
lemma represent_prefix [𝚺ᴬ₀.DefinableRel S] (upd : Updates f B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B) (hb : 1 ≤ b)
    (hB : Exponential b B) (total : ∀ x < B, ∃ y < B, S x y)
    (hj : j ≤ b) :
    ∀ w ≤ B, Exponential j w → ∀ p < B, ∃ u < B, Represents f S B j w p u := by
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
    rw [tr.left, he]
    exact hR
  case succ j ih =>
    intro hj w _ hw p _
    obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp hw
    have hj' := (succ_le_iff_lt.mp hj).le
    exact prefix_step upd rangeD hb hB.range_pos hj' hv (ih hj' v (hv.monotone_le hB hj') hv) p

/-- `y` differs from the output of every trace of the path of `x`. -/
def Avoids (f : V → V → V) (B b x y : V) : Prop :=
  ∀ c < B, Trace f (path b x) x b c → y ≠ f c b

instance avoids_definable (B b : V) : 𝚺ᴬ₀.DefinableRel (Avoids f B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Avoids Trace path
  definability

/-- Some `y < B` avoids all traces. -/
lemma avoids_total (hB : 1 < B) (b x : V) : ∃ y < B, Avoids f B b x y := by
  by_cases h : Avoids f B b x 0
  · exact ⟨0, zero_lt_one.trans hB, h⟩
  unfold Avoids at h
  push Not at h
  obtain ⟨c, _, hc, hzero⟩ := h
  refine ⟨1, hB, ?_⟩
  intro d _ hd
  rw [← trace_agrees hc hd b le_rfl, ← hzero]
  exact one_ne_zero

/-- No decoder on `b`-bit words admits all single updates. -/
lemma not_updates (hb : 1 ≤ b) (hB : Exponential b B)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B) : ¬Updates f B b := by
  intro upd
  have h := represent_prefix (S := Avoids f B b) upd rangeD hb hB
    (fun x _ ↦ avoids_total (lt_of_le_of_lt hb hB.lt) b x) le_rfl
  obtain ⟨u, hu, rep⟩ := h B le_rfl hB 0 hB.range_pos
  obtain ⟨c, hc, tr⟩ := path_trace upd rangeD hb hu le_rfl u
  exact rep u hu (div_eq_zero_of_lt B hu) c hc tr c hc tr rfl

/-- Some single update of some code is not realized by the decoder. -/
lemma missed_update (hb : 1 ≤ b) (hB : Exponential b B)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B) :
    ∃ c < B, ∃ i ≤ b, ∃ w < B, ¬∃ d < B,
      f d i = w ∧ ∀ k ≤ b, k ≠ i → f d k = f c k := by
  by_contra! h
  exact not_updates hb hB rangeD h

end Update

section Schema

open _root_.FFL.Entailment

/-- `R` is total and single-valued within the bounds `B` and `b`. -/
def DecoderGraph (R : V → V → V → Prop) (B b : V) : Prop :=
  ∀ c < B, ∀ i ≤ b, ∃ y < B, R y c i ∧ ∀ z < B, R z c i → z = y

/-- Some single update of a code below `B` is realized by no code below `B` in the relation `R`. -/
def Misses (R : V → V → V → Prop) (B b : V) : Prop :=
  ∃ c < B, ∃ i ≤ b, ∃ w < B, ¬∃ d < B,
    R w d i ∧ ∀ k ≤ b, k ≠ i → ∀ y < B, R y c k → R y d k

/-- Every decoder graph `φ` that is total and single-valued within the bounds has `Misses`. -/
def updateFormula (φ : ArithmeticSemiformula ℕ 3) : ArithmeticFormula ℕ :=
  “∀ b, ∀ B, 0 < b → !exponentialDef b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    ∃ c < B, ∃ i <⁺ b, ∃ w < B, ¬∃ d < B,
      !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def updateSentence (φ : ArithmeticSemiformula ℕ 3) : ArithmeticSentence :=
  .univCl (updateFormula φ)

lemma models_updateSentence_iff (φ : ArithmeticSemiformula ℕ 3) :
    V↓[ℒₒᵣ] ⊧ updateSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i ↦ φ.Eval ![y, c, i] e) B b →
      Misses (fun y c i ↦ φ.Eval ![y, c, i] e) B b := by
  simp [models_iff, Semiformula.eval_univCl, updateSentence, updateFormula, DecoderGraph,
    Misses, Semiformula.eval_substs, le_iff_lt_succ]

variable {R : V → V → V → Prop} {B b : V}

/-- A relational decoder extended by `0` outside the rectangle. -/
def Completed (R : V → V → V → Prop) (B b y c i : V) : Prop :=
  (c < B ∧ i ≤ b ∧ y < B ∧ R y c i) ∨ (¬(c < B ∧ i ≤ b) ∧ y = 0)

lemma completed_unique (hR : DecoderGraph R B b) (c i : V) : ∃! y, Completed R B b y c i := by
  by_cases h : c < B ∧ i ≤ b
  · obtain ⟨y, hy, hf, hu⟩ := hR c h.left i h.right
    exact ⟨y, Or.inl ⟨h.left, h.right, hy, hf⟩, fun z hz ↦ by
      rcases hz with ⟨_, _, hzb, hzf⟩ | ⟨hn, _⟩
      · exact hu z hzb hzf
      · exact (hn h).elim⟩
  · refine ⟨0, Or.inr ⟨h, rfl⟩, ?_⟩
    rintro z (⟨hc, hi, _, _⟩ | ⟨_, hz⟩)
    · exact (h ⟨hc, hi⟩).elim
    · exact hz

noncomputable def decoder (hR : DecoderGraph R B b) (c i : V) : V :=
  Classical.choose! (completed_unique hR c i)

lemma decoder_graph (hR : DecoderGraph R B b) (y c i : V) :
    y = decoder hR c i ↔ Completed R B b y c i :=
  Classical.choose!_eq_iff_right _

instance decoder_bounded (hR : DecoderGraph R B b) : Bounded₂ (decoder hR) := by
  use &B
  intro v
  have h := (decoder_graph hR _ (v 0) (v 1)).mp rfl
  rcases h with ⟨_, _, hy, _⟩ | ⟨_, hy⟩
  · simpa using hy.le
  · simp [hy]

instance decoder_definable [𝚺ᴬ₀.DefinableRel₃ R] (hR : DecoderGraph R B b) :
    𝚺ᴬ₀.DefinableFunction₂ (decoder hR) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hd : 𝚺ᴬ₀.DefinableRel₃ (Completed R B b) := by
    unfold Completed
    definability
  exact hd.of_iff (fun v ↦ decoder_graph hR (v 0) (v 1) (v 2))

lemma decoder_spec (hR : DecoderGraph R B b) {c i : V} (hc : c < B) (hi : i ≤ b) :
    decoder hR c i < B ∧ R (decoder hR c i) c i := by
  rcases (decoder_graph hR _ c i).mp rfl with ⟨_, _, h⟩ | ⟨h, _⟩
  · exact h
  · exact (h ⟨hc, hi⟩).elim

/-- A decoder graph that is total and single-valued within the bounds misses an update. -/
lemma graph_misses [𝚺ᴬ₀.DefinableRel₃ R] (hb : 0 < b) (hB : Exponential b B)
    (hR : DecoderGraph R B b) : Misses R B b := by
  have rangeD : ∀ c < B, ∀ i ≤ b, decoder hR c i < B :=
    fun _ hc _ hi ↦ (decoder_spec hR hc hi).left
  obtain ⟨c, hc, i, hi, w, hw, hmiss⟩ :=
    missed_update (pos_iff_one_le.mp hb) hB rangeD
  refine ⟨c, hc, i, hi, w, hw, ?_⟩
  rintro ⟨d, hd, he, keep⟩
  apply hmiss
  refine ⟨d, hd, ((decoder_graph hR w d i).mpr (Or.inl ⟨hd, hi, hw, he⟩)).symm, ?_⟩
  intro k hk hki
  obtain ⟨hy, hfy⟩ := decoder_spec hR hc hk
  exact ((decoder_graph hR _ d k).mpr (Or.inl ⟨hd, hk, hy, keep k hk hki _ hy hfy⟩)).symm

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma graph_definable {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (e : ℕ → V) :
    𝚺ᴬ₀.DefinableRel₃ (fun y c i ↦ φ.Eval ![y, c, i] e) := by
  apply (Bounding.definable_of_hierarchy hφ e).of_iff
  intro v
  simp [← Matrix.fun_eq_vec_three]

/-- `𝗜𝚺₀` proves `updateSentence φ` for every bounded `φ`. -/
lemma update_provable {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚺₀ ⊢ updateSentence φ := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_updateSentence_iff φ).mpr
  intro e b B hb hB hR
  have := graph_definable hφ e
  exact graph_misses hb hB hR

end Schema

section Message

variable {R : V → V → V → Prop} {B b c i w : V}

/-- No code `d` realizes the update of `c` at `i` to `w`. -/
def Gap (R : V → V → V → Prop) (B b c i w : V) : Prop :=
  ¬∃ d < B, R w d i ∧ ∀ k ≤ b, k ≠ i → ∀ y < B, R y c k → R y d k

/-- The lexicographically first gap. -/
def FirstGap (R : V → V → V → Prop) (B b c i w : V) : Prop :=
  Gap R B b c i w ∧
  (∀ a < c, ¬∃ k ≤ b, ∃ z < B, Gap R B b a k z) ∧
  (∀ k < i, ¬∃ z < B, Gap R B b c k z) ∧
  ∀ z < w, ¬Gap R B b c i z

/-- A first gap exists. -/
lemma first_gap_exists [𝚺ᴬ₀.DefinableRel₃ R] (h : Misses R B b) :
    ∃ c < B, ∃ i ≤ b, ∃ w < B, FirstGap R B b c i w := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hd : 𝚺ᴬ₀.DefinablePred (fun a ↦ ∃ k ≤ b, ∃ z < B, Gap R B b a k z) := by
    unfold Gap
    definability
  obtain ⟨a, ha, hit⟩ := h
  obtain ⟨c, hc, hminc⟩ := ISigma0.least_number hd (x := a) hit
  have hcb : c < B := lt_of_le_of_lt (le_of_not_gt fun h ↦ hminc a h hit) ha
  have he : 𝚺ᴬ₀.DefinablePred (fun k ↦ ∃ z < B, Gap R B b c k z) := by
    unfold Gap
    definability
  obtain ⟨k, hk, hit'⟩ := hc
  obtain ⟨i, hi, hmini⟩ := ISigma0.least_number he (x := k) hit'
  have hib : i ≤ b := le_trans (le_of_not_gt fun h ↦ hmini k h hit') hk
  have hf : 𝚺ᴬ₀.DefinablePred (Gap R B b c i) := by
    unfold Gap
    definability
  obtain ⟨z, hz, hit''⟩ := hi
  obtain ⟨w, hw, hminw⟩ := ISigma0.least_number hf (x := z) hit''
  have hwb : w < B := lt_of_le_of_lt (le_of_not_gt fun h ↦ hminw z h hit'') hz
  exact ⟨c, hcb, i, hib, w, hwb, hw, hminc, hmini, hminw⟩

lemma first_gap_unique {a k z : V}
    (hi : i ≤ b) (hw : w < B) (h : FirstGap R B b c i w)
    (hk : k ≤ b) (hz : z < B) (h' : FirstGap R B b a k z) :
    c = a ∧ i = k ∧ w = z := by
  have e : c = a := le_antisymm
    (le_of_not_gt fun lt ↦ h.right.left a lt ⟨k, hk, z, hz, h'.left⟩)
    (le_of_not_gt fun lt ↦ h'.right.left c lt ⟨i, hi, w, hw, h.left⟩)
  subst a
  have e : i = k := le_antisymm
    (le_of_not_gt fun lt ↦ h.right.right.left k lt ⟨z, hz, h'.left⟩)
    (le_of_not_gt fun lt ↦ h'.right.right.left i lt ⟨w, hw, h.left⟩)
  subst k
  exact ⟨rfl, rfl, le_antisymm
    (le_of_not_gt fun lt ↦ h.right.right.right z lt h'.left)
    (le_of_not_gt fun lt ↦ h'.right.right.right w lt h.left)⟩

/-- The message selected by the first gap. -/
def Message (R : V → V → V → Prop) (B b y j : V) : Prop :=
  ∃ c < B, ∃ i ≤ b, ∃ w < B, FirstGap R B b c i w ∧
    ((j = i ∧ y = w) ∨ (j ≠ i ∧ y < B ∧ R y c j))

lemma message_iff (hc : c < B) (hi : i ≤ b) (hw : w < B)
    (h : FirstGap R B b c i w) (y j : V) :
    Message R B b y j ↔ (j = i ∧ y = w) ∨ (j ≠ i ∧ y < B ∧ R y c j) := by
  constructor
  · rintro ⟨a, _, k, hk, z, hz, h', e⟩
    obtain ⟨rfl, rfl, rfl⟩ := first_gap_unique hi hw h hk hz h'
    exact e
  · intro e
    exact ⟨c, hc, i, hi, w, hw, h, e⟩

def IsMissingTable (R : V → V → V → Prop) (S : V → V → Prop) (B b : V) : Prop :=
  (∀ j ≤ b, ∃ y < B, S y j ∧ ∀ z, S z j → z = y) ∧
  ¬∃ d < B, ∀ j ≤ b, ∀ y < B, S y j → R y d j

/-- The message is total, single-valued and missed by every code. -/
lemma message_missing [𝚺ᴬ₀.DefinableRel₃ R] (hb : 0 < b) (hB : Exponential b B)
    (hR : DecoderGraph R B b) : IsMissingTable R (Message R B b) B b := by
  obtain ⟨c, hc, i, hi, w, hw, h⟩ := first_gap_exists (graph_misses hb hB hR)
  have spec := message_iff hc hi hw h
  constructor
  · intro j hj
    by_cases hji : j = i
    · refine ⟨w, hw, (spec w j).mpr (Or.inl ⟨hji, rfl⟩), ?_⟩
      intro z hz
      exact ((spec z j).mp hz).elim (fun p ↦ p.right) (fun p ↦ (p.left hji).elim)
    · obtain ⟨y, hy, hv, uniq⟩ := hR c hc j hj
      refine ⟨y, hy, (spec y j).mpr (Or.inr ⟨hji, hy, hv⟩), ?_⟩
      intro z hz
      exact ((spec z j).mp hz).elim (fun p ↦ (hji p.left).elim)
        (fun p ↦ uniq z p.right.left p.right.right)
  · rintro ⟨d, hd, decode⟩
    apply h.left
    refine ⟨d, hd, decode i hi w hw ((spec w i).mpr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro k hk hki y hy hf
    exact decode k hk y hy ((spec y k).mpr (Or.inr ⟨hki, hy, hf⟩))

end Message

section MessageSchema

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

lemma message_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (messageFormula φ) := by
  simp [messageFormula, firstGapFormula, gapFormula, Bounding.Hierarchy.pi_zero_iff_sigma_zero, hφ]

lemma eval_gapFormula (v : Fin 5 → V) (e : ℕ → V) :
    (gapFormula φ).Eval v e ↔
      Gap (fun y c i ↦ φ.Eval ![y, c, i] e) (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [gapFormula, Gap, Semiformula.eval_substs, le_iff_lt_succ]

lemma eval_firstGapFormula (v : Fin 5 → V) (e : ℕ → V) :
    (firstGapFormula φ).Eval v e ↔
      FirstGap (fun y c i ↦ φ.Eval ![y, c, i] e) (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [firstGapFormula, FirstGap, eval_gapFormula, Semiformula.eval_substs, le_iff_lt_succ]

lemma eval_messageFormula (v : Fin 4 → V) (e : ℕ → V) :
    (messageFormula φ).Eval v e ↔
      Message (fun y c i ↦ φ.Eval ![y, c, i] e) (v 0) (v 1) (v 2) (v 3) := by
  simp [messageFormula, Message, eval_firstGapFormula, Semiformula.eval_substs, le_iff_lt_succ]

def missingTableFormula (ψ : ArithmeticSemiformula ℕ 4) : ArithmeticFormula ℕ :=
  “∀ b, ∀ B, 0 < b → !exponentialDef b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    (∀ j <⁺ b, ∃ y < B, !ψ B b y j ∧ ∀ z, !ψ B b z j → z = y) ∧
    ¬∃ d < B, ∀ j <⁺ b, ∀ y < B, !ψ B b y j → !φ y d j”

def messageSentence : ArithmeticSentence :=
  .univCl (missingTableFormula φ (messageFormula φ))

lemma models_messageSentence_iff :
    V↓[ℒₒᵣ] ⊧ messageSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i ↦ φ.Eval ![y, c, i] e) B b →
      IsMissingTable (fun y c i ↦ φ.Eval ![y, c, i] e)
        (Message (fun y c i ↦ φ.Eval ![y, c, i] e) B b) B b := by
  simp [models_iff, Semiformula.eval_univCl, messageSentence, missingTableFormula,
    DecoderGraph, IsMissingTable, Semiformula.eval_substs, eval_messageFormula, le_iff_lt_succ]

/-- `𝗜𝚺₀` proves `messageSentence φ` for every bounded `φ`. -/
lemma message_provable (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) : 𝗜𝚺₀ ⊢ messageSentence φ := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_messageSentence_iff φ).mpr
  intro e b B hb hB hR
  have := graph_definable hφ e
  exact message_missing hb hB hR

end MessageSchema

end FFL.FirstOrder.Arithmetic
