module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Relativized.Basic
/-! # Relativized missing message

The update lemma and the canonical missing message over `ℒₒᵣ(R)`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

section Update

variable [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction]

variable {f : V → V → V} [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
section
variable {path : V → V}
variable {B b u j : V}

/-- A trace exists. -/
lemma trace_exists [Bounded₁ path] [𝚺ᴿ₀.DefinableFunction₁ path]
    (upd : Updates f B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B)
    (pathBound : ∀ t < b, path t ≤ b) (hu : u < B) (hj : j ≤ b) :
    ∃ c < B, Trace f path u j c := by
  revert hj
  induction j using succ_induction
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
  revert hi
  induction i using succ_induction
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
  revert hi
  induction i using succ_induction
  · definability
  case zero =>
    intro _
    rw [hc.right 0 (le_iff_lt_succ.mp (Arithmetic.zero_le j)), hc.left, hd.left]
  case succ i ih =>
    intro h
    have hij := succ_le_iff_lt.mp h
    rw [hc.right (i + 1) (le_iff_lt_succ.mp h), hd.right i hij, shift i hij, ih hij.le]


end

variable {B b j w : V}

/-- Every path has a trace. -/
lemma path_trace (upd : Updates f B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B) (hb : 1 ≤ b)
    {u : V} (hu : u < B) (hj : j ≤ b) (x : V) :
    ∃ c < B, Trace f (path j x) u j c :=
  trace_exists upd rangeD (fun t _ ↦ (digit_le_one (j - (t + 1)) x).trans hb) hu hj


variable {S : V → V → Prop}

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
lemma represent_prefix [𝚺ᴿ₀.DefinableRel S] (upd : Updates f B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, f c i < B) (hb : 1 ≤ b)
    (hB : Exponential b B) (total : ∀ x < B, ∃ y < B, S x y)
    (hj : j ≤ b) :
    ∀ w ≤ B, Exponential j w → ∀ p < B, ∃ u < B, Represents f S B j w p u := by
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
    rw [tr.left, he]
    exact hR
  case succ j ih =>
    intro hj w _ hw p _
    obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp hw
    have hj' := (succ_le_iff_lt.mp hj).le
    exact prefix_step upd rangeD hb hB.range_pos hj' hv (ih hj' v (hv.monotone_le hB hj') hv) p

instance avoids_definable (B b : V) : 𝚺ᴿ₀.DefinableRel (Avoids f B b) := by
  unfold Avoids Trace path
  definability

/-- Some `y < B` avoids all traces. -/
lemma avoids_total (hB : 1 < B) (b x : V) : ∃ y < B, Avoids f B b x y := by
  by_cases h : Avoids f B b x 0
  · use 0
    exact ⟨zero_lt_one.trans hB, h⟩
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


variable {R : V → V → V → Prop}

instance decoder_definable [𝚺ᴿ₀.DefinableRel₃ R] (hR : DecoderGraph R B b) :
    𝚺ᴿ₀.DefinableFunction₂ (decoder hR) := by
  have hd : 𝚺ᴿ₀.DefinableRel₃ (Completed R B b) := by
    unfold Completed
    definability
  exact hd.of_iff (fun v ↦ decoder_graph hR (v 0) (v 1) (v 2))


/-- A total single-valued decoder graph within the bounds misses an update. -/
lemma graph_misses [𝚺ᴿ₀.DefinableRel₃ R] (hb : 0 < b) (hB : Exponential b B)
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

end Update

section Message

variable [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction]

variable {R : V → V → V → Prop} {B b : V}

/-- A first gap exists. -/
lemma first_gap_exists [𝚺ᴿ₀.DefinableRel₃ R] (h : Misses R B b) :
    ∃ c < B, ∃ i ≤ b, ∃ w < B, FirstGap R B b c i w := by
  have hd : 𝚺ᴿ₀.DefinablePred (fun a ↦ ∃ k ≤ b, ∃ z < B, Gap R B b a k z) := by
    unfold Gap
    definability
  obtain ⟨a, ha, hit⟩ := h
  obtain ⟨c, hc, hminc⟩ := least_number hd (x := a) hit
  have hcb : c < B := lt_of_le_of_lt (le_of_not_gt fun h ↦ hminc a h hit) ha
  have he : 𝚺ᴿ₀.DefinablePred (fun k ↦ ∃ z < B, Gap R B b c k z) := by
    unfold Gap
    definability
  obtain ⟨k, hk, hit'⟩ := hc
  obtain ⟨i, hi, hmini⟩ := least_number he (x := k) hit'
  have hib : i ≤ b := le_trans (le_of_not_gt fun h ↦ hmini k h hit') hk
  have hf : 𝚺ᴿ₀.DefinablePred (Gap R B b c i) := by
    unfold Gap
    definability
  obtain ⟨z, hz, hit''⟩ := hi
  obtain ⟨w, hw, hminw⟩ := least_number hf (x := z) hit''
  have hwb : w < B := lt_of_le_of_lt (le_of_not_gt fun h ↦ hminw z h hit'') hz
  exact ⟨c, hcb, i, hib, w, hwb, hw, hminc, hmini, hminw⟩


/-- The message is total, single-valued and missed by every code. -/
lemma message_missing [𝚺ᴿ₀.DefinableRel₃ R] (hb : 0 < b) (hB : Exponential b B)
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

section Schema

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

/-- Every decoder graph `φ` that is total and single-valued within the bounds has `Misses`. -/
def updateFormula (φ : Semiformula ℒₒᵣ(R) ℕ 3) : Formula ℒₒᵣ(R) ℕ :=
  “∀ b, ∀ B, 0 < b → !exponentialDef.valᴿ b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    ∃ c < B, ∃ i <⁺ b, ∃ w < B, ¬∃ d < B,
      !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def updateSentence (φ : Semiformula ℒₒᵣ(R) ℕ 3) : Sentence ℒₒᵣ(R) :=
  .univCl (updateFormula φ)

lemma models_updateSentence_iff (φ : Semiformula ℒₒᵣ(R) ℕ 3) :
    V↓[ℒₒᵣ(R)] ⊧ updateSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i ↦ φ.Eval ![y, c, i] e) B b →
      Misses (fun y c i ↦ φ.Eval ![y, c, i] e) B b := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, updateSentence, updateFormula,
    DecoderGraph, Misses, Semiformula.eval_substs, le_iff_lt_succ]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma graph_definable {φ : Semiformula ℒₒᵣ(R) ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 φ) (e : ℕ → V) :
    𝚺ᴿ₀.DefinableRel₃ (fun y c i ↦ φ.Eval ![y, c, i] e) := by
  apply (Bounding.definable_of_hierarchy hφ e).of_iff
  intro v
  simp [← Matrix.fun_eq_vec_three]

/-- `𝗜𝚫₀(R)` proves `updateSentence φ` for every bounded `φ`. -/
lemma update_provable {φ : Semiformula ℒₒᵣ(R) ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀(R) ⊢ updateSentence φ := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_updateSentence_iff φ).mpr
  intro e b B hb hB hR
  have := graph_definable hφ e
  exact graph_misses hb hB hR

variable (φ : Semiformula ℒₒᵣ(R) ℕ 3)

def gapFormula : Semiformula ℒₒᵣ(R) ℕ 5 :=
  “B b c i w. ¬∃ d < B,
    !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def firstGapFormula : Semiformula ℒₒᵣ(R) ℕ 5 :=
  “B b c i w. !(gapFormula φ) B b c i w ∧
    (∀ a < c, ¬∃ k <⁺ b, ∃ z < B, !(gapFormula φ) B b a k z) ∧
    (∀ k < i, ¬∃ z < B, !(gapFormula φ) B b c k z) ∧
    ∀ z < w, ¬!(gapFormula φ) B b c i z”

def messageFormula : Semiformula ℒₒᵣ(R) ℕ 4 :=
  “B b y j. ∃ c < B, ∃ i <⁺ b, ∃ w < B, !(firstGapFormula φ) B b c i w ∧
    ((j = i ∧ y = w) ∨ (j ≠ i ∧ y < B ∧ !φ y c j))”

lemma message_bounded (hφ : ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 φ) :
    ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 (messageFormula φ) := by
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

def missingTableFormula (ψ : Semiformula ℒₒᵣ(R) ℕ 4) : Formula ℒₒᵣ(R) ℕ :=
  “∀ b, ∀ B, 0 < b → !exponentialDef.valᴿ b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    (∀ j <⁺ b, ∃ y < B, !ψ B b y j ∧ ∀ z, !ψ B b z j → z = y) ∧
    ¬∃ d < B, ∀ j <⁺ b, ∀ y < B, !ψ B b y j → !φ y d j”

def messageSentence : Sentence ℒₒᵣ(R) :=
  .univCl (missingTableFormula φ (messageFormula φ))

lemma models_messageSentence_iff :
    V↓[ℒₒᵣ(R)] ⊧ messageSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i ↦ φ.Eval ![y, c, i] e) B b →
      IsMissingTable (fun y c i ↦ φ.Eval ![y, c, i] e)
        (Message (fun y c i ↦ φ.Eval ![y, c, i] e) B b) B b := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, messageSentence, missingTableFormula,
    DecoderGraph, IsMissingTable, Semiformula.eval_substs, eval_messageFormula, le_iff_lt_succ]

/-- `𝗜𝚺₀` proves `messageSentence φ` for every bounded `φ`. -/
lemma message_provable (hφ : ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 φ) : 𝗜𝚫₀(R) ⊢ messageSentence φ := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_messageSentence_iff φ).mpr
  intro e b B hb hB hR
  have := graph_definable hφ e
  exact message_missing hb hB hR

end Schema

end FFL.FirstOrder.Arithmetic.Relativized
