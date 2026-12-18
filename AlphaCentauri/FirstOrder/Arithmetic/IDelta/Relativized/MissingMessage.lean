module

public import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Basic
/-! # Relativized missing message

The update lemma and the canonical missing message over the language with one extra predicate.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section Update

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme]

variable {D : V → V → V} [Bounded₂ D] [level.DefinableFunction₂ D]
section
variable {path : V → V}
variable {B b u j : V}

/-- A trace exists. -/
lemma trace_exists [Bounded₁ path] [level.DefinableFunction₁ path]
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
    use c
    exact ⟨hc, hstart, fun t ht ↦ False.elim ((not_lt_of_ge (Arithmetic.zero_le t)) ht)⟩
  case succ j ih =>
    intro hj
    have hjb : j < b := succ_le_iff_lt.mp hj
    obtain ⟨c, hc, hstart, hstep⟩ := ih hjb.le
    have hw := rangeD (D c j) (rangeD c hc j hjb.le) (path j) (pathBound j hjb)
    obtain ⟨d, hd, hnew, keep⟩ := upd c hc (j + 1) hj _ hw
    have same : ∀ i ≤ j, D d i = D c i := by
      intro i hi
      exact keep i (hi.trans hjb.le) (le_iff_lt_succ.mp hi).ne
    use d
    apply And.intro hd
    apply And.intro ((same 0 (Arithmetic.zero_le _)).trans hstart)
    intro t ht
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with hlt | rfl
    · rw [same (t + 1) (lt_iff_succ_le.mp hlt), same t hlt.le, hstep t hlt]
    · rw [same t le_rfl, hnew]

/-- Two traces of the same run agree up to `j`. -/
lemma trace_agrees {c d : V} (hc : Trace D path u j c) (hd : Trace D path u j d)
    (i : V) (hi : i ≤ j) : D c i = D d i := by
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
    (hc : Trace D path u (j + 1) c) (hd : Trace D tail (D u (path 0)) j d)
    (i : V) (hi : i ≤ j) : D c (i + 1) = D d i := by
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
lemma path_trace (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) (hb : 1 ≤ b)
    {u : V} (hu : u < B) (hj : j ≤ b) (x : V) :
    ∃ c < B, Trace D (path j x) u j c :=
  trace_exists upd rangeD (fun t _ ↦ (digit_le_one (j - (t + 1)) x).trans hb) hu hj


variable {R : V → V → Prop}

/-- A prefix is represented at height `j + 1` if all prefixes are represented at height `j`. -/
lemma prefix_step (upd : Updates D B b)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) (hb : 1 ≤ b)
    (hB : 0 < B) (hj : j ≤ b) (hw : Exponential j w)
    (ih : ∀ p < B, ∃ u < B, Represents D R B j w p u) (p : V) :
    ∃ u < B, Represents D R B (j + 1) (2 * w) p u := by
  obtain ⟨l, hl, left⟩ := extend_prefix hB ih (2 * p)
  obtain ⟨r, hr, right⟩ := extend_prefix hB ih (2 * p + 1)
  obtain ⟨u, hu, h0, h1⟩ := pair_of_updates upd hb hl hr
  use u
  apply And.intro hu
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
lemma represent_prefix [level.DefinableRel R] (upd : Updates D B b)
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
    use u
    apply And.intro hu
    intro x _ he c _ tr
    rw [hw.zero_uniq, div_one] at he
    rw [tr.left, he]
    exact hR
  case succ j ih =>
    intro hj w _ hw p _
    obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp hw
    have hj' := (succ_le_iff_lt.mp hj).le
    exact prefix_step upd rangeD hb hB.range_pos hj' hv (ih hj' v (hv.monotone_le hB hj') hv) p

instance avoids_definable (B b : V) : level.DefinableRel (Avoids D B b) := by
  unfold Avoids Trace path
  definability

/-- Some `y < B` avoids all traces. -/
lemma avoids_total (hB : 1 < B) (b x : V) : ∃ y < B, Avoids D B b x y := by
  by_cases h : Avoids D B b x 0
  · use 0
    exact ⟨zero_lt_one.trans hB, h⟩
  unfold Avoids at h
  push Not at h
  obtain ⟨c, _, hc, hzero⟩ := h
  use 1
  apply And.intro hB
  intro d _ hd
  rw [← trace_agrees hc hd b le_rfl, ← hzero]
  exact one_ne_zero

/-- No decoder on `b`-bit words admits all single updates. -/
lemma not_updates (hb : 1 ≤ b) (hB : Exponential b B)
    (rangeD : ∀ c < B, ∀ i ≤ b, D c i < B) : ¬Updates D B b := by
  intro upd
  have h := represent_prefix (R := Avoids D B b) upd rangeD hb hB
    (fun x _ ↦ avoids_total (lt_of_le_of_lt hb hB.lt) b x) le_rfl
  obtain ⟨u, hu, rep⟩ := h B le_rfl hB 0 hB.range_pos
  obtain ⟨c, hc, tr⟩ := path_trace upd rangeD hb hu le_rfl u
  exact rep u hu (div_eq_zero_of_lt B hu) c hc tr c hc tr rfl

/-- Some single update of some code is not realized by the decoder. -/
lemma missed_update (hb : 1 ≤ b) (hB : Exponential b B)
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
  exact hd.of_iff (fun v ↦ decoder_graph hF (v 0) (v 1) (v 2))


/-- A total single-valued decoder graph within the bounds misses an update. -/
lemma graph_misses [level.DefinableRel₃ F] (hb : 0 < b) (hB : Exponential b B)
    (hF : DecoderGraph F B b) : Misses F B b := by
  have rangeD : ∀ c < B, ∀ i ≤ b, decoder hF c i < B :=
    fun _ hc _ hi ↦ (decoder_spec hF hc hi).left
  obtain ⟨c, hc, i, hi, w, hw, hmiss⟩ :=
    missed_update (pos_iff_one_le.mp hb) hB rangeD
  use c
  apply And.intro hc
  use i
  apply And.intro hi
  use w
  apply And.intro hw
  rintro ⟨d, hd, he, keep⟩
  apply hmiss
  use d
  apply And.intro hd
  apply And.intro (((decoder_graph hF w d i).mpr (Or.inl ⟨hd, hi, hw, he⟩)).symm)
  intro k hk hki
  obtain ⟨hy, hfy⟩ := decoder_spec hF hc hk
  exact ((decoder_graph hF _ d k).mpr (Or.inl ⟨hd, hk, hy, keep k hk hki _ hy hfy⟩)).symm

end Update

section Message

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme]

variable {F : V → V → V → Prop} {B b : V}

/-- A first gap exists. -/
lemma first_gap_exists [level.DefinableRel₃ F] (h : Misses F B b) :
    ∃ c < B, ∃ i ≤ b, ∃ w < B, FirstGap F B b c i w := by
  have hd : level.DefinablePred (fun a ↦ ∃ k ≤ b, ∃ z < B, Gap F B b a k z) := by
    unfold Gap
    definability
  obtain ⟨a, ha, hit⟩ := h
  obtain ⟨c, hc, hminc⟩ := least_number hd (x := a) hit
  have hcb : c < B := lt_of_le_of_lt (le_of_not_gt fun h ↦ hminc a h hit) ha
  have he : level.DefinablePred (fun k ↦ ∃ z < B, Gap F B b c k z) := by
    unfold Gap
    definability
  obtain ⟨k, hk, hit'⟩ := hc
  obtain ⟨i, hi, hmini⟩ := least_number he (x := k) hit'
  have hib : i ≤ b := le_trans (le_of_not_gt fun h ↦ hmini k h hit') hk
  have hf : level.DefinablePred (Gap F B b c i) := by
    unfold Gap
    definability
  obtain ⟨z, hz, hit''⟩ := hi
  obtain ⟨w, hw, hminw⟩ := least_number hf (x := z) hit''
  have hwb : w < B := lt_of_le_of_lt (le_of_not_gt fun h ↦ hminw z h hit'') hz
  use c
  exact ⟨hcb, i, hib, w, hwb, hw, hminc, hmini, hminw⟩


/-- The message is total, single-valued and missed by every code. -/
lemma message_missing [level.DefinableRel₃ F] (hb : 0 < b) (hB : Exponential b B)
    (hF : DecoderGraph F B b) : IsMissingTable F (Message F B b) B b := by
  obtain ⟨c, hc, i, hi, w, hw, h⟩ := first_gap_exists (graph_misses hb hB hF)
  have spec := message_iff hc hi hw h
  constructor
  · intro j hj
    by_cases hji : j = i
    · use w
      apply And.intro hw
      apply And.intro ((spec w j).mpr (Or.inl ⟨hji, rfl⟩))
      intro z hz
      exact ((spec z j).mp hz).elim (fun p ↦ p.right) (fun p ↦ (p.left hji).elim)
    · obtain ⟨y, hy, hv, uniq⟩ := hF c hc j hj
      use y
      apply And.intro hy
      apply And.intro ((spec y j).mpr (Or.inr ⟨hji, hy, hv⟩))
      intro z hz
      exact ((spec z j).mp hz).elim (fun p ↦ (hji p.left).elim)
        (fun p ↦ uniq z p.right.left p.right.right)
  · rintro ⟨d, hd, decode⟩
    apply h.left
    use d
    apply And.intro hd
    apply And.intro (decode i hi w hw ((spec w i).mpr (Or.inl ⟨rfl, rfl⟩)))
    intro k hk hki y hy hf
    exact decode k hk y hy ((spec y k).mpr (Or.inr ⟨hki, hy, hf⟩))

end Message

section Schema

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

/-- Every decoder graph `φ` that is total and single-valued within the bounds has `Misses`. -/
def updateFormula (φ : Semiformula language ℕ 3) : Formula language ℕ :=
  “∀ b, ∀ B, 0 < b → !(Semiformula.lMap embed exponentialDef.val) b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    ∃ c < B, ∃ i <⁺ b, ∃ w < B, ¬∃ d < B,
      !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def updateSentence (φ : Semiformula language ℕ 3) : Sentence language :=
  .univCl (updateFormula φ)

lemma models_updateSentence_iff (φ : Semiformula language ℕ 3) :
    V↓[language] ⊧ updateSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i ↦ φ.Eval ![y, c, i] e) B b →
      Misses (fun y c i ↦ φ.Eval ![y, c, i] e) B b := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, updateSentence, updateFormula,
    DecoderGraph, Misses, Semiformula.eval_substs, le_iff_lt_succ]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma graph_definable {φ : Semiformula language ℕ 3}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (e : ℕ → V) :
    level.DefinableRel₃ (fun y c i ↦ φ.Eval ![y, c, i] e) := by
  apply (Bounding.definable_of_hierarchy hφ e).of_iff
  intro v
  simp [← Matrix.fun_eq_vec_three]

/-- `theory` proves `updateSentence φ` for every bounded `φ`. -/
lemma update_provable {φ : Semiformula language ℕ 3}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) :
    theory ⊢ updateSentence φ := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_updateSentence_iff φ).mpr
  intro e b B hb hB hF
  have := graph_definable hφ e
  exact graph_misses hb hB hF

variable (φ : Semiformula language ℕ 3)

def gapFormula : Semiformula language ℕ 5 :=
  “B b c i w. ¬∃ d < B,
    !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def firstGapFormula : Semiformula language ℕ 5 :=
  “B b c i w. !(gapFormula φ) B b c i w ∧
    (∀ a < c, ¬∃ k <⁺ b, ∃ z < B, !(gapFormula φ) B b a k z) ∧
    (∀ k < i, ¬∃ z < B, !(gapFormula φ) B b c k z) ∧
    ∀ z < w, ¬!(gapFormula φ) B b c i z”

def messageFormula : Semiformula language ℕ 4 :=
  “B b y j. ∃ c < B, ∃ i <⁺ b, ∃ w < B, !(firstGapFormula φ) B b c i w ∧
    ((j = i ∧ y = w) ∨ (j ≠ i ∧ y < B ∧ !φ y c j))”

lemma message_bounded (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) :
    ℬ[<, language].Hierarchy 𝚺 0 (messageFormula φ) := by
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

def missingTableFormula (M : Semiformula language ℕ 4) : Formula language ℕ :=
  “∀ b, ∀ B, 0 < b → !(Semiformula.lMap embed exponentialDef.val) b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    (∀ j <⁺ b, ∃ y < B, !M B b y j ∧ ∀ z, !M B b z j → z = y) ∧
    ¬∃ d < B, ∀ j <⁺ b, ∀ y < B, !M B b y j → !φ y d j”

def messageSentence : Sentence language :=
  .univCl (missingTableFormula φ (messageFormula φ))

lemma models_messageSentence_iff :
    V↓[language] ⊧ messageSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i ↦ φ.Eval ![y, c, i] e) B b →
      IsMissingTable (fun y c i ↦ φ.Eval ![y, c, i] e)
        (Message (fun y c i ↦ φ.Eval ![y, c, i] e) B b) B b := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, messageSentence, missingTableFormula,
    DecoderGraph, IsMissingTable, Semiformula.eval_substs, eval_messageFormula, le_iff_lt_succ]

/-- `𝗜𝚺₀` proves `messageSentence φ` for every bounded `φ`. -/
lemma message_provable (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) : theory ⊢ messageSentence φ := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_messageSentence_iff φ).mpr
  intro e b B hb hB hF
  have := graph_definable hφ e
  exact message_missing hb hB hF

end Schema

end FFL.FirstOrder.Arithmetic.Relativized
