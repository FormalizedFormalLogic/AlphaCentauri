import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Basic
import BoundedPrimes.Iteration
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.MissingMessage
import BoundedPrimes.IterationSchema
import BoundedPrimes.PackingSchema
import BoundedPrimes.Column
import BoundedPrimes.CarryLaw
import BoundedPrimes.Sum
import BoundedPrimes.SumFormula
import BoundedPrimes.PolySum

/-! # Relativized short sums

Short iteration, packing, column counts, carries and bounded sums over the language with one extra predicate. -/

/-! ## Iteration -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {R : V → V → V → Prop} {I : V → V → V → V → Prop}
variable {k S K n h x j : V}

section

variable [level.DefinableRel₃ R]

instance block_definable (k S K : V) : level.DefinableRel₄ (Block R k S K) := by
  unfold Block BlockRun
  definability

/-- Record construction by bounded induction on the internal time j. -/
theorem block_run_exists (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) (a : V) (hx : x < S) (hj : j ≤ n) :
    ∀ w ≤ K, Exponential (k * j) w → ∃ c < w * S, BlockRun R k S K a x j c := by
  revert hj
  induction j using succ_induction
  · unfold BlockRun
    definability
  case zero =>
    intro _ w _ hw
    rw [mul_zero] at hw
    refine ⟨x, by simpa [hw.zero_uniq] using hx, mod_eq_self_of_lt hx, ?_⟩
    exact fun t ht => False.elim (not_lt_of_ge (Arithmetic.zero_le t) ht)
  case succ j ih =>
    intro hj w _ hw
    have hj' := (succ_le_iff_lt.mp hj).le
    obtain ⟨u, hu, he⟩ := place_exists hK hj'
    obtain ⟨c, hc, hr⟩ := ih hj' u hu he
    obtain ⟨y, ⟨hy, hstep⟩, _⟩ := r (a + j) _ (mod_lt (c / u) hs.range_pos)
    rw [hw.uniq (next_place he hs)]
    exact ⟨_, pack_lt hc hy, hr.append hs he hc hy hstep⟩

/-- A single packed block evaluates a time-dependent transition for every
length up to n. The graph itself is bounded by the explicit power witnesses. -/
theorem one_block (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) : Iteration R S n (Block R k S K) := by
  constructor
  · intro a j hj x hx
    obtain ⟨w, hw, he⟩ := place_exists hK hj
    obtain ⟨c, hc, hr⟩ := block_run_exists r hs hK a hx hj w hw he
    refine ⟨c / w % S, ⟨mod_lt _ hs.range_pos, w, hw, he, c, hc, hr, rfl⟩, ?_⟩
    rintro y ⟨_, v, _, hv, d, _, hd, rfl⟩
    rw [hv.uniq he]
    exact block_run_agrees r hs hK hj hd hr le_rfl w hw he
  · intro a x hx
    have h1 := pos_iff_one_le.mp hK.range_pos
    refine ⟨1, h1, by simp, x, by simpa using hx, ⟨mod_eq_self_of_lt hx, ?_⟩, ?_⟩
    · exact fun i hi => False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)
    · simp [hx]
  · rintro a j hj x hx y _ z hz ⟨w, hw, he, c, _, hr, rfl⟩ hstep
    have hn := next_place he hs
    have hw' := hn.monotone_le hK (Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hj))
    obtain ⟨d, hd, hd'⟩ := block_run_exists r hs hK a hx (lt_iff_succ_le.mp hj) _ hw' hn
    have e := block_run_agrees r hs hK hj.le hr
      (hd'.cut (le_of_lt (lt_add_one j))) le_rfl w hw he
    rw [e] at hstep
    refine ⟨_, hw', hn, d, hd, hd', ?_⟩
    exact (r (a + j) _ (mod_lt (d / w) hs.range_pos)).unique
      ⟨mod_lt _ hs.range_pos, hd'.2 j (lt_add_one j) w hw he⟩ ⟨hz, hstep⟩

end

instance jump_definable [level.DefinableRel₄ I] (n a : V) :
    level.DefinableRel₃ (Jump I n a) := by
  unfold Jump
  definability

instance boundary_definable [level.DefinableRel₄ I] (k S K n : V) :
    level.DefinableRel₄ (Boundary I k S K n) := by
  unfold Boundary Block BlockRun Jump
  definability

instance compose_definable [level.DefinableRel₄ I] (k S K n : V) :
    level.DefinableRel₄ (ComposeBlocks I k S K n) := by
  unfold ComposeBlocks
  definability

lemma jumps [level.DefinableRel₄ I] (it : Iteration R S n I)
    (hs : Exponential k S) (hK : Exponential (k * h) K) (a : V) :
    Iteration (Jump I n a) S h (Block (Jump I n a) k S K) :=
  one_block (fun t => it.total (a + n * t) n le_rfl) hs hK

/-- Composition multiplies the number of available steps by h.
The power witness for storing a single block of h transitions suffices. -/
theorem compose_iteration [level.DefinableRel₄ I] (it : Iteration R S n I)
    (hn : 0 < n) (hs : Exponential k S) (hK : Exponential (k * h) K) :
    Iteration R S (n * h) (ComposeBlocks I k S K n) := by
  constructor
  · intro a j hj x hx
    have hq : j / n ≤ h := by simpa [hn] using div_monotone hj n
    have hr := (mod_lt j hn).le
    obtain ⟨v, ⟨hv, hv'⟩, uv⟩ := (jumps it hs hK a).total 0 _ hq x hx
    obtain ⟨y, ⟨hy, hy'⟩, uy⟩ := it.total (a + n * (j / n)) _ hr v hv
    refine ⟨y, ⟨hy, v, hv, hv', hy'⟩, ?_⟩
    rintro z ⟨hz, w, hw, hw', hz'⟩
    rw [uv w ⟨hw, hw'⟩] at hz'
    exact uy z ⟨hz, hz'⟩
  · intro a x hx
    refine ⟨x, hx, ?_, ?_⟩
    · simpa [Boundary] using (jumps it hs hK a).zero 0 x hx
    · simpa using it.zero a x hx
  · rintro a j hj x hx y hy z hz ⟨v, hv, hv', hy'⟩ hz'
    have hq : j / n < h := div_lt_of_lt_mul (by rwa [mul_comm])
    have hr := mod_lt j hn
    have he : a + n * (j / n) + j % n = a + j := by rw [add_assoc, div_add_mod]
    have last := it.step (a + n * (j / n)) (j % n) hr v hv y hy z hz hy' (he.symm ▸ hz')
    have hj' : j + 1 = n * (j / n) + (j % n + 1) := by rw [← add_assoc, div_add_mod]
    rcases lt_or_eq_of_le (lt_iff_succ_le.mp hr) with lt | eq
    · unfold ComposeBlocks
      rw [hj', div_mul_add' _ _ lt, mod_mul_add' _ _ hn, mod_eq_self_of_lt lt]
      exact ⟨v, hv, hv', last⟩
    · rw [eq] at last
      have jump : Jump I n a (0 + j / n) v z := by simpa [Jump] using last
      have out := (jumps it hs hK a).step 0 (j / n) hq x hx v hv z hz hv' jump
      have hnext : j + 1 = n * (j / n + 1) := by rw [hj', eq, mul_add, mul_one]
      unfold ComposeBlocks
      rw [hnext, div_mul_right _ hn, mod_mul_self_right]
      exact ⟨z, hz, out, it.zero _ z hz⟩

omit [V↓[lang] ⊧* scheme] in
theorem iterGraph_definable [level.DefinableRel₃ R] (k S K h : V) (d : ℕ) :
    level.DefinableRel₄ (iterGraph R k S K h d) := by
  induction d with
  | zero => rw [iterGraph]; infer_instance
  | succ d ih =>
    rw [iterGraph]
    exact compose_definable _ _ _ _

/-- The same short power K works at every fixed standard depth d. -/
theorem short_iteration [level.DefinableRel₃ R] (r : Transition R S)
    (hh : 0 < h) (hs : Exponential k S) (hK : Exponential (k * h) K) (d : ℕ) :
    Iteration R S (h ^ (d + 1)) (iterGraph R k S K h d) := by
  induction d with
  | zero =>
    rw [iterGraph, pow_one]
    exact one_block r hs hK
  | succ d ih =>
    have := iterGraph_definable (R := R) k S K h d
    rw [iterGraph, pow_succ h (d + 1)]
    exact compose_iteration ih (pow_pos hh _) hs hK

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Iteration Schema -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

private theorem lifted_graph {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

def slotFormula : Semiformula lang ℕ 4 :=
  “y c u S. ∃ q <⁺ c, !(Semiformula.lMap embed divDef.val) q c u ∧ !(Semiformula.lMap embed remDef.val) y q S”

lemma eval_slotFormula (v : Fin 4 → V) (e : ℕ → V) :
    slotFormula.Eval v e ↔ v 0 = v 1 / v 2 % v 3 := by
  simp [slotFormula, eval_embed, Semiformula.eval_substs, lt_succ_iff_le]

def blockFormula (δ : Semiformula lang ℕ 8) : Semiformula lang ℕ 8 :=
  “k S K h a j x y. ∃ w <⁺ K, !(Semiformula.lMap embed exponentialDef.val) (k * j) w ∧
    ∃ c < w * S, (!(Semiformula.lMap embed remDef.val) x c S ∧
      ∀ t < j, ∀ u <⁺ K, !(Semiformula.lMap embed exponentialDef.val) (k * t) u →
        ∃ r <⁺ c, ∃ s <⁺ c, !slotFormula r c u S ∧ !slotFormula s c (u * S) S ∧
          !δ k S K h a t r s) ∧ !slotFormula y c w S”

theorem block_bounded {δ : Semiformula lang ℕ 8}
    (hd : ℬ[<, lang].Hierarchy 𝚺 0 δ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (blockFormula δ) := by
  simp [blockFormula, slotFormula, hd, lifted_graph, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

lemma eval_blockFormula (δ : Semiformula lang ℕ 8) (v : Fin 8 → V) (e : ℕ → V) :
    (blockFormula δ).Eval v e ↔
      Block (fun t r s => δ.Eval ![v 0, v 1, v 2, v 3, v 4, t, r, s] e)
        (v 0) (v 1) (v 2) 0 (v 5) (v 6) (v 7) := by
  have bound : ∀ c u S : V, c / u % S ≤ c :=
    fun c u S => (mod_le (c / u) S).trans (div_le c u)
  simp [blockFormula, eval_embed, lt_succ_iff_le, Block, BlockRun, eval_slotFormula, Semiformula.eval_substs,
    Matrix.comp_vecCons'', eq_comm (a := v 6), eq_comm (a := v 7), bound]

def basicStep (φ : Semiformula lang ℕ 3) : Semiformula lang ℕ 8 :=
  “k S K h a t r s. !φ (a + t) r s”

def jumpFormula (I : Semiformula lang ℕ 8) (d : ℕ) : Semiformula lang ℕ 8 :=
  “k S K h a t r s. !I k S K h (a + !((powerTerm d).lMap embed) h * t) (!((powerTerm d).lMap embed) h) r s”

def joinFormula (I : Semiformula lang ℕ 8) (d : ℕ) : Semiformula lang ℕ 8 :=
  “k S K h a j x y. ∃ q <⁺ j, ∃ r <⁺ j, !(Semiformula.lMap embed divDef.val) q j (!((powerTerm d).lMap embed) h) ∧
    !(Semiformula.lMap embed remDef.val) r j (!((powerTerm d).lMap embed) h) ∧ ∃ v < S,
      !(blockFormula (jumpFormula I d)) k S K h a q x v ∧
      !I k S K h (a + !((powerTerm d).lMap embed) h * q) r v y”

theorem join_bounded {I : Semiformula lang ℕ 8}
    (hi : ℬ[<, lang].Hierarchy 𝚺 0 I) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (joinFormula I d) := by
  have hj : ℬ[<, lang].Hierarchy 𝚺 0 (jumpFormula I d) := by simp [jumpFormula, hi]
  simp [joinFormula, lifted_graph, hi, block_bounded hj]

def iterationFormula (φ : Semiformula lang ℕ 3) : ℕ → Semiformula lang ℕ 8
  | 0 => blockFormula (basicStep φ)
  | d + 1 => joinFormula (iterationFormula φ d) (d + 1)

theorem iteration_bounded {φ : Semiformula lang ℕ 3}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (iterationFormula φ d) := by
  induction d with
  | zero =>
    rw [iterationFormula]
    apply block_bounded
    simp [basicStep, hφ]
  | succ d ih =>
    rw [iterationFormula]
    exact join_bounded ih _

/-- Evaluation is uniform in the widths, sizes, initial time and state. -/
theorem eval_iterationFormula (φ : Semiformula lang ℕ 3) (d : ℕ)
    (v : Fin 8 → V) (e : ℕ → V) :
    (iterationFormula φ d).Eval v e ↔
      iterGraph (fun t x y => φ.Eval ![t, x, y] e)
        (v 0) (v 1) (v 2) (v 3) d (v 4) (v 5) (v 6) (v 7) := by
  induction d generalizing v with
  | zero =>
    rw [iterationFormula, iterGraph, eval_blockFormula]
    simp [basicStep, Block, BlockRun, Semiformula.eval_substs]
  | succ d ih =>
    rw [iterationFormula, iterGraph]
    simp [joinFormula, eval_embed, val_embed, lt_succ_iff_le, ComposeBlocks, Boundary, eval_blockFormula, jumpFormula,
      Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', ih]
    rfl


def iterationSpec (φ : Semiformula lang ℕ 3) (I : Semiformula lang ℕ 8)
    (d : ℕ) : Formula lang ℕ :=
  “∀ k, ∀ S, ∀ K, ∀ h,
    0 < h → !(Semiformula.lMap embed exponentialDef.val) k S → !(Semiformula.lMap embed exponentialDef.val) (k * h) K →
    (∀ t, ∀ x < S, ∃ y < S, !φ t x y ∧ ∀ z < S, !φ t x z → z = y) →
    (∀ a, ∀ j <⁺ (!((powerTerm (d + 1)).lMap embed) h), ∀ x < S, ∃ y < S,
      !I k S K h a j x y ∧ ∀ z < S, !I k S K h a j x z → z = y) ∧
    (∀ a, ∀ x < S, !I k S K h a 0 x x) ∧
    (∀ a, ∀ j < (!((powerTerm (d + 1)).lMap embed) h), ∀ x < S, ∀ y < S, ∀ z < S,
      !I k S K h a j x y → !φ (a + j) y z → !I k S K h a (j + 1) x z)”

def iterationSentence (φ : Semiformula lang ℕ 3) (d : ℕ) : Sentence lang :=
  .univCl (iterationSpec φ (iterationFormula φ d) d)

theorem models_iterationSentence_iff (φ : Semiformula lang ℕ 3) (d : ℕ) :
    V↓[lang] ⊧ iterationSentence φ d ↔ ∀ (e : ℕ → V) (k S K h : V),
      0 < h → Exponential k S → Exponential (k * h) K →
      Transition (fun t x y => φ.Eval ![t, x, y] e) S →
      Iteration (fun t x y => φ.Eval ![t, x, y] e) S (h ^ (d + 1))
        (iterGraph (fun t x y => φ.Eval ![t, x, y] e) k S K h d) := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, iterationSentence, iterationSpec,
    Semiterm.val_substs, val_embed, lt_succ_iff_le, val_powerTerm, Matrix.comp_vecCons'', eval_iterationFormula,
    Semiformula.eval_substs, iteration_iff, Transition, bounded_unique_iff]

theorem iteration_provable {φ : Semiformula lang ℕ 3}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    theory ⊢ iterationSentence φ d := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_iterationSentence_iff φ d).mpr
  intro e k S K h hh hs hK ht
  have := graph_definable hφ e
  exact short_iteration ht hh hs hK d


end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Packing -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {k n K S : V}

/-- One word may be chosen at each location by any bounded relation. -/
theorem pack_words {F : V → V → Prop} [level.DefinableRel F]
    (hs : Exponential k S) (hK : Exponential (k * n) K)
    (total : ∀ i < n, ∃ y < S, F i y) :
    ∃ c < K, ∀ i < n, ∀ u ≤ K, Exponential (k * i) u → F i (c / u % S) := by
  suffices ∀ j ≤ n, ∀ w ≤ K, Exponential (k * j) w →
      ∃ c < w, ∀ i < j, ∀ u ≤ K, Exponential (k * i) u → F i (c / u % S) from
    this n le_rfl K le_rfl hK
  intro j
  induction j using succ_induction
  · definability
  case zero =>
    intro _ w _ hw
    exact ⟨0, hw.range_pos, fun i hi => False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)⟩
  case succ j ih =>
    intro hj w _ hw
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨v, hv, he⟩ := place_exists hK hj'.le
    obtain ⟨c, hc, h⟩ := ih hj'.le v hv he
    obtain ⟨y, hy, hf⟩ := total j hj'
    rw [hw.uniq (next_place he hs)]
    refine ⟨_, pack_lt hc hy, ?_⟩
    intro i hi u hu hu'
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
    · rw [slot_stable hu'.range_pos hs.range_pos
        (dvd_mul_of_dvd_left (place_dvd hs hu' he lt) y) c]
      exact h i lt u hu hu'
    · rw [hu'.uniq he, div_add_mul_self' _ _ he.range_pos,
        div_eq_zero_of_lt _ hc, zero_add, mod_eq_self_of_lt hy]
      exact hf

/-- Every bounded predicate on the positions of an available word gives one
and only one word. The exponent n is an element of the model. -/
theorem bit_comprehension {P : V → Prop} [level.DefinablePred P]
    (hK : Exponential n K) :
    ∃! c, c < K ∧ ∀ i < n, (digit i c = 1 ↔ P i) := by
  have hK' : Exponential (1 * n) K := by simpa using hK
  let F : V → V → Prop := fun i y => y = 1 ↔ P i
  have hd : level.DefinableRel F := by
    unfold F
    simp only [iff_iff_implies_and_implies]
    definability
  have total : ∀ i < n, ∃ y < 2, F i y := by
    intro i _
    by_cases h : P i
    · exact ⟨1, one_lt_two, by simp [F, h]⟩
    · exact ⟨0, by simp, by simp [F, h]⟩
  obtain ⟨c, hc, h⟩ := pack_words Exponential.exponential_one_two hK' total
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨u, hu, he⟩ := place_exists hK' hi.le
    rw [digit_eq (show Exponential i u by simpa using he)]
    exact h i hi u hu he
  rintro d ⟨hdk, hbits⟩
  apply packed_ext Exponential.exponential_one_two hK' hdk hc
  intro i hi u hu he
  have e := (hbits i hi).trans (show c / u % 2 = 1 ↔ P i from h i hi u hu he).symm
  rw [digit_eq (show Exponential i u by simpa using he)] at e
  rcases mod_two (d / u) with h₀ | h₁
  · exact h₀.trans (mod_two_not_one_iff.mp (fun h' => zero_ne_one (h₀.symm.trans (e.mpr h')))).symm
  · exact h₁.trans (e.mp h₁).symm

/-- An actual free oracle row, on a prefix that fits into one word. -/
theorem row_word (x : V) (hK : Exponential n K) :
    ∃! c, c < K ∧ ∀ i < n, (digit i c = 1 ↔ rel x i) := by
  have : level.DefinablePred (rel x) := by definability
  exact bit_comprehension hK

def codesBits (φ : Semiformula lang ℕ 1) : Semiformula lang ℕ 2 :=
  “c n. ∀ i < n, !(Semiformula.lMap embed digitDef.val) 1 i c ↔ !φ i”

def comprehensionFormula (φ : Semiformula lang ℕ 1) : Formula lang ℕ :=
  “∀ n, ∀ K, !(Semiformula.lMap embed exponentialDef.val) n K →
    ∃ c < K, !(codesBits φ) c n ∧ ∀ d < K, !(codesBits φ) d n → d = c”

def comprehensionSentence (φ : Semiformula lang ℕ 1) : Sentence lang :=
  .univCl (comprehensionFormula φ)

omit [V↓[lang] ⊧* scheme] in
theorem models_comprehensionSentence_iff (φ : Semiformula lang ℕ 1) :
    V↓[lang] ⊧ comprehensionSentence φ ↔ ∀ (e : ℕ → V) (n K : V),
      Exponential n K → WordExists (fun i => φ.Eval ![i] e) n K := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, comprehensionSentence, comprehensionFormula,
    WordExists, codesBits, Semiformula.eval_substs, bounded_unique_iff, eq_comm (a := (1 : V))]

theorem comprehension_provable {φ : Semiformula lang ℕ 1}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) :
    theory ⊢ comprehensionSentence φ := by
  simp only [provable_iff, models_comprehensionSentence_iff]
  intro V _ _ _ _ e n K hK
  have : level.DefinablePred (fun i => φ.Eval ![i] e) :=
    Bounding.definablePred_of_hierarchy hφ e
  exact bit_comprehension (P := fun i => φ.Eval ![i] e) hK

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Columns -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

section

variable {P : V → Prop} {S k K h N n x : V} {d : ℕ}

instance countStep_definable [level.DefinablePred P] (S : V) :
    level.DefinableRel₃ (CountStep P S) := by
  unfold CountStep
  definability

instance bitCount_definable [level.DefinablePred P] (k S K h : V) (d : ℕ) :
    level.DefinableRel (BitCount P k S K h d) := by
  have := iterGraph_definable (R := CountStep P S) k S K h d
  unfold BitCount
  definability

variable [level.DefinablePred P]

theorem count_total (s : Short k S K h d N) (hn : n ≤ N) :
    ∃! y, BitCount P k S K h d n y :=
  (short_iteration (count_transition P S) s.positive s.states s.record d).total
    0 n (hn.trans s.steps) 0 s.states.range_pos

theorem count_zero (s : Short k S K h d N) : BitCount P k S K h d 0 0 :=
  ⟨s.states.range_pos,
    (short_iteration (count_transition P S) s.positive s.states s.record d).zero
      0 0 s.states.range_pos⟩

lemma count_next (s : Short k S K h d N) (hn : n < N)
    (hx : BitCount P k S K h d n x) (hxn : x ≤ n) :
    (P n → BitCount P k S K h d (n + 1) (x + 1)) ∧
    (¬P n → BitCount P k S K h d (n + 1) x) := by
  have ht := lt_of_lt_of_le hn s.steps
  have room := lt_of_le_of_lt (lt_iff_succ_le.mp (lt_of_le_of_lt hxn hn)) s.room
  have step := (short_iteration (count_transition P S) s.positive s.states s.record d).step
    0 n ht 0 s.states.range_pos x hx.1
  rw [zero_add] at step
  exact ⟨fun p => ⟨room, step _ room hx.2 (Or.inl ⟨p, room, rfl⟩)⟩,
    fun p => ⟨hx.1, step _ hx.1 hx.2 (Or.inr ⟨fun h => p h.1, rfl⟩)⟩⟩

theorem count_bound (s : Short k S K h d N) (hn : n ≤ N)
    (hx : BitCount P k S K h d n x) : x ≤ n := by
  suffices ∃ y ≤ n, BitCount P k S K h d n y by
    obtain ⟨y, hy, hit⟩ := this
    exact ((count_total s hn).unique hx hit).le.trans hy
  clear hx
  revert hn
  induction n using succ_induction
  · definability
  case zero => exact fun _ => ⟨0, le_rfl, count_zero s⟩
  case succ n ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨y, hy, hit⟩ := ih lt.le
    have e := count_next s lt hit hy
    by_cases p : P n
    · exact ⟨y + 1, add_le_add_left hy _, e.1 p⟩
    · exact ⟨y, hy.trans (lt_add_one n).le, e.2 p⟩

theorem count_recurrence (s : Short k S K h d N) (hn : n < N)
    (hx : BitCount P k S K h d n x) :
    (P n → BitCount P k S K h d (n + 1) (x + 1)) ∧
    (¬P n → BitCount P k S K h d (n + 1) x) :=
  count_next s hn hx (count_bound s hn.le hx)

end

variable {F : V → V → Prop} {k S K h B N j m x y : V} {d : ℕ}

instance onBit_definable [level.DefinableRel F] (B j : V) :
    level.DefinablePred (OnBit F B j) := by
  unfold OnBit
  definability

theorem column_total [level.DefinableRel F] (s : Short k S K h d N)
    (hm : m ≤ N) (j : V) : ∃! y, Column F k S K h B d j m y :=
  count_total s hm

theorem column_next [level.DefinableRel F] (s : Short k S K h d N)
    (rows : Entries F N B) (hm : m < N) (hx : x < B) (hf : F m x)
    (hy : Column F k S K h B d j m y) :
    Column F k S K h B d j (m + 1) (y + digit j x) := by
  have next := count_recurrence s hm hy
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j x) with e | e
  · have off : ¬ OnBit F B j m := by
      rintro ⟨v, hv, hfv, he⟩
      rw [(rows m hm).unique ⟨hv, hfv⟩ ⟨hx, hf⟩, e] at he
      exact zero_ne_one he
    rw [e, add_zero]
    exact next.2 off
  · rw [e]
    exact next.1 ⟨x, hx, hf, e⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Carry -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {A D : V → V → Prop} {S k K h b B j x z : V} {d : ℕ}

section

variable [level.DefinableRel A]

instance carryStep_definable (S : V) : level.DefinableRel₃ (CarryStep A S) := by
  unfold CarryStep
  definability

instance carry_definable (k S K h : V) (d : ℕ) :
    level.DefinableRel (Carry A k S K h d) := by
  have := iterGraph_definable (R := CarryStep A S) k S K h d
  unfold Carry
  definability

theorem carry_total (r : Width k S K h d b B) (ha : SmallColumns A S)
    (hj : j ≤ b) : ∃! x, Carry A k S K h d j x :=
  (short_iteration (carry_transition ha) r.positive r.states r.record d).total
    0 j (hj.trans r.steps) 0 r.states.range_pos

theorem carry_zero (r : Width k S K h d b B) (ha : SmallColumns A S) :
    Carry A k S K h d 0 0 :=
  ⟨r.states.range_pos,
    (short_iteration (carry_transition ha) r.positive r.states r.record d).zero
      0 0 r.states.range_pos⟩

theorem carry_next (r : Width k S K h d b B) (ha : SmallColumns A S)
    (hj : j < b) (hx : Carry A k S K h d j x) (hz : z < S) (hcol : A j z) :
    Carry A k S K h d (j + 1) ((x + z) / 2) := by
  have step := (short_iteration (carry_transition ha) r.positive r.states r.record d).step
    0 j (lt_of_lt_of_le hj r.steps) 0 r.states.range_pos x hx.1 _ (half_lt hx.1 hz) hx.2
  rw [zero_add] at step
  exact ⟨half_lt hx.1 hz, step ⟨z, hz, hcol, rfl⟩⟩

theorem low_word_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ l < B, LowWord A (Carry A k S K h d) S b l := by
  let P := fun j => ∃ x < S, Carry A k S K h d j x ∧ ∃ z < S, A j z ∧ (x + z) % 2 = 1
  have hd : level.DefinablePred P := by
    unfold P
    definability
  obtain ⟨l, ⟨hl, bits⟩, _⟩ := bit_comprehension (P := P) r.word
  refine ⟨l, hl, ?_⟩
  intro j hj x hx hc z hz hcol
  have he : digit j l = 1 ↔ (x + z) % 2 = 1 := by
    rw [bits j hj]
    constructor
    · rintro ⟨u, _, hu, w, hw, hw', e⟩
      rw [(carry_total r ha hj.le).unique hu hc, (ha j).unique ⟨hw, hw'⟩ ⟨hz, hcol⟩] at e
      exact e
    · exact fun e => ⟨x, hx, hc, z, hz, hcol, e⟩
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j l) with e | e
  · exact e.trans (mod_two_not_one_iff.mp (fun h => zero_ne_one (e.symm.trans (he.mpr h)))).symm
  · exact e.trans (he.mp e).symm

theorem readout_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ y < B * S, Readout A k S K h d b B y := by
  obtain ⟨l, hl, low⟩ := low_word_exists r ha
  obtain ⟨x, hx⟩ := (carry_total r ha le_rfl).exists
  exact ⟨_, pack_lt hl hx.1, l, hl, low, x, hx.1, hx, rfl⟩

end

variable [level.DefinableRel A] [level.DefinableRel D]

/-- Change from column counts A to D by adding the digits of v. -/
theorem readout_add (r : Width k S K h d b B)
    (ha : SmallColumns A S) (hd : SmallColumns D S)
    {v y y' : V} (hv : v < B)
    (inc : ∀ j < b, ∀ z < S, A j z → z + digit j v < S ∧ D j (z + digit j v))
    (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout D k S K h d b B y') : y' = y + v := by
  obtain ⟨l, hl, low, c, _, hc, rfl⟩ := h₁
  obtain ⟨l', hl', low', c', _, hc', rfl⟩ := h₂
  suffices ∀ j ≤ b, ∀ w ≤ B, Exponential j w →
      ∃ x < S, Carry A k S K h d j x ∧
        ∃ x' < S, Carry D k S K h d j x' ∧
          l' % w + w * x' = l % w + w * x + v % w by
    obtain ⟨x, _, hx, x', _, hx', eq⟩ := this b le_rfl B le_rfl r.word
    rw [(carry_total r ha le_rfl).unique hx hc, (carry_total r hd le_rfl).unique hx' hc',
      mod_eq_self_of_lt hl, mod_eq_self_of_lt hl', mod_eq_self_of_lt hv] at eq
    exact eq
  intro j
  induction j using succ_induction
  · definability
  case zero =>
    intro _ w _ hw
    exact ⟨0, r.states.range_pos, carry_zero r ha, 0, r.states.range_pos, carry_zero r hd,
      by simp [hw.zero_uniq]⟩
  case succ j ih =>
    intro hj w _ hw
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨u, ⟨hu, he⟩, _⟩ := power_initial_segment r.word hj'.le
    obtain ⟨x, hx, hcx, x', hx', hcx', eq⟩ := ih hj'.le u hu he
    obtain ⟨z, ⟨hz, hcol⟩, _⟩ := ha j
    obtain ⟨hz', hcol'⟩ := inc j hj' z hz hcol
    have step := carry_next r ha hj' hcx hz hcol
    have step' := carry_next r hd hj' hcx' hz' hcol'
    refine ⟨_, step.1, step, _, step'.1, step', ?_⟩
    rw [hw.uniq he.succ,
      column_value_next he (low' j hj' x' hx' hcx' _ hz' hcol'),
      column_value_next he (low j hj' x hx hcx _ hz hcol),
      eq, low_next he v, mul_add]
    ac_rfl

theorem readout_unique (r : Width k S K h d b B) (ha : SmallColumns A S)
    {y y' : V} (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout A k S K h d b B y') : y = y' := by
  have inc : ∀ j < b, ∀ z < S, A j z → z + digit j 0 < S ∧ A j (z + digit j 0) := by
    intro j _ z hz hf
    simpa [digit_zero] using And.intro hz hf
  simpa using readout_add r ha ha r.word.range_pos inc h₂ h₁

theorem readout_zero (r : Width k S K h d b B) (ha : SmallColumns A S)
    (zero : ∀ j, A j 0) : Readout A k S K h d b B 0 := by
  have always : ∀ j ≤ b, Carry A k S K h d j 0 := by
    intro j
    induction j using succ_induction
    · definability
    case zero => exact fun _ => carry_zero r ha
    case succ j ih =>
      intro h
      have lt := succ_le_iff_lt.mp h
      simpa using carry_next r ha lt (ih lt.le) r.states.range_pos (zero j)
  refine ⟨0, r.word.range_pos, ?_, 0, r.states.range_pos, always b le_rfl, by simp⟩
  intro j hj x _ hcx z hz hcol
  rw [(carry_total r ha hj.le).unique hcx (always j hj.le),
    (ha j).unique ⟨hz, hcol⟩ ⟨r.states.range_pos, zero j⟩]
  simp [digit_zero]

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Sum -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {F A : V → V → Prop} {S k K h b B N m y : V} {d : ℕ}

theorem prefix_bound [level.DefinableRel A] (p : PrefixSum F N B A)
    (rows : Entries F N B) (hm : m ≤ N) (hy : A m y) : y ≤ m * B := by
  suffices ∃ z ≤ m * B, A m z by
    obtain ⟨z, hz, h⟩ := this
    exact ((p.total m hm).unique hy h).le.trans hz
  clear hy
  revert hm
  induction m using succ_induction
  · definability
  case zero => exact fun _ => ⟨0, Arithmetic.zero_le _, p.zero⟩
  case succ m ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨z, hz, hit⟩ := ih lt.le
    obtain ⟨v, ⟨hv, hf⟩, _⟩ := rows m lt
    refine ⟨_, ?_, p.next m lt v hv hf z hit⟩
    rw [add_mul, one_mul]
    exact (add_le_add_left hz v).trans (add_le_add_right hv.le _)

variable [level.DefinableRel F]

lemma columns_small (s : Short k S K h d N) (hm : m ≤ N) :
    SmallColumns (fun j => Column F k S K h B d j m) S := by
  intro j
  obtain ⟨z, hz, uniq⟩ := column_total (F := F) (B := B) s hm j
  exact ⟨z, ⟨hz.1, hz⟩, fun x hx => uniq x hx.2⟩

instance column_at_prefix [level.DefinableRel₃ (Column F k S K h B d)] (m : V) :
    level.DefinableRel (fun j => Column F k S K h B d j m) := by
  definability

/-- The nonstandard recurrence for long entries using only small states.
The uniformity hypothesis on columns is proved for every bounded input
formula by column_uniform. -/
theorem short_sum [level.DefinableRel₃ (Column F k S K h B d)]
    (s : Short k S K h d N) (r : Width k S K h d b B) (rows : Entries F N B) :
    PrefixSum F N B (SumGraph F k S K h d b B) := by
  constructor
  · intro m hm
    have sm := columns_small (F := F) (B := B) s hm
    obtain ⟨y, _, hy⟩ := readout_exists r sm
    exact ⟨y, hy, fun z hz => readout_unique r sm hz hy⟩
  · exact readout_zero r (columns_small s (Arithmetic.zero_le N)) (fun _ => count_zero s)
  · intro m hm x hx hf y hy
    have sm := columns_small (F := F) (B := B) s hm.le
    have sn := columns_small (F := F) (B := B) s (lt_iff_succ_le.mp hm)
    obtain ⟨y', _, hy'⟩ := readout_exists r sn
    have inc : ∀ j < b, ∀ z < S, Column F k S K h B d j m z →
        z + digit j x < S ∧ Column F k S K h B d j (m + 1) (z + digit j x) := by
      intro j _ z _ hz
      have step := column_next s rows hm hx hf hz
      exact ⟨step.1, step⟩
    have eq := readout_add r sm sn hx inc hy hy'
    rw [← eq]
    exact hy'

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Sum Formula -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private theorem bounded_builtin {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

attribute [local simp] bounded_builtin eval_embed

/-- Turn the first free variable into the first argument of a formula. -/
def expose {n : ℕ} (φ : Semiformula lang ℕ n) : Semiformula lang ℕ (n + 1) :=
  Rew.rewrite (fun i : ℕ => Nat.casesOn i (#0) (fun j => &j)) ▹ (Rew.bShift ▹ φ)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_expose {n : ℕ} (φ : Semiformula lang ℕ n) (v : Fin n → V)
    (a : V) (e : ℕ → V) :
    (expose φ).Eval (a :> v) e ↔ φ.Eval v (a :>ₙ e) := by
  rw [expose, Semiformula.eval_rewrite, Semiformula.eval_bShift]
  apply iff_of_eq
  congr 2
  funext i
  cases i <;> simp

@[simp] theorem expose_bounded {n : ℕ} {φ : Semiformula lang ℕ n} :
    ℬ[<, lang].Hierarchy 𝚺 0 (expose φ) ↔ ℬ[<, lang].Hierarchy 𝚺 0 φ := by
  simp [expose]

/-- Reserve the first six free positions for j, k, S, K, h, B. -/
def liftSix {n : ℕ} (φ : Semiformula lang ℕ n) : Semiformula lang ℕ n :=
  Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ φ)))))

def columnStepFormula (φ : Semiformula lang ℕ 2) : Semiformula lang ℕ 3 :=
  “t x y. ((∃ v < &5, !(liftSix φ) t v ∧ !(Semiformula.lMap embed digitDef.val) 1 &0 v) ∧ x + 1 < &2 ∧ y = x + 1) ∨
    (¬((∃ v < &5, !(liftSix φ) t v ∧ !(Semiformula.lMap embed digitDef.val) 1 &0 v) ∧ x + 1 < &2) ∧ y = x)”

def columnFormula (φ : Semiformula lang ℕ 2) (d : ℕ) : Semiformula lang ℕ 3 :=
  expose (n := 2) “m y. y < &2 ∧
    !(iterationFormula (columnStepFormula φ) d) &1 &2 &3 &4 0 m 0 y”

theorem column_bounded {φ : Semiformula lang ℕ 2}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (columnFormula φ d) := by
  have hs : ℬ[<, lang].Hierarchy 𝚺 0 (columnStepFormula φ) := by
    simp [columnStepFormula, liftSix, Bounding.Hierarchy.pi_zero_iff_sigma_zero, hφ]
  simp [columnFormula, iteration_bounded hs]

theorem eval_columnFormula (φ : Semiformula lang ℕ 2) (d : ℕ)
    (k S K h B j m y : V) (e : ℕ → V) :
    (columnFormula φ d).Eval ![j, m, y] (sumEnv k S K h B e) ↔
      Column (fun t v => φ.Eval ![t,v] e) k S K h B d j m y := by
  rw [columnFormula, eval_expose]
  simp [sumEnv, eval_iterationFormula, Matrix.comp_vecCons'', columnStepFormula,
    liftSix, Column, BitCount, eq_comm (a := (1 : V))]
  intro _
  suffices (fun t x y => ((∃ v < B, φ.Eval ![t,v] e ∧ digit j v = 1) ∧ x + 1 < S ∧ y = x + 1) ∨
    (((∀ v < B, φ.Eval ![t,v] e → ¬digit j v = 1) ∨ S ≤ x + 1) ∧ y = x)) =
      CountStep (OnBit (fun t v => φ.Eval ![t,v] e) B j) S by rw [this]
  funext t x y
  rw [CountStep, Classical.not_and_iff_not_or_not]
  simp [OnBit]

theorem column_uniform {φ : Semiformula lang ℕ 2}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ)
    (k S K h B : V) (e : ℕ → V) :
    level.DefinableRel₃ (Column (fun t v => φ.Eval ![t,v] e) k S K h B d) := by
  apply (Bounding.definable_of_hierarchy (column_bounded hφ d) (sumEnv k S K h B e)).of_iff
  intro v
  simpa [← Matrix.fun_eq_vec_three] using
    (eval_columnFormula φ d k S K h B (v 0) (v 1) (v 2) e).symm

def carryStepFormula (φ : Semiformula lang ℕ 2) (d : ℕ) :
    Semiformula lang ℕ 3 :=
  “j x y. ∃ z < &2, !(Rew.shift ▹ columnFormula φ d) j &0 z ∧ !(Semiformula.lMap embed divDef.val) y (x + z) 2”

def carryFormula (φ : Semiformula lang ℕ 2) (d : ℕ) :
    Semiformula lang ℕ 3 :=
  expose (n := 2) “j x. x < &2 ∧
    !(iterationFormula (carryStepFormula φ d) d) &1 &2 &3 &4 0 j 0 x”

def sumCore (φ : Semiformula lang ℕ 2) (d : ℕ) :
    Semiformula lang ℕ 3 :=
  “b m y. ∃ l < &4,
    (∀ j < b, ∀ x < &1, !(carryFormula φ d) m j x →
      ∀ z < &1, !(columnFormula φ d) j m z →
        ∃ a < 2, !(Semiformula.lMap embed digitDef.val) a j l ∧ !(Semiformula.lMap embed remDef.val) a (x + z) 2) ∧
    ∃ c < &1, !(carryFormula φ d) m b c ∧ y = l + &4 * c”

def withSizes (f : Semiformula lang ℕ 3) : Semiformula lang ℕ 8 :=
  “k S K h B b m y.
    !(expose (expose (expose (expose (expose f))))) B h K S k b m y”

def sumFormula (φ : Semiformula lang ℕ 2) (d : ℕ) : Semiformula lang ℕ 8 :=
  withSizes (sumCore φ d)

variable {φ : Semiformula lang ℕ 2}

theorem carry_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (carryFormula φ d) := by
  have ht : ℬ[<, lang].Hierarchy 𝚺 0 (carryStepFormula φ d) := by
    simp [carryStepFormula, column_bounded hφ]
  simp [carryFormula, iteration_bounded ht]

theorem sumCore_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (sumCore φ d) := by
  simp [sumCore, Bounding.Hierarchy.pi_zero_iff_sigma_zero, column_bounded hφ, carry_bounded hφ]

/-- Every fixed depth and bounded summand formula give a bounded sum formula. -/
theorem sum_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (sumFormula φ d) := by
  simp [sumFormula, withSizes, sumCore_bounded hφ]

variable (φ) (d : ℕ) (k S K h B b m j x y : V) (e : ℕ → V)

lemma eval_carryStepFormula :
    (carryStepFormula φ d).Eval ![j,x,y] (m :>ₙ sumEnv k S K h B e) ↔
      CarryStep (fun i => Column (fun t v => φ.Eval ![t,v] e) k S K h B d i m) S j x y := by
  have env : sumEnv k S K h B e 1 = S := rfl
  simp [carryStepFormula, CarryStep, env, eval_columnFormula]

theorem eval_carryFormula :
    (carryFormula φ d).Eval ![m,j,x] (sumEnv k S K h B e) ↔
      Carry (fun i => Column (fun t v => φ.Eval ![t,v] e) k S K h B d i m)
        k S K h d j x := by
  rw [carryFormula, eval_expose]
  have env₀ : sumEnv k S K h B e 0 = k := rfl
  have env₁ : sumEnv k S K h B e 1 = S := rfl
  have env₂ : sumEnv k S K h B e 2 = K := rfl
  have env₃ : sumEnv k S K h B e 3 = h := rfl
  simp [env₀, env₁, env₂, env₃, eval_iterationFormula, Matrix.comp_vecCons'',
    eval_carryStepFormula, Carry]

lemma eval_sumCore :
    (sumCore φ d).Eval ![b,m,y] (sumEnv k S K h B e) ↔
      SumGraph (fun t v => φ.Eval ![t,v] e) k S K h d b B m y := by
  have env₁ : sumEnv k S K h B e 1 = S := rfl
  have env₄ : sumEnv k S K h B e 4 = B := rfl
  have bit : ∀ i l x : V, digit i l = x % 2 ↔ x % 2 = digit i l := fun _ _ _ => eq_comm
  simp [sumCore, env₁, env₄, eval_carryFormula, eval_columnFormula, SumGraph,
    Readout, LowWord, bit]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_withSizes (f : Semiformula lang ℕ 3) (v : Fin 8 → V) :
    (withSizes f).Eval v e ↔
      f.Eval ![v 5,v 6,v 7] (sumEnv (v 0) (v 1) (v 2) (v 3) (v 4) e) := by
  simp [withSizes, Matrix.comp_vecCons'', eval_expose, sumEnv]

theorem eval_sumFormula (v : Fin 8 → V) :
    (sumFormula φ d).Eval v e ↔
      SumGraph (fun t z => φ.Eval ![t,z] e)
        (v 0) (v 1) (v 2) (v 3) d (v 5) (v 4) (v 6) (v 7) := by
  rw [sumFormula, eval_withSizes, eval_sumCore]

/-- Boundedness in the prefix length and output with all other arguments fixed. -/
theorem sum_uniform {ψ : Semiformula lang ℕ 2}
    (hψ : ℬ[<, lang].Hierarchy 𝚺 0 ψ) :
    level.DefinableRel (SumGraph (fun t z => ψ.Eval ![t,z] e) k S K h d b B) := by
  let f : Semiformula lang ℕ 2 := “m y. !(Rew.shift ▹ sumCore ψ d) &0 m y”
  have hf : ℬ[<, lang].Hierarchy 𝚺 0 f := by simp [f, sumCore_bounded hψ]
  apply (Bounding.definableRel_of_hierarchy hf (b :>ₙ sumEnv k S K h B e)).of_iff
  intro v
  simp [f, eval_sumCore]

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Poly Sum -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc
  eval_embed val_embed

section

variable [V↓[lang] ⊧* scheme]

def SumStatement (φ : Semiformula lang ℕ 2) (d : ℕ) (M : Type*)
    [ORingStructure M] [Oracle M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (k S K h B b N : M),
    0 < h → Exponential k S → Exponential (k * h) K → Exponential b B →
    N < S → N ≤ h ^ (d + 1) → b ≤ h ^ (d + 1) →
    Entries (fun t v => φ.Eval ![t,v] e) N B →
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (SumGraph (fun t v => φ.Eval ![t,v] e) k S K h d b B) N B

theorem sum_statement {φ : Semiformula lang ℕ 2}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) : SumStatement φ d V := by
  intro e k S K h B b N hh hs hK hB hN hn hb rows
  have hf : level.DefinableRel (fun t v => φ.Eval ![t,v] e) :=
    Bounding.definableRel_of_hierarchy hφ e
  have hc := column_uniform hφ d k S K h B e
  have ha := sum_uniform d k S K h B b e hφ
  have s : Short k S K h d N := ⟨hh, hs, hK, hn, hN⟩
  have w : Width k S K h d b B := ⟨hh, hs, hK, hb, hB⟩
  have p := short_sum s w rows
  exact ⟨p, fun _ hm _ hy => prefix_bound p rows hm hy⟩

end

variable {a c : ℕ} {X N : V}

/-- Restrict the input graph using the first free variable X. -/
def restrictFormula (φ : Semiformula lang ℕ 2) (c : ℕ) :
    Semiformula lang ℕ 2 :=
  “t v. v < !((powerTerm (c + 1)).lMap embed) &0 ∧ !(Rew.shift ▹ φ) t v”

def polyFormula (φ : Semiformula lang ℕ 2) (a c : ℕ) :
    Semiformula lang ℕ 3 :=
  “X m y. ∃ H <⁺ X, !(Semiformula.lMap embed logDef.val) H X ∧ ∃ q <⁺ X, !(Semiformula.lMap embed sqrtDef.val) q H ∧
    ∃ w <⁺ X, ∃ S <⁺ X, ∃ K <⁺ X,
      (!(Semiformula.lMap embed exponentialDef.val) H w ∧ !(Semiformula.lMap embed exponentialDef.val) q S ∧ !(Semiformula.lMap embed exponentialDef.val) (q * q) K) ∧
      !(expose (sumFormula (restrictFormula φ c) (rounds a)))
        X q S K q (!((powerTerm (c + 1)).lMap embed) (2 * w)) ((H + 1) * ↑(c + 1)) m y”

variable {φ : Semiformula lang ℕ 2}

lemma restrict_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (c : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (restrictFormula φ c) := by
  simp [restrictFormula, hφ]

theorem poly_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (polyFormula φ a c) := by
  simp [polyFormula, bounded_builtin, sum_bounded (restrict_bounded hφ c)]

lemma restrict_eval (φ : Semiformula lang ℕ 2) (c : ℕ) (X : V) (e : ℕ → V) :
    (fun t v => (restrictFormula φ c).Eval ![t,v] (X :>ₙ e)) =
      Restrict (fun t v => φ.Eval ![t,v] e) (X ^ (c + 1)) := by
  funext t v
  simp [restrictFormula, Semiterm.val_substs, val_powerTerm, Restrict]

theorem eval_polyFormula (φ : Semiformula lang ℕ 2) (a c : ℕ)
    (X m y : V) (e : ℕ → V) :
    (polyFormula φ a c).Eval ![X,m,y] e ↔
      PolySum (fun t v => φ.Eval ![t,v] e) a c X m y := by
  have sq : √(log X) ≤ X := (sqrt_le_self _).trans (log_le_self _)
  simp [polyFormula, lt_succ_iff_le, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    eval_expose, eval_sumFormula, restrict_eval, PolySum, Sizes, radix, wordLength, sq, numeral_eq_natCast]

theorem poly_uniform (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (a c : ℕ) (X : V) (e : ℕ → V) :
    level.DefinableRel (PolySum (fun t v => φ.Eval ![t,v] e) a c X) := by
  let ψ : Semiformula lang ℕ 2 := “m y. !(Rew.shift ▹ polyFormula φ a c) &0 m y”
  have hd : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hφ]
  apply (Bounding.definableRel_of_hierarchy hd (X :>ₙ e)).of_iff
  intro v
  simp [ψ, eval_polyFormula]

theorem poly_correct [V↓[lang] ⊧* scheme] (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (e : ℕ → V)
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : N ≤ (log X) ^ a)
    (rows : Entries (fun t v => φ.Eval ![t,v] e) N (X ^ (c + 1))) :
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (PolySum (fun t v => φ.Eval ![t,v] e) a c X) N (X ^ (c + 1)) := by
  obtain ⟨w, _, S, _, K, _, sz⟩ := sizes_exist pos
  obtain ⟨s, r, bound⟩ := sum_sizes big hn sz
  have ev := restrict_eval φ c X e
  have inputs := restrict_entries rows bound
  rw [← ev] at inputs
  have p := sum_statement (restrict_bounded hφ c) (rounds a) (X :>ₙ e)
    (radix X) S K (radix X) _ _ N s.positive s.states s.record r.word s.room s.steps r.steps inputs
  rw [ev] at p
  have q : PrefixSum _ _ _ (PolySum (fun t v => φ.Eval ![t,v] e) a c X) :=
    (p.1.of_restrict bound).transfer (polySum_iff sz pos)
  have := poly_uniform hφ a c X e
  exact ⟨q, fun _ hm _ hy => prefix_bound q rows hm hy⟩

def polySpec (φ : Semiformula lang ℕ 2) (ψ : Semiformula lang ℕ 3)
    (a c : ℕ) : Formula lang ℕ :=
  “∀ X, ∀ N, ∀ H, !(Semiformula.lMap embed logDef.val) H X → 0 < X → ↑(cutoff a c) < H + 1 →
    N < (!((powerTerm a).lMap embed) H) + 1 →
    (∀ t < N, ∃ v < (!((powerTerm (c + 1)).lMap embed) X), !φ t v ∧
      ∀ w < (!((powerTerm (c + 1)).lMap embed) X), !φ t w → w = v) →
    ((∀ m <⁺ N, ∃ y, !ψ X m y ∧ ∀ z, !ψ X m z → z = y) ∧
      !ψ X 0 0 ∧
      ∀ m < N, ∀ v < (!((powerTerm (c + 1)).lMap embed) X), !φ m v →
        ∀ y, !ψ X m y → !ψ X (m + 1) (y + v)) ∧
    ∀ m <⁺ N, ∀ y, !ψ X m y → y < m * (!((powerTerm (c + 1)).lMap embed) X) + 1”

def polySentence (φ : Semiformula lang ℕ 2) (a c : ℕ) : Sentence lang :=
  .univCl (polySpec φ (polyFormula φ a c) a c)

def PolyStatement (φ : Semiformula lang ℕ 2) (a c : ℕ) (M : Type*)
    [ORingStructure M] [Oracle M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (X N : M), 0 < X → (cutoff a c : M) ≤ log X → N ≤ (log X) ^ a →
    Entries (fun t v => φ.Eval ![t,v] e) N (X ^ (c + 1)) →
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (PolySum (fun t v => φ.Eval ![t,v] e) a c X) N (X ^ (c + 1))

theorem models_polySentence_iff (φ : Semiformula lang ℕ 2) (a c : ℕ) :
    V↓[lang] ⊧ polySentence φ a c ↔ PolyStatement φ a c V := by
  simp [models_iff, Semiformula.eval_univCl, polySentence, polySpec, PolyStatement,
    Semiterm.val_substs, val_powerTerm, numeral_eq_natCast, eval_polyFormula,
    Entries, CorrectSum, prefix_iff, ExistsUnique, and_assoc, le_iff_lt_succ]

theorem poly_provable {φ : Semiformula lang ℕ 2}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    theory ⊢ polySentence φ a c := by
  simp only [provable_iff, models_polySentence_iff]
  intro V _ _ _ _ e X N pos big hn rows
  exact poly_correct hφ e pos big hn rows

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
