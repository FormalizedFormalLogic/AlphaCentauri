module

public import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.MissingMessage
public import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortSum
/-! # Relativized short sums

Short iteration, packing and bounded sums over `language`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section Iteration

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme]

variable {R : V → V → V → Prop} {I : V → V → V → V → Prop}
variable {k S K n h x j : V}

section

variable [level.DefinableRel₃ R]

instance block_definable (k S K : V) : level.DefinableRel₄ (Block R k S K) := by
  unfold Block BlockRun
  definability

/-- A packed record of the first `j` steps exists. -/
lemma block_run_exists (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) (a : V) (hx : x < S) (hj : j ≤ n) :
    ∀ w ≤ K, Exponential (k * j) w → ∃ c < w * S, BlockRun R k S K a x j c := by
  revert hj
  induction j using succ_induction
  · unfold BlockRun
    definability
  case zero =>
    intro _ w _ hw
    rw [mul_zero] at hw
    use x
    apply And.intro (by simpa [hw.zero_uniq] using hx)
    apply And.intro (mod_eq_self_of_lt hx)
    intro t ht
    exact False.elim (not_lt_of_ge (Arithmetic.zero_le t) ht)
  case succ j ih =>
    intro hj w _ hw
    have hj' := (succ_le_iff_lt.mp hj).le
    obtain ⟨u, hu, he⟩ := place_exists hK hj'
    obtain ⟨c, hc, hr⟩ := ih hj' u hu he
    obtain ⟨y, ⟨hy, hstep⟩, _⟩ := r (a + j) _ (mod_lt (c / u) hs.range_pos)
    rw [hw.uniq (next_place he hs)]
    exact ⟨_, pack_lt hc hy, hr.append hs he hc hy hstep⟩

/-- A single packed block iterates a time-dependent transition for every length up to `n`. -/
lemma one_block (r : Transition R S) (hs : Exponential k S)
    (hK : Exponential (k * n) K) : Iteration R S n (Block R k S K) := by
  constructor
  · intro a j hj x hx
    obtain ⟨w, hw, he⟩ := place_exists hK hj
    obtain ⟨c, hc, hr⟩ := block_run_exists r hs hK a hx hj w hw he
    use c / w % S
    apply And.intro ⟨mod_lt _ hs.range_pos, w, hw, he, c, hc, hr, rfl⟩
    rintro y ⟨_, v, _, hv, d, _, hd, rfl⟩
    rw [hv.uniq he]
    exact block_run_agrees r hs hK hj hd hr le_rfl w hw he
  · intro a x hx
    have h1 := pos_iff_one_le.mp hK.range_pos
    use 1
    refine ⟨h1, by simp, x, by simpa using hx, ⟨mod_eq_self_of_lt hx, ?_⟩, ?_⟩
    · intro i hi
      exact False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)
    · simp [hx]
  · rintro a j hj x hx y _ z hz ⟨w, hw, he, c, _, hr, rfl⟩ hstep
    have hn := next_place he hs
    have hw' := hn.monotone_le hK (Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hj))
    obtain ⟨d, hd, hd'⟩ := block_run_exists r hs hK a hx (lt_iff_succ_le.mp hj) _ hw' hn
    have e := block_run_agrees r hs hK hj.le hr
      (hd'.cut (le_of_lt (lt_add_one j))) le_rfl w hw he
    rw [e] at hstep
    use w * S
    apply And.intro hw'
    apply And.intro hn
    use d
    apply And.intro hd
    apply And.intro hd'
    exact (r (a + j) _ (mod_lt (d / w) hs.range_pos)).unique
      ⟨mod_lt _ hs.range_pos, hd'.right j (lt_add_one j) w hw he⟩ ⟨hz, hstep⟩

end

instance jump_definable [level.DefinableRel₄ I] (n a : V) : level.DefinableRel₃ (Jump I n a) := by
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
  one_block (fun t ↦ it.total (a + n * t) n le_rfl) hs hK

/-- Composition multiplies the number of available steps by `h`. -/
lemma compose_iteration [level.DefinableRel₄ I] (it : Iteration R S n I)
    (hn : 0 < n) (hs : Exponential k S) (hK : Exponential (k * h) K) :
    Iteration R S (n * h) (ComposeBlocks I k S K n) := by
  constructor
  · intro a j hj x hx
    have hq : j / n ≤ h := by simpa [hn] using div_monotone hj n
    have hr := (mod_lt j hn).le
    obtain ⟨v, ⟨hv, hv'⟩, uv⟩ := (jumps it hs hK a).total 0 _ hq x hx
    obtain ⟨y, ⟨hy, hy'⟩, uy⟩ := it.total (a + n * (j / n)) _ hr v hv
    use y
    apply And.intro ⟨hy, v, hv, hv', hy'⟩
    rintro z ⟨hz, w, hw, hw', hz'⟩
    rw [uv w ⟨hw, hw'⟩] at hz'
    exact uy z ⟨hz, hz'⟩
  · intro a x hx
    use x
    and_intros
    · exact hx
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
      use v
    · rw [eq] at last
      have jump : Jump I n a (0 + j / n) v z := by simpa [Jump] using last
      have out := (jumps it hs hK a).step 0 (j / n) hq x hx v hv z hz hv' jump
      have hnext : j + 1 = n * (j / n + 1) := by rw [hj', eq, mul_add, mul_one]
      unfold ComposeBlocks
      rw [hnext, div_mul_right _ hn, mod_mul_self_right]
      use z
      exact ⟨hz, out, it.zero _ z hz⟩

omit [V↓[language] ⊧* scheme] in
lemma iterGraph_definable [level.DefinableRel₃ R] (k S K h : V) (d : ℕ) :
    level.DefinableRel₄ (iterGraph R k S K h d) := by
  induction d with
  | zero => rw [iterGraph]; infer_instance
  | succ d ih =>
    rw [iterGraph]
    exact compose_definable _ _ _ _

/-- The same short power `K` works at every fixed standard depth `d`. -/
lemma short_iteration [level.DefinableRel₃ R] (r : Transition R S)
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

end Iteration

section IterationSchema

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

private lemma lifted_graph {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, language].Hierarchy 𝚺 0
      (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

def slotFormula : Semiformula language ℕ 4 :=
  “y c u S. ∃ q <⁺ c,
    !(Semiformula.lMap embed divDef.val) q c u ∧ !(Semiformula.lMap embed remDef.val) y q S”

lemma eval_slotFormula (v : Fin 4 → V) (e : ℕ → V) :
    slotFormula.Eval v e ↔ v 0 = v 1 / v 2 % v 3 := by
  simp [slotFormula, eval_embed, Semiformula.eval_substs, lt_succ_iff_le]

def blockFormula (δ : Semiformula language ℕ 8) : Semiformula language ℕ 8 :=
  “k S K h a j x y. ∃ w <⁺ K, !(Semiformula.lMap embed exponentialDef.val) (k * j) w ∧
    ∃ c < w * S, (!(Semiformula.lMap embed remDef.val) x c S ∧
      ∀ t < j, ∀ u <⁺ K, !(Semiformula.lMap embed exponentialDef.val) (k * t) u →
        ∃ r <⁺ c, ∃ s <⁺ c, !slotFormula r c u S ∧ !slotFormula s c (u * S) S ∧
          !δ k S K h a t r s) ∧ !slotFormula y c w S”

lemma block_bounded {δ : Semiformula language ℕ 8}
    (hd : ℬ[<, language].Hierarchy 𝚺 0 δ) :
    ℬ[<, language].Hierarchy 𝚺 0 (blockFormula δ) := by
  simp [blockFormula, slotFormula, hd, lifted_graph, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

lemma eval_blockFormula (δ : Semiformula language ℕ 8) (v : Fin 8 → V) (e : ℕ → V) :
    (blockFormula δ).Eval v e ↔
      Block (fun t r s ↦ δ.Eval ![v 0, v 1, v 2, v 3, v 4, t, r, s] e)
        (v 0) (v 1) (v 2) 0 (v 5) (v 6) (v 7) := by
  have bound : ∀ c u S : V, c / u % S ≤ c :=
    fun c u S ↦ (mod_le (c / u) S).trans (div_le c u)
  simp [blockFormula, eval_embed, lt_succ_iff_le, Block, BlockRun, eval_slotFormula,
    Semiformula.eval_substs, Matrix.comp_vecCons'', eq_comm (a := v 6), eq_comm (a := v 7), bound]

def basicStep (φ : Semiformula language ℕ 3) : Semiformula language ℕ 8 :=
  “k S K h a t r s. !φ (a + t) r s”

def jumpFormula (I : Semiformula language ℕ 8) (d : ℕ) : Semiformula language ℕ 8 :=
  “k S K h a t r s.
    !I k S K h (a + !(Semiterm.lMap embed (powerTerm d)) h * t)
      (!(Semiterm.lMap embed (powerTerm d)) h) r s”

def joinFormula (I : Semiformula language ℕ 8) (d : ℕ) : Semiformula language ℕ 8 :=
  “k S K h a j x y. ∃ q <⁺ j, ∃ r <⁺ j,
    !(Semiformula.lMap embed divDef.val) q j (!(Semiterm.lMap embed (powerTerm d)) h) ∧
    !(Semiformula.lMap embed remDef.val) r j (!(Semiterm.lMap embed (powerTerm d)) h) ∧ ∃ v < S,
      !(blockFormula (jumpFormula I d)) k S K h a q x v ∧
      !I k S K h (a + !(Semiterm.lMap embed (powerTerm d)) h * q) r v y”

lemma join_bounded {I : Semiformula language ℕ 8}
    (hi : ℬ[<, language].Hierarchy 𝚺 0 I) (d : ℕ) :
    ℬ[<, language].Hierarchy 𝚺 0 (joinFormula I d) := by
  have hj : ℬ[<, language].Hierarchy 𝚺 0 (jumpFormula I d) := by simp [jumpFormula, hi]
  simp [joinFormula, lifted_graph, hi, block_bounded hj]

def iterationFormula (φ : Semiformula language ℕ 3) : ℕ → Semiformula language ℕ 8
  | 0 => blockFormula (basicStep φ)
  | d + 1 => joinFormula (iterationFormula φ d) (d + 1)

lemma iteration_bounded {φ : Semiformula language ℕ 3}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, language].Hierarchy 𝚺 0 (iterationFormula φ d) := by
  induction d with
  | zero =>
    rw [iterationFormula]
    apply block_bounded
    simp [basicStep, hφ]
  | succ d ih =>
    rw [iterationFormula]
    exact join_bounded ih _

/-- The iteration formula evaluates to `iterGraph`. -/
lemma eval_iterationFormula (φ : Semiformula language ℕ 3) (d : ℕ)
    (v : Fin 8 → V) (e : ℕ → V) :
    (iterationFormula φ d).Eval v e ↔
      iterGraph (fun t x y ↦ φ.Eval ![t, x, y] e)
        (v 0) (v 1) (v 2) (v 3) d (v 4) (v 5) (v 6) (v 7) := by
  induction d generalizing v with
  | zero =>
    rw [iterationFormula, iterGraph, eval_blockFormula]
    simp [basicStep, Block, BlockRun, Semiformula.eval_substs]
  | succ d ih =>
    rw [iterationFormula, iterGraph]
    simp [joinFormula, eval_embed, val_embed, lt_succ_iff_le, ComposeBlocks, Boundary,
      eval_blockFormula, jumpFormula,
      Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', ih]
    rfl

def iterationSpec (φ : Semiformula language ℕ 3) (I : Semiformula language ℕ 8) (d : ℕ) :
    Formula language ℕ :=
  “∀ k, ∀ S, ∀ K, ∀ h,
    0 < h → !(Semiformula.lMap embed exponentialDef.val) k S →
      !(Semiformula.lMap embed exponentialDef.val) (k * h) K →
    (∀ t, ∀ x < S, ∃ y < S, !φ t x y ∧ ∀ z < S, !φ t x z → z = y) →
    (∀ a, ∀ j <⁺ (!(Semiterm.lMap embed (powerTerm (d + 1))) h), ∀ x < S, ∃ y < S,
      !I k S K h a j x y ∧ ∀ z < S, !I k S K h a j x z → z = y) ∧
    (∀ a, ∀ x < S, !I k S K h a 0 x x) ∧
    (∀ a, ∀ j < (!(Semiterm.lMap embed (powerTerm (d + 1))) h), ∀ x < S, ∀ y < S, ∀ z < S,
      !I k S K h a j x y → !φ (a + j) y z → !I k S K h a (j + 1) x z)”

def iterationSentence (φ : Semiformula language ℕ 3) (d : ℕ) : Sentence language :=
  .univCl (iterationSpec φ (iterationFormula φ d) d)

lemma models_iterationSentence_iff (φ : Semiformula language ℕ 3) (d : ℕ) :
    V↓[language] ⊧ iterationSentence φ d ↔ ∀ (e : ℕ → V) (k S K h : V),
      0 < h → Exponential k S → Exponential (k * h) K →
      Transition (fun t x y ↦ φ.Eval ![t, x, y] e) S →
      Iteration (fun t x y ↦ φ.Eval ![t, x, y] e) S (h ^ (d + 1))
        (iterGraph (fun t x y ↦ φ.Eval ![t, x, y] e) k S K h d) := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, iterationSentence, iterationSpec,
    Semiterm.val_substs, val_embed, lt_succ_iff_le, val_powerTerm, Matrix.comp_vecCons'',
    eval_iterationFormula, Semiformula.eval_substs, iteration_iff, Transition, bounded_unique_iff]

lemma iteration_provable {φ : Semiformula language ℕ 3}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (d : ℕ) :
    theory ⊢ iterationSentence φ d := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_iterationSentence_iff φ d).mpr
  intro e k S K h hh hs hK ht
  have := graph_definable hφ e
  exact short_iteration ht hh hs hK d

end IterationSchema

section Packing

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme]

variable {k n K S : V}

/-- A bounded relation selects one word at each location. -/
lemma pack_words {F : V → V → Prop} [level.DefinableRel F]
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
    use 0
    exact ⟨hw.range_pos, fun i hi ↦ False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)⟩
  case succ j ih =>
    intro hj w _ hw
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨v, hv, he⟩ := place_exists hK hj'.le
    obtain ⟨c, hc, h⟩ := ih hj'.le v hv he
    obtain ⟨y, hy, hf⟩ := total j hj'
    rw [hw.uniq (next_place he hs)]
    use c + v * y
    apply And.intro (pack_lt hc hy)
    intro i hi u hu hu'
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
    · rw [slot_stable hu'.range_pos hs.range_pos
        (dvd_mul_of_dvd_left (place_dvd hs hu' he lt) y) c]
      exact h i lt u hu hu'
    · rw [hu'.uniq he, div_add_mul_self' _ _ he.range_pos,
        div_eq_zero_of_lt _ hc, zero_add, mod_eq_self_of_lt hy]
      exact hf

/-- Every bounded predicate on positions determines a unique word. -/
lemma bit_comprehension {P : V → Prop} [level.DefinablePred P]
    (hK : Exponential n K) :
    ∃! c, c < K ∧ ∀ i < n, (digit i c = 1 ↔ P i) := by
  have hK' : Exponential (1 * n) K := by simpa using hK
  let F : V → V → Prop := fun i y ↦ y = 1 ↔ P i
  have hd : level.DefinableRel F := by
    unfold F
    simp only [iff_iff_implies_and_implies]
    definability
  have total : ∀ i < n, ∃ y < 2, F i y := by
    intro i _
    by_cases h : P i
    · use 1
      exact ⟨one_lt_two, by simp [F, h]⟩
    · use 0
      exact ⟨by simp, by simp [F, h]⟩
  obtain ⟨c, hc, h⟩ := pack_words Exponential.exponential_one_two hK' total
  use c
  and_intros
  · exact hc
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
  · exact h₀.trans (mod_two_not_one_iff.mp (fun h' ↦ zero_ne_one (h₀.symm.trans (e.mpr h')))).symm
  · exact h₁.trans (e.mp h₁).symm

def codesBits (φ : Semiformula language ℕ 1) : Semiformula language ℕ 2 :=
  “c n. ∀ i < n, !(Semiformula.lMap embed digitDef.val) 1 i c ↔ !φ i”

def comprehensionFormula (φ : Semiformula language ℕ 1) : Formula language ℕ :=
  “∀ n, ∀ K, !(Semiformula.lMap embed exponentialDef.val) n K →
    ∃ c < K, !(codesBits φ) c n ∧ ∀ d < K, !(codesBits φ) d n → d = c”

def comprehensionSentence (φ : Semiformula language ℕ 1) : Sentence language :=
  .univCl (comprehensionFormula φ)

omit [V↓[language] ⊧* scheme] in
lemma models_comprehensionSentence_iff (φ : Semiformula language ℕ 1) :
    V↓[language] ⊧ comprehensionSentence φ ↔ ∀ (e : ℕ → V) (n K : V),
      Exponential n K → WordExists (fun i ↦ φ.Eval ![i] e) n K := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, comprehensionSentence,
    comprehensionFormula, WordExists, codesBits, Semiformula.eval_substs, bounded_unique_iff,
    eq_comm (a := (1 : V))]

lemma comprehension_provable {φ : Semiformula language ℕ 1}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) :
    theory ⊢ comprehensionSentence φ := by
  simp only [provable_iff, models_comprehensionSentence_iff]
  intro V _ _ _ _ e n K hK
  have : level.DefinablePred (fun i ↦ φ.Eval ![i] e) :=
    Bounding.definablePred_of_hierarchy hφ e
  exact bit_comprehension (P := fun i ↦ φ.Eval ![i] e) hK

end Packing

section Columns

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme]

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

lemma count_total (s : Short k S K h d N) (hn : n ≤ N) : ∃! y, BitCount P k S K h d n y :=
  (short_iteration (count_transition P S) s.positive s.states s.record d).total
    0 n (hn.trans s.steps) 0 s.states.range_pos

lemma count_zero (s : Short k S K h d N) : BitCount P k S K h d 0 0 :=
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
    0 n ht 0 s.states.range_pos x hx.left
  rw [zero_add] at step
  exact ⟨fun p ↦ ⟨room, step _ room hx.right (Or.inl ⟨p, room, rfl⟩)⟩,
    fun p ↦ ⟨hx.left, step _ hx.left hx.right (Or.inr ⟨fun h ↦ p h.left, rfl⟩)⟩⟩

lemma count_bound (s : Short k S K h d N) (hn : n ≤ N) (hx : BitCount P k S K h d n x) : x ≤ n := by
  suffices ∃ y ≤ n, BitCount P k S K h d n y by
    obtain ⟨y, hy, hit⟩ := this
    exact ((count_total s hn).unique hx hit).le.trans hy
  clear hx
  revert hn
  induction n using succ_induction
  · definability
  case zero =>
    intro _
    use 0
    exact ⟨le_rfl, count_zero s⟩
  case succ n ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨y, hy, hit⟩ := ih lt.le
    have e := count_next s lt hit hy
    by_cases p : P n
    · use y + 1
      exact ⟨add_le_add_left hy _, e.left p⟩
    · use y
      exact ⟨hy.trans (lt_add_one n).le, e.right p⟩

lemma count_recurrence (s : Short k S K h d N) (hn : n < N)
    (hx : BitCount P k S K h d n x) :
    (P n → BitCount P k S K h d (n + 1) (x + 1)) ∧
    (¬P n → BitCount P k S K h d (n + 1) x) :=
  count_next s hn hx (count_bound s hn.le hx)

end

variable {F : V → V → Prop} {k S K h B N j m x y : V} {d : ℕ}

instance onBit_definable [level.DefinableRel F] (B j : V) : level.DefinablePred (OnBit F B j) := by
  unfold OnBit
  definability

lemma column_total [level.DefinableRel F] (s : Short k S K h d N)
    (hm : m ≤ N) (j : V) : ∃! y, Column F k S K h B d j m y :=
  count_total s hm

lemma column_next [level.DefinableRel F] (s : Short k S K h d N)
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
    exact next.right off
  · rw [e]
    exact next.left ⟨x, hx, hf, e⟩

end Columns

section Carry

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme]

variable {A D : V → V → Prop} {S k K h b B j x z : V} {d : ℕ}

section

variable [level.DefinableRel A]

instance carryStep_definable (S : V) : level.DefinableRel₃ (CarryStep A S) := by
  unfold CarryStep
  definability

instance carry_definable (k S K h : V) (d : ℕ) : level.DefinableRel (Carry A k S K h d) := by
  have := iterGraph_definable (R := CarryStep A S) k S K h d
  unfold Carry
  definability

lemma carry_total (r : Width k S K h d b B) (ha : SmallColumns A S)
    (hj : j ≤ b) : ∃! x, Carry A k S K h d j x :=
  (short_iteration (carry_transition ha) r.positive r.states r.record d).total
    0 j (hj.trans r.steps) 0 r.states.range_pos

lemma carry_zero (r : Width k S K h d b B) (ha : SmallColumns A S) : Carry A k S K h d 0 0 :=
  ⟨r.states.range_pos,
    (short_iteration (carry_transition ha) r.positive r.states r.record d).zero
      0 0 r.states.range_pos⟩

lemma carry_next (r : Width k S K h d b B) (ha : SmallColumns A S)
    (hj : j < b) (hx : Carry A k S K h d j x) (hz : z < S) (hcol : A j z) :
    Carry A k S K h d (j + 1) ((x + z) / 2) := by
  have step := (short_iteration (carry_transition ha) r.positive r.states r.record d).step
    0 j (lt_of_lt_of_le hj r.steps) 0 r.states.range_pos x hx.left _ (half_lt hx.left hz) hx.right
  rw [zero_add] at step
  exact ⟨half_lt hx.left hz, step ⟨z, hz, hcol, rfl⟩⟩

lemma low_word_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ l < B, LowWord A (Carry A k S K h d) S b l := by
  let P := fun j ↦ ∃ x < S, Carry A k S K h d j x ∧ ∃ z < S, A j z ∧ (x + z) % 2 = 1
  have hd : level.DefinablePred P := by
    unfold P
    definability
  obtain ⟨l, ⟨hl, bits⟩, _⟩ := bit_comprehension (P := P) r.word
  use l
  apply And.intro hl
  intro j hj x hx hc z hz hcol
  have he : digit j l = 1 ↔ (x + z) % 2 = 1 := by
    rw [bits j hj]
    constructor
    · rintro ⟨u, _, hu, w, hw, hw', e⟩
      rw [(carry_total r ha hj.le).unique hu hc, (ha j).unique ⟨hw, hw'⟩ ⟨hz, hcol⟩] at e
      exact e
    · intro e
      exact ⟨x, hx, hc, z, hz, hcol, e⟩
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j l) with e | e
  · exact e.trans (mod_two_not_one_iff.mp (fun h ↦ zero_ne_one (e.symm.trans (he.mpr h)))).symm
  · exact e.trans (he.mp e).symm

lemma readout_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ y < B * S, Readout A k S K h d b B y := by
  obtain ⟨l, hl, low⟩ := low_word_exists r ha
  obtain ⟨x, hx⟩ := (carry_total r ha le_rfl).exists
  exact ⟨_, pack_lt hl hx.left, l, hl, low, x, hx.left, hx, rfl⟩

end

variable [level.DefinableRel A] [level.DefinableRel D]

/-- Changing the column counts from `A` to `D` by adding the digits of `v`. -/
lemma readout_add (r : Width k S K h d b B)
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
    use 0
    exact ⟨r.states.range_pos, carry_zero r ha, 0, r.states.range_pos, carry_zero r hd,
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
    use (x + z) / 2
    apply And.intro step.left
    apply And.intro step
    use (x' + (z + digit j v)) / 2
    apply And.intro step'.left
    apply And.intro step'
    rw [hw.uniq he.succ,
      column_value_next he (low' j hj' x' hx' hcx' _ hz' hcol'),
      column_value_next he (low j hj' x hx hcx _ hz hcol),
      eq, low_next he v, mul_add]
    ac_rfl

lemma readout_unique (r : Width k S K h d b B) (ha : SmallColumns A S)
    {y y' : V} (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout A k S K h d b B y') : y = y' := by
  have inc : ∀ j < b, ∀ z < S, A j z → z + digit j 0 < S ∧ A j (z + digit j 0) := by
    intro j _ z hz hf
    simpa [digit_zero] using And.intro hz hf
  simpa using readout_add r ha ha r.word.range_pos inc h₂ h₁

lemma readout_zero (r : Width k S K h d b B) (ha : SmallColumns A S)
    (zero : ∀ j, A j 0) : Readout A k S K h d b B 0 := by
  have always : ∀ j ≤ b, Carry A k S K h d j 0 := by
    intro j
    induction j using succ_induction
    · definability
    case zero =>
      intro _
      exact carry_zero r ha
    case succ j ih =>
      intro h
      have lt := succ_le_iff_lt.mp h
      simpa using carry_next r ha lt (ih lt.le) r.states.range_pos (zero j)
  use 0
  refine ⟨r.word.range_pos, ?_, 0, r.states.range_pos, always b le_rfl, by simp⟩
  intro j hj x _ hcx z hz hcol
  rw [(carry_total r ha hj.le).unique hcx (always j hj.le),
    (ha j).unique ⟨hz, hcol⟩ ⟨r.states.range_pos, zero j⟩]
  simp [digit_zero]

end Carry

section Sum

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme]

variable {F A : V → V → Prop} {S k K h b B N m y : V} {d : ℕ}

lemma prefix_bound [level.DefinableRel A] (p : PrefixSum F N B A)
    (rows : Entries F N B) (hm : m ≤ N) (hy : A m y) : y ≤ m * B := by
  suffices ∃ z ≤ m * B, A m z by
    obtain ⟨z, hz, h⟩ := this
    exact ((p.total m hm).unique hy h).le.trans hz
  clear hy
  revert hm
  induction m using succ_induction
  · definability
  case zero =>
    intro _
    use 0
    exact ⟨Arithmetic.zero_le _, p.zero⟩
  case succ m ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨z, hz, hit⟩ := ih lt.le
    obtain ⟨v, ⟨hv, hf⟩, _⟩ := rows m lt
    use z + v
    constructor
    · rw [add_mul, one_mul]
      exact (add_le_add_left hz v).trans (add_le_add_right hv.le _)
    · exact p.next m lt v hv hf z hit

variable [level.DefinableRel F]

lemma columns_small (s : Short k S K h d N) (hm : m ≤ N) :
    SmallColumns (fun j ↦ Column F k S K h B d j m) S := by
  intro j
  obtain ⟨z, hz, uniq⟩ := column_total (F := F) (B := B) s hm j
  use z
  exact ⟨⟨hz.left, hz⟩, fun x hx ↦ uniq x hx.right⟩

instance column_at_prefix [level.DefinableRel₃ (Column F k S K h B d)] (m : V) :
    level.DefinableRel (fun j ↦ Column F k S K h B d j m) := by
  definability

/-- The recurrence for long entries using only small states. -/
lemma short_sum [level.DefinableRel₃ (Column F k S K h B d)]
    (s : Short k S K h d N) (r : Width k S K h d b B) (rows : Entries F N B) :
    PrefixSum F N B (SumGraph F k S K h d b B) := by
  constructor
  · intro m hm
    have sm := columns_small (F := F) (B := B) s hm
    obtain ⟨y, _, hy⟩ := readout_exists r sm
    use y
    exact ⟨hy, fun z hz ↦ readout_unique r sm hz hy⟩
  · exact readout_zero r (columns_small s (Arithmetic.zero_le N)) (fun _ ↦ count_zero s)
  · intro m hm x hx hf y hy
    have sm := columns_small (F := F) (B := B) s hm.le
    have sn := columns_small (F := F) (B := B) s (lt_iff_succ_le.mp hm)
    obtain ⟨y', _, hy'⟩ := readout_exists r sn
    have inc : ∀ j < b, ∀ z < S, Column F k S K h B d j m z →
        z + digit j x < S ∧ Column F k S K h B d j (m + 1) (z + digit j x) := by
      intro j _ z _ hz
      have step := column_next s rows hm hx hf hz
      exact ⟨step.left, step⟩
    have eq := readout_add r sm sn hx inc hy hy'
    rw [← eq]
    exact hy'

end Sum

section SumFormula

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma bounded_builtin {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, language].Hierarchy 𝚺 0
      (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

attribute [local simp] bounded_builtin eval_embed

/-- Turning the first free variable into the first argument of a formula. -/
def expose {n : ℕ} (φ : Semiformula language ℕ n) : Semiformula language ℕ (n + 1) :=
  Rew.rewrite (fun i : ℕ ↦ Nat.casesOn i (#0) (fun j ↦ &j)) ▹ (Rew.bShift ▹ φ)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_expose {n : ℕ} (φ : Semiformula language ℕ n) (v : Fin n → V)
    (a : V) (e : ℕ → V) :
    (expose φ).Eval (a :> v) e ↔ φ.Eval v (a :>ₙ e) := by
  rw [expose, Semiformula.eval_rewrite, Semiformula.eval_bShift]
  apply iff_of_eq
  congr 2
  funext i
  cases i <;> simp

@[simp]
lemma expose_bounded {n : ℕ} {φ : Semiformula language ℕ n} :
    ℬ[<, language].Hierarchy 𝚺 0 (expose φ) ↔ ℬ[<, language].Hierarchy 𝚺 0 φ := by
  simp [expose]

/-- Shifts the first six free variables, reserving them for `j`, `k`, `S`, `K`, `h`, `B`. -/
def liftSix {n : ℕ} (φ : Semiformula language ℕ n) : Semiformula language ℕ n :=
  Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ φ)))))

def columnStepFormula (φ : Semiformula language ℕ 2) : Semiformula language ℕ 3 :=
  “t x y.
    ((∃ v < &5, !(liftSix φ) t v ∧ !(Semiformula.lMap embed digitDef.val) 1 &0 v) ∧
        x + 1 < &2 ∧ y = x + 1) ∨
      (¬((∃ v < &5, !(liftSix φ) t v ∧ !(Semiformula.lMap embed digitDef.val) 1 &0 v) ∧
        x + 1 < &2) ∧ y = x)”

def columnFormula (φ : Semiformula language ℕ 2) (d : ℕ) : Semiformula language ℕ 3 :=
  expose (n := 2) “m y. y < &2 ∧
    !(iterationFormula (columnStepFormula φ) d) &1 &2 &3 &4 0 m 0 y”

lemma column_bounded {φ : Semiformula language ℕ 2}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, language].Hierarchy 𝚺 0 (columnFormula φ d) := by
  have hs : ℬ[<, language].Hierarchy 𝚺 0 (columnStepFormula φ) := by
    simp [columnStepFormula, liftSix, Bounding.Hierarchy.pi_zero_iff_sigma_zero, hφ]
  simp [columnFormula, iteration_bounded hs]

lemma eval_columnFormula (φ : Semiformula language ℕ 2) (d : ℕ)
    (k S K h B j m y : V) (e : ℕ → V) :
    (columnFormula φ d).Eval ![j, m, y] (sumEnv k S K h B e) ↔
      Column (fun t v ↦ φ.Eval ![t,v] e) k S K h B d j m y := by
  have h : (fun t x y ↦ ((∃ v < B, φ.Eval ![t, v] e ∧ digit j v = 1) ∧ x + 1 < S ∧ y = x + 1) ∨
      (((∀ v < B, φ.Eval ![t, v] e → ¬digit j v = 1) ∨ S ≤ x + 1) ∧ y = x)) =
        CountStep (OnBit (fun t v ↦ φ.Eval ![t, v] e) B j) S := by
    funext t x y
    rw [CountStep, Classical.not_and_iff_not_or_not]
    simp [OnBit]
  rw [columnFormula, eval_expose]
  simp [sumEnv, eval_iterationFormula, Matrix.comp_vecCons'', columnStepFormula,
    liftSix, Column, BitCount, eq_comm (a := (1 : V)), h]

lemma column_uniform {φ : Semiformula language ℕ 2}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (d : ℕ)
    (k S K h B : V) (e : ℕ → V) :
    level.DefinableRel₃ (Column (fun t v ↦ φ.Eval ![t,v] e) k S K h B d) := by
  apply (Bounding.definable_of_hierarchy (column_bounded hφ d) (sumEnv k S K h B e)).of_iff
  intro v
  simpa [← Matrix.fun_eq_vec_three] using
    (eval_columnFormula φ d k S K h B (v 0) (v 1) (v 2) e).symm

def carryStepFormula (φ : Semiformula language ℕ 2) (d : ℕ) : Semiformula language ℕ 3 :=
  “j x y. ∃ z < &2,
    !(Rew.shift ▹ columnFormula φ d) j &0 z ∧ !(Semiformula.lMap embed divDef.val) y (x + z) 2”

def carryFormula (φ : Semiformula language ℕ 2) (d : ℕ) : Semiformula language ℕ 3 :=
  expose (n := 2) “j x. x < &2 ∧
    !(iterationFormula (carryStepFormula φ d) d) &1 &2 &3 &4 0 j 0 x”

def sumCore (φ : Semiformula language ℕ 2) (d : ℕ) : Semiformula language ℕ 3 :=
  “b m y. ∃ l < &4,
    (∀ j < b, ∀ x < &1, !(carryFormula φ d) m j x →
      ∀ z < &1, !(columnFormula φ d) j m z →
        ∃ a < 2, !(Semiformula.lMap embed digitDef.val) a j l ∧
          !(Semiformula.lMap embed remDef.val) a (x + z) 2) ∧
    ∃ c < &1, !(carryFormula φ d) m b c ∧ y = l + &4 * c”

def withSizes (f : Semiformula language ℕ 3) : Semiformula language ℕ 8 :=
  “k S K h B b m y.
    !(expose (expose (expose (expose (expose f))))) B h K S k b m y”

def sumFormula (φ : Semiformula language ℕ 2) (d : ℕ) : Semiformula language ℕ 8 :=
  withSizes (sumCore φ d)

variable {φ : Semiformula language ℕ 2}

lemma carry_bounded (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, language].Hierarchy 𝚺 0 (carryFormula φ d) := by
  have ht : ℬ[<, language].Hierarchy 𝚺 0 (carryStepFormula φ d) := by
    simp [carryStepFormula, column_bounded hφ]
  simp [carryFormula, iteration_bounded ht]

lemma sumCore_bounded (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, language].Hierarchy 𝚺 0 (sumCore φ d) := by
  simp [sumCore, Bounding.Hierarchy.pi_zero_iff_sigma_zero, column_bounded hφ, carry_bounded hφ]

lemma sum_bounded (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, language].Hierarchy 𝚺 0 (sumFormula φ d) := by
  simp [sumFormula, withSizes, sumCore_bounded hφ]

variable (φ) (d : ℕ) (k S K h B b m j x y : V) (e : ℕ → V)

lemma eval_carryStepFormula :
    (carryStepFormula φ d).Eval ![j,x,y] (m :>ₙ sumEnv k S K h B e) ↔
      CarryStep (fun i ↦ Column (fun t v ↦ φ.Eval ![t,v] e) k S K h B d i m) S j x y := by
  have env : sumEnv k S K h B e 1 = S := rfl
  simp [carryStepFormula, CarryStep, env, eval_columnFormula]

lemma eval_carryFormula :
    (carryFormula φ d).Eval ![m,j,x] (sumEnv k S K h B e) ↔
      Carry (fun i ↦ Column (fun t v ↦ φ.Eval ![t,v] e) k S K h B d i m)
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
      SumGraph (fun t v ↦ φ.Eval ![t,v] e) k S K h d b B m y := by
  have env₁ : sumEnv k S K h B e 1 = S := rfl
  have env₄ : sumEnv k S K h B e 4 = B := rfl
  have bit : ∀ i l x : V, digit i l = x % 2 ↔ x % 2 = digit i l := fun _ _ _ ↦ eq_comm
  simp [sumCore, env₁, env₄, eval_carryFormula, eval_columnFormula, SumGraph,
    Readout, LowWord, bit]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_withSizes (f : Semiformula language ℕ 3) (v : Fin 8 → V) :
    (withSizes f).Eval v e ↔
      f.Eval ![v 5,v 6,v 7] (sumEnv (v 0) (v 1) (v 2) (v 3) (v 4) e) := by
  simp [withSizes, Matrix.comp_vecCons'', eval_expose, sumEnv]

lemma eval_sumFormula (v : Fin 8 → V) :
    (sumFormula φ d).Eval v e ↔
      SumGraph (fun t z ↦ φ.Eval ![t,z] e)
        (v 0) (v 1) (v 2) (v 3) d (v 5) (v 4) (v 6) (v 7) := by
  rw [sumFormula, eval_withSizes, eval_sumCore]

lemma sum_uniform {ψ : Semiformula language ℕ 2}
    (hψ : ℬ[<, language].Hierarchy 𝚺 0 ψ) :
    level.DefinableRel (SumGraph (fun t z ↦ ψ.Eval ![t,z] e) k S K h d b B) := by
  let f : Semiformula language ℕ 2 := “m y. !(Rew.shift ▹ sumCore ψ d) &0 m y”
  have hf : ℬ[<, language].Hierarchy 𝚺 0 f := by simp [f, sumCore_bounded hψ]
  apply (Bounding.definableRel_of_hierarchy hf (b :>ₙ sumEnv k S K h B e)).of_iff
  intro v
  simp [f, eval_sumCore]

end SumFormula

section PolySum

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc
  eval_embed val_embed

section

variable [V↓[language] ⊧* scheme]

def SumStatement (φ : Semiformula language ℕ 2) (d : ℕ) (M : Type*)
    [ORingStructure M] [Oracle M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (k S K h B b N : M),
    0 < h → Exponential k S → Exponential (k * h) K → Exponential b B →
    N < S → N ≤ h ^ (d + 1) → b ≤ h ^ (d + 1) →
    Entries (fun t v ↦ φ.Eval ![t,v] e) N B →
    CorrectSum (fun t v ↦ φ.Eval ![t,v] e)
      (SumGraph (fun t v ↦ φ.Eval ![t,v] e) k S K h d b B) N B

lemma sum_statement {φ : Semiformula language ℕ 2}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (d : ℕ) : SumStatement φ d V := by
  intro e k S K h B b N hh hs hK hB hN hn hb rows
  have hf : level.DefinableRel (fun t v ↦ φ.Eval ![t,v] e) :=
    Bounding.definableRel_of_hierarchy hφ e
  have hc := column_uniform hφ d k S K h B e
  have ha := sum_uniform d k S K h B b e hφ
  have s : Short k S K h d N := ⟨hh, hs, hK, hn, hN⟩
  have w : Width k S K h d b B := ⟨hh, hs, hK, hb, hB⟩
  have p := short_sum s w rows
  use p
  intro _ hm _ hy
  exact prefix_bound p rows hm hy

end

variable {a c : ℕ} {X N : V}

/-- Restricts the input graph to arguments below a power of the first free variable `X`. -/
def restrictFormula (φ : Semiformula language ℕ 2) (c : ℕ) : Semiformula language ℕ 2 :=
  “t v. v < !(Semiterm.lMap embed (powerTerm (c + 1))) &0 ∧ !(Rew.shift ▹ φ) t v”

def polyFormula (φ : Semiformula language ℕ 2) (a c : ℕ) : Semiformula language ℕ 3 :=
  “X m y. ∃ H <⁺ X, !(Semiformula.lMap embed logDef.val) H X ∧ ∃ q <⁺ X,
    !(Semiformula.lMap embed sqrtDef.val) q H ∧
    ∃ w <⁺ X, ∃ S <⁺ X, ∃ K <⁺ X,
      (!(Semiformula.lMap embed exponentialDef.val) H w ∧
        !(Semiformula.lMap embed exponentialDef.val) q S ∧
        !(Semiformula.lMap embed exponentialDef.val) (q * q) K) ∧
      !(expose (sumFormula (restrictFormula φ c) (rounds a)))
        X q S K q (!(Semiterm.lMap embed (powerTerm (c + 1))) (2 * w)) ((H + 1) * ↑(c + 1)) m y”

variable {φ : Semiformula language ℕ 2}

lemma restrict_bounded (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (c : ℕ) :
    ℬ[<, language].Hierarchy 𝚺 0 (restrictFormula φ c) := by
  simp [restrictFormula, hφ]

lemma poly_bounded (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    ℬ[<, language].Hierarchy 𝚺 0 (polyFormula φ a c) := by
  simp [polyFormula, bounded_builtin, sum_bounded (restrict_bounded hφ c)]

lemma restrict_eval (φ : Semiformula language ℕ 2) (c : ℕ) (X : V) (e : ℕ → V) :
    (fun t v ↦ (restrictFormula φ c).Eval ![t,v] (X :>ₙ e)) =
      Restrict (fun t v ↦ φ.Eval ![t,v] e) (X ^ (c + 1)) := by
  funext t v
  simp [restrictFormula, Semiterm.val_substs, val_powerTerm, Restrict]

lemma eval_polyFormula (φ : Semiformula language ℕ 2) (a c : ℕ)
    (X m y : V) (e : ℕ → V) :
    (polyFormula φ a c).Eval ![X,m,y] e ↔
      PolySum (fun t v ↦ φ.Eval ![t,v] e) a c X m y := by
  have sq : √(log X) ≤ X := (sqrt_le_self _).trans (log_le_self _)
  simp [polyFormula, lt_succ_iff_le, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    eval_expose, eval_sumFormula, restrict_eval, PolySum, Sizes, radix, wordLength, sq,
      numeral_eq_natCast]

lemma poly_uniform (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (a c : ℕ) (X : V) (e : ℕ → V) :
    level.DefinableRel (PolySum (fun t v ↦ φ.Eval ![t,v] e) a c X) := by
  let ψ : Semiformula language ℕ 2 := “m y. !(Rew.shift ▹ polyFormula φ a c) &0 m y”
  have hd : ℬ[<, language].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hφ]
  apply (Bounding.definableRel_of_hierarchy hd (X :>ₙ e)).of_iff
  intro v
  simp [ψ, eval_polyFormula]

lemma poly_correct [V↓[language] ⊧* scheme] (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (e : ℕ → V)
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : N ≤ (log X) ^ a)
    (rows : Entries (fun t v ↦ φ.Eval ![t, v] e) N (X ^ (c + 1))) :
    CorrectSum (fun t v ↦ φ.Eval ![t,v] e)
      (PolySum (fun t v ↦ φ.Eval ![t,v] e) a c X) N (X ^ (c + 1)) := by
  obtain ⟨w, _, S, _, K, _, sz⟩ := sizes_exist pos
  obtain ⟨s, r, bound⟩ := sum_sizes big hn sz
  have ev := restrict_eval φ c X e
  have inputs := restrict_entries rows bound
  rw [← ev] at inputs
  have p := sum_statement (restrict_bounded hφ c) (rounds a) (X :>ₙ e)
    (radix X) S K (radix X) _ _ N s.positive s.states s.record r.word s.room s.steps r.steps inputs
  rw [ev] at p
  have q : PrefixSum _ _ _ (PolySum (fun t v ↦ φ.Eval ![t,v] e) a c X) :=
    (p.left.of_restrict bound).transfer (polySum_iff sz pos)
  have := poly_uniform hφ a c X e
  use q
  intro _ hm _ hy
  exact prefix_bound q rows hm hy

def polySpec (φ : Semiformula language ℕ 2) (ψ : Semiformula language ℕ 3) (a c : ℕ) :
    Formula language ℕ :=
  “∀ X, ∀ N, ∀ H, !(Semiformula.lMap embed logDef.val) H X → 0 < X → ↑(cutoff a c) < H + 1 →
    N < (!(Semiterm.lMap embed (powerTerm a)) H) + 1 →
    (∀ t < N, ∃ v < (!(Semiterm.lMap embed (powerTerm (c + 1))) X), !φ t v ∧
      ∀ w < (!(Semiterm.lMap embed (powerTerm (c + 1))) X), !φ t w → w = v) →
    ((∀ m <⁺ N, ∃ y, !ψ X m y ∧ ∀ z, !ψ X m z → z = y) ∧
      !ψ X 0 0 ∧
      ∀ m < N, ∀ v < (!(Semiterm.lMap embed (powerTerm (c + 1))) X), !φ m v →
        ∀ y, !ψ X m y → !ψ X (m + 1) (y + v)) ∧
    ∀ m <⁺ N, ∀ y, !ψ X m y → y < m * (!(Semiterm.lMap embed (powerTerm (c + 1))) X) + 1”

def polySentence (φ : Semiformula language ℕ 2) (a c : ℕ) : Sentence language :=
  .univCl (polySpec φ (polyFormula φ a c) a c)

def PolyStatement (φ : Semiformula language ℕ 2) (a c : ℕ) (M : Type*)
    [ORingStructure M] [Oracle M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (X N : M), 0 < X → (cutoff a c : M) ≤ log X → N ≤ (log X) ^ a →
    Entries (fun t v ↦ φ.Eval ![t,v] e) N (X ^ (c + 1)) →
    CorrectSum (fun t v ↦ φ.Eval ![t,v] e)
      (PolySum (fun t v ↦ φ.Eval ![t,v] e) a c X) N (X ^ (c + 1))

lemma models_polySentence_iff (φ : Semiformula language ℕ 2) (a c : ℕ) :
    V↓[language] ⊧ polySentence φ a c ↔ PolyStatement φ a c V := by
  simp [models_iff, Semiformula.eval_univCl, polySentence, polySpec, PolyStatement,
    Semiterm.val_substs, val_powerTerm, numeral_eq_natCast, eval_polyFormula,
    Entries, CorrectSum, prefix_iff, ExistsUnique, and_assoc, le_iff_lt_succ]

lemma poly_provable {φ : Semiformula language ℕ 2}
    (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    theory ⊢ polySentence φ a c := by
  simp only [provable_iff, models_polySentence_iff]
  intro V _ _ _ _ e X N pos big hn rows
  exact poly_correct hφ e pos big hn rows

end PolySum

end FFL.FirstOrder.Arithmetic.Relativized
