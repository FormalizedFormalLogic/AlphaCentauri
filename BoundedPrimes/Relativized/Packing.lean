import BoundedPrimes.Relativized.Rules
import BoundedPrimes.Relativized.Models
import BoundedPrimes.PackingSchema

/-! Packing at an available width (§2.1). The oracle can prescribe each
bit separately. A width requires its explicit binary power witness. -/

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
