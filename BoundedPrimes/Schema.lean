import BoundedPrimes.Update
import BoundedPrimes.Divisor
import Foundation.FirstOrder.Arithmetic.Schema.DeltaInduction

/-!
Expose the literal IΔ₀ statement and the first-order schema for (5).
The input graph has argument order (output, code, index).
Its free variables are arbitrary parameters, closed by universal closure.
-/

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
