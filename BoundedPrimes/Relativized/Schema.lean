import BoundedPrimes.Relativized.Message
import BoundedPrimes.Relativized.Models

/-! Relativized §3 and the missing message from §5. The arguments of a
decoder graph are (output, code, index). The resulting message graph
has arguments (B, b, output, index) and keeps all original parameters. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

/-- A graph with three argument places and any number of free parameters. -/
def updateFormula (φ : Semiformula lang ℕ 3) : Formula lang ℕ :=
  “∀ b, ∀ B, 0 < b → !(Semiformula.lMap embed exponentialDef.val) b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    ∃ c < B, ∃ i <⁺ b, ∃ w < B, ¬∃ d < B,
      !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def updateSentence (φ : Semiformula lang ℕ 3) : Sentence lang :=
  .univCl (updateFormula φ)

theorem models_updateSentence_iff (φ : Semiformula lang ℕ 3) :
    V↓[lang] ⊧ updateSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i => φ.Eval ![y, c, i] e) B b →
      Misses (fun y c i => φ.Eval ![y, c, i] e) B b := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, updateSentence, updateFormula, DecoderGraph,
    Misses, Semiformula.eval_substs, le_iff_lt_succ]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma graph_definable {φ : Semiformula lang ℕ 3}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (e : ℕ → V) :
    level.DefinableRel₃ (fun y c i => φ.Eval ![y, c, i] e) := by
  apply (Bounding.definable_of_hierarchy hφ e).of_iff
  intro v
  simp [← Matrix.fun_eq_vec_three]

/-- Every fixed bounded graph formula yields a derivation of (3).
Parameters are universally closed. The quantifier over formulas is external. -/
theorem update_provable {φ : Semiformula lang ℕ 3}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) :
    theory ⊢ updateSentence φ := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_updateSentence_iff φ).mpr
  intro e b B hb hB hF
  have := graph_definable hφ e
  exact graph_misses hb hB hF

variable (φ : Semiformula lang ℕ 3)

def gapFormula : Semiformula lang ℕ 5 :=
  “B b c i w. ¬∃ d < B,
    !φ w d i ∧ ∀ k <⁺ b, k ≠ i → ∀ y < B, !φ y c k → !φ y d k”

def firstGapFormula : Semiformula lang ℕ 5 :=
  “B b c i w. !(gapFormula φ) B b c i w ∧
    (∀ a < c, ¬∃ k <⁺ b, ∃ z < B, !(gapFormula φ) B b a k z) ∧
    (∀ k < i, ¬∃ z < B, !(gapFormula φ) B b c k z) ∧
    ∀ z < w, ¬!(gapFormula φ) B b c i z”

def messageFormula : Semiformula lang ℕ 4 :=
  “B b y j. ∃ c < B, ∃ i <⁺ b, ∃ w < B, !(firstGapFormula φ) B b c i w ∧
    ((j = i ∧ y = w) ∨ (j ≠ i ∧ y < B ∧ !φ y c j))”

/-- The transformation preserves boundedness of formulas. -/
theorem message_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (messageFormula φ) := by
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

def missingTableFormula (M : Semiformula lang ℕ 4) : Formula lang ℕ :=
  “∀ b, ∀ B, 0 < b → !(Semiformula.lMap embed exponentialDef.val) b B →
    (∀ c < B, ∀ i <⁺ b, ∃ y < B, !φ y c i ∧ ∀ z < B, !φ z c i → z = y) →
    (∀ j <⁺ b, ∃ y < B, !M B b y j ∧ ∀ z, !M B b z j → z = y) ∧
    ¬∃ d < B, ∀ j <⁺ b, ∀ y < B, !M B b y j → !φ y d j”

def messageSentence : Sentence lang :=
  .univCl (missingTableFormula φ (messageFormula φ))

theorem models_messageSentence_iff :
    V↓[lang] ⊧ messageSentence φ ↔ ∀ (e : ℕ → V) (b B : V),
      0 < b → Exponential b B →
      DecoderGraph (fun y c i => φ.Eval ![y, c, i] e) B b →
      IsMissingTable (fun y c i => φ.Eval ![y, c, i] e)
        (Message (fun y c i => φ.Eval ![y, c, i] e) B b) B b := by
  simp [models_iff, eval_embed, Semiformula.eval_univCl, messageSentence, missingTableFormula,
    DecoderGraph, IsMissingTable, Semiformula.eval_substs, eval_messageFormula, le_iff_lt_succ]

/-- Every fixed bounded decoder gives a bounded message graph that the theory
proves to be total and single-valued on the indices, and missed by every code. -/
theorem message_provable (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) :
    theory ⊢ messageSentence φ := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_messageSentence_iff φ).mpr
  intro e b B hb hB hF
  have := graph_definable hφ e
  exact message_missing hb hB hF

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
