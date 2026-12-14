import BoundedPrimes.Message

/-!
A uniform transformation of a decoder formula into the missing message (11).
The four argument places of the new graph are (B, b, output, index).
It has the original free variables and no witness parameters.
-/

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
