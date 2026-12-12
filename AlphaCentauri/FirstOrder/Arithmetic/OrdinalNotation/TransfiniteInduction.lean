module

public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.Order
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing
/-!
# Transfinite induction along ordinal notations in models of `𝗜𝚺 n`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

variable {P : V → Prop} {γ k : V} {m n : ℕ}

lemma quote_omegaTower (c : ℕ) (a : ONote) :
    (⌜ONote.omegaTower c a⌝ : V) = (fun x ↦ oadd x 1 0)^[c] ⌜a⌝ := by
  induction c with
  | zero => rfl
  | succ c ih => simp [ONote.omegaTower_succ, Function.iterate_succ_apply', ih]

lemma quote_omegaTower_one (c : ℕ) :
    (⌜ONote.omegaTower c 1⌝ : V) = (fun x ↦ oadd x 1 0)^[c] (oadd 0 1 0) := by
  rw [quote_omegaTower, show (1 : ONote) = ONote.oadd 0 1 0 from rfl, quote_oadd]
  simp

lemma nf_quote_omegaTower_one (c : ℕ) : NF (⌜ONote.omegaTower c 1⌝ : V) := by
  rw [quote_omegaTower_one]
  exact nf_iterate_oadd nf_one c

/-- `P` is progressive: it holds at `γ` whenever `γ = 0` or `P` holds at every member of the
fundamental sequence of `γ`. -/
def Progressive (P : V → Prop) : Prop :=
  ∀ γ, (γ ≠ 0 → ∀ x, P (π₂ (fundamentalSequence x γ))) → P γ

/-- The Gentzen jump of `P`: `jump P β` states that `P γ` implies `P (appendTerm γ β k)` for all
`γ` and `k`. -/
def jump (P : V → Prop) (β : V) : Prop := ∀ γ k, P γ → P (appendTerm γ β k)

lemma Progressive.zero (h : Progressive P) : P 0 := h 0 (by simp)

lemma Progressive.appendTerm_zero_succ (h : Progressive P) (hk : P (appendTerm γ 0 k)) :
    P (appendTerm γ 0 (k + 1)) := by
  apply h
  intro _ x
  simpa [pi₂_fundamentalSequence_appendTerm, fundamentalSequence_zero] using hk

lemma jump_definable (hP : 𝚷ᴬ_[m + 1].DefinablePred P) : 𝚷ᴬ_[m + 2].DefinablePred (jump P) := by
  have : 𝚺ᴬ_[m + 2].DefinablePred P := hP.of_lt (by simp)
  have : 𝚷ᴬ_[m + 2].DefinablePred P := hP.of_lt (by simp)
  unfold jump
  definability

/-- The jump of a progressive `𝚷ᴬ_[m + 1]` predicate is progressive in models of `𝗜𝚺(m + 1)`. -/
lemma progressive_jump [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1)] (hP : 𝚷ᴬ_[m + 1].DefinablePred P)
    (h : Progressive P) : Progressive (jump P) := by
  intro β hβ γ k hγ
  have := hP
  apply InductionOnHierarchy.succ_induction 𝚷 (m + 1) (P := fun k ↦ P (appendTerm γ β k))
  · definability
  · simpa using hγ
  · intro k ih
    rcases eq_or_ne β 0 with (rfl | hβ₀)
    · exact h.appendTerm_zero_succ ih
    apply h
    intro _ x
    rw [pi₂_fundamentalSequence_appendTerm]
    exact hβ hβ₀ x _ _ ih

lemma Progressive.iterate_jump [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] (j : ℕ) (hmj : m + j ≤ n)
    (hP : 𝚷ᴬ_[m + 1].DefinablePred P) (h : Progressive P) : Progressive (jump^[j] P) := by
  induction j generalizing m P with
  | zero => exact h
  | succ j ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1) := mod_ISigma_of_le (s₂ := n) (by omega)
    rw [Function.iterate_succ_apply]
    exact ih (by omega) (jump_definable hP) (progressive_jump hP h)

/-- The code of `γ` followed by the terms of `α`. -/
noncomputable def appendNotation (γ : V) : ONote → V
  | .zero => γ
  | .oadd e n a => appendNotation (appendTerm γ ⌜e⌝ (n : ℕ)) a

lemma appendNotation_zero (α : ONote) : appendNotation (0 : V) α = ⌜α⌝ := by
  have hoadd (α : ONote) {e n : V} (hn : n ≠ 0) (γ : V) :
      appendNotation (oadd e n γ) α = oadd e n (appendNotation γ α) := by
    induction α generalizing γ with
    | zero => rfl
    | oadd e' n' a _ iha => simp [appendNotation, appendTerm_oadd hn, iha]
  induction α with
  | zero => simp [appendNotation]
  | oadd e n a _ iha => simp [appendNotation, appendTerm_zero_left, hoadd, iha]

/-- In models of `𝗜𝚺 n`, a progressive `𝚷ᴬ_[m + 1]` predicate `P` with `m + k ≤ n` is preserved by
`appendNotation · α` for every `α` in normal form below `ONote.omegaTower (k + 1) 1`. -/
lemma Progressive.appendNotation [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] (k : ℕ) (hmk : m + k ≤ n)
    (hP : 𝚷ᴬ_[m + 1].DefinablePred P) (h : Progressive P) {α : ONote} (hα : α.NF)
    (hlt : α < ONote.omegaTower (k + 1) 1) (hγ : P γ) : P (appendNotation γ α) := by
  induction k generalizing m P α γ with
  | zero =>
    obtain ⟨c, hc⟩ :=
      Ordinal.lt_omega0.mp (by simpa [ONote.lt_def, ONote.omegaTower_succ] using hlt)
    have := hα
    obtain rfl : α = ONote.ofNat c := ONote.repr_inj.mp (by simpa using hc)
    have hj (j : ℕ) : P (appendTerm γ 0 (j : V)) := by
      induction j with
      | zero => simpa using hγ
      | succ j ih => simpa using h.appendTerm_zero_succ ih
    rcases c with (_ | c)
    · exact hγ
    · simpa [appendNotation, ONote.ofNat] using hj (c + 1)
  | succ k ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1) := mod_ISigma_of_le (s₂ := n) (by omega)
    induction α generalizing γ with
    | zero => exact hγ
    | oadd e c a _ iha =>
      rw [ONote.omegaTower_succ (k + 1), ONote.lt_def] at hlt
      have he : e < ONote.omegaTower (k + 1) 1 := by
        rw [ONote.lt_def]
        exact (hα.below_of_lt' (by simpa using hlt)).lt
      have hj : jump P (⌜e⌝ : V) := by
        simpa [appendNotation_zero] using ih (by omega) (jump_definable hP)
          (progressive_jump hP h) hα.fst he (progressive_jump hP h).zero
      apply iha hα.snd _ (hj γ c hγ)
      rw [ONote.omegaTower_succ (k + 1), ONote.lt_def]
      exact lt_of_le_of_lt (by simp) hlt

/-- In models of `𝗜𝚺 n`, if the `j`-th jump of a progressive `𝚷ᴬ_[m + 1]` predicate `P` holds at
`appendTerm 0 0 (x + 1)`, then `P` holds at the `x`-th member of the fundamental sequence of
`ONote.omegaTower (j + 1) 1`, provided `m + j ≤ n`. -/
lemma Progressive.fundamentalSequence_omegaTower [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] (j : ℕ) (hmj : m + j ≤ n)
    (hP : 𝚷ᴬ_[m + 1].DefinablePred P) (h : Progressive P) {x : V}
    (hx : (jump^[j] P) (appendTerm 0 0 (x + 1))) :
    P (π₂ (fundamentalSequence x (⌜ONote.omegaTower (j + 1) 1⌝ : V))) := by
  induction j generalizing m P with
  | zero =>
    have h₁ : fundamentalSequence x (⌜(1 : ONote)⌝ : V) = ⟪1, 0⟫ := by
      rw [show (1 : ONote) = ONote.oadd 0 1 0 from rfl, quote_oadd,
        fundamentalSequence_of_tail_eq_zero (by simp) (by simp)]
      simp [fundamentalSequence_zero, oaddPred_one]
    rw [ONote.omegaTower_succ, quote_oadd, fundamentalSequence_of_tail_eq_zero (by simp) (by simp)]
    simpa [h₁, oaddPred_one, appendTerm_zero_left] using hx
  | succ j ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1) := mod_ISigma_of_le (s₂ := n) (by omega)
    rw [Function.iterate_succ_apply] at hx
    have he : (⌜ONote.omegaTower (j + 2) 1⌝ : V) =
        appendTerm 0 ⌜ONote.omegaTower (j + 1) 1⌝ (0 + 1) := by
      rw [ONote.omegaTower_succ (j + 1), quote_oadd, appendTerm_zero_left (by simp)]
      simp
    rw [he, pi₂_fundamentalSequence_appendTerm, appendTerm_zero_right]
    exact ih (by omega) (jump_definable hP) (progressive_jump hP h) hx 0 _ h.zero

/-- The formula defining `jump P` from a formula `σ` defining `P`. -/
noncomputable def _root_.FFL.FirstOrder.Arithmetic.ordinalNotationJumpDef
    (σ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “β. ∀ γ, ∀ k, !σ γ → ∀ s, !appendTermDef s γ β k → !σ s”

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
