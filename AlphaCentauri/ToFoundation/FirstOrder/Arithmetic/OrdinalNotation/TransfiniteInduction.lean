module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.Order
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing

/-!
# Transfinite induction along ordinal notations in models of $\mathsf{I}\Sigma_n$
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

variable {P : V → Prop} {γ d : V} {m : ℕ}

/-- `P` holds at every normal form below `γ`. -/
def Below (P : V → Prop) (γ : V) : Prop := ∀ δ, NF δ → Lt δ γ → P δ

/-- `P` is progressive: it holds at a normal form whenever it holds at every normal form below. -/
def Progressive (P : V → Prop) : Prop := ∀ γ, NF γ → Below P γ → P γ

/-- The Gentzen jump of `P`: `jump P β` states that `Below P γ` implies
`Below P (γ + ω ^ β)` for every normal form `γ` with `γ + ω ^ β` in normal form.
- [Som95, Lemma 4.4] -/
def jump (P : V → Prop) (β : V) : Prop :=
  ∀ γ, NF γ → NF (addTerm γ β 1) → Below P γ → Below P (addTerm γ β 1)

lemma below_zero (P : V → Prop) : Below P 0 := by
  intro δ _ h
  exact absurd h (not_lt_zero δ)

lemma below_definable (hP : 𝚷ᴬ_[m + 1].DefinablePred P) : 𝚷ᴬ_[m + 1].DefinablePred (Below P) := by
  have := hP
  unfold Below
  definability

lemma jump_definable (hP : 𝚷ᴬ_[m + 1].DefinablePred P) : 𝚷ᴬ_[m + 2].DefinablePred (jump P) := by
  have hB : 𝚷ᴬ_[m + 1].DefinablePred (Below P) := below_definable hP
  have : 𝚺ᴬ_[m + 2].DefinablePred (Below P) := hB.of_lt (by simp)
  have : 𝚷ᴬ_[m + 2].DefinablePred (Below P) := hB.of_lt (by simp)
  unfold jump
  definability

lemma below_addTerm [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1)] (hP : 𝚷ᴬ_[m + 1].DefinablePred P) (hd : jump P d)
    (hγ : NF γ) (hadm : ∀ k ≠ 0, NF (addTerm γ d k)) (hb : Below P γ) (k : V) :
    Below P (addTerm γ d k) := by
  have := below_definable hP
  apply InductionOnHierarchy.succ_induction 𝚷 (m + 1) (P := fun k ↦ Below P (addTerm γ d k))
  · definability
  · simpa [addTerm_zero_right] using hb
  · intro k ih
    rw [← addTerm_add_one]
    apply hd _ _ _ ih
    · rcases eq_or_ne k 0 with (rfl | hk)
      · simpa [addTerm_zero_right] using hγ
      · exact hadm k hk
    · rw [addTerm_add_one]
      exact hadm _ (by simp)

lemma Progressive.jump_zero (h : Progressive P) : jump P 0 := by
  intro γ hγ hadm hb δ hδ hlt
  rcases lt_of_fundamentalSequence_eq_succ hadm (fundamentalSequence_addTerm_zero hγ hadm 0) hδ
    hlt with (hlt | rfl)
  · exact hb δ hδ hlt
  · exact h δ hγ hb

/-- The jump of a progressive $\Pi_{m + 1}$ predicate is progressive in models of
$\mathsf{I}\Sigma_{m + 1}$.
- [Som95, Lemma 4.4] -/
lemma progressive_jump [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1)] (hP : 𝚷ᴬ_[m + 1].DefinablePred P)
    (h : Progressive P) : Progressive (jump P) := by
  intro β hβ ih γ hγ hadm hb δ hδ hlt
  rcases eq_or_ne β 0 with (rfl | hβ₀)
  · exact h.jump_zero γ hγ hadm hb δ hδ hlt
  obtain ⟨x, -, hx⟩ := exists_lt_fundamentalSequence_of_limit hadm
    (fundamentalSequence_addTerm_of_ne_zero hγ hβ hβ₀ hadm (pair_unpair _).symm) hδ hlt
  rw [fundamentalSequence_addTerm_of_ne_zero hγ hβ hβ₀ hadm (pair_unpair _).symm, pi₂_pair] at hx
  obtain ⟨hd, hdβ⟩ := hβ.fundamentalSequence_lt hβ₀ x
  apply below_addTerm hP (ih _ hd hdβ) hγ _ hb _ δ hδ hx
  intro k hk
  exact nf_addTerm_of_lt hγ hadm hd hdβ hk

/-- In models of $\mathsf{I}\Sigma_n$, a progressive $\Pi_{m + 1}$ predicate holds at every
notation below $\omega_{k + 1}$ in normal form, provided $m + k \le n$.
- [Som95, Theorem 4.1(a)] -/
lemma Progressive.quote_of_lt_omegaTower {n : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] (k : ℕ) {m : ℕ}
    (hmk : m + k ≤ n) (hP : 𝚷ᴬ_[m + 1].DefinablePred P) (h : Progressive P) {α : ONote}
    (hα : α.NF) (hlt : α < ONote.omegaTower (k + 1) 1) : P ⌜α⌝ := by
  induction k generalizing m P α with
  | zero =>
    obtain ⟨c, rfl⟩ := ONote.exists_eq_ofNat_of_lt_omegaTower_one hα hlt
    clear hα hlt
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      apply h _ ((nf_quote _).mpr inferInstance)
      intro δ hδ hlt
      obtain ⟨i, hi, rfl⟩ := exists_eq_quote_ofNat_of_lt hδ hlt
      exact ih i hi
  | succ k ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1) := mod_ISigma_of_le (s₂ := n) (by omega)
    cases α with
    | zero => simpa using h 0 nf_zero (below_zero P)
    | oadd e c a =>
      rw [ONote.omegaTower_succ (k + 1)] at hlt
      have he : NF (⌜e⌝ : V) := (nf_quote e).mpr hα.fst
      have hj : jump P (⌜e⌝ : V) := ih (by omega) (jump_definable hP) (progressive_jump hP h)
        hα.fst (ONote.lt_of_oadd_lt_oadd_one hlt)
      have hadm (k : V) (hk : k ≠ 0) : NF (addTerm 0 (⌜e⌝ : V) k) := by
        rw [addTerm_zero_left hk]
        exact nf_oadd_iff.mpr ⟨he, nf_zero, Or.inl rfl⟩
      have hb := below_addTerm hP hj nf_zero hadm (below_zero P) (((c : ℕ) : V) + 1)
      rw [addTerm_zero_left (by simp)] at hb
      apply hb _ ((nf_quote _).mpr hα)
      have hlt' : ONote.oadd e c a < ONote.oadd e (c + 1) 0 :=
        ONote.oadd_lt_oadd_2 hα (by simp)
      have := hα
      have := hα.fst
      simpa using (lt_quote_iff (V := V)).mpr hlt'

lemma Progressive.iterate_jump {n : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] (j : ℕ) (hmj : m + j ≤ n)
    (hP : 𝚷ᴬ_[m + 1].DefinablePred P) (h : Progressive P) : Progressive (jump^[j] P) := by
  induction j generalizing m P with
  | zero => exact h
  | succ j ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1) := mod_ISigma_of_le (s₂ := n) (by omega)
    rw [Function.iterate_succ_apply]
    exact ih (by omega) (jump_definable hP) (progressive_jump hP h)

/-- In models of $\mathsf{I}\Sigma_n$, if the `j`-th jump of a progressive $\Pi_{m + 1}$ predicate
`P` holds at the finite notation $x + 1$, then `P` holds at the `x`-th member of the fundamental
sequence of $\omega_{j + 1}$, provided $m + j \le n$. -/
lemma Progressive.fundamentalSequence_omegaTower {n : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] (j : ℕ)
    (hmj : m + j ≤ n) (hP : 𝚷ᴬ_[m + 1].DefinablePred P) (h : Progressive P) {x : V}
    (hx : (jump^[j] P) (addTerm 0 0 (x + 1))) :
    ∃ d, fundamentalSequence x (⌜ONote.omegaTower (j + 1) 1⌝ : V) = ⟪2, d⟫ ∧ P d := by
  induction j generalizing m P with
  | zero =>
    use addTerm 0 0 (x + 1)
    and_intros
    · have hone : (⌜(1 : ONote)⌝ : V) = addTerm 0 0 1 := by
        rw [addTerm_zero_left one_ne_zero, ← quote_zero, ← Nat.cast_one, ← PNat.val_ofNat 1,
          ← quote_oadd]
        rfl
      have h₁ : NF (⌜(1 : ONote)⌝ : V) := (nf_quote _).mpr ONote.nf_one
      have hω : (⌜ONote.omegaTower 1 1⌝ : V) = addTerm 0 ⌜(1 : ONote)⌝ 1 := by
        rw [ONote.omegaTower_succ, quote_oadd, addTerm_zero_left one_ne_zero]
        simp
      have hadm : NF (addTerm 0 (⌜(1 : ONote)⌝ : V) 1) := by
        rw [← hω]
        exact (nf_quote _).mpr (ONote.omegaTower_NF ONote.nf_one 1)
      have hfs : fundamentalSequence x (⌜(1 : ONote)⌝ : V) = ⟪1, 0⟫ := by
        rw [hone]
        exact fundamentalSequence_addTerm_zero nf_zero (hone ▸ h₁) x
      rw [hω, fundamentalSequence_addTerm_of_ne_zero nf_zero h₁ (quote_ne_zero (by decide)) hadm
        hfs]
      simp
    · exact hx
  | succ j ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1) := mod_ISigma_of_le (s₂ := n) (by omega)
    rw [Function.iterate_succ_apply] at hx
    obtain ⟨d, hd, hjd⟩ := ih (by omega) (jump_definable hP) (progressive_jump hP h) hx
    have hω : NF (⌜ONote.omegaTower (j + 1) 1⌝ : V) :=
      (nf_quote _).mpr (ONote.omegaTower_NF ONote.nf_one _)
    have hω₀ : (⌜ONote.omegaTower (j + 1) 1⌝ : V) ≠ 0 :=
      quote_ne_zero (by simp [ONote.omegaTower_succ])
    have hdnf : NF d := by simpa [hd] using (hω.fundamentalSequence_lt hω₀ x).1
    have hadm : NF (addTerm 0 d 1) := by
      rw [addTerm_zero_left one_ne_zero]
      exact nf_oadd_iff.mpr ⟨hdnf, nf_zero, Or.inl rfl⟩
    have he : (⌜ONote.omegaTower (j + 2) 1⌝ : V) = addTerm 0 ⌜ONote.omegaTower (j + 1) 1⌝ 1 := by
      rw [ONote.omegaTower_succ (j + 1), quote_oadd, addTerm_zero_left one_ne_zero]
      simp
    have hadm' : NF (addTerm 0 (⌜ONote.omegaTower (j + 1) 1⌝ : V) 1) := by
      rw [← he]
      exact (nf_quote _).mpr (ONote.omegaTower_NF ONote.nf_one _)
    use addTerm 0 d 1
    and_intros
    · rw [he, fundamentalSequence_addTerm_of_ne_zero nf_zero hω hω₀ hadm' hd]
      simp
    · exact h _ hadm (hjd 0 nf_zero hadm (below_zero P))

/-- The formula defining `Below P` from a formula `σ` defining `P`. -/
noncomputable def _root_.FFL.FirstOrder.Arithmetic.ordinalNotationBelowDef
    (σ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “γ. ∀ δ, !ordinalNotationNFDef.sigma δ → !ordinalNotationLtDef.sigma δ γ → !σ δ”

/-- The formula defining `jump P` from a formula `σ` defining `P`. -/
noncomputable def _root_.FFL.FirstOrder.Arithmetic.ordinalNotationJumpDef
    (σ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “β. ∀ γ, !ordinalNotationNFDef.sigma γ → ∀ s, !addTermDef s γ β 1 →
    !ordinalNotationNFDef.sigma s → !(ordinalNotationBelowDef σ) γ → !(ordinalNotationBelowDef σ) s”

variable {σ : ArithmeticSemisentence 1}

lemma eval_ordinalNotationBelowDef (hσ : ∀ a : V, V ⊧/![a] σ ↔ P a) (γ : V) :
    V ⊧/![γ] (ordinalNotationBelowDef σ) ↔ Below P γ := by
  simp [ordinalNotationBelowDef, Below, hσ]

lemma eval_ordinalNotationJumpDef (hσ : ∀ a : V, V ⊧/![a] σ ↔ P a) (β : V) :
    V ⊧/![β] (ordinalNotationJumpDef σ) ↔ jump P β := by
  simp [ordinalNotationJumpDef, jump, eval_ordinalNotationBelowDef hσ]

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
