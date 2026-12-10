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

variable {P : V → Prop} {β γ d : V} {m : ℕ}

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
  apply Bounding.HierarchySymbol.Definable.all
  apply Bounding.HierarchySymbol.Definable.imp
  · definability
  apply Bounding.HierarchySymbol.Definable.imp
  · definability
  apply Bounding.HierarchySymbol.Definable.imp
  · definability
  · definability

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

/-- The jump of a progressive $\Pi_{m + 1}$ predicate is progressive in models of
$\mathsf{I}\Sigma_{m + 1}$.
- [Som95, Lemma 4.4] -/
lemma progressive_jump [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1)] (hP : 𝚷ᴬ_[m + 1].DefinablePred P)
    (h : Progressive P) : Progressive (jump P) := by
  intro β hβ ih γ hγ hadm hb δ hδ hlt
  rcases eq_or_ne β 0 with (rfl | hβ₀)
  · rcases lt_of_fundamentalSequence_eq_succ hadm (fundamentalSequence_addTerm_zero hγ hadm 0) hδ
      hlt with (hlt | rfl)
    · exact hb δ hδ hlt
    · exact h δ hγ hb
  obtain ⟨x, -, hx⟩ := exists_lt_fundamentalSequence_of_limit hadm
    (fundamentalSequence_addTerm_of_ne_zero hγ hβ hβ₀ hadm (pair_unpair _).symm) hδ hlt
  rw [fundamentalSequence_addTerm_of_ne_zero hγ hβ hβ₀ hadm (pair_unpair _).symm, pi₂_pair] at hx
  obtain ⟨hd, hdβ⟩ := hβ.fundamentalSequence_lt hβ₀ x
  apply below_addTerm hP (ih _ hd hdβ) hγ _ hb _ δ hδ hx
  intro k hk
  exact nf_addTerm_of_lt hγ hadm hd hdβ hk

lemma progressive_quote_ofNat (h : Progressive P) (c : ℕ) : P ⌜ONote.ofNat c⌝ := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    apply h _ ((nf_quote _).mpr inferInstance)
    intro δ hδ hlt
    obtain ⟨i, hi, rfl⟩ := exists_eq_quote_ofNat_of_lt hδ hlt
    exact ih i hi

/-- In models of $\mathsf{I}\Sigma_n$, a progressive $\Pi_{m + 1}$ predicate holds at every
notation below $\omega_{k + 1}$ in normal form, provided $m + k \le n$.
- [Som95, Theorem 4.1] -/
theorem Progressive.quote_of_lt_omegaTower {n : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] (k : ℕ) {m : ℕ}
    (hmk : m + k ≤ n) (hP : 𝚷ᴬ_[m + 1].DefinablePred P) (h : Progressive P) {α : ONote}
    (hα : α.NF) (hlt : α < ONote.omegaTower (k + 1) 1) : P ⌜α⌝ := by
  induction k generalizing m P α with
  | zero =>
    obtain ⟨c, rfl⟩ := ONote.exists_eq_ofNat_of_lt_omegaTower_one hα hlt
    exact progressive_quote_ofNat h c
  | succ k ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1) := mod_ISigma_of_le (s₂ := n) (by omega)
    cases α with
    | zero => simpa using h 0 nf_zero (below_zero P)
    | oadd e c a =>
      rw [ONote.omegaTower_succ (k + 1)] at hlt
      have he : NF (⌜e⌝ : V) := (nf_quote e).mpr hα.fst
      have hj : jump P (⌜e⌝ : V) := ih (by omega) (jump_definable hP) (progressive_jump hP h)
        hα.fst (ONote.lt_of_oadd_lt_oadd_one hlt)
      have hb := below_addTerm hP hj nf_zero (by
        intro k hk
        simpa [addTerm_zero_left hk] using nf_oadd_iff.mpr ⟨he, nf_zero, Or.inl rfl⟩)
        (below_zero P) (((c : ℕ) : V) + 1)
      rw [addTerm_zero_left (by simp)] at hb
      apply hb _ ((nf_quote _).mpr hα)
      have hlt' : ONote.oadd e c a < ONote.oadd e (c + 1) 0 :=
        ONote.oadd_lt_oadd_2 hα (by simp)
      have := hα
      have := hα.fst
      simpa using (lt_quote_iff (V := V)).mpr hlt'

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
