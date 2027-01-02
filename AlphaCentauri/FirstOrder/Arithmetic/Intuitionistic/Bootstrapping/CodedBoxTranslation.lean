module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.BoxTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.CodedProvabilityAt
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FefermanEquivalence

/-!
# The box translation of coded formulas

Inside a model `V` of `𝗜𝚺₁`, the box translation of a coded formula, standard or not, its agreement
with the code of the box translation of a standard formula, and its commutation with substitution.
Both hold up to equivalence in the sense of `V`.

- [Vis82]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bounding FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {τ : 𝚺ᴬ₁.Semisentence 1}
  {f g k m n p q s t u v w x y z : V}

/-! ### The provability of a coded formula at its own variables -/

variable (T) in
/-- The coded formula saying that `p`, with `n` bound variables, is provable in `T` at the numerals
of the values of its bound and free variables. It is the version of `T.standardProvabilityAt` for
codes. -/
noncomputable def qqStandardProvabilityAtᵢ (n p : V) : V :=
  qqProvableAtᵢ T (bvarVec 0 n) (fvarVec ‖freeVariablesᵢ ℒₒᵣ p‖) p

variable (T) in
noncomputable def qqStandardProvabilityAtᵢGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y n p. ∃ u, !bvarVecDef u 0 n ∧ ∃ s, !(freeVariablesᵢGraph ℒₒᵣ) s p ∧ ∃ l, !lengthDef l s ∧
    ∃ g, !fvarVecDef g l ∧ !(qqProvableAtᵢGraph T) y u g p”

instance qqStandardProvabilityAtᵢ.defined :
    𝚺ᴬ₁-Function₂[V] qqStandardProvabilityAtᵢ T via qqStandardProvabilityAtᵢGraph T :=
  .mk fun v ↦ by
    simp [qqStandardProvabilityAtᵢGraph, qqStandardProvabilityAtᵢ, freeVariablesᵢ.defined.iff,
      qqProvableAtᵢ.defined.iff]

instance qqStandardProvabilityAtᵢ.definable : 𝚺ᴬ₁-Function₂[V] qqStandardProvabilityAtᵢ T :=
  qqStandardProvabilityAtᵢ.defined.to_definable

instance qqStandardProvabilityAtᵢ.definable' (Γ m) :
    Γᴬ_[m + 1]-Function₂[V] qqStandardProvabilityAtᵢ T :=
  qqStandardProvabilityAtᵢ.definable.of_sigmaOne

private lemma isSemitermVec_bvarVec_zero (n : V) : IsSemitermVec ℒₒᵣ n n (bvarVec 0 n) :=
  .bvarVec (by simp)

@[simp, grind .]
lemma isSemiformulaᵢ_qqStandardProvabilityAtᵢ :
    IsSemiformulaᵢ ℒₒᵣ n (qqStandardProvabilityAtᵢ T n p) :=
  isSemiformulaᵢ_qqProvableAtᵢ (isSemitermVec_bvarVec_zero n) (isSemitermVec_fvarVec _ n)

lemma exists_le_of_mem_freeVariablesᵢ_qqStandardProvabilityAtᵢ
    (hx : x ∈ freeVariablesᵢ ℒₒᵣ (qqStandardProvabilityAtᵢ T n p)) :
    ∃ y ∈ freeVariablesᵢ ℒₒᵣ p, x ≤ y := by
  rcases mem_freeVariablesᵢ_qqProvableAtᵢ (isSemitermVec_bvarVec_zero n)
    (isSemitermVec_fvarVec _ n) hx with ⟨i, hi, hx⟩ | ⟨i, hi, hx⟩
  · simp [nth_bvarVec _ _ _ hi] at hx
  · obtain rfl : x = i := by simpa [nth_fvarVec _ _ hi] using hx
    have h : 0 < freeVariablesᵢ ℒₒᵣ p := by
      by_contra! h
      simp [nonpos_iff_eq_zero.mp h] at hi
    exact ⟨_, log_mem_of_pos h, by simpa [length_of_pos h, lt_succ_iff_le] using hi⟩

lemma substᵢ_qqStandardProvabilityAtᵢ (hv : IsSemitermVec ℒₒᵣ n m v) :
    substᵢ ℒₒᵣ v (qqStandardProvabilityAtᵢ T n p) =
      qqProvableAtᵢ T v (fvarVec ‖freeVariablesᵢ ℒₒᵣ p‖) p := by
  rw [qqStandardProvabilityAtᵢ, substᵢ_qqProvableAtᵢ hv (isSemitermVec_bvarVec_zero n)
    (isSemitermVec_fvarVec _ n), termSubstVec_bvarVec_zero hv,
    termSubstVec_eq_self (isSemitermVec_fvarVec _ 0)]

private lemma isSemitermVec_len (hv : IsSemitermVec ℒₒᵣ n m v) :
    IsSemitermVec ℒₒᵣ (len v) m v := by
  rwa [hv.lh]

private lemma substᵢ_substᵢ_fvSubstᵢ_qqStandardProvabilityAtᵢ
    (hf : IsSemitermVec ℒₒᵣ (len f) 0 f) (hw : IsSemitermVec ℒₒᵣ n m w)
    (hv : IsSemitermVec ℒₒᵣ m 0 v) :
    substᵢ ℒₒᵣ v (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (qqStandardProvabilityAtᵢ T n p))) =
      qqProvableAtᵢ T (termSubstVec ℒₒᵣ n v w)
        (termFvSubstVec ℒₒᵣ ‖freeVariablesᵢ ℒₒᵣ p‖ f (fvarVec ‖freeVariablesᵢ ℒₒᵣ p‖)) p := by
  have h := hf.termFvSubstVec (isSemitermVec_fvarVec (L := ℒₒᵣ) ‖freeVariablesᵢ ℒₒᵣ p‖ 0)
  rw [qqStandardProvabilityAtᵢ, fvSubstᵢ_qqProvableAtᵢ hf (isSemitermVec_bvarVec_zero n)
    (isSemitermVec_fvarVec _ n), termFvSubstVec_bvarVec,
    substᵢ_qqProvableAtᵢ hw (isSemitermVec_bvarVec_zero n) (h.weaken zero_le),
    termSubstVec_bvarVec_zero hw, termSubstVec_eq_self h,
    substᵢ_qqProvableAtᵢ hv hw (h.weaken zero_le), termSubstVec_eq_self h]

private lemma exists_bound (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hw : IsSemitermVec ℒₒᵣ n m w)
    (hf : ∀ x < len f, (∃ i, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a) :
    ∃ k : V, (∀ x ∈ freeVariablesᵢ ℒₒᵣ (substᵢ ℒₒᵣ w p), x < k) ∧
      (∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < k) ∧
      ∀ x < len f, (∃ i < k, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a := by
  use substᵢ ℒₒᵣ w p + w + f
  and_intros
  · intro x hx
    have h := lt_of_mem_freeVariablesᵢ (hp.subst hw).isUFormulaᵢ x hx
    exact lt_of_lt_of_le h (by simp [add_assoc])
  · intro i hi x hx
    have h := (lt_of_mem_termFreeVariables (hw.nth hi).isUTerm x hx).trans_le (nth_le w i)
    exact lt_of_lt_of_le h (by simp [add_right_comm _ w])
  · intro x hx
    apply (hf x hx).imp_left
    rintro ⟨i, hi⟩
    have h : i < f := lt_of_lt_of_le (var_lt_qqFvar i) <| hi ▸ nth_le f x
    exact ⟨i, lt_of_lt_of_le h (by simp), hi⟩

private lemma numeralInstanceᵢ_qqStandardProvabilityAtᵢ (y z n p : V) :
    numeralInstanceᵢ y z (qqStandardProvabilityAtᵢ T n p) =
      qqProvableAtᵢ T (numeralVec n y) (numeralVec ‖freeVariablesᵢ ℒₒᵣ p‖ z) p := by
  have h := isSemitermVec_fvarVec (L := ℒₒᵣ) ‖freeVariablesᵢ ℒₒᵣ p‖ 0
  have h₁ := isSemitermVec_numeralVec ‖freeVariablesᵢ ℒₒᵣ p‖ z 0
  have h₂ := isSemitermVec_numeralVec n y 0
  have e : termFvSubstVec ℒₒᵣ ‖freeVariablesᵢ ℒₒᵣ p‖ (numeralVec ‖freeVariablesᵢ ℒₒᵣ p‖ z)
      (fvarVec ‖freeVariablesᵢ ℒₒᵣ p‖) = numeralVec ‖freeVariablesᵢ ℒₒᵣ p‖ z := by
    apply nth_ext' ‖freeVariablesᵢ ℒₒᵣ p‖ (by simp [h.isUTerm]) (by simp)
    intro i hi
    rw [nth_termFvSubstVec h.isUTerm hi, nth_fvarVec _ i hi, termFvSubst_fvar,
      ite_eq_left (by simpa using hi)]
  rw [numeralInstanceᵢ_eq (n := n) (m := ‖freeVariablesᵢ ℒₒᵣ p‖) (by simp),
    qqStandardProvabilityAtᵢ,
    fvSubstᵢ_qqProvableAtᵢ (by simp) (isSemitermVec_bvarVec_zero n) (isSemitermVec_fvarVec _ n),
    termFvSubstVec_bvarVec, e,
    substᵢ_qqProvableAtᵢ h₂ (isSemitermVec_bvarVec_zero n) (h₁.weaken zero_le),
    termSubstVec_bvarVec_zero h₂, termSubstVec_eq_self h₁]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_le_of_mem_freeVariablesᵢ_qqStandardProvabilityAtᵢ hx
  exact lt_of_le_of_lt hxy (lt_length_of_mem hy)

/-! ### Equivalence -/

section

variable [𝗛𝗔 ⪯ T] (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

private lemma qqProvableAtᵢ_fvarVecFrom_iff (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hp : IsSemiformulaᵢ ℒₒᵣ (len u) p) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) :
    FefermanDerivableᵢ τ.val s
      (qqProvableAtᵢ T 0 (vecAppend g u) (substᵢ ℒₒᵣ (fvarVecFrom (len g) (len u)) p)) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) := by
  have hg' : IsSemitermVec ℒₒᵣ (len (vecAppend g u)) 0 (vecAppend g u) := hg.vecAppend hu
  have hv := isSemitermVec_fvarVecFrom (L := ℒₒᵣ) (len g) (len u) 0
  have e : termSubstVec ℒₒᵣ (len u) 0
      (termFvSubstVec ℒₒᵣ (len u) (vecAppend g u) (fvarVecFrom (len g) (len u))) = u := by
    have h := hg'.termFvSubstVec hv
    apply nth_ext' (len u) (by simp [h.isUTerm]) rfl
    intro i hi
    rw [nth_termSubstVec h.isUTerm hi, termSubst_eq_self (h.nth hi) (by simp),
      nth_termFvSubstVec hv.isUTerm hi, nth_fvarVecFrom hi, termFvSubst_fvar,
      ite_eq_left (by simp [hi]), nth_vecAppend_len_add]
  rw [qqProvableAtᵢ_substᵢ_iff H hs (by simp) hg' hp (by simp)
    (fun i hi x hx ↦ by
      obtain rfl : x = len g + i := by simpa [nth_fvarVecFrom hi] using hx
      simpa using hi), e]
  have h₁ (i : V) (hi : i < len u) := FefermanDerivableᵢ.eq_refl H hs (hu.nth hi)
  have h₂ (i : V) (hi : i < len g) := FefermanDerivableᵢ.eq_refl H hs (hg.nth hi)
  constructor
  · exact qqProvableAtᵢ_congr H hs hu hg' hu hg hp hf le_rfl le_rfl (by simp) le_rfl
      h₁ fun x hx ↦ by simpa [nth_vecAppend_of_lt hx] using h₂ x hx
  · exact qqProvableAtᵢ_congr H hs hu hg hu hg' hp hf le_rfl le_rfl le_rfl (by simp)
      h₁ fun x hx ↦ by simpa [nth_vecAppend_of_lt hx] using h₂ x hx

/-- Formulas equivalent over the axioms of `T` are provable in `T` at the same terms. -/
theorem qqProvableAtᵢ_iff_of_equiv (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (h : FefermanEquivᵢ (Presentation.formula T).val (len u) p q)
    (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) (hfq : ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < len g) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g q) := by
  have hg' : IsSemitermVec ℒₒᵣ (len (vecAppend g u)) 0 (vecAppend g u) := hg.vecAppend hu
  have hv := isSemitermVec_fvarVecFrom (L := ℒₒᵣ) (len g) (len u) 0
  have key {p q : V} (h : FefermanEquivᵢ (Presentation.formula T).val (len u) p q)
      (hp : FefermanDerivableᵢ τ.val s
        (qqProvableAtᵢ T 0 (vecAppend g u) (substᵢ ℒₒᵣ (fvarVecFrom (len g) (len u)) p))) :
      FefermanDerivableᵢ τ.val s
        (qqProvableAtᵢ T 0 (vecAppend g u) (substᵢ ℒₒᵣ (fvarVecFrom (len g) (len u)) q)) :=
    qqProvableAtᵢ_of_derivable H hs (by simp) hg'
      (t := {substᵢ ℒₒᵣ (fvarVecFrom (len g) (len u)) p})
      ((h.derivable_iff hv).mp <| .initial (by simp [h.isSemiformulaᵢ_left.subst hv]) (by simp))
      (by simpa using hp)
  rw [← qqProvableAtᵢ_fvarVecFrom_iff H hs hu hg h.isSemiformulaᵢ_left hfp,
    ← qqProvableAtᵢ_fvarVecFrom_iff H hs hu hg h.isSemiformulaᵢ_right hfq]
  exact ⟨key h, key h.symm⟩

omit [𝗛𝗔 ⪯ T] in
private lemma qqStandardProvabilityAtᵢ_iff (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hv : IsSemitermVec ℒₒᵣ n 0 v) (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) :
    FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ v (qqStandardProvabilityAtᵢ T n p)) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T v (fvarVec m) p) := by
  obtain rfl := hv.lh
  rw [substᵢ_qqStandardProvabilityAtᵢ hv]
  exact qqProvableAtᵢ_fvarVec_iff H hs hv hp (fun x ↦ lt_length_of_mem)
    (length_le_iff_forall_mem_lt.mpr hf)

/-- Formulas equivalent over the axioms of `T` have equivalent provability. -/
theorem FefermanEquivᵢ.qqStandardProvabilityAtᵢ
    (h : FefermanEquivᵢ (Presentation.formula T).val n p q) :
    FefermanEquivᵢ τ.val n (qqStandardProvabilityAtᵢ T n p) (qqStandardProvabilityAtᵢ T n q) := by
  apply FefermanEquivᵢ.intro (by simp) (by simp)
  intro v s hv hs
  have hp := h.isSemiformulaᵢ_left
  have hq := h.isSemiformulaᵢ_right
  obtain rfl := hv.lh
  have hm (x : V) (hx : x ∈ freeVariablesᵢ ℒₒᵣ (p ^🡒 q)) :
      x < ‖freeVariablesᵢ ℒₒᵣ (p ^🡒 q)‖ := lt_length_of_mem hx
  simp only [freeVariablesᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ, mem_cup_iff] at hm
  rw [qqStandardProvabilityAtᵢ_iff H hs hv hp fun x hx ↦ hm x (.inl hx),
    qqStandardProvabilityAtᵢ_iff H hs hv hq fun x hx ↦ hm x (.inr hx)]
  exact qqProvableAtᵢ_iff_of_equiv H hs hv (by simpa using isSemitermVec_fvarVec _ 0) h
    (by simpa using fun x hx ↦ hm x (.inl hx)) (by simpa using fun x hx ↦ hm x (.inr hx))

omit [𝗛𝗔 ⪯ T] in
theorem fefermanEquivᵢ_qqStandardProvabilityAtᵢ_quote {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) :
    FefermanEquivᵢ τ.val (k : V) (qqStandardProvabilityAtᵢ T k ⌜φ⌝)
      ⌜𝔅[T] φ⌝ := by
  apply FefermanEquivᵢ.intro (by simp) (by simp)
  intro v s hv hs
  rw [substᵢ_qqStandardProvabilityAtᵢ hv]
  have hk := hv.lh
  exact qqProvableAtᵢ_quote_iff H hs (by simpa [hk] using hv)
    (by simpa using isSemitermVec_fvarVec _ 0) φ hk

/-- Provability at the variables commutes with substituting terms for the bound variables, and
variables or numerals for the free variables. -/
theorem fefermanEquivᵢ_qqStandardProvabilityAtᵢ_substᵢ_fvSubstᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n m w) (hf : IsSemitermVec ℒₒᵣ (len f) 0 f)
    (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f)
    (hfv : ∀ x < len f, (∃ i, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a) :
    FefermanEquivᵢ τ.val m
      (qqStandardProvabilityAtᵢ T m (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f p)))
      (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (qqStandardProvabilityAtᵢ T n p))) := by
  have hp' := hp.fvSubst hf
  apply FefermanEquivᵢ.intro (by simp)
    ((isSemiformulaᵢ_qqStandardProvabilityAtᵢ.fvSubst hf).subst hw)
  intro v s hv hs
  obtain ⟨k, hk, hwk, hfk⟩ := exists_bound hp' hw hfv
  have h₁ := isSemitermVec_fvarVec (L := ℒₒᵣ) ‖freeVariablesᵢ ℒₒᵣ p‖ 0
  have h₂ := hf.termFvSubstVec h₁
  have h₃ := hv.termSubstVec hw
  have hl : ‖freeVariablesᵢ ℒₒᵣ p‖ ≤ len f := length_le_iff_forall_mem_lt.mpr hfp
  have hi (x : V) (hx : x < ‖freeVariablesᵢ ℒₒᵣ p‖) :
      (termFvSubstVec ℒₒᵣ ‖freeVariablesᵢ ℒₒᵣ p‖ f (fvarVec ‖freeVariablesᵢ ℒₒᵣ p‖)).[x] =
        f.[x] := by
    rw [nth_termFvSubstVec h₁.isUTerm hx, nth_fvarVec _ _ hx, termFvSubst_fvar,
      ite_eq_left (hx.trans_le hl)]
  have h₂' := isSemitermVec_len h₂
  have h₃' := isSemitermVec_len h₃
  have hg := isSemitermVec_len <| isSemitermVec_fvarVec (L := ℒₒᵣ) k 0
  rw [substᵢ_substᵢ_fvSubstᵢ_qqStandardProvabilityAtᵢ hf hw hv,
    qqStandardProvabilityAtᵢ_iff H hs hv (hp'.subst hw) hk,
    qqProvableAtᵢ_substᵢ_iff H hs (isSemitermVec_len hv) hg hp' (by rwa [hv.lh])
      (by simpa using hwk), termFvSubstVec_fvarVec hw.isUTerm,
    qqProvableAtᵢ_fvSubstᵢ_iff H hs h₃' hg hp hf hfp (by simpa using hfk),
    termFvSubstVec_fvarVec hf.isUTerm]
  generalize termFvSubstVec ℒₒᵣ ‖freeVariablesᵢ ℒₒᵣ p‖ f (fvarVec ‖freeVariablesᵢ ℒₒᵣ p‖) = g at *
  have h₄ (i : V) (hi : i < n) := FefermanDerivableᵢ.eq_refl H hs (h₃.nth hi)
  have h₅ (x : V) (hx : x < ‖freeVariablesᵢ ℒₒᵣ p‖) :=
    FefermanDerivableᵢ.eq_refl H hs (hf.nth (hx.trans_le hl))
  constructor
  · exact qqProvableAtᵢ_congr H hs h₃' hf h₃' h₂' hp (fun x ↦ lt_length_of_mem)
      h₃.lh.ge h₃.lh.ge hl h₂.lh.ge h₄ fun x hx ↦ by
        rw [hi x hx]
        exact h₅ x hx
  · exact qqProvableAtᵢ_congr H hs h₃' h₂' h₃' hf hp (fun x ↦ lt_length_of_mem)
      h₃.lh.ge h₃.lh.ge h₂.lh.ge hl h₄ fun x hx ↦ by
        rw [hi x hx]
        exact h₅ x hx

private lemma fefermanProvableᵢ_numeralInstanceᵢ_qqStandardProvabilityAtᵢ
    (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (h : FefermanProvableᵢ (Presentation.formula T).val (numeralInstanceᵢ y z p)) :
    FefermanProvableᵢ τ.val (numeralInstanceᵢ y z (qqStandardProvabilityAtᵢ T n p)) := by
  have hs : IsFormulaSetᵢ ℒₒᵣ (∅ : V) := by simp
  have h₀ : IsSemitermVec ℒₒᵣ (len (0 : V)) 0 0 := by simp
  have hy := isSemitermVec_numeralVec n y 0
  have hz := isSemitermVec_numeralVec ‖freeVariablesᵢ ℒₒᵣ p‖ z 0
  have hfp (x : V) : x ∈ freeVariablesᵢ ℒₒᵣ p → x < ‖freeVariablesᵢ ℒₒᵣ p‖ := lt_length_of_mem
  have h₁ : FefermanDerivableᵢ τ.val ∅ (substNumeralᵢ
      ⌜(fefermanProvableᵢ (Presentation.formula T).val)ⁱ⌝ (numeralInstanceᵢ y z p)) :=
    (FefermanDerivableᵢ.isHeytingTheoryᵢ H hs).of_models_sigma1 (v := ![numeralInstanceᵢ y z p])
      (hierarchy_fefermanProvableᵢ (m := 0) (Presentation.formula T).sigma_prop) (by simpa using h)
  have h₂ := (qqProvableAtᵢ_iff_of_isSentenceᵢ H hs h₀ h₀
    (numeralInstanceᵢ_isSentenceᵢ hp.isUFormulaᵢ)).mpr h₁
  rw [numeralInstanceᵢ_eq hp hfp, qqProvableAtᵢ_substᵢ_iff H hs h₀ h₀ (hp.fvSubst (by simp))
      (by simp) (fun i hi ↦ by
        rw [nth_numeralVec y hi, (Language.IsClosedSemiterm.numeral 0 _).termFreeVariables_eq]
        simp)] at h₂
  have h₃ := hy.isUTerm
  rw [← fvarVec_zero, termFvSubstVec_fvarVec h₃, fvarVec_zero, termSubstVec_eq_self hy,
    qqProvableAtᵢ_fvSubstᵢ_iff H hs (by simp) h₀ hp (by simp) (by simpa using hfp)
      (fun x hx ↦ .inr ⟨_, nth_numeralVec z (by simpa using hx)⟩), len_numeralVec,
    ← fvarVec_zero, termFvSubstVec_fvarVec hz.isUTerm] at h₂
  rwa [numeralInstanceᵢ_qqStandardProvabilityAtᵢ, ← fefermanDerivableᵢ_empty_iff]

/-- Provability with parameters implies its own provability. -/
theorem qqProvableAtᵢ_qqStandardProvabilityAtᵢ (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hp : IsSemiformulaᵢ ℒₒᵣ n p) (h : FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p)) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (qqStandardProvabilityAtᵢ T n p)) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have h₁ : FefermanDerivableAtᵢ τ.val s
      (“q n p. !(qqStandardProvabilityAtᵢGraph T) q n p ∧ !(isSemiformulaᵢ ℒₒᵣ).sigma n p” :
        ArithmeticSemisentence 3)ⁱ
      ![numeral (qqStandardProvabilityAtᵢ T n p), numeral n, numeral p] :=
    HP.of_models_sigma1 (v := ![qqStandardProvabilityAtᵢ T n p, n, p]) (by simp)
      (by simpa [qqStandardProvabilityAtᵢ.defined.iff] using hp)
  apply HP.of_models₂ (t := ![vecTerm u, vecTerm g, numeral p, numeral n,
      numeral (qqStandardProvabilityAtᵢ T n p)]) (φ := provableAtNumeralsᵢ T)
    (ψ := provableAtNumeralsᵢ T) ![0, 1, 2] ![4, 3, 2] ![0, 1, 4]
    (by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm]) (by simp) _ h h₁
  intro M _ _ v h h₁
  have h₁ : v 4 = qqStandardProvabilityAtᵢ T (v 3) (v 2) ∧ IsSemiformulaᵢ ℒₒᵣ (v 3) (v 2) := by
    simpa [qqStandardProvabilityAtᵢ.defined.iff] using h₁
  simp only [models_provableAtNumeralsᵢ_iff] at h ⊢
  simpa [h₁.1] using fefermanProvableᵢ_numeralInstanceᵢ_qqStandardProvabilityAtᵢ
    fefermanProvableᵢ_of_provable_heyting h₁.2 h

/-! ### Provability of formulas without bound variables -/

omit [𝗛𝗔 ⪯ T] in
private lemma qqStandardProvabilityAtᵢ_zero_iff (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hp : IsFormulaᵢ ℒₒᵣ p) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) :
    FefermanDerivableᵢ τ.val s (qqStandardProvabilityAtᵢ T 0 p) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T 0 (fvarVec m) p) := by
  have h := qqStandardProvabilityAtᵢ_iff (T := T) H hs (v := 0) (by simp) hp hf
  rwa [substᵢ_eq_self isSemiformulaᵢ_qqStandardProvabilityAtᵢ (by simp) (by simp)] at h

omit [𝗛𝗔 ⪯ T] in
/-- Provability is closed under derivability over the axioms of `T`. -/
theorem qqStandardProvabilityAtᵢ_of_derivable (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (h : FefermanDerivableᵢ (Presentation.formula T).val t p)
    (ht : ∀ q ∈ t, FefermanDerivableᵢ τ.val s (qqStandardProvabilityAtᵢ T 0 q)) :
    FefermanDerivableᵢ τ.val s (qqStandardProvabilityAtᵢ T 0 p) := by
  have hf {q : V} (hq : IsFormulaᵢ ℒₒᵣ q) (hm : q ≤ t + p) :
      ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < t + p := fun x hx ↦
    (lt_of_mem_freeVariablesᵢ hq.isUFormulaᵢ x hx).trans_le hm
  apply (qqStandardProvabilityAtᵢ_zero_iff H hs h.isFormulaᵢ (hf h.isFormulaᵢ (by simp))).mpr
  apply qqProvableAtᵢ_of_derivable H hs (by simp) (by simpa using isSemitermVec_fvarVec _ 0) h
  intro q hq
  have hq' := h.isFormulaSetᵢ q hq
  exact (qqStandardProvabilityAtᵢ_zero_iff H hs hq' (hf hq' <|
    (lt_of_mem hq).le.trans (by simp))).mp (ht q hq)

/-- Provability implies its own provability. -/
theorem qqStandardProvabilityAtᵢ_qqStandardProvabilityAtᵢ (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hp : IsFormulaᵢ ℒₒᵣ p) (h : FefermanDerivableᵢ τ.val s (qqStandardProvabilityAtᵢ T 0 p)) :
    FefermanDerivableᵢ τ.val s
      (qqStandardProvabilityAtᵢ T 0 (qqStandardProvabilityAtᵢ T 0 p)) := by
  have hf (x : V) (hx : x ∈ freeVariablesᵢ ℒₒᵣ p) : x < ‖freeVariablesᵢ ℒₒᵣ p‖ :=
    lt_length_of_mem hx
  apply (qqStandardProvabilityAtᵢ_zero_iff H hs isSemiformulaᵢ_qqStandardProvabilityAtᵢ
    (m := ‖freeVariablesᵢ ℒₒᵣ p‖) fun x hx ↦ _).mpr
  · exact qqProvableAtᵢ_qqStandardProvabilityAtᵢ H hs (by simp)
      (by simpa using isSemitermVec_fvarVec _ 0) hp
      ((qqStandardProvabilityAtᵢ_zero_iff H hs hp hf).mp h)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_le_of_mem_freeVariablesᵢ_qqStandardProvabilityAtᵢ hx
    exact hxy.trans_lt (hf y hy)

/-- Provability at the variables commutes with the shift. -/
theorem fefermanEquivᵢ_qqStandardProvabilityAtᵢ_shiftᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p) :
    FefermanEquivᵢ τ.val n (qqStandardProvabilityAtᵢ T n (shiftᵢ ℒₒᵣ p))
      (shiftᵢ ℒₒᵣ (qqStandardProvabilityAtᵢ T n p)) := by
  have hw := isSemitermVec_bvarVec_zero n
  have h := fefermanEquivᵢ_qqStandardProvabilityAtᵢ_substᵢ_fvSubstᵢ (T := T) H hp hw
    (isSemitermVec_len <| isSemitermVec_fvarVecFrom 1 ‖freeVariablesᵢ ℒₒᵣ p‖ 0)
    (by simpa using fun x ↦ lt_length_of_mem)
    (by simpa using fun x hx ↦ .inl ⟨1 + x, nth_fvarVecFrom hx⟩)
  have e {q : V} (hq : IsSemiformulaᵢ ℒₒᵣ n q) : substᵢ ℒₒᵣ (bvarVec 0 n) q = q :=
    substᵢ_eq_self hq hw fun i hi ↦ by simp [nth_bvarVec _ _ _ hi]
  have hq := isSemiformulaᵢ_qqStandardProvabilityAtᵢ (T := T) (n := n) (p := p)
  rwa [fvSubstᵢ_fvarVecFrom_one hp.isUFormulaᵢ fun x ↦ lt_length_of_mem,
    fvSubstᵢ_fvarVecFrom_one hq.isUFormulaᵢ, e hp.shift, e hq.shift] at h
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_le_of_mem_freeVariablesᵢ_qqStandardProvabilityAtᵢ hx
  exact hxy.trans_lt (lt_length_of_mem hy)

end

/-! ### The box translation -/

namespace BoxTranslationᵢ

variable (T) in
noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y n k R v. !qqRelDef y k R v”
  falsum := .mkSigma “y n. !qqFalsumDef y”
  and := .mkSigma “y n p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y n p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  imp := .mkSigma “y n p₁ p₂ y₁ y₂. ∃ z, !qqImpDef z y₁ y₂ ∧
    ∃ b, !(qqStandardProvabilityAtᵢGraph T) b n z ∧ !qqAndDef y z b”
  all := .mkSigma “y n p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ ∃ z, !qqAllDef z y₁ ∧
    ∃ b, !(qqStandardProvabilityAtᵢGraph T) b n z ∧ !qqAndDef y z b”
  exs := .mkSigma “y n p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”
  allChanges := .mkSigma “n' n i. n' = n + 1”
  exsChanges := .mkSigma “n' n i. n' = n + 1”

variable (T) in
noncomputable def construction : UformulaRec1ᵢ.Construction V (blueprint T) where
  rel _ := fun k R v ↦ ^rel k R v
  falsum _ := ^⊥
  and _ := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _ := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  imp n := fun _ _ y₁ y₂ ↦ (y₁ ^🡒 y₂) ^⋏ qqStandardProvabilityAtᵢ T n (y₁ ^🡒 y₂)
  all n := fun _ ys ↦ (^∀ ys.[0]) ^⋏ qqStandardProvabilityAtᵢ T n (^∀ ys.[0])
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  allChanges n _ := n + 1
  exsChanges n _ := n + 1
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint, qqStandardProvabilityAtᵢ.defined.iff]
  all_defined := .mk fun v ↦ by simp [blueprint, qqStandardProvabilityAtᵢ.defined.iff]
  exs_defined := .mk fun v ↦ by simp [blueprint]
  allChanges_defined := .mk fun v ↦ by simp [blueprint]
  exChanges_defined := .mk fun v ↦ by simp [blueprint]

end BoxTranslationᵢ

open BoxTranslationᵢ

variable (T) in
/-- The box translation `T.boxTranslation` on codes, for a formula with `n` bound variables.

- [Vis82] -/
noncomputable def boxTranslationᵢ (n p : V) : V := (construction T).result ℒₒᵣ n p

variable (T) in
noncomputable def boxTranslationᵢGraph : 𝚺ᴬ₁.Semisentence 3 := (blueprint T).result ℒₒᵣ

instance boxTranslationᵢ.defined :
    𝚺ᴬ₁-Function₂[V] boxTranslationᵢ T via boxTranslationᵢGraph T :=
  (construction T).result_defined

instance boxTranslationᵢ.definable : 𝚺ᴬ₁-Function₂[V] boxTranslationᵢ T :=
  boxTranslationᵢ.defined.to_definable

instance boxTranslationᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₂[V] boxTranslationᵢ T :=
  boxTranslationᵢ.definable.of_sigmaOne

@[simp, grind =]
lemma boxTranslationᵢ_rel {R : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    boxTranslationᵢ T n (^rel k R v) = ^rel k R v := by
  simp [boxTranslationᵢ, hR, hv, construction]

@[simp, grind =]
lemma boxTranslationᵢ_falsum (n : V) : boxTranslationᵢ T n ^⊥ = ^⊥ := by
  simp [boxTranslationᵢ, construction]

@[simp, grind =]
lemma boxTranslationᵢ_and (hp : IsUFormulaᵢ ℒₒᵣ p) (hq : IsUFormulaᵢ ℒₒᵣ q) :
    boxTranslationᵢ T n (p ^⋏ q) = boxTranslationᵢ T n p ^⋏ boxTranslationᵢ T n q := by
  simp [boxTranslationᵢ, hp, hq, construction]

@[simp, grind =]
lemma boxTranslationᵢ_or (hp : IsUFormulaᵢ ℒₒᵣ p) (hq : IsUFormulaᵢ ℒₒᵣ q) :
    boxTranslationᵢ T n (p ^⋎ q) = boxTranslationᵢ T n p ^⋎ boxTranslationᵢ T n q := by
  simp [boxTranslationᵢ, hp, hq, construction]

@[simp, grind =]
lemma boxTranslationᵢ_imp (hp : IsUFormulaᵢ ℒₒᵣ p) (hq : IsUFormulaᵢ ℒₒᵣ q) :
    boxTranslationᵢ T n (p ^🡒 q) = (boxTranslationᵢ T n p ^🡒 boxTranslationᵢ T n q) ^⋏
      qqStandardProvabilityAtᵢ T n (boxTranslationᵢ T n p ^🡒 boxTranslationᵢ T n q) := by
  simp [boxTranslationᵢ, hp, hq, construction]

@[simp, grind =]
lemma boxTranslationᵢ_all (hp : IsUFormulaᵢ ℒₒᵣ p) :
    boxTranslationᵢ T n (^∀ p) = (^∀ (boxTranslationᵢ T (n + 1) p)) ^⋏
      qqStandardProvabilityAtᵢ T n (^∀ (boxTranslationᵢ T (n + 1) p)) := by
  simp [boxTranslationᵢ, hp, construction]

@[simp, grind =]
lemma boxTranslationᵢ_exs (hp : IsUFormulaᵢ ℒₒᵣ p) :
    boxTranslationᵢ T n (^∃ p) = ^∃ (boxTranslationᵢ T (n + 1) p) := by
  simp [boxTranslationᵢ, hp, construction]

lemma boxTranslationᵢ_eq_zero_of_not_isUFormulaᵢ (h : ¬IsUFormulaᵢ ℒₒᵣ p) :
    boxTranslationᵢ T n p = 0 := (construction T).result_prop_not _ h

@[simp, grind .]
lemma IsSemiformulaᵢ.boxTranslationᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p) :
    IsSemiformulaᵢ ℒₒᵣ n (boxTranslationᵢ T n p) := by
  induction hp using IsSemiformulaᵢ.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv => simp [hR, hv, hv.isUTerm]
  | falsum => simp
  | and n p q hp hq ihp ihq => simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | or n p q hp hq ihp ihq => simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | imp n p q hp hq ihp ihq => simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | all n p hp ih => simp [hp.isUFormulaᵢ, ih]
  | exs n p hp ih => simp [hp.isUFormulaᵢ, ih]

private lemma exists_le_of_mem_union {a b c d : V} (h₁ : ∀ x ∈ a, ∃ y ∈ c, x ≤ y)
    (h₂ : ∀ x ∈ b, ∃ y ∈ d, x ≤ y) : ∀ x ∈ a ∪ b, ∃ y ∈ c ∪ d, x ≤ y := by
  intro x hx
  rcases mem_cup_iff.mp hx with hx | hx
  · obtain ⟨y, hy, h⟩ := h₁ x hx
    exact ⟨y, mem_cup_iff.mpr <| .inl hy, h⟩
  · obtain ⟨y, hy, h⟩ := h₂ x hx
    exact ⟨y, mem_cup_iff.mpr <| .inr hy, h⟩

private lemma exists_le_of_mem_freeVariablesᵢ_and_qqStandardProvabilityAtᵢ
    (hp : IsSemiformulaᵢ ℒₒᵣ n p) (h : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, ∃ y ∈ s, x ≤ y) :
    ∀ x ∈ freeVariablesᵢ ℒₒᵣ (p ^⋏ qqStandardProvabilityAtᵢ T n p), ∃ y ∈ s, x ≤ y := by
  intro x hx
  rw [freeVariablesᵢ_and hp.isUFormulaᵢ isSemiformulaᵢ_qqStandardProvabilityAtᵢ.isUFormulaᵢ,
    mem_cup_iff] at hx
  rcases hx with hx | hx
  · exact h x hx
  · obtain ⟨y, hy, hxy⟩ := exists_le_of_mem_freeVariablesᵢ_qqStandardProvabilityAtᵢ hx
    obtain ⟨z, hz, hyz⟩ := h y hy
    exact ⟨z, hz, hxy.trans hyz⟩

/-- The largest free variable of the box translation of `p` is not larger than that of `p`. -/
lemma exists_le_of_mem_freeVariablesᵢ_boxTranslationᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p) :
    ∀ x ∈ freeVariablesᵢ ℒₒᵣ (boxTranslationᵢ T n p), ∃ y ∈ freeVariablesᵢ ℒₒᵣ p, x ≤ y := by
  induction hp using IsSemiformulaᵢ.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    rw [boxTranslationᵢ_rel hR hv.isUTerm]
    exact fun x hx ↦ ⟨x, hx, le_rfl⟩
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    have hp' := hp.boxTranslationᵢ (T := T)
    have hq' := hq.boxTranslationᵢ (T := T)
    simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ, hp'.isUFormulaᵢ, hq'.isUFormulaᵢ] using!
      exists_le_of_mem_union ihp ihq
  | or n p q hp hq ihp ihq =>
    have hp' := hp.boxTranslationᵢ (T := T)
    have hq' := hq.boxTranslationᵢ (T := T)
    simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ, hp'.isUFormulaᵢ, hq'.isUFormulaᵢ] using!
      exists_le_of_mem_union ihp ihq
  | imp n p q hp hq ihp ihq =>
    have hp' := hp.boxTranslationᵢ (T := T)
    have hq' := hq.boxTranslationᵢ (T := T)
    rw [boxTranslationᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ]
    apply exists_le_of_mem_freeVariablesᵢ_and_qqStandardProvabilityAtᵢ (by simp [hp', hq'])
    simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ, hp'.isUFormulaᵢ, hq'.isUFormulaᵢ] using!
      exists_le_of_mem_union ihp ihq
  | all n p hp ih =>
    have hp' := hp.boxTranslationᵢ (T := T)
    rw [boxTranslationᵢ_all hp.isUFormulaᵢ]
    apply exists_le_of_mem_freeVariablesᵢ_and_qqStandardProvabilityAtᵢ (by simp [hp'])
    simpa [hp.isUFormulaᵢ, hp'.isUFormulaᵢ] using ih
  | exs n p hp ih =>
    have hp' := hp.boxTranslationᵢ (T := T)
    simpa [hp.isUFormulaᵢ, hp'.isUFormulaᵢ] using ih

lemma lt_of_mem_freeVariablesᵢ_boxTranslationᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (h : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) :
    ∀ x ∈ freeVariablesᵢ ℒₒᵣ (boxTranslationᵢ T n p), x < m := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_le_of_mem_freeVariablesᵢ_boxTranslationᵢ hp x hx
  exact lt_of_le_of_lt hxy (h y hy)

@[grind .]
lemma IsSentenceᵢ.boxTranslationᵢ (hp : IsSentenceᵢ ℒₒᵣ p) :
    IsSentenceᵢ ℒₒᵣ (boxTranslationᵢ T 0 p) := by
  apply isSentenceᵢ_iff.mpr
  use hp.isFormulaᵢ.boxTranslationᵢ
  apply mem_ext
  intro x
  have h := exists_le_of_mem_freeVariablesᵢ_boxTranslationᵢ (T := T) hp.isFormulaᵢ x
  simpa [hp.freeVariablesᵢ_eq] using h

section

variable [𝗛𝗔 ⪯ T]

/-- For a standard formula the box translation on codes is equivalent to the code of the box
translation. -/
theorem fefermanEquivᵢ_boxTranslationᵢ_quote
    (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V)) {k : ℕ}
    (φ : Semisentenceᵢ ℒₒᵣ k) :
    FefermanEquivᵢ τ.val (k : V) (boxTranslationᵢ T k ⌜φ⌝) ⌜T.boxTranslation φ⌝ := by
  have hT : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ →
      FefermanProvableᵢ (Presentation.formula T).val (⌜σ⌝ : V) :=
    fefermanProvableᵢ_of_provable_heyting
  have hbox {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k} {p : V} {τ : 𝚺ᴬ₁.Semisentence 1}
      (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
      (h₁ : FefermanEquivᵢ τ.val (k : V) p ⌜φ⌝)
      (h₂ : FefermanEquivᵢ (Presentation.formula T).val (k : V) p ⌜φ⌝) :
      FefermanEquivᵢ τ.val (k : V) (p ^⋏ qqStandardProvabilityAtᵢ T k p)
        ⌜φ ⋏ 𝔅[T] φ⌝ := by
    rw [Sentenceᵢ.quote_and]
    exact h₁.and <| (h₂.qqStandardProvabilityAtᵢ H).trans <|
      fefermanEquivᵢ_qqStandardProvabilityAtᵢ_quote H φ
  induction φ using Semiformulaᵢ.rec' generalizing τ with
  | hRel r v =>
    have h := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (.rel r v)
    rw [Sentenceᵢ.quote_rel, IsSemiformulaᵢ.rel] at h
    rw [T.boxTranslation_rel, Sentenceᵢ.quote_rel, boxTranslationᵢ_rel h.1 h.2.isUTerm]
    exact .refl (by simpa using h)
  | hFalsum => simpa using FefermanEquivᵢ.refl (by simp)
  | hAnd φ ψ ihφ ihψ => simpa using (ihφ H).and (ihψ H)
  | hOr φ ψ ihφ ihψ => simpa using (ihφ H).or (ihψ H)
  | hImp φ ψ ihφ ihψ =>
    rw [Sentenceᵢ.quote_imp, boxTranslationᵢ_imp (by simp) (by simp)]
    apply hbox H
    · simpa using (ihφ H).imp (ihψ H)
    · simpa using (ihφ hT).imp (ihψ hT)
  | hAll φ ih =>
    rw [Sentenceᵢ.quote_all, boxTranslationᵢ_all (by simp)]
    apply hbox H
    · simpa using (show FefermanEquivᵢ _ _ _ _ by simpa using ih H).all
    · simpa using (show FefermanEquivᵢ _ _ _ _ by simpa using ih hT).all
  | hExs φ ih => simpa using (show FefermanEquivᵢ _ _ _ _ by simpa using ih H).exs

section

private lemma substᵢ_fvSubstᵢ_and (hf : IsSemitermVec ℒₒᵣ (len f) 0 f)
    (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hq : IsSemiformulaᵢ ℒₒᵣ n q) :
    substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (p ^⋏ q)) =
      substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f p) ^⋏ substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f q) := by
  rw [fvSubstᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ,
    substᵢ_and (hp.fvSubst hf).isUFormulaᵢ (hq.fvSubst hf).isUFormulaᵢ]

private lemma substᵢ_fvSubstᵢ_or (hf : IsSemitermVec ℒₒᵣ (len f) 0 f)
    (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hq : IsSemiformulaᵢ ℒₒᵣ n q) :
    substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (p ^⋎ q)) =
      substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f p) ^⋎ substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f q) := by
  rw [fvSubstᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ,
    substᵢ_or (hp.fvSubst hf).isUFormulaᵢ (hq.fvSubst hf).isUFormulaᵢ]

private lemma substᵢ_fvSubstᵢ_imp (hf : IsSemitermVec ℒₒᵣ (len f) 0 f)
    (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hq : IsSemiformulaᵢ ℒₒᵣ n q) :
    substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (p ^🡒 q)) =
      substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f p) ^🡒 substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f q) := by
  rw [fvSubstᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ,
    substᵢ_imp (hp.fvSubst hf).isUFormulaᵢ (hq.fvSubst hf).isUFormulaᵢ]

private lemma substᵢ_fvSubstᵢ_all (hf : IsSemitermVec ℒₒᵣ (len f) 0 f)
    (hp : IsSemiformulaᵢ ℒₒᵣ (n + 1) p) :
    substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (^∀ p)) =
      ^∀ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) (fvSubstᵢ ℒₒᵣ f p)) := by
  rw [fvSubstᵢ_all hp.isUFormulaᵢ, substᵢ_all (hp.fvSubst hf).isUFormulaᵢ]

private lemma substᵢ_fvSubstᵢ_exs (hf : IsSemitermVec ℒₒᵣ (len f) 0 f)
    (hp : IsSemiformulaᵢ ℒₒᵣ (n + 1) p) :
    substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (^∃ p)) =
      ^∃ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) (fvSubstᵢ ℒₒᵣ f p)) := by
  rw [fvSubstᵢ_exs hp.isUFormulaᵢ, substᵢ_exs (hp.fvSubst hf).isUFormulaᵢ]

variable (T) in
private def CommutesAt (τ : 𝚺ᴬ₁.Semisentence 1) (f p w n m : V) : Prop :=
  FefermanEquivᵢ τ.val m (boxTranslationᵢ T m (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f p)))
    (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (boxTranslationᵢ T n p)))

private instance (τ : 𝚺ᴬ₁.Semisentence 1) (f : V) : 𝚺ᴬ₁-Relation₄[V] CommutesAt T τ f := by
  unfold CommutesAt
  definability

variable (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
  (hw : IsSemitermVec ℒₒᵣ n m w) (hf : IsSemitermVec ℒₒᵣ (len f) 0 f)
  (hfv : ∀ x < len f, (∃ i, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a)

include H hw hf hfv

private lemma equiv_and_qqStandardProvabilityAtᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f)
    (h₁ : FefermanEquivᵢ τ.val m q (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f p)))
    (h₂ : FefermanEquivᵢ (Presentation.formula T).val m q (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f p))) :
    FefermanEquivᵢ τ.val m (q ^⋏ qqStandardProvabilityAtᵢ T m q)
      (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (p ^⋏ qqStandardProvabilityAtᵢ T n p))) := by
  have h := isSemiformulaᵢ_qqStandardProvabilityAtᵢ (T := T) (n := n) (p := p)
  rw [fvSubstᵢ_and hp.isUFormulaᵢ h.isUFormulaᵢ,
    substᵢ_and (hp.fvSubst hf).isUFormulaᵢ (h.fvSubst hf).isUFormulaᵢ]
  exact h₁.and <| (h₂.qqStandardProvabilityAtᵢ H).trans <|
    fefermanEquivᵢ_qqStandardProvabilityAtᵢ_substᵢ_fvSubstᵢ H hp hw hf hfp hfv

private lemma commutesAt_of_lt (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f)
    (ih : ∀ p' < p, ∀ w' ≤ Max.max w (qVec ℒₒᵣ w), ∀ n' ≤ n + 1, ∀ m' ≤ m + 1,
      IsSemiformulaᵢ ℒₒᵣ n' p' → IsSemitermVec ℒₒᵣ n' m' w' →
      (∀ x ∈ freeVariablesᵢ ℒₒᵣ p', x < len f) →
      CommutesAt T τ f p' w' n' m' ∧ CommutesAt T (Presentation.formula T) f p' w' n' m') :
    CommutesAt T τ f p w n m := by
  have ih₀ (p' : V) (hlt : p' < p) (hp' : IsSemiformulaᵢ ℒₒᵣ n p')
      (h : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p', x < len f) :=
    ih p' hlt w (by simp) n (by simp) m (by simp) hp' hw h
  have ih₁ (p' : V) (hlt : p' < p) (hp' : IsSemiformulaᵢ ℒₒᵣ (n + 1) p')
      (h : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p', x < len f) :=
    ih p' hlt (qVec ℒₒᵣ w) (by simp) (n + 1) (by simp) (m + 1) (by simp) hp' hw.qVec h
  clear ih
  rcases IsSemiformulaᵢ.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
      ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩)
  · have hv₁ := (hf.weaken zero_le).termFvSubstVec hv
    have hv₂ := hw.termSubstVec hv₁
    simpa [CommutesAt, hR, hv.isUTerm, hv₁.isUTerm, hv₂.isUTerm] using
      FefermanEquivᵢ.refl (by simp [hR, hv₂])
  · simpa [CommutesAt] using FefermanEquivᵢ.refl (by simp)
  · rw [freeVariablesᵢ_and h₁.isUFormulaᵢ h₂.isUFormulaᵢ] at hfp
    simp only [mem_cup_iff, or_imp, forall_and] at hfp
    rw [CommutesAt, boxTranslationᵢ_and h₁.isUFormulaᵢ h₂.isUFormulaᵢ,
      substᵢ_fvSubstᵢ_and hf h₁ h₂, substᵢ_fvSubstᵢ_and hf h₁.boxTranslationᵢ h₂.boxTranslationᵢ,
      boxTranslationᵢ_and ((h₁.fvSubst hf).subst hw).isUFormulaᵢ
        ((h₂.fvSubst hf).subst hw).isUFormulaᵢ]
    exact (ih₀ p₁ (by simp) h₁ hfp.1).1.and (ih₀ p₂ (by simp) h₂ hfp.2).1
  · rw [freeVariablesᵢ_or h₁.isUFormulaᵢ h₂.isUFormulaᵢ] at hfp
    simp only [mem_cup_iff, or_imp, forall_and] at hfp
    rw [CommutesAt, boxTranslationᵢ_or h₁.isUFormulaᵢ h₂.isUFormulaᵢ,
      substᵢ_fvSubstᵢ_or hf h₁ h₂, substᵢ_fvSubstᵢ_or hf h₁.boxTranslationᵢ h₂.boxTranslationᵢ,
      boxTranslationᵢ_or ((h₁.fvSubst hf).subst hw).isUFormulaᵢ
        ((h₂.fvSubst hf).subst hw).isUFormulaᵢ]
    exact (ih₀ p₁ (by simp) h₁ hfp.1).1.or (ih₀ p₂ (by simp) h₂ hfp.2).1
  · rw [freeVariablesᵢ_imp h₁.isUFormulaᵢ h₂.isUFormulaᵢ] at hfp
    simp only [mem_cup_iff, or_imp, forall_and] at hfp
    have ih₁ := ih₀ p₁ (by simp) h₁ hfp.1
    have ih₂ := ih₀ p₂ (by simp) h₂ hfp.2
    have hb₁ := h₁.boxTranslationᵢ (T := T)
    have hb₂ := h₂.boxTranslationᵢ (T := T)
    have e := substᵢ_fvSubstᵢ_imp (w := w) hf hb₁ hb₂
    rw [CommutesAt, boxTranslationᵢ_imp h₁.isUFormulaᵢ h₂.isUFormulaᵢ,
      substᵢ_fvSubstᵢ_imp hf h₁ h₂, boxTranslationᵢ_imp ((h₁.fvSubst hf).subst hw).isUFormulaᵢ
        ((h₂.fvSubst hf).subst hw).isUFormulaᵢ]
    apply equiv_and_qqStandardProvabilityAtᵢ H hw hf hfv (by simp [hb₁, hb₂])
    · rw [freeVariablesᵢ_imp hb₁.isUFormulaᵢ hb₂.isUFormulaᵢ]
      exact fun x hx ↦ (mem_cup_iff.mp hx).elim
        (lt_of_mem_freeVariablesᵢ_boxTranslationᵢ h₁ hfp.1 x)
        (lt_of_mem_freeVariablesᵢ_boxTranslationᵢ h₂ hfp.2 x)
    · rw [e]
      exact ih₁.1.imp ih₂.1
    · rw [e]
      exact ih₁.2.imp ih₂.2
  · rw [freeVariablesᵢ_all h.isUFormulaᵢ] at hfp
    have ih := ih₁ p (by simp) h hfp
    have hb := h.boxTranslationᵢ (T := T)
    have e := substᵢ_fvSubstᵢ_all (w := w) hf hb
    rw [CommutesAt, boxTranslationᵢ_all h.isUFormulaᵢ, substᵢ_fvSubstᵢ_all hf h,
      boxTranslationᵢ_all ((h.fvSubst hf).subst hw.qVec).isUFormulaᵢ]
    apply equiv_and_qqStandardProvabilityAtᵢ H hw hf hfv (by simp [hb])
    · rw [freeVariablesᵢ_all hb.isUFormulaᵢ]
      exact lt_of_mem_freeVariablesᵢ_boxTranslationᵢ h hfp
    · rw [e]
      exact ih.1.all
    · rw [e]
      exact ih.2.all
  · rw [freeVariablesᵢ_exs h.isUFormulaᵢ] at hfp
    rw [CommutesAt, boxTranslationᵢ_exs h.isUFormulaᵢ, substᵢ_fvSubstᵢ_exs hf h,
      substᵢ_fvSubstᵢ_exs hf h.boxTranslationᵢ,
      boxTranslationᵢ_exs ((h.fvSubst hf).subst hw.qVec).isUFormulaᵢ]
    exact (ih₁ p (by simp) h hfp).1.exs

end

/-- The box translation on codes commutes with substituting terms for the bound variables, and
variables or numerals for the free variables. -/
theorem fefermanEquivᵢ_boxTranslationᵢ_substᵢ_fvSubstᵢ
    (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
    (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hw : IsSemitermVec ℒₒᵣ n m w)
    (hf : IsSemitermVec ℒₒᵣ (len f) 0 f) (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f)
    (hfv : ∀ x < len f, (∃ i, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a) :
    FefermanEquivᵢ τ.val m (boxTranslationᵢ T m (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f p)))
      (substᵢ ℒₒᵣ w (fvSubstᵢ ℒₒᵣ f (boxTranslationᵢ T n p))) := by
  let P (p w n m : V) : Prop := IsSemiformulaᵢ ℒₒᵣ n p → IsSemitermVec ℒₒᵣ n m w →
    (∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f) →
      CommutesAt T τ f p w n m ∧ CommutesAt T (Presentation.formula T) f p w n m
  have hP : 𝚺ᴬ₁-Relation₄ P := by
    apply HierarchySymbol.Definable.imp (by definability)
    apply HierarchySymbol.Definable.imp (by definability)
    apply HierarchySymbol.Definable.imp (by definability)
    have h (σ : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁-Relation₄[V] CommutesAt T σ f := inferInstance
    exact (h τ).and (h _)
  have h₁ : 𝚺ᴬ₁-Function₄[V] fun _ w _ _ ↦ Max.max w (qVec ℒₒᵣ w) := by definability
  have h₂ : 𝚺ᴬ₁-Function₄[V] fun _ _ n _ ↦ n + 1 := by definability
  have h₃ : 𝚺ᴬ₁-Function₄[V] fun _ _ _ m ↦ m + 1 := by definability
  have key := bounded_all_sigma1_order_induction₃ h₁ h₂ h₃ hP fun p w n m ih hp hw hfp ↦
    ⟨commutesAt_of_lt H hw hf hfv hp hfp ih,
      commutesAt_of_lt fefermanProvableᵢ_of_provable_heyting hw hf hfv hp hfp
        fun p' hp' w' hw' n' hn' m' hm' h₁ h₂ h₃ ↦
          have h := (ih p' hp' w' hw' n' hn' m' hm' h₁ h₂ h₃).2
          ⟨h, h⟩⟩
  exact (key p w n m hp hw hfp).1

section

variable (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

theorem fefermanEquivᵢ_boxTranslationᵢ_substᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    FefermanEquivᵢ τ.val m (boxTranslationᵢ T m (substᵢ ℒₒᵣ w p))
      (substᵢ ℒₒᵣ w (boxTranslationᵢ T n p)) := by
  have h := fefermanEquivᵢ_boxTranslationᵢ_substᵢ_fvSubstᵢ (T := T) H hp hw
    (isSemitermVec_len <| isSemitermVec_fvarVec ‖freeVariablesᵢ ℒₒᵣ p‖ 0)
    (by simpa using fun x ↦ lt_length_of_mem)
    (by simpa using fun x hx ↦ .inl ⟨x, nth_fvarVec _ x hx⟩)
  simpa [hp.isUFormulaᵢ, (hp.boxTranslationᵢ (T := T)).isUFormulaᵢ] using h

private lemma fefermanEquivᵢ_boxTranslationᵢ_substᵢ_shiftᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    FefermanEquivᵢ τ.val m (boxTranslationᵢ T m (substᵢ ℒₒᵣ w (shiftᵢ ℒₒᵣ p)))
      (substᵢ ℒₒᵣ w (shiftᵢ ℒₒᵣ (boxTranslationᵢ T n p))) := by
  have hp' := hp.boxTranslationᵢ (T := T)
  have h := fefermanEquivᵢ_boxTranslationᵢ_substᵢ_fvSubstᵢ (T := T) H hp hw
    (isSemitermVec_len <| isSemitermVec_fvarVecFrom 1 ‖freeVariablesᵢ ℒₒᵣ p‖ 0)
    (by simpa using fun x ↦ lt_length_of_mem)
    (by simpa using fun x hx ↦ .inl ⟨1 + x, nth_fvarVecFrom hx⟩)
  rwa [fvSubstᵢ_fvarVecFrom_one hp.isUFormulaᵢ fun x ↦ lt_length_of_mem,
    fvSubstᵢ_fvarVecFrom_one hp'.isUFormulaᵢ] at h
  exact lt_of_mem_freeVariablesᵢ_boxTranslationᵢ hp fun x ↦ lt_length_of_mem

theorem fefermanEquivᵢ_boxTranslationᵢ_shiftᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p) :
    FefermanEquivᵢ τ.val n (boxTranslationᵢ T n (shiftᵢ ℒₒᵣ p))
      (shiftᵢ ℒₒᵣ (boxTranslationᵢ T n p)) := by
  have hw := isSemitermVec_bvarVec_zero n
  have h := fefermanEquivᵢ_boxTranslationᵢ_substᵢ_shiftᵢ (T := T) H hp hw
  have e {q : V} (hq : IsSemiformulaᵢ ℒₒᵣ n q) : substᵢ ℒₒᵣ (bvarVec 0 n) q = q :=
    substᵢ_eq_self hq hw fun i hi ↦ by simp [nth_bvarVec _ _ _ hi]
  rwa [e hp.shift, e hp.boxTranslationᵢ.shift] at h

theorem fefermanEquivᵢ_boxTranslationᵢ_substs1ᵢ {t : V} (hp : IsSemiformulaᵢ ℒₒᵣ 1 p)
    (ht : IsTerm ℒₒᵣ t) :
    FefermanEquivᵢ τ.val 0 (boxTranslationᵢ T 0 (substs1ᵢ ℒₒᵣ t p))
      (substs1ᵢ ℒₒᵣ t (boxTranslationᵢ T 1 p)) :=
  fefermanEquivᵢ_boxTranslationᵢ_substᵢ H hp (by simpa using ht)

theorem fefermanEquivᵢ_boxTranslationᵢ_freeᵢ (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) :
    FefermanEquivᵢ τ.val 0 (boxTranslationᵢ T 0 (freeᵢ ℒₒᵣ p))
      (freeᵢ ℒₒᵣ (boxTranslationᵢ T 1 p)) :=
  fefermanEquivᵢ_boxTranslationᵢ_substᵢ_shiftᵢ H hp (by simp)

end

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
