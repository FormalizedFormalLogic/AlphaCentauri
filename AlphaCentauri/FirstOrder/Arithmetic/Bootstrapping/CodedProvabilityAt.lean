module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InternalTSchema
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.VecTerm

/-!
# Provability with parameters for coded formulas

Inside a model `V` of `𝗜𝚺₁`, the coded formula saying that a coded formula, standard or not, is
provable at the numerals of the values of its variables, and its derivability conditions, which hold
in the sense of `V`.

The values of the variables are given by two coded vectors of terms, `u` for the bound variables and
`g` for the free variables. Each enters the formula as a single term, so that substituting terms
into the formula is the same as substituting them into `u` and `g`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### The coded formula -/

section

variable {j : ℕ} {k l m n u g w p : V}

/-- The coded formula saying that the sentence obtained from `p` by substituting the numerals of the
values of `u` for the bound variables and those of `g` for the free variables satisfies `τ`, with
the numerals of `c` for the parameters of `τ`. -/
noncomputable def qqAtNumeralsᵢ (τ : ArithmeticSemisentence (j + 1)) (c : Fin j → V) (u g p : V) :
    V :=
  substᵢ ℒₒᵣ (matrixToVec (vecTerm u :> vecTerm g :> numeral p :> fun i ↦ numeral (c i)))
    ⌜(atNumeralsᵢ τ)ⁱ⌝

private lemma isSemiterm_args {c : Fin j → V} (hu : IsSemitermVec ℒₒᵣ k n u)
    (hg : IsSemitermVec ℒₒᵣ l n g) (i : Fin (j + 3)) :
    IsSemiterm ℒₒᵣ n ((vecTerm u :> vecTerm g :> numeral p :> fun i ↦ numeral (c i) :
      Fin (j + 3) → V) i) := by
  cases i using Fin.cases with
  | zero => exact hu.isSemiterm_vecTerm
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hg.isSemiterm_vecTerm
    | succ i =>
      cases i using Fin.cases with
      | zero => exact numeral_semiterm n p
      | succ i => exact numeral_semiterm n (c i)

variable {τ : ArithmeticSemisentence (j + 1)} {c : Fin j → V}

@[simp, grind .]
lemma isSemiformulaᵢ_qqAtNumeralsᵢ (hu : IsSemitermVec ℒₒᵣ k n u) (hg : IsSemitermVec ℒₒᵣ l n g) :
    IsSemiformulaᵢ ℒₒᵣ n (qqAtNumeralsᵢ τ c u g p) :=
  (Sentenceᵢ.quote_isSemiformulaᵢ _).subst (IsSemitermVec.matrixToVec (isSemiterm_args hu hg))

lemma substᵢ_qqAtNumeralsᵢ (hw : IsSemitermVec ℒₒᵣ n m w) (hu : IsSemitermVec ℒₒᵣ k n u)
    (hg : IsSemitermVec ℒₒᵣ l n g) :
    substᵢ ℒₒᵣ w (qqAtNumeralsᵢ τ c u g p) =
      qqAtNumeralsᵢ τ c (termSubstVec ℒₒᵣ k w u) (termSubstVec ℒₒᵣ l w g) p := by
  have h := isSemiterm_args (p := p) (c := c) hu hg
  rw [qqAtNumeralsᵢ, substᵢ_substᵢ (Sentenceᵢ.quote_isSemiformulaᵢ _) hw
    (IsSemitermVec.matrixToVec h), termSubstVec_matrixToVec _ fun i ↦ (h i).isUTerm, qqAtNumeralsᵢ]
  congr 2
  funext i
  cases i using Fin.cases with
  | zero => exact termSubst_vecTerm hw hu
  | succ i =>
    cases i using Fin.cases with
    | zero => exact termSubst_vecTerm hw hg
    | succ i =>
      cases i using Fin.cases with
      | zero => exact numeral_substs hw p
      | succ i => exact numeral_substs hw (c i)

lemma shiftᵢ_qqAtNumeralsᵢ (hu : IsSemitermVec ℒₒᵣ k n u) (hg : IsSemitermVec ℒₒᵣ l n g) :
    shiftᵢ ℒₒᵣ (qqAtNumeralsᵢ τ c u g p) =
      qqAtNumeralsᵢ τ c (termShiftVec ℒₒᵣ k u) (termShiftVec ℒₒᵣ l g) p := by
  have h := isSemiterm_args (p := p) (c := c) hu hg
  rw [qqAtNumeralsᵢ, shiftᵢ_substᵢ (Sentenceᵢ.quote_isSemiformulaᵢ _)
    (IsSemitermVec.matrixToVec h), termShiftVec_matrixToVec fun i ↦ (h i).isUTerm,
    shiftᵢ_quote, qqAtNumeralsᵢ]
  congr 2
  funext i
  cases i using Fin.cases with
  | zero => exact termShift_vecTerm hu
  | succ i =>
    cases i using Fin.cases with
    | zero => exact termShift_vecTerm hg
    | succ i =>
      cases i using Fin.cases with
      | zero => exact numeral_shift p
      | succ i => exact numeral_shift (c i)

lemma fvSubstᵢ_qqAtNumeralsᵢ (hw : IsSemitermVec ℒₒᵣ (len w) 0 w) (hu : IsSemitermVec ℒₒᵣ k n u)
    (hg : IsSemitermVec ℒₒᵣ l n g) :
    fvSubstᵢ ℒₒᵣ w (qqAtNumeralsᵢ τ c u g p) =
      qqAtNumeralsᵢ τ c (termFvSubstVec ℒₒᵣ k w u) (termFvSubstVec ℒₒᵣ l w g) p := by
  have h := isSemiterm_args (p := p) (c := c) hu hg
  rw [qqAtNumeralsᵢ, fvSubstᵢ_substᵢ hw (Sentenceᵢ.quote_isSemiformulaᵢ _)
    (IsSemitermVec.matrixToVec h), termFvSubstVec_matrixToVec fun i ↦ (h i).isUTerm,
    fvSubstᵢ_eq_self (Sentenceᵢ.quote_isUFormulaᵢ _) (by simp), qqAtNumeralsᵢ]
  congr 2
  funext i
  cases i using Fin.cases with
  | zero => exact termFvSubst_vecTerm hu
  | succ i =>
    cases i using Fin.cases with
    | zero => exact termFvSubst_vecTerm hg
    | succ i =>
      cases i using Fin.cases with
      | zero => exact termFvSubst_numeral w p
      | succ i => exact termFvSubst_numeral w (c i)

lemma mem_freeVariablesᵢ_qqAtNumeralsᵢ {x : V} (hu : IsSemitermVec ℒₒᵣ k n u)
    (hg : IsSemitermVec ℒₒᵣ l n g) (hx : x ∈ freeVariablesᵢ ℒₒᵣ (qqAtNumeralsᵢ τ c u g p)) :
    (∃ i < k, x ∈ termFreeVariables ℒₒᵣ u.[i]) ∨ ∃ i < l, x ∈ termFreeVariables ℒₒᵣ g.[i] := by
  have h := isSemiterm_args (p := p) (c := c) hu hg
  have hx := (mem_freeVariablesᵢ_substᵢ (Sentenceᵢ.quote_isSemiformulaᵢ _)
    (IsSemitermVec.matrixToVec h) x hx).resolve_left (by simp)
  obtain ⟨i, hi, hx⟩ := hx
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  rw [matrixToVec_nth] at hx
  have h₀ (a : V) : x ∉ termFreeVariables ℒₒᵣ (numeral a) := by
    simp [(Language.IsClosedSemiterm.numeral 0 a).termFreeVariables_eq]
  cases i using Fin.cases with
  | zero => exact .inl <| (mem_termFreeVariables_vecTerm_iff hu).mp hx
  | succ i =>
    cases i using Fin.cases with
    | zero => exact .inr <| (mem_termFreeVariables_vecTerm_iff hg).mp hx
    | succ i =>
      cases i using Fin.cases with
      | zero => exact absurd hx (h₀ p)
      | succ i => exact absurd hx (h₀ (c i))

end

/-! ### Provability -/

section

variable {n m r s t u g w p q : V} {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1]

variable (T) in
/-- The formula with the variables `y`, `z`, `p`, saying that the numeral instance of `p` at `y` and
`z` is provable in `T`. -/
noncomputable def provableAtNumeralsᵢ : ArithmeticSemisentence 3 :=
  atNumeralsᵢ (j := 0) (fefermanProvableᵢ (Presentation.formula T).val)

@[simp]
lemma models_provableAtNumeralsᵢ_iff {v : Fin 3 → V} :
    V ⊧/v (provableAtNumeralsᵢ T) ↔
      FefermanProvableᵢ (Presentation.formula T).val (numeralInstanceᵢ (v 0) (v 1) (v 2)) := by
  apply models_atNumeralsᵢ_iff.trans
  rw [← models_fefermanProvableᵢ_iff]
  exact iff_of_eq <| congrArg (V ⊧/· _) <| funext fun i ↦ by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact i.elim0

@[simp, grind .]
lemma hierarchy_provableAtNumeralsᵢ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (provableAtNumeralsᵢ T) := by
  simp [provableAtNumeralsᵢ, atNumeralsᵢ,
    hierarchy_fefermanProvableᵢ (m := 0) (Presentation.formula T).sigma_prop]

variable (T) in
/-- The coded formula saying that `p` is provable in `T` at the numerals of the values of `u` for
the bound variables and those of `g` for the free variables. -/
noncomputable def qqProvableAtᵢ (u g p : V) : V :=
  qqAtNumeralsᵢ (j := 0) (fefermanProvableᵢ (Presentation.formula T).val) ![] u g p

variable (T) in
noncomputable def qqProvableAtᵢGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y u g p. ∃ a, !vecTermDef a u ∧ ∃ b, !vecTermDef b g ∧ ∃ n, !numeralGraph n p ∧
    ∃ v₂, !adjoinDef v₂ n 0 ∧ ∃ v₁, !adjoinDef v₁ b v₂ ∧ ∃ v, !adjoinDef v a v₁ ∧
    !(substᵢGraph ℒₒᵣ) y v ↑(⌜(provableAtNumeralsᵢ T)ⁱ⌝ : ℕ)”

private lemma qqProvableAtᵢ_eq (u g p : V) : qqProvableAtᵢ T u g p =
    substᵢ ℒₒᵣ (vecTerm u ∷ vecTerm g ∷ numeral p ∷ 0) ⌜(provableAtNumeralsᵢ T)ⁱ⌝ := rfl

instance qqProvableAtᵢ.defined :
    𝚺ᴬ₁-Function₃[V] qqProvableAtᵢ T via qqProvableAtᵢGraph T := .mk fun v ↦ by
  have e : ((⌜(provableAtNumeralsᵢ T)ⁱ⌝ : ℕ) : V) = ⌜(provableAtNumeralsᵢ T)ⁱ⌝ :=
    Sentenceᵢ.coe_quote_eq_quote _
  simp [qqProvableAtᵢGraph, qqProvableAtᵢ_eq, vecTerm.defined.iff, -Sentenceᵢ.coe_quote, e]

instance qqProvableAtᵢ.definable : 𝚺ᴬ₁-Function₃[V] qqProvableAtᵢ T :=
  qqProvableAtᵢ.defined.to_definable

instance qqProvableAtᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₃[V] qqProvableAtᵢ T :=
  qqProvableAtᵢ.definable.of_sigmaOne

@[simp, grind .]
lemma isSemiformulaᵢ_qqProvableAtᵢ {k l : V} (hu : IsSemitermVec ℒₒᵣ k n u)
    (hg : IsSemitermVec ℒₒᵣ l n g) : IsSemiformulaᵢ ℒₒᵣ n (qqProvableAtᵢ T u g p) :=
  isSemiformulaᵢ_qqAtNumeralsᵢ hu hg

lemma substᵢ_qqProvableAtᵢ {k l : V} (hw : IsSemitermVec ℒₒᵣ n m w)
    (hu : IsSemitermVec ℒₒᵣ k n u) (hg : IsSemitermVec ℒₒᵣ l n g) :
    substᵢ ℒₒᵣ w (qqProvableAtᵢ T u g p) =
      qqProvableAtᵢ T (termSubstVec ℒₒᵣ k w u) (termSubstVec ℒₒᵣ l w g) p :=
  substᵢ_qqAtNumeralsᵢ hw hu hg

lemma shiftᵢ_qqProvableAtᵢ {k l : V} (hu : IsSemitermVec ℒₒᵣ k n u)
    (hg : IsSemitermVec ℒₒᵣ l n g) :
    shiftᵢ ℒₒᵣ (qqProvableAtᵢ T u g p) =
      qqProvableAtᵢ T (termShiftVec ℒₒᵣ k u) (termShiftVec ℒₒᵣ l g) p :=
  shiftᵢ_qqAtNumeralsᵢ hu hg

lemma fvSubstᵢ_qqProvableAtᵢ {k l : V} (hw : IsSemitermVec ℒₒᵣ (len w) 0 w)
    (hu : IsSemitermVec ℒₒᵣ k n u) (hg : IsSemitermVec ℒₒᵣ l n g) :
    fvSubstᵢ ℒₒᵣ w (qqProvableAtᵢ T u g p) =
      qqProvableAtᵢ T (termFvSubstVec ℒₒᵣ k w u) (termFvSubstVec ℒₒᵣ l w g) p :=
  fvSubstᵢ_qqAtNumeralsᵢ hw hu hg

lemma mem_freeVariablesᵢ_qqProvableAtᵢ {k l x : V} (hu : IsSemitermVec ℒₒᵣ k n u)
    (hg : IsSemitermVec ℒₒᵣ l n g) (hx : x ∈ freeVariablesᵢ ℒₒᵣ (qqProvableAtᵢ T u g p)) :
    (∃ i < k, x ∈ termFreeVariables ℒₒᵣ u.[i]) ∨ ∃ i < l, x ∈ termFreeVariables ℒₒᵣ g.[i] :=
  mem_freeVariablesᵢ_qqAtNumeralsᵢ hu hg hx

/-! ### Derivability conditions -/

variable {τ : 𝚺ᴬ₁.Semisentence 1}

private lemma fefermanDerivableᵢ_qqProvableAtᵢ_iff :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) ↔
      FefermanDerivableAtᵢ τ.val s (provableAtNumeralsᵢ T)ⁱ ![vecTerm u, vecTerm g, numeral p] :=
  Iff.rfl

variable [𝗛𝗔 ⪯ T] (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
  (hs : IsFormulaSetᵢ ℒₒᵣ s) (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
  (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)

include H hs hu hg

open FefermanDerivableAtᵢ

omit [𝗛𝗔 ⪯ T] in
/-- Provability with parameters is closed under derivability in `T`. -/
theorem qqProvableAtᵢ_of_derivable
    (h : FefermanDerivableᵢ (Presentation.formula T).val t p)
    (ht : ∀ q ∈ t, FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g q)) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) := by
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  let φ : ArithmeticSemisentence 4 := “q y z t. ¬q ∈ t ∨ !(provableAtNumeralsᵢ T) y z q”
  have hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ := by simp [φ]
  have h₁ : ∀ q < t, FefermanDerivableAtᵢ τ.val s φⁱ
      (numeral q :> ![vecTerm u, vecTerm g, numeral t]) := by
    intro q _
    by_cases hq : q ∈ t
    · exact of_models₁ H (t := ![numeral q, vecTerm u, vecTerm g, numeral t]) ![1, 2, 0] id
        (by simp [Fin.forall_fin_succ, hu', hg']) hφ (fun M _ _ v h ↦ by
          simp only [models_provableAtNumeralsᵢ_iff] at h
          simpa [φ] using .inr h)
        (fefermanDerivableᵢ_qqProvableAtᵢ_iff.mp (ht q hq))
    · exact of_models₁ H (t := ![numeral q, vecTerm u, vecTerm g, numeral t]) (φ := “q t. ¬q ∈ t”)
        ![0, 3] id (by simp [Fin.forall_fin_succ, hu', hg']) hφ
        (fun M _ _ v h ↦ by
          have h : v 0 ∉ v 3 := by simpa using h
          simp [φ, h])
        (of_models_sigma1 H hs (v := ![q, t]) (by simp) (by simpa using hq))
  have h₂ : FefermanDerivableAtᵢ τ.val s (Bootstrapping.ballGraph φ)ⁱ
      (numeral t :> ![vecTerm u, vecTerm g, numeral t]) :=
    FefermanDerivableAtᵢ.ballGraph H hφ hs (by simp [Fin.forall_fin_succ, hu', hg']) h₁
  have h₃ : FefermanDerivableAtᵢ τ.val s (fefermanDerivableᵢ (Presentation.formula T)).valⁱ
      ![numeral t, numeral p] :=
    of_models_sigma1 H hs (v := ![t, p]) (by simp) ((models_fefermanDerivableᵢ_iff _).mpr h)
  apply fefermanDerivableᵢ_qqProvableAtᵢ_iff.mpr
  apply of_models₂ H (t := ![numeral t, vecTerm u, vecTerm g, numeral p])
    ![0, 1, 2, 0] ![0, 3] ![1, 2, 3]
    (by simp [Fin.forall_fin_succ, hu', hg']) (by simp) _ h₂ h₃
  intro M _ _ v h₁ h₂
  rw [eval_ballGraph] at h₁
  simp only [models_provableAtNumeralsᵢ_iff]
  apply FefermanProvableᵢ.numeralInstanceᵢ_of_derivable
    ((models_fefermanDerivableᵢ_iff _).mp h₂)
  intro q hq
  have h : q ∉ v 0 ∨ FefermanProvableᵢ (Presentation.formula T).val
      (numeralInstanceᵢ (v 1) (v 2) q) := by simpa [φ] using h₁ q (lt_of_mem hq)
  exact h.resolve_left (not_not_intro hq)

private lemma qqProvableAtᵢ_qqEQ (ht : IsSemiterm ℒₒᵣ (len u) t) (hr : IsSemiterm ℒₒᵣ (len u) r)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (t ^= r), x < len g)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (t ^= r)))) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (t ^= r)) := by
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have hfv : (∀ x ∈ termFreeVariables ℒₒᵣ t, x < len g) ∧
      ∀ x ∈ termFreeVariables ℒₒᵣ r, x < len g := by
    simpa [mem_freeVariablesᵢ_qqEQ ht.isUTerm hr.isUTerm, or_imp, forall_and] using hf
  have ht' := ht.termFvSubst (hg.weaken (zero_le (a := len u)))
  have hr' := hr.termFvSubst (hg.weaken (zero_le (a := len u)))
  rw [fvSubstᵢ_qqEQ ht.isUTerm hr.isUTerm, substᵢ_qqEQ ht'.isUTerm hr'.isUTerm] at h
  have h₁ : FefermanDerivableAtᵢ τ.val s
      (“c t r. !qqEQDef c t r ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma r” :
        ArithmeticSemisentence 3)ⁱ ![numeral (t ^= r), numeral t, numeral r] :=
    of_models_sigma1 H hs (v := ![t ^= r, t, r]) (by simp) (by simp [ht.isUTerm, hr.isUTerm])
  apply fefermanDerivableᵢ_qqProvableAtᵢ_iff.mpr
  apply of_models₄ H
    (t := ![termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t), termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r),
      vecTerm u, vecTerm g, numeral t, numeral r, numeral (t ^= r)])
    ![0, 2, 3, 4] ![1, 2, 3, 5] ![2, 3, 6] ![6, 4, 5] ![0, 1]
    (by simp [Fin.forall_fin_succ, hu', hg', hu.termSubst ht', hu.termSubst hr']) (by simp) _
    (termValueAt_vecTerm H hs hu hg ht hfv.1) (termValueAt_vecTerm H hs hu hg hr hfv.2) h₁
    (fefermanDerivableAtᵢ_eq_iff.mpr h)
  intro M _ _ v h₁ h₂ h₃ h₄
  have h₁ : v 0 = termValueAt (v 2) (v 3) (v 4) := by simpa [termValueAt.defined.iff] using h₁
  have h₂ : v 1 = termValueAt (v 2) (v 3) (v 5) := by simpa [termValueAt.defined.iff] using h₂
  have h₃ : v 6 = v 4 ^= v 5 ∧ IsUTerm ℒₒᵣ (v 4) ∧ IsUTerm ℒₒᵣ (v 5) := by simpa using h₃
  have h₄ : v 0 = v 1 := by simpa using h₄
  rw [h₁, h₂] at h₄
  simpa [h₃.1] using FefermanProvableᵢ.numeralInstanceᵢ_qqEQ
    (fefermanProvableᵢ_of_provable_heyting (T := T)) h₃.2.1 h₃.2.2 h₄

private lemma qqProvableAtᵢ_qqLT (ht : IsSemiterm ℒₒᵣ (len u) t) (hr : IsSemiterm ℒₒᵣ (len u) r)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (t ^< r), x < len g)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (t ^< r)))) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (t ^< r)) := by
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have hfv : (∀ x ∈ termFreeVariables ℒₒᵣ t, x < len g) ∧
      ∀ x ∈ termFreeVariables ℒₒᵣ r, x < len g := by
    simpa [mem_freeVariablesᵢ_qqLT ht.isUTerm hr.isUTerm, or_imp, forall_and] using hf
  have ht' := ht.termFvSubst (hg.weaken (zero_le (a := len u)))
  have hr' := hr.termFvSubst (hg.weaken (zero_le (a := len u)))
  rw [fvSubstᵢ_qqLT ht.isUTerm hr.isUTerm, substᵢ_qqLT ht'.isUTerm hr'.isUTerm] at h
  have h₁ : FefermanDerivableAtᵢ τ.val s
      (“c t r. !qqLTDef c t r ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma r” :
        ArithmeticSemisentence 3)ⁱ ![numeral (t ^< r), numeral t, numeral r] :=
    of_models_sigma1 H hs (v := ![t ^< r, t, r]) (by simp) (by simp [ht.isUTerm, hr.isUTerm])
  apply fefermanDerivableᵢ_qqProvableAtᵢ_iff.mpr
  apply of_models₄ H
    (t := ![termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t), termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r),
      vecTerm u, vecTerm g, numeral t, numeral r, numeral (t ^< r)])
    ![0, 2, 3, 4] ![1, 2, 3, 5] ![2, 3, 6] ![6, 4, 5] ![0, 1]
    (by simp [Fin.forall_fin_succ, hu', hg', hu.termSubst ht', hu.termSubst hr']) (by simp) _
    (termValueAt_vecTerm H hs hu hg ht hfv.1) (termValueAt_vecTerm H hs hu hg hr hfv.2) h₁
    (fefermanDerivableAtᵢ_lt_iff.mpr h)
  intro M _ _ v h₁ h₂ h₃ h₄
  have h₁ : v 0 = termValueAt (v 2) (v 3) (v 4) := by simpa [termValueAt.defined.iff] using h₁
  have h₂ : v 1 = termValueAt (v 2) (v 3) (v 5) := by simpa [termValueAt.defined.iff] using h₂
  have h₃ : v 6 = v 4 ^< v 5 ∧ IsUTerm ℒₒᵣ (v 4) ∧ IsUTerm ℒₒᵣ (v 5) := by simpa using h₃
  have h₄ : v 0 < v 1 := by simpa using h₄
  rw [h₁, h₂] at h₄
  simpa [h₃.1] using FefermanProvableᵢ.numeralInstanceᵢ_qqLT
    (fefermanProvableᵢ_of_provable_heyting (T := T)) h₃.2.1 h₃.2.2 h₄

/-- An atomic formula, at the terms `u` and `g`, implies that it is provable in `T`. -/
theorem qqProvableAtᵢ_of_rel {k R v : V} (hp : IsSemiformulaᵢ ℒₒᵣ (len u) (^rel k R v))
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (^rel k R v), x < len g)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (^rel k R v)))) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (^rel k R v)) := by
  obtain ⟨t, r, ht, hr, e | e⟩ := isSemiformulaᵢ_rel_cases hp
  · rw [e] at hf h ⊢
    exact qqProvableAtᵢ_qqEQ H hs hu hg ht hr hf h
  · rw [e] at hf h ⊢
    exact qqProvableAtᵢ_qqLT H hs hu hg ht hr hf h

private noncomputable def valueGraph : ArithmeticSemisentence 5 := Bootstrapping.ballGraph
  “i y' y z w. ∃ t, !nthDef t w i ∧ ∃ x, !polyNthDef x y' i ∧ !termValueAtDef x y z t”

omit [𝗛𝗔 ⪯ T] H hs hu hg in
private lemma eval_valueGraph {v : Fin 5 → V} : V ⊧/v valueGraph ↔
    ∀ i < v 0, polyNth (v 1) i = termValueAt (v 2) (v 3) (v 4).[i] := by
  rw [valueGraph, eval_ballGraph]
  simp [polyNth.defined.iff, termValueAt.defined.iff]

omit [𝗛𝗔 ⪯ T] in
private lemma derivable_valueGraph {v : V} (hv : IsSemitermVec ℒₒᵣ (len v) 0 v)
    (hw : IsSemitermVec ℒₒᵣ (len v) (len u) w)
    (hf : ∀ i < len v, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g)
    (h : ∀ i < len v, v.[i] = termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g w.[i])) :
    FefermanDerivableAtᵢ τ.val s valueGraphⁱ
      ![numeral (len v), vecTerm v, vecTerm u, vecTerm g, numeral w] := by
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have hv' : IsTerm ℒₒᵣ (vecTerm v) := hv.isSemiterm_vecTerm
  apply FefermanDerivableAtᵢ.ballGraph H (by simp) hs
    (t := ![vecTerm v, vecTerm u, vecTerm g, numeral w])
    (by simp [Fin.forall_fin_succ, hu', hg', hv'])
  intro i hi
  apply of_models₃ H (t := ![numeral i, vecTerm v, vecTerm u, vecTerm g, numeral w, v.[i],
    numeral w.[i]]) (φ₂ := “t w i. !nthDef t w i”) ![5, 1, 0] ![5, 2, 3, 6] ![0, 1, 2, 3, 4]
    ![6, 4, 0]
    (by simp [Fin.forall_fin_succ, hu', hg', hv', hv.nth hi]) (by simp) _
    (polyNth_vecTerm H hs hv i hi)
    (by rw [h i hi]; exact termValueAt_vecTerm H hs hu hg (hw.nth hi) (hf i hi))
    (of_models_sigma1 H hs (v := ![w.[i], w, i]) (by simp) (by simp))
  intro M _ _ v h₁ h₂ h₃
  have h₁ : v 5 = polyNth (v 1) (v 0) := by simpa [polyNth.defined.iff] using h₁
  have h₂ : v 5 = termValueAt (v 2) (v 3) (v 6) := by simpa [termValueAt.defined.iff] using h₂
  have h₃ : v 6 = (v 4).[v 0] := by simpa using h₃
  simp [polyNth.defined.iff, termValueAt.defined.iff, ← h₃, ← h₁, h₂]

/-- Substituting the terms `w` into `p` agrees, up to derivability over `𝗛𝗔`, with substituting the
terms `w` into the coded formula. -/
theorem qqProvableAtᵢ_substᵢ_iff (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n (len u) w)
    (hf : ∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (substᵢ ℒₒᵣ w p)) ↔
      FefermanDerivableᵢ τ.val s
        (qqProvableAtᵢ T (termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w)) g p) := by
  have hwg := (hg.weaken (zero_le (a := len u))).termFvSubstVec hw
  have hw' := hu.termSubstVec hwg
  generalize hv : termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w) = v at hw'
  have hvi : ∀ i < n, v.[i] = termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g w.[i]) := fun i hi ↦ by
    rw [← hv, nth_termSubstVec hwg.isUTerm hi, nth_termFvSubstVec hw.isUTerm hi]
  obtain rfl : len v = n := hw'.lh
  have h₂ := derivable_valueGraph H hs hu hg hw' hw hf hvi
  have h₃ : FefermanDerivableAtᵢ τ.val s
      (“q p n m w. !(substᵢGraph ℒₒᵣ) q w p ∧ !(isSemiformulaᵢ ℒₒᵣ).sigma n p ∧
        !(isSemitermVec ℒₒᵣ).sigma n m w” : ArithmeticSemisentence 5)ⁱ
      ![numeral (substᵢ ℒₒᵣ w p), numeral p, numeral (len v), numeral (len u), numeral w] :=
    of_models_sigma1 H hs (v := ![substᵢ ℒₒᵣ w p, p, len v, len u, w]) (by simp) (by simp [hp, hw])
  have key (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 8 → M)
      (h₂ : M ⊧/(v ∘ ![5, 2, 0, 1, 7]) valueGraph)
      (h₃ : M ⊧/(v ∘ ![3, 4, 5, 6, 7]) (“q p n m w. !(substᵢGraph ℒₒᵣ) q w p ∧
        !(isSemiformulaᵢ ℒₒᵣ).sigma n p ∧
        !(isSemitermVec ℒₒᵣ).sigma n m w” : ArithmeticSemisentence 5)) :
      FefermanProvableᵢ (Presentation.formula T).val (numeralInstanceᵢ (v 0) (v 1) (v 3)) ↔
        FefermanProvableᵢ (Presentation.formula T).val (numeralInstanceᵢ (v 2) (v 1) (v 4)) := by
    have h₃ : v 3 = substᵢ ℒₒᵣ (v 7) (v 4) ∧ IsSemiformulaᵢ ℒₒᵣ (v 5) (v 4) ∧
      IsSemitermVec ℒₒᵣ (v 5) (v 6) (v 7) := by simpa using h₃
    rw [h₃.1]
    apply FefermanProvableᵢ.numeralInstanceᵢ_substᵢ_iff
      (fefermanProvableᵢ_of_provable_heyting (T := T)) h₃.2.1 h₃.2.2
    exact eval_valueGraph.mp h₂
  have ht : ∀ i, IsTerm ℒₒᵣ (![vecTerm u, vecTerm g, vecTerm v, numeral (substᵢ ℒₒᵣ w p),
      numeral p, numeral (len v), numeral (len u), numeral w] i) := by
    simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm,
      hw'.isSemiterm_vecTerm]
  rw [fefermanDerivableᵢ_qqProvableAtᵢ_iff, fefermanDerivableᵢ_qqProvableAtᵢ_iff]
  constructor
  · intro h
    apply of_models₃ H ![5, 2, 0, 1, 7] ![3, 4, 5, 6, 7] ![2, 1, 4] ![0, 1, 3] ht (by simp) _
      h₂ h₃ h
    intro M _ _ v h₂ h₃ h
    simpa using (key M v h₂ h₃).mp (by simpa using h)
  · intro h
    apply of_models₃ H ![5, 2, 0, 1, 7] ![3, 4, 5, 6, 7] ![0, 1, 3] ![2, 1, 4] ht (by simp) _
      h₂ h₃ h
    intro M _ _ v h₂ h₃ h
    simpa using (key M v h₂ h₃).mpr (by simpa using h)

omit [𝗛𝗔 ⪯ T] in
/-- Renaming the free variables of `p`, or substituting numerals for them, agrees, up to
derivability over `𝗛𝗔`, with doing so in the coded formula. -/
theorem qqProvableAtᵢ_fvSubstᵢ_iff {f : V} (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hf : IsSemitermVec ℒₒᵣ (len f) 0 f) (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f)
    (hfv : ∀ x < len f, (∃ i < len g, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (fvSubstᵢ ℒₒᵣ f p)) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u (termFvSubstVec ℒₒᵣ (len f) g f) p) := by
  have hv' := hg.termFvSubstVec hf
  generalize hv : termFvSubstVec ℒₒᵣ (len f) g f = v at hv'
  have hl : len v = len f := hv'.lh
  have hvi : ∀ i < len v, v.[i] = termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g f.[i]) := fun i hi ↦ by
    rw [hl] at hi
    rw [termSubst_eq_self (IsSemiterm.termFvSubst hg (hf.nth hi)) (by simp), ← hv,
      nth_termFvSubstVec hf.isUTerm hi]
  have h₂ := derivable_valueGraph H hs hu hg (hl ▸ hv') (hl ▸ hf.weaken (zero_le (a := len u)))
    (fun x hx y hy ↦ by
      rcases hfv x (hl ▸ hx) with ⟨i, hi, e⟩ | ⟨a, e⟩
      · obtain rfl : y = i := by simpa [e] using hy
        exact hi
      · simp [e, (Language.IsClosedSemiterm.numeral 0 a).termFreeVariables_eq] at hy) hvi
  let ψ : ArithmeticSemisentence 5 := “q p n f l. !(fvSubstᵢGraph ℒₒᵣ) q f p ∧
    !(isSemiformulaᵢ ℒₒᵣ).sigma n p ∧ !lenDef l f ∧ !(isSemitermVec ℒₒᵣ).sigma l 0 f ∧
    (∃ v, !(freeVariablesᵢGraph ℒₒᵣ) v p ∧ ∀ x ∈' v, x < l) ∧
    ∀ x < l, ∃ t, !nthDef t f x ∧ ((∃ i, !qqFvarDef t i) ∨ ∃ a, !numeralGraph t a)”
  have h₃ : FefermanDerivableAtᵢ τ.val s ψⁱ
      ![numeral (fvSubstᵢ ℒₒᵣ f p), numeral p, numeral n, numeral f, numeral (len v)] :=
    of_models_sigma1 H hs (v := ![fvSubstᵢ ℒₒᵣ f p, p, n, f, len v]) (by simp [ψ]) <| by
      have h : ∀ x < len f, (∃ i, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a := fun x hx ↦
        (hfv x hx).imp_left fun ⟨i, _, e⟩ ↦ ⟨i, e⟩
      simpa [ψ, freeVariablesᵢ.defined.iff, fvSubstᵢ.defined.iff, hl, hp, hf] using ⟨hfp, h⟩
  have key (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 8 → M)
      (h₂ : M ⊧/(v ∘ ![7, 2, 0, 1, 6]) valueGraph) (h₃ : M ⊧/(v ∘ ![3, 4, 5, 6, 7]) ψ) :
      numeralInstanceᵢ (v 0) (v 1) (v 3) = numeralInstanceᵢ (v 0) (v 2) (v 4) := by
    have h₃ : v 3 = fvSubstᵢ ℒₒᵣ (v 6) (v 4) ∧ IsSemiformulaᵢ ℒₒᵣ (v 5) (v 4) ∧
        v 7 = len (v 6) ∧ IsSemitermVec ℒₒᵣ (v 7) 0 (v 6) ∧
        (∀ x ∈ freeVariablesᵢ ℒₒᵣ (v 4), x < v 7) ∧
        ∀ x < v 7, (∃ i, (v 6).[x] = ^&i) ∨ ∃ a, (v 6).[x] = numeral a := by
      simpa [ψ, freeVariablesᵢ.defined.iff, fvSubstᵢ.defined.iff] using h₃
    obtain ⟨e, hp, hl, hf, hfp, hfv⟩ := h₃
    have h₂ : ∀ i < v 7, polyNth (v 2) i = termValueAt (v 0) (v 1) (v 6).[i] :=
      eval_valueGraph.mp h₂
    rw [hl] at hf hfp hfv h₂
    rw [e]
    exact numeralInstanceᵢ_fvSubstᵢ hp hf hfp hfv h₂
  have ht : ∀ i, IsTerm ℒₒᵣ (![vecTerm u, vecTerm g, vecTerm v, numeral (fvSubstᵢ ℒₒᵣ f p),
      numeral p, numeral n, numeral f, numeral (len v)] i) := by
    simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm,
      hv'.isSemiterm_vecTerm]
  rw [fefermanDerivableᵢ_qqProvableAtᵢ_iff, fefermanDerivableᵢ_qqProvableAtᵢ_iff]
  constructor
  · intro h
    apply of_models₃ H ![7, 2, 0, 1, 6] ![3, 4, 5, 6, 7] ![0, 2, 4] ![0, 1, 3] ht (by simp) _
      h₂ h₃ h
    intro M _ _ v h₂ h₃ h
    simpa [key M v h₂ h₃] using h
  · intro h
    apply of_models₃ H ![7, 2, 0, 1, 6] ![3, 4, 5, 6, 7] ![0, 1, 3] ![0, 2, 4] ht (by simp) _
      h₂ h₃ h
    intro M _ _ v h₂ h₃ h
    simpa [key M v h₂ h₃] using h

omit [𝗛𝗔 ⪯ T] in
/-- The coded formula for a shifted formula. -/
theorem qqProvableAtᵢ_shiftᵢ_iff {x : V} (hx : IsTerm ℒₒᵣ x) (hp : IsSemiformulaᵢ ℒₒᵣ n p) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u (x ∷ g) (shiftᵢ ℒₒᵣ p)) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) := by
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have h₁ := FefermanDerivableAtᵢ.qqPolyCons H hs hx hg'
  have h₂ : FefermanDerivableAtᵢ τ.val s
      (“q p n. !(shiftᵢGraph ℒₒᵣ) q p ∧ !(isSemiformulaᵢ ℒₒᵣ).sigma n p” :
        ArithmeticSemisentence 3)ⁱ ![numeral (shiftᵢ ℒₒᵣ p), numeral p, numeral n] :=
    of_models_sigma1 H hs (v := ![shiftᵢ ℒₒᵣ p, p, n]) (by simp) (by simp [hp])
  have key (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 7 → M)
      (h₁ : M ⊧/(v ∘ ![1, 2, 3]) (“w x y. w = (x + y) * (x + y) + x + 1” :
        ArithmeticSemisentence 3))
      (h₂ : M ⊧/(v ∘ ![4, 5, 6]) (“q p n. !(shiftᵢGraph ℒₒᵣ) q p ∧
        !(isSemiformulaᵢ ℒₒᵣ).sigma n p” : ArithmeticSemisentence 3)) :
      numeralInstanceᵢ (v 0) (v 1) (v 4) = numeralInstanceᵢ (v 0) (v 3) (v 5) := by
    have h₁ : v 1 = polyCons (v 2) (v 3) := by simpa [polyCons] using h₁
    have h₂ : v 4 = shiftᵢ ℒₒᵣ (v 5) ∧ IsSemiformulaᵢ ℒₒᵣ (v 6) (v 5) := by simpa using h₂
    rw [h₁, h₂.1]
    exact numeralInstanceᵢ_shiftᵢ h₂.2 (by simp)
  have ht : ∀ i, IsTerm ℒₒᵣ (![vecTerm u, qqPolyCons x (vecTerm g), x, vecTerm g,
      numeral (shiftᵢ ℒₒᵣ p), numeral p, numeral n] i) := by
    simp [Fin.forall_fin_succ, hu', hg', hx]
  rw [fefermanDerivableᵢ_qqProvableAtᵢ_iff, fefermanDerivableᵢ_qqProvableAtᵢ_iff, vecTerm_adjoin]
  constructor
  · intro h
    apply of_models₃ H ![1, 2, 3] ![4, 5, 6] ![0, 3, 5] ![0, 1, 4] ht (by simp) _ h₁ h₂ h
    intro M _ _ v h₁ h₂ h
    simpa [key M v h₁ h₂] using h
  · intro h
    apply of_models₃ H ![1, 2, 3] ![4, 5, 6] ![0, 1, 4] ![0, 3, 5] ht (by simp) _ h₁ h₂ h
    intro M _ _ v h₁ h₂ h
    simpa [key M v h₁ h₂] using h

omit hu hg [𝗛𝗔 ⪯ T] in
private lemma ballGraph_polyNth_eq {u u' : V} (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
    (hu' : IsSemitermVec ℒₒᵣ (len u') 0 u') (hn : n ≤ len u) (hn' : n ≤ len u')
    (h : ∀ i < n, FefermanDerivableᵢ τ.val s (u.[i] ^= u'.[i])) :
    FefermanDerivableAtᵢ τ.val s (Bootstrapping.ballGraph
      (“i y y'. ∃ x, !polyNthDef x y i ∧ !polyNthDef x y' i” : ArithmeticSemisentence 3))ⁱ
      ![numeral n, vecTerm u, vecTerm u'] := by
  have h₁ : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have h₂ : IsTerm ℒₒᵣ (vecTerm u') := hu'.isSemiterm_vecTerm
  apply FefermanDerivableAtᵢ.ballGraph H (by simp) hs (t := ![vecTerm u, vecTerm u'])
    (by simp [Fin.forall_fin_succ, h₁, h₂])
  intro i hi
  have hiu := lt_of_lt_of_le hi hn
  have hiu' := lt_of_lt_of_le hi hn'
  apply of_models₃ H (t := ![numeral i, vecTerm u, vecTerm u', u.[i], u'.[i]])
    ![3, 1, 0] ![4, 2, 0] ![0, 1, 2] ![3, 4]
    (by simp [Fin.forall_fin_succ, h₁, h₂, hu.nth hiu, hu'.nth hiu']) (by simp) _
    (polyNth_vecTerm H hs hu i hiu) (polyNth_vecTerm H hs hu' i hiu')
    (fefermanDerivableAtᵢ_eq_iff.mpr (h i hi))
  intro M _ _ v h₁ h₂ h₃
  have h₁ : v 3 = polyNth (v 1) (v 0) := by simpa [polyNth.defined.iff] using h₁
  have h₂ : v 4 = polyNth (v 2) (v 0) := by simpa [polyNth.defined.iff] using h₂
  have h₃ : v 3 = v 4 := by simpa using h₃
  simp [polyNth.defined.iff, ← h₁, ← h₂, h₃]

omit [𝗛𝗔 ⪯ T] in
/-- The coded formula depends, up to derivability over `𝗛𝗔`, only on the terms for the variables
that occur. -/
theorem qqProvableAtᵢ_congr {u' g' : V} (hu₁ : IsSemitermVec ℒₒᵣ (len u') 0 u')
    (hg₁ : IsSemitermVec ℒₒᵣ (len g') 0 g') (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m)
    (hn : n ≤ len u) (hn' : n ≤ len u') (hm : m ≤ len g) (hm' : m ≤ len g')
    (hnu : ∀ i < n, FefermanDerivableᵢ τ.val s (u.[i] ^= u'.[i]))
    (hmg : ∀ x < m, FefermanDerivableᵢ τ.val s (g.[x] ^= g'.[x]))
    (h : FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p)) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u' g' p) := by
  have h₁ := ballGraph_polyNth_eq H hs hu hu₁ hn hn' hnu
  have h₂ := ballGraph_polyNth_eq H hs hg hg₁ hm hm' hmg
  have h₃ : FefermanDerivableAtᵢ τ.val s
      (“p n m. !(isSemiformulaᵢ ℒₒᵣ).sigma n p ∧
        ∃ f, !(freeVariablesᵢGraph ℒₒᵣ) f p ∧ ∀ x ∈' f, x < m” : ArithmeticSemisentence 3)ⁱ
      ![numeral p, numeral n, numeral m] :=
    of_models_sigma1 H hs (v := ![p, n, m]) (by simp)
      (by simpa [freeVariablesᵢ.defined.iff, hp] using hf)
  rw [fefermanDerivableᵢ_qqProvableAtᵢ_iff] at h ⊢
  apply of_models₄ H (t := ![vecTerm u, vecTerm g, vecTerm u', vecTerm g', numeral p, numeral n,
    numeral m]) ![5, 0, 2] ![6, 1, 3] ![2, 3, 4] ![4, 5, 6] ![0, 1, 4]
    (by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm,
      hu₁.isSemiterm_vecTerm, hg₁.isSemiterm_vecTerm]) (by simp) _ h₁ h₂ h₃ h
  intro M _ _ v h₁ h₂ h₃ h
  rw [eval_ballGraph] at h₁ h₂
  have h₃ : IsSemiformulaᵢ ℒₒᵣ (v 5) (v 4) ∧ ∀ x ∈ freeVariablesᵢ ℒₒᵣ (v 4), x < v 6 := by
    simpa [freeVariablesᵢ.defined.iff] using h₃
  have h₁ : ∀ i < v 5, polyNth (v 0) i = polyNth (v 2) i := fun i hi ↦ by
    simpa [polyNth.defined.iff] using h₁ i hi
  have h₂ : ∀ i < v 6, polyNth (v 1) i = polyNth (v 3) i := fun i hi ↦ by
    simpa [polyNth.defined.iff] using h₂ i hi
  simpa [numeralInstanceᵢ_congr h₃.1 h₁ fun x hx ↦ h₂ x (h₃.2 x hx)] using h

omit [𝗛𝗔 ⪯ T] in
/-- For a sentence the coded formula is the provability formula at its code. -/
theorem qqProvableAtᵢ_iff_of_isSentenceᵢ (hp : IsSentenceᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) ↔
      FefermanDerivableᵢ τ.val s
        (substNumeralᵢ ⌜(fefermanProvableᵢ (Presentation.formula T).val)ⁱ⌝ p) := by
  have hT : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (fefermanProvableᵢ (Presentation.formula T).val) :=
    hierarchy_fefermanProvableᵢ (m := 0) (Presentation.formula T).sigma_prop
  have h₁ : FefermanDerivableAtᵢ τ.val s ((isSentenceᵢ ℒₒᵣ).sigma.val)ⁱ ![numeral p] :=
    of_models_sigma1 H hs (v := ![p]) (by simp) (by simpa using hp)
  have ht : ∀ i, IsTerm ℒₒᵣ (![vecTerm u, vecTerm g, numeral p] i) := by
    simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm]
  rw [fefermanDerivableᵢ_qqProvableAtᵢ_iff]
  change _ ↔ FefermanDerivableAtᵢ τ.val s (fefermanProvableᵢ (Presentation.formula T).val)ⁱ
    ![numeral p]
  have e {M : Type} (v : Fin 3 → M) : v ∘ ![2] = ![v 2] := by funext i; simp
  constructor
  · intro h
    apply of_models₂ H ![2] ![0, 1, 2] ![2] ht hT _ h₁ h
    intro M _ _ v h₁ h
    have h₁ : IsSentenceᵢ ℒₒᵣ (v 2) := by simpa [e] using h₁
    simpa [e, numeralInstanceᵢ_eq_self h₁] using h
  · intro h
    apply of_models₂ H ![2] ![2] ![0, 1, 2] ht (by simp) _ h₁ h
    intro M _ _ v h₁ h
    have h₁ : IsSentenceᵢ ℒₒᵣ (v 2) := by simpa [e] using h₁
    simpa [e, numeralInstanceᵢ_eq_self h₁] using h

omit [𝗛𝗔 ⪯ T] in
/-- For the code of a standard formula the coded formula is the code of `□_T φ`. -/
theorem qqProvableAtᵢ_quote_iff {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) (hk : len u = k) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g ⌜φ⌝) ↔
      FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u ⌜T.standardProvabilityAt φ⌝) := by
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have hi (i : Fin k) : ((i : ℕ) : V) < len u := by simp [hk]
  let t : Fin (k + 3) → V :=
    vecTerm u :> vecTerm g :> numeral ⌜φ⌝ :> fun i : Fin k ↦ u.[((i : ℕ) : V)]
  have ht : ∀ i, IsTerm ℒₒᵣ (t i) := by
    simp [t, Fin.forall_fin_succ, hu', hg', hu.nth, hi]
  have e : matrixToVec (fun i : Fin k ↦ u.[((i : ℕ) : V)]) = u := by
    apply nth_ext' (k : V) (by simp) hk
    intro i hi
    obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
    simp
  let χ (i : Fin k) : ArithmeticSemisentence 2 := “x y. ∃ j, j = ↑(i : ℕ) ∧ !polyNthDef x y j”
  let f (i : Fin k) : Fin 2 → Fin (k + 3) := ![i.succ.succ.succ, 0]
  have h₁ : FefermanDerivableAtᵢ τ.val s (Matrix.conj fun i ↦ χ i ⇜ fun l ↦ #(f i l))ⁱ t := by
    apply FefermanDerivableAtᵢ.conj H hs ht
    intro i
    apply (rename_iff ht (f i)).mpr
    apply of_models₂ H (t := ![u.[((i : ℕ) : V)], vecTerm u, numeral ((i : ℕ) : V)])
      (φ₁ := “x. x = ↑(i : ℕ)”) ![0, 1, 2] ![2] ![0, 1]
      (by simp [Fin.forall_fin_succ, hu', hu.nth (hi i)]) (by simp [χ]) _
      (polyNth_vecTerm H hs hu _ (hi i))
      (of_models_sigma1 H hs (v := ![((i : ℕ) : V)]) (by simp) (by simp))
    intro M _ _ v h₁ h₂
    have h₁ : v 0 = polyNth (v 1) (v 2) := by simpa [polyNth.defined.iff] using h₁
    have h₂ : v 2 = (i : ℕ) := by simpa using h₂
    simp [χ, polyNth.defined.iff, h₁, h₂]
  have h₂ : FefermanDerivableAtᵢ τ.val s (“x. x = ⌜φ⌝” : ArithmeticSemisentence 1)ⁱ
      ![numeral ⌜φ⌝] :=
    of_models_sigma1 H hs (v := ![⌜φ⌝]) (by simp) (by simp)
  have key (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin (k + 3) → M)
      (h₁ : M ⊧/(v ∘ id) (Matrix.conj fun i ↦ χ i ⇜ fun l ↦ #(f i l)))
      (h₂ : M ⊧/(v ∘ ![2]) (“x. x = ⌜φ⌝” : ArithmeticSemisentence 1)) :
      numeralInstanceᵢ (v 0) (v 1) (v 2) =
        substNumeralsᵢ ⌜φ⌝ fun i : Fin k ↦ v i.succ.succ.succ := by
    have h₁ : ∀ i : Fin k, v i.succ.succ.succ = polyNth (v 0) (i : ℕ) := by
      have h₁ : ∀ i, M ⊧/(fun l ↦ v (f i l)) (χ i) := by
        simpa [Semiformula.eval_substs, Function.comp_def] using h₁
      intro i
      simpa [χ, f, polyNth.defined.iff] using h₁ i
    have h₂ : v 2 = ⌜φ⌝ := by simpa using h₂
    rw [h₂, numeralInstanceᵢ_quote]
    exact congrArg _ <| funext fun i ↦ (h₁ i).symm
  have hφ := hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop φ
  have e₁ : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u ⌜T.standardProvabilityAt φ⌝) ↔
      FefermanDerivableAtᵢ τ.val s (fefermanProvableAtᵢ (Presentation.formula T).val φ)ⁱ
        (t ∘ fun i : Fin k ↦ i.succ.succ.succ) := by
    conv_lhs => rw [← e]
    rfl
  rw [e₁, fefermanDerivableᵢ_qqProvableAtᵢ_iff]
  constructor
  · intro h
    apply of_models₃ H id ![2] _ ![0, 1, 2] ht hφ _ h₁ h₂ h
    intro M _ _ v h₁ h₂ h
    simpa [key M v h₁ h₂, FefermanProvableAtᵢ, ProvableAtᵢ, Function.comp_def] using h
  · intro h
    apply of_models₃ H id ![2] ![0, 1, 2] _ ht (by simp) _ h₁ h₂ h
    intro M _ _ v h₁ h₂ h
    simpa [key M v h₁ h₂, FefermanProvableAtᵢ, ProvableAtᵢ, Function.comp_def] using h

omit hu hg

/-- `qqProvableAtᵢ_substᵢ_iff` for the substitution of one term, when the free variables of the
coded formula are the first `m` variables. -/
lemma qqProvableAtᵢ_substs1ᵢ_iff (ht : IsTerm ℒₒᵣ t)
    (hf : ∀ x ∈ termFreeVariables ℒₒᵣ t, x < m) (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T 0 (fvarVec m) (substs1ᵢ ℒₒᵣ t p)) ↔
      FefermanDerivableᵢ τ.val s
        (substs1ᵢ ℒₒᵣ t (qqProvableAtᵢ T ?[^#0] (fvarVec m) p)) := by
  have ht₁ : IsSemitermVec ℒₒᵣ 1 0 (?[t] : V) := by simpa using ht
  have hm : IsSemitermVec ℒₒᵣ m 1 (fvarVec m) := isSemitermVec_fvarVec m 1
  have hm' : IsSemitermVec ℒₒᵣ (len (fvarVec m)) 0 (fvarVec m) := by
    simpa using isSemitermVec_fvarVec m 0
  have e₁ : termFvSubstVec ℒₒᵣ 1 (fvarVec m) ?[t] = ?[t] := by
    rw [← zero_add (1 : V), termFvSubstVec_cons ht.isUTerm (by simp), termFvSubstVec_nil,
      termFvSubst_fvarVec ht.isUTerm]
  have e₂ : termSubstVec ℒₒᵣ m ?[t] (fvarVec m) = fvarVec m := by
    apply nth_ext' m (by simp [hm.isUTerm]) (by simp)
    intro i hi
    rw [nth_termSubstVec hm.isUTerm hi, nth_fvarVec _ i hi, termSubst_fvar]
  change _ ↔ FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ ?[t] _)
  rw [substᵢ_qqProvableAtᵢ ht₁ (by simp) hm (k := 1), e₂, termSubstVec_cons₁ (by simp),
    termSubst_bvar, nth_adjoin_zero]
  apply (qqProvableAtᵢ_substᵢ_iff H hs (by simp) hm' hp (by simpa using ht) _).trans
  · rw [e₁, termSubstVec_cons₁ ht.isUTerm, termSubst_eq_self ht (by simp)]
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa using hf

omit [𝗛𝗔 ⪯ T] in
/-- `qqProvableAtᵢ_shiftᵢ_iff` when the free variables of the coded formula are the first `m`
variables. -/
lemma qqProvableAtᵢ_fvarVec_shiftᵢ_iff (hp : IsFormulaᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T 0 (fvarVec (m + 1)) (shiftᵢ ℒₒᵣ p)) ↔
      FefermanDerivableᵢ τ.val s (shiftᵢ ℒₒᵣ (qqProvableAtᵢ T 0 (fvarVec m) p)) := by
  have hm : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := isSemitermVec_fvarVec m 0
  rw [shiftᵢ_qqProvableAtᵢ (IsSemitermVec.nil 0) hm, termShiftVec_nil,
    ← adjoin_termShiftVec_fvarVec]
  exact qqProvableAtᵢ_shiftᵢ_iff H hs (by simp) (by simp [hm.isUTerm])
    (by simp) hp

omit [𝗛𝗔 ⪯ T] in
/-- The coded formula does not depend on free variables beyond those of `p`. -/
lemma qqProvableAtᵢ_fvarVec_iff {m' : V} (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
    (hp : IsSemiformulaᵢ ℒₒᵣ (len u) p) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) (hm : m ≤ m') :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u (fvarVec m) p) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u (fvarVec m') p) := by
  have h (k : V) : IsSemitermVec ℒₒᵣ (len (fvarVec k)) 0 (fvarVec k) := by
    simpa using isSemitermVec_fvarVec k 0
  constructor
  · exact qqProvableAtᵢ_congr H hs hu (h m) hu (h m') hp hf le_rfl le_rfl (by simp) (by simpa)
      (fun i hi ↦ FefermanDerivableᵢ.eq_refl H hs (hu.nth hi))
      fun x hx ↦ by
        rw [nth_fvarVec _ x hx, nth_fvarVec _ x (lt_of_lt_of_le hx hm)]
        exact FefermanDerivableᵢ.eq_refl H hs (by simp)
  · exact qqProvableAtᵢ_congr H hs hu (h m') hu (h m) hp hf le_rfl le_rfl (by simpa) (by simp)
      (fun i hi ↦ FefermanDerivableᵢ.eq_refl H hs (hu.nth hi))
      fun x hx ↦ by
        rw [nth_fvarVec _ x hx, nth_fvarVec _ x (lt_of_lt_of_le hx hm)]
        exact FefermanDerivableᵢ.eq_refl H hs (by simp)

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
