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

/-! ### Facts about the numeral instances -/

section

variable {n r s t u g w p : V} {τ : 𝚺ᴬ₁.Semisentence 1}
  (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
  (hs : IsFormulaSetᵢ ℒₒᵣ s) (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
  (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)

section

include H hs hu hg

private lemma derivable_isTrueAtomᵢ_qqEQ (ht : IsSemiterm ℒₒᵣ (len u) t)
    (hr : IsSemiterm ℒₒᵣ (len u) r) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (t ^= r), x < len g)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (t ^= r)))) :
    FefermanDerivableAtᵢ τ.val s isTrueAtomᵢ.valⁱ ![vecTerm u, vecTerm g, numeral (t ^= r)] := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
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
    HP.of_models_sigma1 (v := ![t ^= r, t, r]) (by simp) (by simp [ht.isUTerm, hr.isUTerm])
  apply HP.of_models₄
    (t := ![termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t), termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r),
      vecTerm u, vecTerm g, numeral t, numeral r, numeral (t ^= r)])
    ![0, 2, 3, 4] ![1, 2, 3, 5] ![2, 3, 6] ![6, 4, 5] ![0, 1]
    (by simp [Fin.forall_fin_succ, hu', hg', hu.termSubst ht', hu.termSubst hr']) (by simp) _
    (FefermanDerivableAtᵢ.termValueAt_vecTerm H hs hu hg ht hfv.1)
    (FefermanDerivableAtᵢ.termValueAt_vecTerm H hs hu hg hr hfv.2) h₁
    (provableAtTermsᵢ_eq_iff.mpr h)
  intro M _ _ v h₁ h₂ h₃ h₄
  have h₁ : v 0 = termValueAt (v 2) (v 3) (v 4) := by simpa [termValueAt.defined.iff] using h₁
  have h₂ : v 1 = termValueAt (v 2) (v 3) (v 5) := by simpa [termValueAt.defined.iff] using h₂
  have h₃ : v 6 = v 4 ^= v 5 ∧ IsUTerm ℒₒᵣ (v 4) ∧ IsUTerm ℒₒᵣ (v 5) := by simpa using h₃
  have h₄ : v 0 = v 1 := by simpa using h₄
  simpa using show IsTrueAtomᵢ (v 2) (v 3) (v 6) from
    ⟨v 4, v 5, h₃.2.1, h₃.2.2, .inl ⟨h₃.1, by rw [← h₁, ← h₂, h₄]⟩⟩

private lemma derivable_isTrueAtomᵢ_qqLT (ht : IsSemiterm ℒₒᵣ (len u) t)
    (hr : IsSemiterm ℒₒᵣ (len u) r) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (t ^< r), x < len g)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (t ^< r)))) :
    FefermanDerivableAtᵢ τ.val s isTrueAtomᵢ.valⁱ ![vecTerm u, vecTerm g, numeral (t ^< r)] := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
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
    HP.of_models_sigma1 (v := ![t ^< r, t, r]) (by simp) (by simp [ht.isUTerm, hr.isUTerm])
  apply HP.of_models₄
    (t := ![termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t), termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r),
      vecTerm u, vecTerm g, numeral t, numeral r, numeral (t ^< r)])
    ![0, 2, 3, 4] ![1, 2, 3, 5] ![2, 3, 6] ![6, 4, 5] ![0, 1]
    (by simp [Fin.forall_fin_succ, hu', hg', hu.termSubst ht', hu.termSubst hr']) (by simp) _
    (FefermanDerivableAtᵢ.termValueAt_vecTerm H hs hu hg ht hfv.1)
    (FefermanDerivableAtᵢ.termValueAt_vecTerm H hs hu hg hr hfv.2) h₁
    (provableAtTermsᵢ_lt_iff.mpr h)
  intro M _ _ v h₁ h₂ h₃ h₄
  have h₁ : v 0 = termValueAt (v 2) (v 3) (v 4) := by simpa [termValueAt.defined.iff] using h₁
  have h₂ : v 1 = termValueAt (v 2) (v 3) (v 5) := by simpa [termValueAt.defined.iff] using h₂
  have h₃ : v 6 = v 4 ^< v 5 ∧ IsUTerm ℒₒᵣ (v 4) ∧ IsUTerm ℒₒᵣ (v 5) := by simpa using h₃
  have h₄ : v 0 < v 1 := by simpa using h₄
  simpa using show IsTrueAtomᵢ (v 2) (v 3) (v 6) from
    ⟨v 4, v 5, h₃.2.1, h₃.2.2, .inr ⟨h₃.1, by rwa [← h₁, ← h₂]⟩⟩

private lemma derivable_isTrueAtomᵢ {k R v : V} (hp : IsSemiformulaᵢ ℒₒᵣ (len u) (^rel k R v))
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (^rel k R v), x < len g)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (^rel k R v)))) :
    FefermanDerivableAtᵢ τ.val s isTrueAtomᵢ.valⁱ
      ![vecTerm u, vecTerm g, numeral (^rel k R v)] := by
  obtain ⟨t, r, ht, hr, e | e⟩ := isSemiformulaᵢ_rel_cases hp
  · rw [e] at hf h ⊢
    exact derivable_isTrueAtomᵢ_qqEQ H hs hu hg ht hr hf h
  · rw [e] at hf h ⊢
    exact derivable_isTrueAtomᵢ_qqLT H hs hu hg ht hr hf h

end

private noncomputable def valueGraph : ArithmeticSemisentence 5 := Bootstrapping.ballGraph
  “i y' y z w. ∃ t, !nthDef t w i ∧ ∃ x, !polyNthDef x y' i ∧ !termValueAtDef x y z t”

private lemma eval_valueGraph {v : Fin 5 → V} : V ⊧/v valueGraph ↔
    ∀ i < v 0, polyNth (v 1) i = termValueAt (v 2) (v 3) (v 4).[i] := by
  rw [valueGraph, eval_ballGraph]
  simp [polyNth.defined.iff, termValueAt.defined.iff]

include H hs

section

include hu hg

private lemma derivable_valueGraph {v : V} (hv : IsSemitermVec ℒₒᵣ (len v) 0 v)
    (hw : IsSemitermVec ℒₒᵣ (len v) (len u) w)
    (hf : ∀ i < len v, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g)
    (h : ∀ i < len v, v.[i] = termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g w.[i])) :
    FefermanDerivableAtᵢ τ.val s valueGraphⁱ
      ![numeral (len v), vecTerm v, vecTerm u, vecTerm g, numeral w] := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have hv' : IsTerm ℒₒᵣ (vecTerm v) := hv.isSemiterm_vecTerm
  apply FefermanDerivableAtᵢ.ballGraph H (by simp) hs
    (t := ![vecTerm v, vecTerm u, vecTerm g, numeral w])
    (by simp [Fin.forall_fin_succ, hu', hg', hv'])
  intro i hi
  apply HP.of_models₃ (t := ![numeral i, vecTerm v, vecTerm u, vecTerm g, numeral w, v.[i],
    numeral w.[i]]) (φ₂ := “t w i. !nthDef t w i”) ![5, 1, 0] ![5, 2, 3, 6] ![0, 1, 2, 3, 4]
    ![6, 4, 0]
    (by simp [Fin.forall_fin_succ, hu', hg', hv', hv.nth hi]) (by simp) _
    (FefermanDerivableAtᵢ.polyNth_vecTerm H hs hv i hi)
    (h i hi ▸ FefermanDerivableAtᵢ.termValueAt_vecTerm H hs hu hg (hw.nth hi) (hf i hi))
    (HP.of_models_sigma1 (v := ![w.[i], w, i]) (by simp) (by simp))
  intro M _ _ v h₁ h₂ h₃
  have h₁ : v 5 = polyNth (v 1) (v 0) := by simpa [polyNth.defined.iff] using h₁
  have h₂ : v 5 = termValueAt (v 2) (v 3) (v 6) := by simpa [termValueAt.defined.iff] using h₂
  have h₃ : v 6 = (v 4).[v 0] := by simpa using h₃
  simp [polyNth.defined.iff, termValueAt.defined.iff, ← h₃, ← h₁, h₂]

private lemma derivable_isSubstAtᵢ (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n (len u) w)
    (hf : ∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g) :
    FefermanDerivableAtᵢ τ.val s isSubstAtᵢ.valⁱ
      ![vecTerm u, vecTerm g, vecTerm (termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w)),
        numeral p, numeral (substᵢ ℒₒᵣ w p)] := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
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
    HP.of_models_sigma1 (v := ![substᵢ ℒₒᵣ w p, p, len v, len u, w]) (by simp) (by simp [hp, hw])
  apply HP.of_models₂ (t := ![vecTerm u, vecTerm g, vecTerm v, numeral (substᵢ ℒₒᵣ w p),
      numeral p, numeral (len v), numeral (len u), numeral w]) ![5, 2, 0, 1, 7] ![3, 4, 5, 6, 7]
    ![0, 1, 2, 4, 3] (by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm,
      hw'.isSemiterm_vecTerm]) (by simp) _ h₂ h₃
  intro M _ _ v h₂ h₃
  have h₃ : v 3 = substᵢ ℒₒᵣ (v 7) (v 4) ∧ IsSemiformulaᵢ ℒₒᵣ (v 5) (v 4) ∧
    IsSemitermVec ℒₒᵣ (v 5) (v 6) (v 7) := by simpa using h₃
  exact models_isSubstAtᵢ_iff.mpr
    ⟨v 5, v 6, v 7, h₃.2.1, h₃.2.2, h₃.1, eval_valueGraph.mp h₂⟩

end

private lemma ballGraph_polyNth_eq {u u' : V} (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
    (hu' : IsSemitermVec ℒₒᵣ (len u') 0 u') (hn : n ≤ len u) (hn' : n ≤ len u')
    (h : ∀ i < n, FefermanDerivableᵢ τ.val s (u.[i] ^= u'.[i])) :
    FefermanDerivableAtᵢ τ.val s (Bootstrapping.ballGraph
      (“i y y'. ∃ x, !polyNthDef x y i ∧ !polyNthDef x y' i” : ArithmeticSemisentence 3))ⁱ
      ![numeral n, vecTerm u, vecTerm u'] := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have h₁ : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have h₂ : IsTerm ℒₒᵣ (vecTerm u') := hu'.isSemiterm_vecTerm
  apply FefermanDerivableAtᵢ.ballGraph H (by simp) hs (t := ![vecTerm u, vecTerm u'])
    (by simp [Fin.forall_fin_succ, h₁, h₂])
  intro i hi
  have hiu := lt_of_lt_of_le hi hn
  have hiu' := lt_of_lt_of_le hi hn'
  apply HP.of_models₃ (t := ![numeral i, vecTerm u, vecTerm u', u.[i], u'.[i]])
    ![3, 1, 0] ![4, 2, 0] ![0, 1, 2] ![3, 4]
    (by simp [Fin.forall_fin_succ, h₁, h₂, hu.nth hiu, hu'.nth hiu']) (by simp) _
    (FefermanDerivableAtᵢ.polyNth_vecTerm H hs hu i hiu)
    (FefermanDerivableAtᵢ.polyNth_vecTerm H hs hu' i hiu') (provableAtTermsᵢ_eq_iff.mpr (h i hi))
  intro M _ _ v h₁ h₂ h₃
  have h₁ : v 3 = polyNth (v 1) (v 0) := by simpa [polyNth.defined.iff] using h₁
  have h₂ : v 4 = polyNth (v 2) (v 0) := by simpa [polyNth.defined.iff] using h₂
  have h₃ : v 3 = v 4 := by simpa using h₃
  simp [polyNth.defined.iff, ← h₁, ← h₂, h₃]

end

/-! ### Derivability conditions for an arbitrary predicate -/

section

variable {j : ℕ} {n m r s t u g w p q : V} {τ : 𝚺ᴬ₁.Semisentence 1}
  {θ : ArithmeticSemisentence (j + 1)} {χ : ArithmeticSemisentence j} {c : Fin j → V}

private lemma fefermanDerivableᵢ_qqAtNumeralsᵢ_iff :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g p) ↔
      FefermanDerivableAtᵢ τ.val s (atNumeralsᵢ θ)ⁱ
        (vecTerm u :> vecTerm g :> numeral p :> fun i ↦ numeral (c i)) :=
  Iff.rfl

/-- The variables of `atNumeralsᵢ θ` among those in `ι` and the parameters. -/
private abbrev atIndex {ι : Type} (y z p : ι) : Fin (j + 3) → ι ⊕ Fin j :=
  .inl y :> .inl z :> .inl p :> .inr

private lemma models_atIndex_iff {ι : Type} {y z p : ι} {v : ι ⊕ Fin j → V} :
    V ⊧/(v ∘ atIndex y z p) (atNumeralsᵢ θ) ↔
      V ⊧/(numeralInstanceᵢ (v (.inl y)) (v (.inl z)) (v (.inl p)) :> v ∘ .inr) θ :=
  models_atNumeralsᵢ_iff

private lemma at_congr {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k} {t t' : Fin k → V}
    (h : FefermanDerivableAtᵢ τ.val s φ t) (e : ∀ i, t i = t' i) :
    FefermanDerivableAtᵢ τ.val s φ t' := funext e ▸ h

private lemma isTerm_elim {ι : Type} {t : ι → V} (ht : ∀ i, IsTerm ℒₒᵣ (t i)) :
    ∀ i, IsTerm ℒₒᵣ (Sum.elim t (fun i ↦ numeral (c i)) i)
  | .inl i => ht i
  | .inr _ => by simp

private lemma hierarchy_atNumeralsᵢ (hθ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 θ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (atNumeralsᵢ θ) := by simp [atNumeralsᵢ, hθ]

/-- The formula with the variables `q`, `y`, `z`, `t` followed by parameters, saying that the
numeral instance of `q` at `y` and `z` satisfies `θ` if `q` is in `t`. -/
private noncomputable def memAtNumeralsᵢ (θ : ArithmeticSemisentence (j + 1)) :
    ArithmeticSemisentence (j + 4) :=
  “¬#0 ∈ #3” ⋎ atNumeralsᵢ θ ⇜ (#1 :> #2 :> #0 :> fun i ↦ #i.succ.succ.succ.succ)

private lemma models_memAtNumeralsᵢ_iff {v : Fin (j + 4) → V} : V ⊧/v (memAtNumeralsᵢ θ) ↔
    (v 0 ∈ v 3 →
      V ⊧/(numeralInstanceᵢ (v 1) (v 2) (v 0) :> fun i ↦ v i.succ.succ.succ.succ) θ) := by
  simp [memAtNumeralsᵢ, Semiformula.eval_substs, models_atNumeralsᵢ_iff, imp_iff_not_or]

variable (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
  (hs : IsFormulaSetᵢ ℒₒᵣ s) (hθ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 θ)
  (hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 χ) (hc : V ⊧/c χ)
  (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)

include H hs hθ

/-- Two instances are equivalent if this follows from derivable facts about the terms. -/
private lemma iff_of_models (hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 χ) (hc : V ⊧/c χ) {k l₁ l₂ : ℕ}
    {t : Fin k → V} (ht : ∀ i, IsTerm ℒₒᵣ (t i)) {φ₁ : ArithmeticSemisentence l₁}
    {φ₂ : ArithmeticSemisentence l₂} (f₁ : Fin l₁ → Fin k) (f₂ : Fin l₂ → Fin k)
    (y z p y' z' p' : Fin k) (h₁ : FefermanDerivableAtᵢ τ.val s φ₁ⁱ (t ∘ f₁))
    (h₂ : FefermanDerivableAtᵢ τ.val s φ₂ⁱ (t ∘ f₂))
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin k → M) (c : Fin j → M),
      M ⊧/(v ∘ f₁) φ₁ → M ⊧/(v ∘ f₂) φ₂ → M ⊧/c χ →
        (M ⊧/(numeralInstanceᵢ (v y) (v z) (v p) :> c) θ ↔
          M ⊧/(numeralInstanceᵢ (v y') (v z') (v p') :> c) θ)) :
    FefermanDerivableAtᵢ τ.val s (atNumeralsᵢ θ)ⁱ
        (t y :> t z :> t p :> fun i ↦ numeral (c i)) ↔
      FefermanDerivableAtᵢ τ.val s (atNumeralsᵢ θ)ⁱ
        (t y' :> t z' :> t p' :> fun i ↦ numeral (c i)) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  constructor
  · intro h'
    apply HP.of_models₄ (t := Sum.elim t fun i ↦ numeral (c i)) (.inl ∘ f₁) (.inl ∘ f₂)
      (atIndex y' z' p') .inr (atIndex y z p) (isTerm_elim ht) (hierarchy_atNumeralsᵢ hθ) _
      h₁ h₂ (HP.of_models_sigma1 hχ hc) h'
    intro M _ _ v h₁ h₂ h₃ h'
    exact models_atIndex_iff.mpr <| (h M (v ∘ .inl) _ h₁ h₂ h₃).mp <| models_atIndex_iff.mp h'
  · intro h'
    apply HP.of_models₄ (t := Sum.elim t fun i ↦ numeral (c i)) (.inl ∘ f₁) (.inl ∘ f₂)
      (atIndex y z p) .inr (atIndex y' z' p') (isTerm_elim ht) (hierarchy_atNumeralsᵢ hθ) _
      h₁ h₂ (HP.of_models_sigma1 hχ hc) h'
    intro M _ _ v h₁ h₂ h₃ h'
    exact models_atIndex_iff.mpr <| (h M (v ∘ .inl) _ h₁ h₂ h₃).mpr <| models_atIndex_iff.mp h'

/-- Two instances are equivalent if it follows from derivable facts about the terms that they are
the same. -/
private lemma iff_of_numeralInstanceᵢ_eq {k l₁ l₂ : ℕ} {t : Fin k → V}
    (ht : ∀ i, IsTerm ℒₒᵣ (t i)) {φ₁ : ArithmeticSemisentence l₁} {φ₂ : ArithmeticSemisentence l₂}
    (f₁ : Fin l₁ → Fin k) (f₂ : Fin l₂ → Fin k) (y z p y' z' p' : Fin k)
    (h₁ : FefermanDerivableAtᵢ τ.val s φ₁ⁱ (t ∘ f₁))
    (h₂ : FefermanDerivableAtᵢ τ.val s φ₂ⁱ (t ∘ f₂))
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin k → M),
      M ⊧/(v ∘ f₁) φ₁ → M ⊧/(v ∘ f₂) φ₂ →
        numeralInstanceᵢ (v y) (v z) (v p) = numeralInstanceᵢ (v y') (v z') (v p')) :
    FefermanDerivableAtᵢ τ.val s (atNumeralsᵢ θ)ⁱ
        (t y :> t z :> t p :> fun i ↦ numeral (c i)) ↔
      FefermanDerivableAtᵢ τ.val s (atNumeralsᵢ θ)ⁱ
        (t y' :> t z' :> t p' :> fun i ↦ numeral (c i)) :=
  iff_of_models H hs hθ (χ := ⊤) (by simp) (by simp) ht f₁ f₂ y z p y' z' p' h₁ h₂
    fun M _ _ v _ h₁ h₂ _ ↦ by rw [h M v h₁ h₂]

include hu hg

section

include hχ hc

/-- If the instances at numerals that satisfy `θ` are closed under the relation `δ`, then so are the
coded formulas. -/
theorem qqAtNumeralsᵢ_of_derivable {δ : ArithmeticSemisentence (j + 2)}
    (hδ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 δ)
    (hθδ : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c : Fin j → M) (y z t p : M),
      M ⊧/c χ → M ⊧/(t :> p :> c) δ → (∀ q ∈ t, M ⊧/(numeralInstanceᵢ y z q :> c) θ) →
        M ⊧/(numeralInstanceᵢ y z p :> c) θ)
    (h : V ⊧/(t :> p :> c) δ)
    (ht : ∀ q ∈ t, FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g q)) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g p) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (memAtNumeralsᵢ θ) := by
    simp [memAtNumeralsᵢ, hierarchy_atNumeralsᵢ hθ]
  have h₁ : ∀ q < t, FefermanDerivableAtᵢ τ.val s (memAtNumeralsᵢ θ)ⁱ
      (numeral q :> vecTerm u :> vecTerm g :> numeral t :> fun i ↦ numeral (c i)) := by
    intro q _
    have ht' : ∀ i, IsTerm ℒₒᵣ (![numeral q, vecTerm u, vecTerm g, numeral t] i) := by
      simp [Fin.forall_fin_succ, hu', hg']
    by_cases hq : q ∈ t
    · apply HP.of_models₁ (t := Sum.elim ![numeral q, vecTerm u, vecTerm g, numeral t]
          fun i ↦ numeral (c i)) (φ := atNumeralsᵢ θ) (atIndex 1 2 0)
        (.inl 0 :> .inl 1 :> .inl 2 :> .inl 3 :> .inr)
        (isTerm_elim ht') hφ _ (ht q hq)
      intro M _ _ v h
      exact models_memAtNumeralsᵢ_iff.mpr fun _ ↦ models_atIndex_iff.mp h
    · apply HP.of_models₁ (t := Sum.elim ![numeral q, vecTerm u, vecTerm g, numeral t]
          fun i ↦ numeral (c i)) ![.inl 0, .inl 3] (.inl 0 :> .inl 1 :> .inl 2 :> .inl 3 :> .inr)
        (isTerm_elim ht') hφ _
        (HP.of_models_sigma1 (φ := “q t. ¬q ∈ t”) (v := ![q, t]) (by simp) (by simpa using hq))
      intro M _ _ v h
      have h : v (.inl 0) ∉ v (.inl 3) := by simpa using h
      exact models_memAtNumeralsᵢ_iff.mpr fun h' ↦ absurd h' h
  have ht' : ∀ i, IsTerm ℒₒᵣ
      ((vecTerm u :> vecTerm g :> numeral t :> fun i ↦ numeral (c i) : Fin (j + 3) → V) i) := by
    simp [Fin.forall_fin_succ, hu', hg']
  apply fefermanDerivableᵢ_qqAtNumeralsᵢ_iff.mpr
  apply HP.of_models₃ (t := Sum.elim ![numeral t, vecTerm u, vecTerm g, numeral p]
      fun i ↦ numeral (c i)) (φ := Bootstrapping.ballGraph (memAtNumeralsᵢ θ)) (φ₁ := δ) (φ₂ := χ)
    (.inl 0 :> .inl 1 :> .inl 2 :> .inl 0 :> .inr) (.inl 0 :> .inl 3 :> .inr) (atIndex 1 2 3)
    .inr (isTerm_elim (by simp [Fin.forall_fin_succ, hu', hg'])) (hierarchy_atNumeralsᵢ hθ) _
    (at_congr (FefermanDerivableAtᵢ.ballGraph H hφ hs ht' h₁) (by simp [Fin.forall_fin_succ]))
    (at_congr (HP.of_models_sigma1 hδ h) (by simp [Fin.forall_fin_succ]))
    (HP.of_models_sigma1 hχ hc)
  intro M _ _ v h₁ h₂ h₃
  rw [eval_ballGraph] at h₁
  apply models_atIndex_iff.mpr
  apply hθδ M _ _ _ (v (.inl 0)) _ h₃
  · simpa [Matrix.comp_vecCons'] using h₂
  · intro q hq
    have h := models_memAtNumeralsᵢ_iff.mp (h₁ q (lt_of_mem hq))
    simpa [hq, Function.comp_def] using h

/-- If all true atomic formulas satisfy `θ`, then an atomic formula, at the terms `u` and `g`,
implies the coded formula for it. -/
theorem qqAtNumeralsᵢ_of_rel {k R v : V}
    (hθχ : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c : Fin j → M) (y z p : M),
      M ⊧/c χ → IsTrueAtomᵢ y z p → M ⊧/(numeralInstanceᵢ y z p :> c) θ)
    (hp : IsSemiformulaᵢ ℒₒᵣ (len u) (^rel k R v))
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (^rel k R v), x < len g)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (^rel k R v)))) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g (^rel k R v)) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have h₁ := derivable_isTrueAtomᵢ H hs hu hg hp hf h
  apply fefermanDerivableᵢ_qqAtNumeralsᵢ_iff.mpr
  apply HP.of_models₂ (t := Sum.elim ![vecTerm u, vecTerm g, numeral (^rel k R v)]
      fun i ↦ numeral (c i)) ![.inl 0, .inl 1, .inl 2] .inr (atIndex 0 1 2)
    (isTerm_elim (by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm]))
    (hierarchy_atNumeralsᵢ hθ) _ h₁ (HP.of_models_sigma1 hχ hc)
  intro M _ _ v h₁ h₂
  exact models_atIndex_iff.mpr <| hθχ M _ _ _ _ h₂ <| by simpa using h₁

/-- If satisfying `θ` does not distinguish the substitution of terms from that of the numerals of
their values, then substituting the terms `w` into `p` agrees, up to derivability over `𝗛𝗔`, with
substituting them into the coded formula. -/
theorem qqAtNumeralsᵢ_substᵢ_iff
    (hθχ : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c : Fin j → M) (y z y' p q : M),
      M ⊧/c χ → IsSubstAtᵢ y z y' p q →
        (M ⊧/(numeralInstanceᵢ y z q :> c) θ ↔ M ⊧/(numeralInstanceᵢ y' z p :> c) θ))
    (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hw : IsSemitermVec ℒₒᵣ n (len u) w)
    (hf : ∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g (substᵢ ℒₒᵣ w p)) ↔
      FefermanDerivableᵢ τ.val s
        (qqAtNumeralsᵢ θ c (termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w)) g p) := by
  have hwg := (hg.weaken (zero_le (a := len u))).termFvSubstVec hw
  have hw' := hu.termSubstVec hwg
  have h₁ := derivable_isSubstAtᵢ H hs hu hg hp hw hf
  generalize termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w) = v at hw' h₁ ⊢
  have ht : ∀ i, IsTerm ℒₒᵣ (![vecTerm u, vecTerm g, vecTerm v, numeral p,
      numeral (substᵢ ℒₒᵣ w p)] i) := by
    simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm,
      hw'.isSemiterm_vecTerm]
  exact iff_of_models H hs hθ hχ hc ht ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4] 0 1 4 2 1 3 h₁ h₁
    fun M _ _ v c h₁ _ h₂ ↦ hθχ M c _ _ _ _ _ h₂ <|
      (models_isSubstAtᵢ_iff (v := v ∘ ![0, 1, 2, 3, 4])).mp h₁

end

/-- Renaming the free variables of `p`, or substituting numerals for them, agrees, up to
derivability over `𝗛𝗔`, with doing so in the coded formula. -/
theorem qqAtNumeralsᵢ_fvSubstᵢ_iff {f : V} (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hf : IsSemitermVec ℒₒᵣ (len f) 0 f) (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f)
    (hfv : ∀ x < len f, (∃ i < len g, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g (fvSubstᵢ ℒₒᵣ f p)) ↔
      FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u (termFvSubstVec ℒₒᵣ (len f) g f) p) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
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
    HP.of_models_sigma1 (v := ![fvSubstᵢ ℒₒᵣ f p, p, n, f, len v]) (by simp [ψ]) <| by
      have h : ∀ x < len f, (∃ i, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a := fun x hx ↦
        (hfv x hx).imp_left fun ⟨i, _, e⟩ ↦ ⟨i, e⟩
      simpa [ψ, freeVariablesᵢ.defined.iff, fvSubstᵢ.defined.iff, hl, hp, hf] using ⟨hfp, h⟩
  apply iff_of_numeralInstanceᵢ_eq H hs hθ (t := ![vecTerm u, vecTerm g, vecTerm v,
    numeral (fvSubstᵢ ℒₒᵣ f p), numeral p, numeral n, numeral f, numeral (len v)])
    (by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm,
      hv'.isSemiterm_vecTerm]) ![7, 2, 0, 1, 6] ![3, 4, 5, 6, 7] 0 1 3 0 2 4 h₂ h₃
  intro M _ _ v h₂ h₃
  obtain ⟨e, hp, hl, hf, hfp, hfv⟩ : v 3 = fvSubstᵢ ℒₒᵣ (v 6) (v 4) ∧
      IsSemiformulaᵢ ℒₒᵣ (v 5) (v 4) ∧ v 7 = len (v 6) ∧ IsSemitermVec ℒₒᵣ (v 7) 0 (v 6) ∧
      (∀ x ∈ freeVariablesᵢ ℒₒᵣ (v 4), x < v 7) ∧
      ∀ x < v 7, (∃ i, (v 6).[x] = ^&i) ∨ ∃ a, (v 6).[x] = numeral a := by
    simpa [ψ, freeVariablesᵢ.defined.iff, fvSubstᵢ.defined.iff] using h₃
  have h₂ : ∀ i < v 7, polyNth (v 2) i = termValueAt (v 0) (v 1) (v 6).[i] :=
    eval_valueGraph.mp h₂
  rw [hl] at hf hfp hfv h₂
  rw [e]
  exact numeralInstanceᵢ_fvSubstᵢ hp hf hfp hfv h₂

/-- The coded formula for a shifted formula. -/
theorem qqAtNumeralsᵢ_shiftᵢ_iff {x : V} (hx : IsTerm ℒₒᵣ x) (hp : IsSemiformulaᵢ ℒₒᵣ n p) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u (x ∷ g) (shiftᵢ ℒₒᵣ p)) ↔
      FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g p) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have h₂ : FefermanDerivableAtᵢ τ.val s
      (“q p n. !(shiftᵢGraph ℒₒᵣ) q p ∧ !(isSemiformulaᵢ ℒₒᵣ).sigma n p” :
        ArithmeticSemisentence 3)ⁱ ![numeral (shiftᵢ ℒₒᵣ p), numeral p, numeral n] :=
    HP.of_models_sigma1 (v := ![shiftᵢ ℒₒᵣ p, p, n]) (by simp) (by simp [hp])
  apply iff_of_numeralInstanceᵢ_eq H hs hθ (t := ![vecTerm u, vecTerm (x ∷ g), x, vecTerm g,
    numeral (shiftᵢ ℒₒᵣ p), numeral p, numeral n])
    (by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg', hx]) ![1, 2, 3] ![4, 5, 6]
    0 1 4 0 3 5 (by
      have h := FefermanDerivableAtᵢ.qqPolyCons H hs hx hg'
      rwa [← vecTerm_adjoin] at h) h₂
  intro M _ _ v h₁ h₂
  have h₁ : v 1 = polyCons (v 2) (v 3) := by simpa [polyCons] using h₁
  have h₂ : v 4 = shiftᵢ ℒₒᵣ (v 5) ∧ IsSemiformulaᵢ ℒₒᵣ (v 6) (v 5) := by simpa using h₂
  rw [h₁, h₂.1]
  exact numeralInstanceᵢ_shiftᵢ h₂.2 (by simp)

/-- The coded formula depends, up to derivability over `𝗛𝗔`, only on the terms for the variables
that occur. -/
theorem qqAtNumeralsᵢ_congr {u' g' : V} (hu₁ : IsSemitermVec ℒₒᵣ (len u') 0 u')
    (hg₁ : IsSemitermVec ℒₒᵣ (len g') 0 g') (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m)
    (hn : n ≤ len u) (hn' : n ≤ len u') (hm : m ≤ len g) (hm' : m ≤ len g')
    (hnu : ∀ i < n, FefermanDerivableᵢ τ.val s (u.[i] ^= u'.[i]))
    (hmg : ∀ x < m, FefermanDerivableᵢ τ.val s (g.[x] ^= g'.[x]))
    (h : FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g p)) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u' g' p) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have h₁ := ballGraph_polyNth_eq H hs hu hu₁ hn hn' hnu
  have h₂ := ballGraph_polyNth_eq H hs hg hg₁ hm hm' hmg
  have h₃ : FefermanDerivableAtᵢ τ.val s
      (“p n m. !(isSemiformulaᵢ ℒₒᵣ).sigma n p ∧
        ∃ f, !(freeVariablesᵢGraph ℒₒᵣ) f p ∧ ∀ x ∈' f, x < m” : ArithmeticSemisentence 3)ⁱ
      ![numeral p, numeral n, numeral m] :=
    HP.of_models_sigma1 (v := ![p, n, m]) (by simp)
      (by simpa [freeVariablesᵢ.defined.iff, hp] using hf)
  have ht : ∀ i, IsTerm ℒₒᵣ (![vecTerm u, vecTerm g, vecTerm u', vecTerm g', numeral p, numeral n,
      numeral m] i) := by
    simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm,
      hu₁.isSemiterm_vecTerm, hg₁.isSemiterm_vecTerm]
  have h₄ : FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u' g p) := by
    apply (iff_of_numeralInstanceᵢ_eq H hs hθ ht ![5, 0, 2] ![4, 5, 6] 0 1 4 2 1 4 h₁ h₃ _).mp h
    intro M _ _ v h₁ h₃
    rw [eval_ballGraph] at h₁
    have h₃ : IsSemiformulaᵢ ℒₒᵣ (v 5) (v 4) ∧ ∀ x ∈ freeVariablesᵢ ℒₒᵣ (v 4), x < v 6 := by
      simpa [freeVariablesᵢ.defined.iff] using h₃
    exact numeralInstanceᵢ_congr h₃.1 (fun i hi ↦ by simpa [polyNth.defined.iff] using h₁ i hi)
      fun _ _ ↦ rfl
  apply (iff_of_numeralInstanceᵢ_eq H hs hθ ht ![6, 1, 3] ![4, 5, 6] 2 1 4 2 3 4 h₂ h₃ _).mp h₄
  intro M _ _ v h₂ h₃
  rw [eval_ballGraph] at h₂
  have h₃ : IsSemiformulaᵢ ℒₒᵣ (v 5) (v 4) ∧ ∀ x ∈ freeVariablesᵢ ℒₒᵣ (v 4), x < v 6 := by
    simpa [freeVariablesᵢ.defined.iff] using h₃
  exact numeralInstanceᵢ_congr h₃.1 (fun _ _ ↦ rfl)
    fun x hx ↦ by simpa [polyNth.defined.iff] using h₂ x (h₃.2 x hx)

/-- For a sentence the coded formula is the instance of `θ` at its code. -/
theorem qqAtNumeralsᵢ_iff_of_isSentenceᵢ (hp : IsSentenceᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g p) ↔
      FefermanDerivableAtᵢ τ.val s θⁱ (numeral p :> fun i ↦ numeral (c i)) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have h₁ : FefermanDerivableAtᵢ τ.val s ((isSentenceᵢ ℒₒᵣ).sigma.val)ⁱ ![numeral p] :=
    HP.of_models_sigma1 (v := ![p]) (by simp) (by simpa using hp)
  have ht := isTerm_elim (c := c) (t := ![vecTerm u, vecTerm g, numeral p])
    (by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hg.isSemiterm_vecTerm])
  have key (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 3 ⊕ Fin j → M)
      (h₁ : M ⊧/(v ∘ ![.inl 2]) (isSentenceᵢ ℒₒᵣ).sigma.val) :
      M ⊧/(v ∘ atIndex 0 1 2) (atNumeralsᵢ θ) ↔ M ⊧/(v ∘ (.inl 2 :> .inr)) θ := by
    have h₁ : IsSentenceᵢ ℒₒᵣ (v (.inl 2)) := by simpa using h₁
    rw [models_atIndex_iff, numeralInstanceᵢ_eq_self h₁, Matrix.comp_vecCons'']
  have e : ∀ i, (Sum.elim ![vecTerm u, vecTerm g, numeral p] (fun i ↦ numeral (c i)) ∘
      (.inl 2 :> .inr : Fin (j + 1) → Fin 3 ⊕ Fin j)) i =
        (numeral p :> fun i ↦ numeral (c i) : Fin (j + 1) → V) i := by simp [Fin.forall_fin_succ]
  rw [fefermanDerivableᵢ_qqAtNumeralsᵢ_iff]
  constructor
  · intro h
    exact at_congr (HP.of_models₂ (t := Sum.elim ![vecTerm u, vecTerm g, numeral p]
      fun i ↦ numeral (c i)) ![.inl 2] (atIndex 0 1 2) (.inl 2 :> .inr) ht hθ
      (fun M _ _ v h₁ ↦ (key M v h₁).mp) h₁ h) e
  · intro h
    exact HP.of_models₂ (t := Sum.elim ![vecTerm u, vecTerm g, numeral p]
      fun i ↦ numeral (c i)) ![.inl 2] (.inl 2 :> .inr) (atIndex 0 1 2) ht
      (hierarchy_atNumeralsᵢ hθ)
      (fun M _ _ v h₁ ↦ (key M v h₁).mpr) h₁ (at_congr h fun i ↦ (e i).symm)

private noncomputable def entryGraph (i : ℕ) : ArithmeticSemisentence 2 :=
  “x y. ∃ j, j = ↑i ∧ !polyNthDef x y j”

/-- The formula with the variables `x`, `v₀`, …, saying that `vᵢ` is the `i`-th entry of `x`. -/
private noncomputable def entriesGraph (k : ℕ) : ArithmeticSemisentence (k + 1) :=
  Matrix.conj fun i : Fin k ↦
    entryGraph i ⇜ fun l ↦ #((![i.succ, 0] : Fin 2 → Fin (k + 1)) l)

omit H hs hθ hu hg in
private lemma models_entryGraph_iff {i : ℕ} {v : Fin 2 → V} :
    V ⊧/v (entryGraph i) ↔ v 0 = polyNth (v 1) i := by simp [entryGraph, polyNth.defined.iff]

omit H hs hθ hu hg in
private lemma models_entriesGraph_iff {k : ℕ} {v : Fin (k + 1) → V} :
    V ⊧/v (entriesGraph k) ↔ ∀ i : Fin k, v i.succ = polyNth (v 0) (i : ℕ) := by
  simp [entriesGraph, Semiformula.eval_substs, models_entryGraph_iff]

omit hθ hg in
private lemma derivable_entriesGraph {k : ℕ} (hk : len u = k) :
    FefermanDerivableAtᵢ τ.val s (entriesGraph k)ⁱ
      (vecTerm u :> fun i : Fin k ↦ u.[((i : ℕ) : V)]) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have hi (i : Fin k) : ((i : ℕ) : V) < len u := by simp [hk]
  have ht : ∀ i, IsTerm ℒₒᵣ ((vecTerm u :> fun i : Fin k ↦ u.[((i : ℕ) : V)] :
      Fin (k + 1) → V) i) := by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hu.nth, hi]
  apply HP.conj ht
  intro i
  apply (ProvableAtTermsᵢ.rename_iff ht ![i.succ, 0]).mpr
  apply HP.of_models₂ (t := ![u.[((i : ℕ) : V)], vecTerm u, numeral ((i : ℕ) : V)])
    (φ₁ := “x. x = ↑(i : ℕ)”) ![0, 1, 2] ![2] ![0, 1]
    (by simp [Fin.forall_fin_succ, hu.isSemiterm_vecTerm, hu.nth (hi i)]) (by simp [entryGraph]) _
    (FefermanDerivableAtᵢ.polyNth_vecTerm H hs hu _ (hi i))
    (HP.of_models_sigma1 (v := ![((i : ℕ) : V)]) (by simp) (by simp))
  intro M _ _ v h₁ h₂
  have h₁ : v 0 = polyNth (v 1) (v 2) := by simpa [polyNth.defined.iff] using h₁
  have h₂ : v 2 = (i : ℕ) := by simpa using h₂
  simp [models_entryGraph_iff, h₁, h₂]

/-- If the formula `ψ` says of `v` and the parameters that the instance of `φ` at the numerals of
`v` satisfies `θ`, then the coded formula for the code of `φ` is the code of `ψ`. -/
theorem qqAtNumeralsᵢ_quote_iff (hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 χ) (hc : V ⊧/c χ) {k l : ℕ}
    (φ : Semisentenceᵢ ℒₒᵣ k) (hk : len u = k) {ψ : ArithmeticSemisentence l}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (f : Fin l → Fin k ⊕ Fin j)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c : Fin j → M) (v : Fin k → M),
      M ⊧/c χ → (M ⊧/(substNumeralsᵢ ⌜φ⌝ v :> c) θ ↔ M ⊧/(Sum.elim v c ∘ f) ψ)) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u g ⌜φ⌝) ↔
      FefermanDerivableAtᵢ τ.val s ψⁱ
        (Sum.elim (fun i : Fin k ↦ u.[((i : ℕ) : V)]) (fun i ↦ numeral (c i)) ∘ f) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hi (i : Fin k) : ((i : ℕ) : V) < len u := by simp [hk]
  have h₁ := derivable_entriesGraph H hs hu hk
  have h₂ : FefermanDerivableAtᵢ τ.val s (“x. x = ⌜φ⌝” : ArithmeticSemisentence 1)ⁱ
      ![numeral ⌜φ⌝] :=
    HP.of_models_sigma1 (v := ![⌜φ⌝]) (by simp) (by simp)
  let t : Fin k ⊕ Fin 3 → V :=
    Sum.elim (fun i : Fin k ↦ u.[((i : ℕ) : V)]) ![vecTerm u, vecTerm g, numeral ⌜φ⌝]
  have ht : ∀ i, IsTerm ℒₒᵣ (Sum.elim t (fun i ↦ numeral (c i)) i) := by
    apply isTerm_elim
    simp [t, Fin.forall_fin_succ, hu', hg.isSemiterm_vecTerm, hu.nth, hi]
  let e₁ : Fin (k + 1) → (Fin k ⊕ Fin 3) ⊕ Fin j := .inl (.inr 0) :> fun i ↦ .inl (.inl i)
  let e₂ : Fin k ⊕ Fin j → (Fin k ⊕ Fin 3) ⊕ Fin j := Sum.elim (fun i ↦ .inl (.inl i)) .inr
  have key (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : (Fin k ⊕ Fin 3) ⊕ Fin j → M)
      (h₁ : M ⊧/(v ∘ e₁) (entriesGraph k))
      (h₂ : M ⊧/(v ∘ ![.inl (.inr 2)]) (“x. x = ⌜φ⌝” : ArithmeticSemisentence 1))
      (h₃ : M ⊧/(v ∘ .inr) χ) :
      M ⊧/(v ∘ atIndex (.inr 0) (.inr 1) (.inr 2)) (atNumeralsᵢ θ) ↔ M ⊧/(v ∘ e₂ ∘ f) ψ := by
    have h₁ : ∀ i : Fin k, v (.inl (.inl i)) = polyNth (v (.inl (.inr 0))) (i : ℕ) := by
      simpa [e₁] using models_entriesGraph_iff.mp h₁
    have h₂ : v (.inl (.inr 2)) = ⌜φ⌝ := by simpa using h₂
    have e : Sum.elim (fun i ↦ v (.inl (.inl i))) (v ∘ .inr) ∘ f = v ∘ e₂ ∘ f := by
      funext i
      cases h : f i <;> simp [e₂, h]
    rw [models_atIndex_iff, h₂, numeralInstanceᵢ_quote, ← funext h₁, h M _ _ h₃, e]
  have h₁' := at_congr (t' := Sum.elim t (fun i ↦ numeral (c i)) ∘ e₁) h₁
    (by simp [Fin.forall_fin_succ, t, e₁])
  have e (i) : (Sum.elim t (fun i ↦ numeral (c i)) ∘ e₂ ∘ f) i =
      (Sum.elim (fun i : Fin k ↦ u.[((i : ℕ) : V)]) (fun i ↦ numeral (c i)) ∘ f) i := by
    cases h : f i <;> simp [e₂, t, h]
  rw [fefermanDerivableᵢ_qqAtNumeralsᵢ_iff]
  constructor
  · intro h
    exact at_congr (HP.of_models₄ (t := Sum.elim t fun i ↦ numeral (c i)) e₁ ![.inl (.inr 2)]
      (e₂ ∘ f) .inr (atIndex (.inr 0) (.inr 1) (.inr 2)) ht hψ
      (fun M _ _ v h₁ h₂ h₃ ↦ (key M v h₁ h₂ h₃).mp) h₁' h₂ (HP.of_models_sigma1 hχ hc) h) e
  · intro h
    exact HP.of_models₄ (t := Sum.elim t fun i ↦ numeral (c i)) e₁ ![.inl (.inr 2)]
      (atIndex (.inr 0) (.inr 1) (.inr 2)) .inr (e₂ ∘ f) ht (hierarchy_atNumeralsᵢ hθ)
      (fun M _ _ v h₁ h₂ h₃ ↦ (key M v h₁ h₂ h₃).mpr) h₁' h₂ (HP.of_models_sigma1 hχ hc)
      (at_congr h fun i ↦ (e i).symm)

omit hu hg

section

include hχ hc

/-- `qqAtNumeralsᵢ_substᵢ_iff` for the substitution of one term, when the free variables of the
coded formula are the first `m` variables. -/
lemma qqAtNumeralsᵢ_substs1ᵢ_iff
    (hθχ : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c : Fin j → M) (y z y' p q : M),
      M ⊧/c χ → IsSubstAtᵢ y z y' p q →
        (M ⊧/(numeralInstanceᵢ y z q :> c) θ ↔ M ⊧/(numeralInstanceᵢ y' z p :> c) θ))
    (ht : IsTerm ℒₒᵣ t) (hf : ∀ x ∈ termFreeVariables ℒₒᵣ t, x < m)
    (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c 0 (fvarVec m) (substs1ᵢ ℒₒᵣ t p)) ↔
      FefermanDerivableᵢ τ.val s
        (substs1ᵢ ℒₒᵣ t (qqAtNumeralsᵢ θ c ?[^#0] (fvarVec m) p)) := by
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
  rw [substᵢ_qqAtNumeralsᵢ ht₁ (by simp) hm (k := 1), e₂, termSubstVec_cons₁ (by simp),
    termSubst_bvar, nth_adjoin_zero]
  apply (qqAtNumeralsᵢ_substᵢ_iff H hs hθ hχ hc (by simp) hm' hθχ hp (by simpa using ht) _).trans
  · rw [e₁, termSubstVec_cons₁ ht.isUTerm, termSubst_eq_self ht (by simp)]
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa using hf

end

/-- `qqAtNumeralsᵢ_shiftᵢ_iff` when the free variables of the coded formula are the first `m`
variables. -/
lemma qqAtNumeralsᵢ_fvarVec_shiftᵢ_iff (hp : IsFormulaᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c 0 (fvarVec (m + 1)) (shiftᵢ ℒₒᵣ p)) ↔
      FefermanDerivableᵢ τ.val s (shiftᵢ ℒₒᵣ (qqAtNumeralsᵢ θ c 0 (fvarVec m) p)) := by
  have hm : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := isSemitermVec_fvarVec m 0
  rw [shiftᵢ_qqAtNumeralsᵢ (IsSemitermVec.nil 0) hm, termShiftVec_nil,
    ← adjoin_termShiftVec_fvarVec]
  exact qqAtNumeralsᵢ_shiftᵢ_iff H hs hθ (by simp) (by simp [hm.isUTerm])
    (by simp) hp

/-- The coded formula does not depend on free variables beyond those of `p`. -/
lemma qqAtNumeralsᵢ_fvarVec_iff {m' : V} (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
    (hp : IsSemiformulaᵢ ℒₒᵣ (len u) p) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) (hm : m ≤ m') :
    FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u (fvarVec m) p) ↔
      FefermanDerivableᵢ τ.val s (qqAtNumeralsᵢ θ c u (fvarVec m') p) := by
  have h (k : V) : IsSemitermVec ℒₒᵣ (len (fvarVec k)) 0 (fvarVec k) := by
    simpa using isSemitermVec_fvarVec k 0
  constructor
  · exact qqAtNumeralsᵢ_congr H hs hθ hu (h m) hu (h m') hp hf le_rfl le_rfl (by simp) (by simpa)
      (fun i hi ↦ FefermanDerivableᵢ.eq_refl H hs (hu.nth hi))
      fun x hx ↦ by
        rw [nth_fvarVec _ x hx, nth_fvarVec _ x (lt_of_lt_of_le hx hm)]
        exact FefermanDerivableᵢ.eq_refl H hs (by simp)
  · exact qqAtNumeralsᵢ_congr H hs hθ hu (h m') hu (h m) hp hf le_rfl le_rfl (by simpa) (by simp)
      (fun i hi ↦ FefermanDerivableᵢ.eq_refl H hs (hu.nth hi))
      fun x hx ↦ by
        rw [nth_fvarVec _ x hx, nth_fvarVec _ x (lt_of_lt_of_le hx hm)]
        exact FefermanDerivableᵢ.eq_refl H hs (by simp)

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

private lemma hierarchy_provable : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1
    (fefermanProvableᵢ (Presentation.formula T).val) :=
  hierarchy_fefermanProvableᵢ (m := 0) (Presentation.formula T).sigma_prop

private lemma models_provable_iff {c : Fin 0 → V} :
    V ⊧/(p :> c) (fefermanProvableᵢ (Presentation.formula T).val) ↔
      FefermanProvableᵢ (Presentation.formula T).val p := by
  rw [Matrix.empty_eq c]
  exact models_fefermanProvableᵢ_iff

private lemma isHeytingTheoryᵢ_provable [𝗛𝗔 ⪯ T] :
    IsHeytingTheoryᵢ (V := V) (FefermanProvableᵢ (Presentation.formula T).val) :=
  FefermanProvableᵢ.isHeytingTheoryᵢ fefermanProvableᵢ_of_provable_heyting

private lemma models_provable_subst_iff [𝗛𝗔 ⪯ T] {c : Fin 0 → V} {y z y' : V}
    (h : IsSubstAtᵢ y z y' p q) :
    V ⊧/(numeralInstanceᵢ y z q :> c) (fefermanProvableᵢ (Presentation.formula T).val) ↔
      V ⊧/(numeralInstanceᵢ y' z p :> c) (fefermanProvableᵢ (Presentation.formula T).val) := by
  rw [models_provable_iff, models_provable_iff, ← fefermanDerivableᵢ_empty_iff,
    ← fefermanDerivableᵢ_empty_iff]
  exact (FefermanDerivableᵢ.isDerivabilityᵢ _ (p + q)).numeralInstanceᵢ_iff_of_isSubstAtᵢ
    (fun hs _ ↦ FefermanDerivableᵢ.isHeytingTheoryᵢ fefermanProvableᵢ_of_provable_heyting hs)
    (by simp) (by simp) ((depthᵢ_le_self p).trans le_self_add) h

section

variable [𝗛𝗔 ⪯ T] (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
  (hs : IsFormulaSetᵢ ℒₒᵣ s) (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
  (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)

include H hs hu hg

omit [𝗛𝗔 ⪯ T] in
/-- Provability with parameters is closed under derivability in `T`. -/
theorem qqProvableAtᵢ_of_derivable
    (h : FefermanDerivableᵢ (Presentation.formula T).val t p)
    (ht : ∀ q ∈ t, FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g q)) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) := by
  apply qqAtNumeralsᵢ_of_derivable H hs hierarchy_provable (χ := ⊤) (by simp) (by simp) hu hg
    (δ := (fefermanDerivableᵢ (Presentation.formula T)).val) (by simp) _
    ((models_fefermanDerivableᵢ_iff _).mpr h) ht
  intro M _ _ c y z t p _ h ht
  replace h := (models_fefermanDerivableᵢ_iff _).mp h
  simp only [models_provable_iff] at ht ⊢
  simp only [← fefermanDerivableᵢ_empty_iff] at ht ⊢
  exact (FefermanDerivableᵢ.isDerivabilityᵢ _ (t + p)).numeralInstanceᵢ_of_derivable (by simp)
    (by simp) (fun x hx ↦ (depthᵢ_le_self x).trans <| (lt_of_mem hx).le.trans le_self_add)
    ((depthᵢ_le_self p).trans le_add_self) h ht

/-- An atomic formula, at the terms `u` and `g`, implies that it is provable in `T`. -/
theorem qqProvableAtᵢ_of_rel {k R v : V} (hp : IsSemiformulaᵢ ℒₒᵣ (len u) (^rel k R v))
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (^rel k R v), x < len g)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (^rel k R v)))) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (^rel k R v)) :=
  qqAtNumeralsᵢ_of_rel H hs hierarchy_provable (χ := ⊤) (by simp) (by simp) hu hg
    (fun _ _ _ _ _ _ _ _ h ↦ models_provable_iff.mpr <|
      isHeytingTheoryᵢ_provable.numeralInstanceᵢ_of_isTrueAtomᵢ h) hp hf h

/-- Substituting the terms `w` into `p` agrees, up to derivability over `𝗛𝗔`, with substituting the
terms `w` into the coded formula. -/
theorem qqProvableAtᵢ_substᵢ_iff (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n (len u) w)
    (hf : ∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (substᵢ ℒₒᵣ w p)) ↔
      FefermanDerivableᵢ τ.val s
        (qqProvableAtᵢ T (termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w)) g p) :=
  qqAtNumeralsᵢ_substᵢ_iff H hs hierarchy_provable (χ := ⊤) (by simp) (by simp) hu hg
    (fun _ _ _ _ _ _ _ _ _ _ h ↦ models_provable_subst_iff h) hp hw hf

omit [𝗛𝗔 ⪯ T] in
/-- Renaming the free variables of `p`, or substituting numerals for them, agrees, up to
derivability over `𝗛𝗔`, with doing so in the coded formula. -/
theorem qqProvableAtᵢ_fvSubstᵢ_iff {f : V} (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hf : IsSemitermVec ℒₒᵣ (len f) 0 f) (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f)
    (hfv : ∀ x < len f, (∃ i < len g, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g (fvSubstᵢ ℒₒᵣ f p)) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u (termFvSubstVec ℒₒᵣ (len f) g f) p) :=
  qqAtNumeralsᵢ_fvSubstᵢ_iff H hs hierarchy_provable hu hg hp hf hfp hfv

omit [𝗛𝗔 ⪯ T] in
/-- The coded formula for a shifted formula. -/
theorem qqProvableAtᵢ_shiftᵢ_iff {x : V} (hx : IsTerm ℒₒᵣ x) (hp : IsSemiformulaᵢ ℒₒᵣ n p) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u (x ∷ g) (shiftᵢ ℒₒᵣ p)) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) :=
  qqAtNumeralsᵢ_shiftᵢ_iff H hs hierarchy_provable hu hg hx hp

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
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u' g' p) :=
  qqAtNumeralsᵢ_congr H hs hierarchy_provable hu hg hu₁ hg₁ hp hf hn hn' hm hm' hnu hmg h

omit [𝗛𝗔 ⪯ T] in
/-- For a sentence the coded formula is the provability formula at its code. -/
theorem qqProvableAtᵢ_iff_of_isSentenceᵢ (hp : IsSentenceᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g p) ↔
      FefermanDerivableᵢ τ.val s
        (substNumeralᵢ ⌜(fefermanProvableᵢ (Presentation.formula T).val)ⁱ⌝ p) := by
  apply (qqAtNumeralsᵢ_iff_of_isSentenceᵢ H hs hierarchy_provable hu hg hp).trans
  rw [Matrix.empty_eq fun i ↦ numeral (![] i)]
  rfl

omit [𝗛𝗔 ⪯ T] in
/-- For the code of a standard formula the coded formula is the code of `□_T φ`. -/
theorem qqProvableAtᵢ_quote_iff {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) (hk : len u = k) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u g ⌜φ⌝) ↔
      FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u ⌜T.standardProvabilityAt φ⌝) := by
  have e : matrixToVec (fun i : Fin k ↦ u.[((i : ℕ) : V)]) = u := by
    apply nth_ext' (k : V) (by simp) hk
    intro i hi
    obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
    simp
  apply (qqAtNumeralsᵢ_quote_iff H hs hierarchy_provable hu hg (χ := ⊤) (by simp) (by simp) φ hk
    (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop φ) .inl _).trans
  · conv_rhs => rw [← e]
    rfl
  · intro M _ _ c v _
    rw [models_provable_iff, Sum.elim_comp_inl]
    simp [FefermanProvableAtᵢ, ProvableAtᵢ]

omit hu hg

/-- `qqProvableAtᵢ_substᵢ_iff` for the substitution of one term, when the free variables of the
coded formula are the first `m` variables. -/
lemma qqProvableAtᵢ_substs1ᵢ_iff (ht : IsTerm ℒₒᵣ t)
    (hf : ∀ x ∈ termFreeVariables ℒₒᵣ t, x < m) (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T 0 (fvarVec m) (substs1ᵢ ℒₒᵣ t p)) ↔
      FefermanDerivableᵢ τ.val s
        (substs1ᵢ ℒₒᵣ t (qqProvableAtᵢ T ?[^#0] (fvarVec m) p)) :=
  qqAtNumeralsᵢ_substs1ᵢ_iff H hs hierarchy_provable (χ := ⊤) (by simp) (by simp)
    (fun _ _ _ _ _ _ _ _ _ _ h ↦ models_provable_subst_iff h) ht hf hp

omit [𝗛𝗔 ⪯ T] in
/-- `qqProvableAtᵢ_shiftᵢ_iff` when the free variables of the coded formula are the first `m`
variables. -/
lemma qqProvableAtᵢ_fvarVec_shiftᵢ_iff (hp : IsFormulaᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T 0 (fvarVec (m + 1)) (shiftᵢ ℒₒᵣ p)) ↔
      FefermanDerivableᵢ τ.val s (shiftᵢ ℒₒᵣ (qqProvableAtᵢ T 0 (fvarVec m) p)) :=
  qqAtNumeralsᵢ_fvarVec_shiftᵢ_iff H hs hierarchy_provable hp

omit [𝗛𝗔 ⪯ T] in
/-- The coded formula does not depend on free variables beyond those of `p`. -/
lemma qqProvableAtᵢ_fvarVec_iff {m' : V} (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
    (hp : IsSemiformulaᵢ ℒₒᵣ (len u) p) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) (hm : m ≤ m') :
    FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u (fvarVec m) p) ↔
      FefermanDerivableᵢ τ.val s (qqProvableAtᵢ T u (fvarVec m') p) :=
  qqAtNumeralsᵢ_fvarVec_iff H hs hierarchy_provable hu hp hf hm

end

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
