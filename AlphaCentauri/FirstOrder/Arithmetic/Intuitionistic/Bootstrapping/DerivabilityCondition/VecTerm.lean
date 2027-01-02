module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DerivabilityCondition.NumeralInstance

/-!
# Terms for lists of terms

Inside a model of `𝗜𝚺₁`, a coded vector of terms `u`, possibly of nonstandard length, is turned into
one coded term whose value is the code of the list of the values of the entries of `u`. The
equations between these values and the values of instances of coded terms are derivable over `𝗛𝗔` in
the sense of the model.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Terms for lists -/

section

variable {n m t u w : V}

/-- The coded term for `polyCons`. -/
noncomputable def qqPolyCons (t u : V) : V := (t ^+ u) ^* (t ^+ u) ^+ t ^+ numeral 1

noncomputable def qqPolyConsDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y t u. ∃ a, !qqAddGraph a t u ∧ ∃ b, !qqMulGraph b a a ∧ ∃ c, !qqAddGraph c b t ∧
    ∃ n, !numeralGraph n 1 ∧ !qqAddGraph y c n”

instance qqPolyCons.defined : 𝚺ᴬ₁-Function₂[V] qqPolyCons via qqPolyConsDef := .mk fun v ↦ by
  simp [qqPolyConsDef, qqPolyCons]

@[simp, grind =]
lemma isSemiterm_qqPolyCons :
    IsSemiterm ℒₒᵣ n (qqPolyCons t u) ↔ IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by
  simp [qqPolyCons]
  tauto

private lemma isUTerm_add_iff : IsUTerm ℒₒᵣ (t ^+ u) ↔ IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u := by
  simp [qqAdd]

private lemma isUTerm_mul_iff : IsUTerm ℒₒᵣ (t ^* u) ↔ IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u := by
  simp [qqMul]

@[simp]
lemma termSubst_qqPolyCons (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    termSubst ℒₒᵣ w (qqPolyCons t u) = qqPolyCons (termSubst ℒₒᵣ w t) (termSubst ℒₒᵣ w u) := by
  have h : IsUTerm ℒₒᵣ (numeral (1 : V)) := (numeral_semiterm 0 1).isUTerm
  rw [qqPolyCons, termSubst_qqAdd, termSubst_qqAdd, termSubst_qqMul, termSubst_qqAdd,
    numeral_substs hw, qqPolyCons] <;>
    simp only [isUTerm_add_iff, isUTerm_mul_iff, ht, hu, h, and_self]

lemma termShift_qqAdd (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termShift ℒₒᵣ (t ^+ u) = termShift ℒₒᵣ t ^+ termShift ℒₒᵣ u := by simp [qqAdd, ht, hu]

lemma termShift_qqMul (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termShift ℒₒᵣ (t ^* u) = termShift ℒₒᵣ t ^* termShift ℒₒᵣ u := by simp [qqMul, ht, hu]

@[simp]
lemma termShift_qqPolyCons (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termShift ℒₒᵣ (qqPolyCons t u) = qqPolyCons (termShift ℒₒᵣ t) (termShift ℒₒᵣ u) := by
  have h : IsUTerm ℒₒᵣ (numeral (1 : V)) := (numeral_semiterm 0 1).isUTerm
  rw [qqPolyCons, termShift_qqAdd, termShift_qqAdd, termShift_qqMul, termShift_qqAdd,
    numeral_shift, qqPolyCons] <;>
    simp only [isUTerm_add_iff, isUTerm_mul_iff, ht, hu, h, and_self]

lemma termFvSubst_qqPolyCons (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    termFvSubst ℒₒᵣ w (qqPolyCons t u) =
      qqPolyCons (termFvSubst ℒₒᵣ w t) (termFvSubst ℒₒᵣ w u) := by
  have h : IsUTerm ℒₒᵣ (numeral (1 : V)) := (numeral_semiterm 0 1).isUTerm
  rw [qqPolyCons, termFvSubst_qqAdd, termFvSubst_qqAdd, termFvSubst_qqMul, termFvSubst_qqAdd,
    termFvSubst_numeral, qqPolyCons] <;>
    simp only [isUTerm_add_iff, isUTerm_mul_iff, ht, hu, h, and_self]

lemma mem_termFreeVariables_qqPolyCons {x : V} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    x ∈ termFreeVariables ℒₒᵣ (qqPolyCons t u) ↔
      x ∈ termFreeVariables ℒₒᵣ t ∨ x ∈ termFreeVariables ℒₒᵣ u := by
  have h : IsUTerm ℒₒᵣ (numeral (1 : V)) := (numeral_semiterm 0 1).isUTerm
  rw [qqPolyCons, mem_termFreeVariables_qqAdd, mem_termFreeVariables_qqAdd,
    mem_termFreeVariables_qqMul, mem_termFreeVariables_qqAdd,
    (Language.IsClosedSemiterm.numeral 0 (1 : V)).termFreeVariables_eq]
  · simp
    tauto
  all_goals simp only [isUTerm_add_iff, isUTerm_mul_iff, ht, hu, h, and_self]

end

namespace VecTerm

noncomputable def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma “y. !numeralGraph y 0”
  adjoin := .mkSigma “y t u ih. !qqPolyConsDef y t ih”

noncomputable def construction : VecRec.Construction V blueprint where
  nil _ := numeral 0
  adjoin _ t _ ih := qqPolyCons t ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint, qqPolyCons.defined.iff]

end VecTerm

section

variable {k m n t u w : V}

/-- The coded term whose value is the code of the list of the values of the terms in the vector
`u`. -/
noncomputable def vecTerm (u : V) : V := VecTerm.construction.result ![] u

noncomputable def vecTermDef : 𝚺ᴬ₁.Semisentence 2 := VecTerm.blueprint.resultDef

instance vecTerm.defined : 𝚺ᴬ₁-Function₁[V] vecTerm via vecTermDef :=
  VecTerm.construction.result_defined

instance vecTerm.definable : 𝚺ᴬ₁-Function₁[V] vecTerm := vecTerm.defined.to_definable

instance vecTerm.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] vecTerm :=
  vecTerm.definable.of_sigmaOne

@[simp, grind =]
lemma vecTerm_nil : vecTerm (0 : V) = numeral 0 := by simp [vecTerm, VecTerm.construction]

@[simp, grind =]
lemma vecTerm_adjoin (t u : V) : vecTerm (t ∷ u) = qqPolyCons t (vecTerm u) := by
  simp [vecTerm, VecTerm.construction]

@[simp, grind .]
lemma IsSemitermVec.isSemiterm_vecTerm (hu : IsSemitermVec ℒₒᵣ k n u) :
    IsSemiterm ℒₒᵣ n (vecTerm u) := by
  induction u using adjoin_ISigma1.pi1_succ_induction generalizing k with
  | hP => definability
  | nil => simp only [vecTerm_nil]; exact numeral_semiterm n 0
  | adjoin t u ih =>
    obtain rfl : len u + 1 = k := by simpa using hu.lh
    have h : IsSemiterm ℒₒᵣ n t ∧ IsSemitermVec ℒₒᵣ (len u) n u := by simpa using hu
    simp [h.1, ih h.2]

lemma termSubst_vecTerm (hw : IsSemitermVec ℒₒᵣ n m w) (hu : IsSemitermVec ℒₒᵣ k n u) :
    termSubst ℒₒᵣ w (vecTerm u) = vecTerm (termSubstVec ℒₒᵣ k w u) := by
  induction u using adjoin_ISigma1.pi1_succ_induction generalizing k with
  | hP => definability
  | nil =>
    obtain rfl : 0 = k := by simpa using hu.lh
    rw [vecTerm_nil, numeral_substs hw, termSubstVec_nil, vecTerm_nil]
  | adjoin t u ih =>
    obtain rfl : len u + 1 = k := by simpa using hu.lh
    have h : IsSemiterm ℒₒᵣ n t ∧ IsSemitermVec ℒₒᵣ (len u) n u := by simpa using hu
    rw [vecTerm_adjoin, termSubst_qqPolyCons h.1.isUTerm h.2.isSemiterm_vecTerm.isUTerm hw, ih h.2,
      termSubstVec_cons h.1.isUTerm h.2.isUTerm, vecTerm_adjoin]

lemma termShift_vecTerm (hu : IsSemitermVec ℒₒᵣ k n u) :
    termShift ℒₒᵣ (vecTerm u) = vecTerm (termShiftVec ℒₒᵣ k u) := by
  induction u using adjoin_ISigma1.pi1_succ_induction generalizing k with
  | hP => definability
  | nil =>
    obtain rfl : 0 = k := by simpa using hu.lh
    rw [vecTerm_nil, numeral_shift, termShiftVec_nil, vecTerm_nil]
  | adjoin t u ih =>
    obtain rfl : len u + 1 = k := by simpa using hu.lh
    have h : IsSemiterm ℒₒᵣ n t ∧ IsSemitermVec ℒₒᵣ (len u) n u := by simpa using hu
    rw [vecTerm_adjoin, termShift_qqPolyCons h.1.isUTerm h.2.isSemiterm_vecTerm.isUTerm, ih h.2,
      termShiftVec_cons h.1.isUTerm h.2.isUTerm, vecTerm_adjoin]

lemma termFvSubst_vecTerm (hu : IsSemitermVec ℒₒᵣ k n u) :
    termFvSubst ℒₒᵣ w (vecTerm u) = vecTerm (termFvSubstVec ℒₒᵣ k w u) := by
  induction u using adjoin_ISigma1.pi1_succ_induction generalizing k with
  | hP => definability
  | nil =>
    obtain rfl : 0 = k := by simpa using hu.lh
    rw [vecTerm_nil, termFvSubst_numeral, termFvSubstVec_nil, vecTerm_nil]
  | adjoin t u ih =>
    obtain rfl : len u + 1 = k := by simpa using hu.lh
    have h : IsSemiterm ℒₒᵣ n t ∧ IsSemitermVec ℒₒᵣ (len u) n u := by simpa using hu
    rw [vecTerm_adjoin, termFvSubst_qqPolyCons h.1.isUTerm h.2.isSemiterm_vecTerm.isUTerm, ih h.2,
      termFvSubstVec_cons h.1.isUTerm h.2.isUTerm, vecTerm_adjoin]

lemma mem_termFreeVariables_vecTerm_iff {x : V} (hu : IsSemitermVec ℒₒᵣ k n u) :
    x ∈ termFreeVariables ℒₒᵣ (vecTerm u) ↔ ∃ i < k, x ∈ termFreeVariables ℒₒᵣ u.[i] := by
  induction u using adjoin_ISigma1.pi1_succ_induction generalizing k with
  | hP => definability
  | nil =>
    obtain rfl : 0 = k := by simpa using hu.lh
    rw [vecTerm_nil, (Language.IsClosedSemiterm.numeral 0 0).termFreeVariables_eq]
    simp
  | adjoin t u ih =>
    obtain rfl : len u + 1 = k := by simpa using hu.lh
    have h : IsSemiterm ℒₒᵣ n t ∧ IsSemitermVec ℒₒᵣ (len u) n u := by simpa using hu
    rw [vecTerm_adjoin, mem_termFreeVariables_qqPolyCons h.1.isUTerm h.2.isSemiterm_vecTerm.isUTerm,
      ih h.2]
    constructor
    · rintro (hx | ⟨i, hi, hx⟩)
      · exact ⟨0, by simp, by simpa using hx⟩
      · exact ⟨i + 1, by simpa using hi, by simpa using hx⟩
    · rintro ⟨i, hi, hx⟩
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · exact .inl (by simpa using hx)
      · exact .inr ⟨i, by simpa using hi, by simpa using hx⟩

end

/-! ### Derivability about the terms -/

section

variable {n m s t u g w p : V} {τ : 𝚺ᴬ₁.Semisentence 1}

private lemma definable_fefermanDerivableAtᵢ {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) {f : V → Fin k → V}
    (hf : 𝚺ᴬ₁-Function₁ fun x ↦ matrixToVec (f x)) :
    𝚺ᴬ₁-Predicate fun x ↦ FefermanDerivableAtᵢ τ.val s φ (f x) := by
  unfold FefermanDerivableAtᵢ ProvableAtTermsᵢ
  definability

variable (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

namespace FefermanDerivableAtᵢ

/-- A bounded universal quantification with a bound in the model. -/
lemma ballGraph {k : ℕ} {φ : ArithmeticSemisentence (k + 1)} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    (hs : IsFormulaSetᵢ ℒₒᵣ s) {t : Fin k → V} (ht : ∀ i, IsTerm ℒₒᵣ (t i))
    (h : ∀ i < n, FefermanDerivableAtᵢ τ.val s φⁱ (numeral i :> t)) :
    FefermanDerivableAtᵢ τ.val s (Bootstrapping.ballGraph φ)ⁱ (numeral n :> t) := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  suffices ∀ m, m ≤ n →
      FefermanDerivableAtᵢ τ.val s (Bootstrapping.ballGraph φ)ⁱ (numeral m :> t) from this n le_rfl
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP =>
    have h : 𝚺ᴬ₁-Predicate fun m ↦
        FefermanDerivableAtᵢ τ.val s (Bootstrapping.ballGraph φ)ⁱ (numeral m :> t) := by
      apply definable_fefermanDerivableAtᵢ
      change 𝚺ᴬ₁-Function₁ fun m ↦ numeral m ∷ matrixToVec t
      definability
    definability
  | zero =>
    intro _
    apply HP.of_models₁ (t := numeral 0 :> t) (φ := “x. x = 0”) ![0] id
      (by simp [Fin.forall_fin_succ, ht]) (hierarchy_ballGraph hφ)
    · intro M _ _ v h
      have h : v 0 = 0 := by simpa using h
      simp [h]
    · exact HP.of_models_sigma1 (v := ![0]) (by simp) (by simp)
  | succ m ih =>
    intro hm
    apply HP.of_models₃ (t := numeral (m + 1) :> numeral m :> t) (φ₂ := “x y. x = y + 1”)
      Fin.succ Fin.succ (0 :> fun i ↦ i.succ.succ) ![0, 1]
      (by simp [Fin.forall_fin_succ, ht]) (hierarchy_ballGraph hφ) _
      (ih (le_trans le_self_add hm)) (h m (by simpa using lt_iff_succ_le.mpr hm))
      (HP.of_models_sigma1 (v := ![m + 1, m]) (by simp) (by simp))
    intro M _ _ v h₁ h₂ h₃
    have h₃ : v 0 = v 1 + 1 := by simpa using h₃
    rw [eval_ballGraph] at h₁ ⊢
    intro x hx
    have hx : x ≤ v 1 := by simpa [h₃, lt_succ_iff_le] using hx
    rcases eq_or_lt_of_le hx with rfl | hx
    · have e : (v 1 :> fun j : Fin k ↦ (v ∘ (0 :> fun i ↦ i.succ.succ)) j.succ) = v ∘ Fin.succ := by
        funext i
        cases i using Fin.cases <;> rfl
      rwa [e]
    · simpa [Function.comp_def] using h₁ x hx

omit H in
private lemma quote_polyCons :
    (⌜(“w x y. w = (x + y) * (x + y) + x + 1” : ArithmeticSemisentence 3)ⁱ⌝ : V) =
      ^#0 ^= qqPolyCons ^#1 ^#2 := by
  rw [Semiformula.Operator.eq_def, Semiformula.toIntuitionistic_rel, Sentenceᵢ.quote_rel]
  simp only [qqEQ, qqPolyCons, Nat.cast_ofNat, qqRel_inj, true_and]
  simp [Matrix.vecHead, Matrix.vecTail]
  rfl

lemma qqPolyCons (hs : IsFormulaSetᵢ ℒₒᵣ s) (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) :
    FefermanDerivableAtᵢ τ.val s
      (“w x y. w = (x + y) * (x + y) + x + 1” : ArithmeticSemisentence 3)ⁱ
      ![Bootstrapping.qqPolyCons t u, t, u] := by
  have hv : IsSemitermVec ℒₒᵣ ((3 : ℕ) : V) 0 (matrixToVec ![Bootstrapping.qqPolyCons t u, t, u]) :=
    IsSemitermVec.matrixToVec (by simp [Fin.forall_fin_succ, ht, hu])
  have h₁ : IsUTerm ℒₒᵣ (numeral (1 : V)) := (numeral_semiterm 0 1).isUTerm
  rw [FefermanDerivableAtᵢ, ProvableAtTermsᵢ, quote_polyCons, substᵢ_qqEQ (by simp)
    (by simpa [Bootstrapping.qqPolyCons, qqAdd, qqMul] using h₁),
    termSubst_qqPolyCons (by simp) (by simp) hv]
  simpa [Matrix.vecHead, Matrix.vecTail] using
    FefermanDerivableᵢ.eq_refl H hs (isSemiterm_qqPolyCons.mpr ⟨ht, hu⟩)

/-- The entries of the value of `vecTerm u` are the values of the entries of `u`. -/
lemma polyNth_vecTerm (hs : IsFormulaSetᵢ ℒₒᵣ s) (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) :
    ∀ i < len u, FefermanDerivableAtᵢ τ.val s polyNthDef.valⁱ
      ![u.[i], vecTerm u, numeral i] := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  induction u using adjoin_ISigma1.sigma1_succ_induction with
  | hP =>
    change 𝚺ᴬ₁-Predicate fun u ↦ IsSemitermVec ℒₒᵣ (len u) 0 u → ∀ i < len u,
      FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ (u.[i] ∷ vecTerm u ∷ numeral i ∷ 0) _)
    definability
  | nil => simp
  | adjoin t u ih =>
    obtain ⟨ht, hu⟩ : IsTerm ℒₒᵣ t ∧ IsSemitermVec ℒₒᵣ (len u) 0 u := by simpa using hu
    have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [nth_adjoin_zero, vecTerm_adjoin]
      apply HP.of_models₂ (t := ![Bootstrapping.qqPolyCons t (vecTerm u), t, vecTerm u, numeral 0])
        (φ₁ := “x. x = 0”) ![0, 1, 2] ![3] ![1, 0, 3]
        (by simp [Fin.forall_fin_succ, ht, hu']) (by simp) _
        (FefermanDerivableAtᵢ.qqPolyCons H hs ht hu')
        (HP.of_models_sigma1 (v := ![0]) (by simp) (by simp))
      intro M _ _ v h₁ h₂
      have h₁ : v 0 = Bootstrapping.polyCons (v 1) (v 2) := by
        simpa [Bootstrapping.polyCons] using h₁
      have h₂ : v 3 = 0 := by simpa using h₂
      simp [polyNth.defined.iff, h₁, h₂]
    · have hi : i < len u := by simpa using hi
      have hi' : IsTerm ℒₒᵣ u.[i] := hu.nth hi
      rw [nth_adjoin_succ, vecTerm_adjoin]
      apply HP.of_models₃
        (t := ![Bootstrapping.qqPolyCons t (vecTerm u), t, vecTerm u, numeral (i + 1), numeral i,
          u.[i]])
        (φ₁ := “x y. x = y + 1”) ![0, 1, 2] ![3, 4] ![5, 0, 3] ![5, 2, 4]
        (by simp [Fin.forall_fin_succ, ht, hu', hi']) (by simp) _
        (FefermanDerivableAtᵢ.qqPolyCons H hs ht hu')
        (HP.of_models_sigma1 (v := ![i + 1, i]) (by simp) (by simp)) (ih hu i hi)
      intro M _ _ v h₁ h₂ h₃
      have h₁ : v 0 = Bootstrapping.polyCons (v 1) (v 2) := by
        simpa [Bootstrapping.polyCons] using h₁
      have h₂ : v 3 = v 4 + 1 := by simpa using h₂
      have h₃ : v 5 = polyNth (v 2) (v 4) := by simpa [polyNth.defined.iff] using h₃
      simp [polyNth.defined.iff, h₁, h₂, h₃]

/-- The value of an instance of a coded term `t` is the value of `t` at the values of the terms
substituted. -/
lemma termValueAt_vecTerm (hs : IsFormulaSetᵢ ℒₒᵣ s) (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
    (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (ht : IsSemiterm ℒₒᵣ (len u) t)
    (hf : ∀ x ∈ termFreeVariables ℒₒᵣ t, x < len g) :
    FefermanDerivableAtᵢ τ.val s termValueAtDef.valⁱ
      ![termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t), vecTerm u, vecTerm g, numeral t] := by
  have HP := FefermanDerivableᵢ.isHeytingTheoryᵢ H hs
  have hu' : IsTerm ℒₒᵣ (vecTerm u) := hu.isSemiterm_vecTerm
  have hg' : IsTerm ℒₒᵣ (vecTerm g) := hg.isSemiterm_vecTerm
  have hi {t : V} (ht : IsSemiterm ℒₒᵣ (len u) t) :
      IsTerm ℒₒᵣ (termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t)) :=
    hu.termSubst <| ht.termFvSubst <| hg.weaken (by simp)
  have hnum (a : V) : FefermanDerivableAtᵢ τ.val s termValueAtDef.valⁱ
      ![termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g (numeral a)), vecTerm u, vecTerm g,
        numeral (numeral a)] := by
    rw [termFvSubst_numeral, numeral_substs hu]
    apply HP.of_models₁ (t := ![numeral a, vecTerm u, vecTerm g, numeral (numeral a)])
      (φ := “q a. !numeralGraph q a”) ![3, 0] ![0, 1, 2, 3]
      (by simp [Fin.forall_fin_succ, hu', hg']) (by simp) _
      (HP.of_models_sigma1 (v := ![numeral a, a]) (by simp) (by simp))
    intro M _ _ v h
    have h : v 3 = numeral (v 0) := by simpa using h
    simp [termValueAt.defined.iff, h]
  induction ht using isSemiterm_arithmetic_induction with
  | definable =>
    change 𝚺ᴬ₁-Predicate fun t ↦ IsSemiterm ℒₒᵣ (len u) t →
      (∀ x ∈ termFreeVariables ℒₒᵣ t, x < len g) →
      FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ
        (termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t) ∷ vecTerm u ∷ vecTerm g ∷ numeral t ∷ 0) _)
    definability
  | bvar i hi =>
    have hi' : IsTerm ℒₒᵣ u.[i] := hu.nth hi
    rw [termFvSubst_bvar, termSubst_bvar]
    apply HP.of_models₂ (t := ![u.[i], vecTerm u, vecTerm g, numeral ^#i, numeral i])
      (φ₁ := “q i. !qqBvarDef q i”) ![0, 1, 4] ![3, 4] ![0, 1, 2, 3]
      (by simp [Fin.forall_fin_succ, hu', hg', hi']) (by simp) _ (polyNth_vecTerm H hs hu i hi)
      (HP.of_models_sigma1 (v := ![^#i, i]) (by simp) (by simp))
    intro M _ _ v h₁ h₂
    have h₁ : v 0 = polyNth (v 1) (v 4) := by simpa [polyNth.defined.iff] using h₁
    have h₂ : v 3 = ^#(v 4) := by simpa using h₂
    simp [termValueAt.defined.iff, h₁, h₂]
  | fvar x =>
    have hx : x < len g := hf x (by simp)
    have hx' : IsTerm ℒₒᵣ g.[x] := hg.nth hx
    have e : termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g ^&x) = g.[x] := by
      rw [termFvSubst_fvar, ite_eq_left hx]
      exact termSubst_eq_self hx' (by simp)
    rw [e]
    apply HP.of_models₂ (t := ![g.[x], vecTerm u, vecTerm g, numeral ^&x, numeral x])
      (φ₁ := “q i. !qqFvarDef q i”) ![0, 2, 4] ![3, 4] ![0, 1, 2, 3]
      (by simp [Fin.forall_fin_succ, hu', hg', hx']) (by simp) _ (polyNth_vecTerm H hs hg x hx)
      (HP.of_models_sigma1 (v := ![^&x, x]) (by simp) (by simp))
    intro M _ _ v h₁ h₂
    have h₁ : v 0 = polyNth (v 2) (v 4) := by simpa [polyNth.defined.iff] using h₁
    have h₂ : v 3 = ^&(v 4) := by simpa using h₂
    simp [termValueAt.defined.iff, h₁, h₂]
  | zero => exact hnum 0
  | one => exact hnum 1
  | add t r ht hr iht ihr =>
    have hfv : (∀ x ∈ termFreeVariables ℒₒᵣ t, x < len g) ∧
        ∀ x ∈ termFreeVariables ℒₒᵣ r, x < len g := by
      simpa [mem_termFreeVariables_qqAdd ht.isUTerm hr.isUTerm, or_imp, forall_and] using hf
    rw [termFvSubst_qqAdd ht.isUTerm hr.isUTerm, termSubst_qqAdd
      (ht.termFvSubst (hg.weaken (by simp))).isUTerm (hr.termFvSubst (hg.weaken (by simp))).isUTerm]
    have h₁ := hi ht
    have h₂ := hi hr
    have h := FefermanDerivableᵢ.eq_refl H hs
      (t := termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t) ^+ termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r))
      (by simp [h₁, h₂])
    apply HP.of_models₄
      (t := ![termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t) ^+ termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r),
        vecTerm u, vecTerm g, numeral (t ^+ r), termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t),
        termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r), numeral t, numeral r])
      (φ₂ := “c t r. !qqAddGraph c t r ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma r”)
      ![4, 1, 2, 6] ![5, 1, 2, 7] ![0, 1, 2, 3] ![3, 6, 7] ![0, 4, 5]
      (by simp [Fin.forall_fin_succ, h₁, h₂, hu', hg']) (by simp) _
      (iht hfv.1) (ihr hfv.2)
      (HP.of_models_sigma1 (v := ![t ^+ r, t, r]) (by simp)
        (by simp [ht.isUTerm, hr.isUTerm])) (provableAtTermsᵢ_add_iff.mpr h)
    intro M _ _ v h₁ h₂ h₃ h₄
    have h₁ : v 4 = termValueAt (v 1) (v 2) (v 6) := by simpa [termValueAt.defined.iff] using h₁
    have h₂ : v 5 = termValueAt (v 1) (v 2) (v 7) := by simpa [termValueAt.defined.iff] using h₂
    have h₃ : v 3 = v 6 ^+ v 7 ∧ IsUTerm ℒₒᵣ (v 6) ∧ IsUTerm ℒₒᵣ (v 7) := by simpa using h₃
    have h₄ : v 0 = v 4 + v 5 := by simpa using h₄
    simp [termValueAt.defined.iff, h₁, h₂, h₃, h₄]
  | mul t r ht hr iht ihr =>
    have hfv : (∀ x ∈ termFreeVariables ℒₒᵣ t, x < len g) ∧
        ∀ x ∈ termFreeVariables ℒₒᵣ r, x < len g := by
      simpa [mem_termFreeVariables_qqMul ht.isUTerm hr.isUTerm, or_imp, forall_and] using hf
    rw [termFvSubst_qqMul ht.isUTerm hr.isUTerm, termSubst_qqMul
      (ht.termFvSubst (hg.weaken (by simp))).isUTerm (hr.termFvSubst (hg.weaken (by simp))).isUTerm]
    have h₁ := hi ht
    have h₂ := hi hr
    have h := FefermanDerivableᵢ.eq_refl H hs
      (t := termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t) ^* termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r))
      (by simp [h₁, h₂])
    apply HP.of_models₄
      (t := ![termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t) ^* termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r),
        vecTerm u, vecTerm g, numeral (t ^* r), termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g t),
        termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ g r), numeral t, numeral r])
      (φ₂ := “c t r. !qqMulGraph c t r ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma r”)
      ![4, 1, 2, 6] ![5, 1, 2, 7] ![0, 1, 2, 3] ![3, 6, 7] ![0, 4, 5]
      (by simp [Fin.forall_fin_succ, h₁, h₂, hu', hg']) (by simp) _
      (iht hfv.1) (ihr hfv.2)
      (HP.of_models_sigma1 (v := ![t ^* r, t, r]) (by simp)
        (by simp [ht.isUTerm, hr.isUTerm])) (provableAtTermsᵢ_mul_iff.mpr h)
    intro M _ _ v h₁ h₂ h₃ h₄
    have h₁ : v 4 = termValueAt (v 1) (v 2) (v 6) := by simpa [termValueAt.defined.iff] using h₁
    have h₂ : v 5 = termValueAt (v 1) (v 2) (v 7) := by simpa [termValueAt.defined.iff] using h₂
    have h₃ : v 3 = v 6 ^* v 7 ∧ IsUTerm ℒₒᵣ (v 6) ∧ IsUTerm ℒₒᵣ (v 7) := by simpa using h₃
    have h₄ : v 0 = v 4 * v 5 := by simpa using h₄
    simp [termValueAt.defined.iff, h₁, h₂, h₃, h₄]

end FefermanDerivableAtᵢ

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
