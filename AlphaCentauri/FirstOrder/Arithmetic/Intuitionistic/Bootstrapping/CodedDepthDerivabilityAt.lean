module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.CodedProvabilityAt
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DepthDerivabilityAt

/-!
# Derivability of bounded depth with parameters for coded formulas

Inside a model `V` of `𝗜𝚺₁`, the coded formula saying that a coded formula, standard or not, is
derivable from a coded sentence by derivations of bounded depth at the numerals of the values of its
variables, and its derivability conditions, which hold in the sense of `V`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ

universe u

/-! ### The formula -/

/-- The formula with the variables `p`, `n`, `c`, saying that `p` is derivable from `c` and axioms
of `𝗛𝗔` by a derivation in which every formula has depth at most `n`. -/
noncomputable def depthDerivableFromᵢ : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “p n c. ∃ s, !insertDef s c 0 ∧ !depthDerivableᵢ n s p”

/-- The formula with the variables `y`, `z`, `p`, `n`, `c`, saying that the numeral instance of `p`
at `y` and `z` is derivable from `c` and axioms of `𝗛𝗔` by a derivation in which every formula has
depth at most `n`. -/
noncomputable def depthDerivableAtNumeralsᵢ : ArithmeticSemisentence 5 :=
  atNumeralsᵢ (j := 2) depthDerivableFromᵢ.val

/-- The formula with the variables `n`, `c`, saying that `c` is a sentence of depth at most `n` and
that `n` is at least `m`. -/
private noncomputable def isBoundedSentenceᵢ (m : ℕ) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n c. ↑m ≤ n ∧ !(isSentenceᵢ ℒₒᵣ).sigma c ∧ ∃ d, !(depthᵢGraph ℒₒᵣ) d c ∧ d ≤ n”

/-- The coded formula saying that `p` is derivable from `c` by derivations of depth at most `n` at
the numerals of the values of `u` for the bound variables and those of `g` for the free
variables. -/
noncomputable def qqDepthDerivableAtᵢ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (n c u g p : V) : V :=
  qqAtNumeralsᵢ (j := 2) depthDerivableFromᵢ.val ![n, c] u g p

noncomputable def qqDepthDerivableAtᵢGraph : 𝚺ᴬ₁.Semisentence 6 := .mkSigma
  “y n c u g p. ∃ a, !vecTermDef a u ∧ ∃ b, !vecTermDef b g ∧ ∃ p', !numeralGraph p' p ∧
    ∃ n', !numeralGraph n' n ∧ ∃ c', !numeralGraph c' c ∧
    ∃ v₄, !adjoinDef v₄ c' 0 ∧ ∃ v₃, !adjoinDef v₃ n' v₄ ∧ ∃ v₂, !adjoinDef v₂ p' v₃ ∧
    ∃ v₁, !adjoinDef v₁ b v₂ ∧ ∃ v, !adjoinDef v a v₁ ∧
    !(substᵢGraph ℒₒᵣ) y v ↑(⌜depthDerivableAtNumeralsᵢⁱ⌝ : ℕ)”

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {c g k l m n p u w : V}

lemma models_depthDerivableFromᵢ_iff {v : Fin 3 → V} :
    V ⊧/v depthDerivableFromᵢ.val ↔ DepthDerivableᵢ (v 1) {v 2} (v 0) := by
  have e : (insert (v 2) 0 : V) = {v 2} := insert_empty_eq _
  simp [depthDerivableFromᵢ, e]

private lemma hierarchy_depthDerivableFromᵢ :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 depthDerivableFromᵢ.val := by simp

@[simp]
lemma models_depthDerivableAtNumeralsᵢ_iff {v : Fin 5 → V} :
    V ⊧/v depthDerivableAtNumeralsᵢ ↔
      DepthDerivableᵢ (v 3) {v 4} (numeralInstanceᵢ (v 0) (v 1) (v 2)) :=
  models_atNumeralsᵢ_iff.trans models_depthDerivableFromᵢ_iff

@[simp, grind .]
lemma hierarchy_depthDerivableAtNumeralsᵢ :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 depthDerivableAtNumeralsᵢ := by
  simp [depthDerivableAtNumeralsᵢ, atNumeralsᵢ]

private lemma models_isBoundedSentenceᵢ_iff {m : ℕ} {v : Fin 2 → V} :
    V ⊧/v (isBoundedSentenceᵢ m).val ↔
      ↑m ≤ v 0 ∧ IsSentenceᵢ ℒₒᵣ (v 1) ∧ depthᵢ ℒₒᵣ (v 1) ≤ v 0 := by
  simp [isBoundedSentenceᵢ, depthᵢ.defined.iff]

private lemma qqDepthDerivableAtᵢ_eq (n c u g p : V) : qqDepthDerivableAtᵢ n c u g p =
    substᵢ ℒₒᵣ (vecTerm u ∷ vecTerm g ∷ numeral p ∷ numeral n ∷ numeral c ∷ 0)
      ⌜depthDerivableAtNumeralsᵢⁱ⌝ := rfl

instance qqDepthDerivableAtᵢ.defined :
    𝚺ᴬ₁-Function₅[V] qqDepthDerivableAtᵢ via qqDepthDerivableAtᵢGraph := .mk fun v ↦ by
  have e : ((⌜depthDerivableAtNumeralsᵢⁱ⌝ : ℕ) : V) = ⌜depthDerivableAtNumeralsᵢⁱ⌝ :=
    Sentenceᵢ.coe_quote_eq_quote _
  simp [qqDepthDerivableAtᵢGraph, qqDepthDerivableAtᵢ_eq, vecTerm.defined.iff,
    -Sentenceᵢ.coe_quote, e]

instance qqDepthDerivableAtᵢ.definable :
    𝚺ᴬ₁.DefinableFunction₅ (qqDepthDerivableAtᵢ : V → V → V → V → V → V) :=
  qqDepthDerivableAtᵢ.defined.to_definable

instance qqDepthDerivableAtᵢ.definable' (Γ m) :
    Γᴬ_[m + 1].DefinableFunction₅ (qqDepthDerivableAtᵢ : V → V → V → V → V → V) :=
  qqDepthDerivableAtᵢ.definable.of_sigmaOne

@[simp, grind .]
lemma isSemiformulaᵢ_qqDepthDerivableAtᵢ (hu : IsSemitermVec ℒₒᵣ k m u)
    (hg : IsSemitermVec ℒₒᵣ l m g) : IsSemiformulaᵢ ℒₒᵣ m (qqDepthDerivableAtᵢ n c u g p) :=
  isSemiformulaᵢ_qqAtNumeralsᵢ hu hg

lemma substᵢ_qqDepthDerivableAtᵢ {m' : V} (hw : IsSemitermVec ℒₒᵣ m m' w)
    (hu : IsSemitermVec ℒₒᵣ k m u) (hg : IsSemitermVec ℒₒᵣ l m g) :
    substᵢ ℒₒᵣ w (qqDepthDerivableAtᵢ n c u g p) =
      qqDepthDerivableAtᵢ n c (termSubstVec ℒₒᵣ k w u) (termSubstVec ℒₒᵣ l w g) p :=
  substᵢ_qqAtNumeralsᵢ hw hu hg

lemma shiftᵢ_qqDepthDerivableAtᵢ (hu : IsSemitermVec ℒₒᵣ k m u) (hg : IsSemitermVec ℒₒᵣ l m g) :
    shiftᵢ ℒₒᵣ (qqDepthDerivableAtᵢ n c u g p) =
      qqDepthDerivableAtᵢ n c (termShiftVec ℒₒᵣ k u) (termShiftVec ℒₒᵣ l g) p :=
  shiftᵢ_qqAtNumeralsᵢ hu hg

end

/-! ### Derivability conditions -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {y z y' c n p q : V}

private lemma numeralInstanceᵢ_iff_of_isNonstandardElement (hn : IsNonstandardElement n)
    (hc : IsSentenceᵢ ℒₒᵣ c) (hcn : depthᵢ ℒₒᵣ c ≤ n) (h : IsSubstAtᵢ y z y' p q) :
    DepthDerivableᵢ n {c} (numeralInstanceᵢ y z q) ↔
      DepthDerivableᵢ n {c} (numeralInstanceᵢ y' z p) := by
  by_cases hp : depthᵢ ℒₒᵣ p ≤ n
  · exact (DepthDerivableᵢ.isDerivabilityᵢ n).numeralInstanceᵢ_iff_of_isSubstAtᵢ
      (DepthDerivableᵢ.isHeytingTheoryᵢ hn) (by simpa using hc.isFormulaᵢ) (by simpa using hcn) hp h
  · obtain ⟨m, k, w, hpm, hw, rfl, -⟩ := h
    constructor
    · intro h
      have h := h.depthᵢ_succedent_le
      rw [depthᵢ_numeralInstanceᵢ (hpm.subst hw).isUFormulaᵢ, depthᵢ_substᵢ hpm hw] at h
      exact absurd h hp
    · intro h
      have h := h.depthᵢ_succedent_le
      rw [depthᵢ_numeralInstanceᵢ hpm.isUFormulaᵢ] at h
      exact absurd h hp

end

private lemma exists_forall_numeralInstanceᵢ_of_isTrueAtomᵢ :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n c y z p : M), ↑m ≤ n →
      IsSentenceᵢ ℒₒᵣ c → depthᵢ ℒₒᵣ c ≤ n → IsTrueAtomᵢ y z p →
        DepthDerivableᵢ n {c} (numeralInstanceᵢ y z p) := by
  let φ : ArithmeticSemisentence 5 := “n c y z p.
    !(isBoundedSentenceᵢ 0).val n c → !isTrueAtomᵢ.val y z p → !depthDerivableAtNumeralsᵢ y z p n c”
  have hφ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : M) (v : Fin 4 → M) :
      M ⊧/(n :> v) φ ↔ (IsSentenceᵢ ℒₒᵣ (v 0) → depthᵢ ℒₒᵣ (v 0) ≤ n →
        IsTrueAtomᵢ (v 1) (v 2) (v 3) →
          DepthDerivableᵢ n {v 0} (numeralInstanceᵢ (v 1) (v 2) (v 3))) := by
    simp [φ, models_isBoundedSentenceᵢ_iff]
  obtain ⟨m, hm⟩ := exists_forall_of_isNonstandardElement.{0} (T := 𝗜𝚺₁) (φ := φ)
    fun M _ _ _ n v hn ↦ (hφ M n v).mpr fun hc hcn ↦
      (DepthDerivableᵢ.isHeytingTheoryᵢ hn (by simpa using hc.isFormulaᵢ)
        (by simpa using hcn)).numeralInstanceᵢ_of_isTrueAtomᵢ
  exact ⟨m, fun M _ _ n c y z p hn ↦ (hφ M n ![c, y, z, p]).mp <| hm M n _ hn⟩

private lemma exists_forall_numeralInstanceᵢ_iff :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n c y z y' p q : M), ↑m ≤ n →
      IsSentenceᵢ ℒₒᵣ c → depthᵢ ℒₒᵣ c ≤ n → IsSubstAtᵢ y z y' p q →
        (DepthDerivableᵢ n {c} (numeralInstanceᵢ y z q) ↔
          DepthDerivableᵢ n {c} (numeralInstanceᵢ y' z p)) := by
  let φ : ArithmeticSemisentence 7 := “n c y z y' p q.
    !(isBoundedSentenceᵢ 0).val n c → !isSubstAtᵢ.val y z y' p q →
      (!depthDerivableAtNumeralsᵢ y z q n c ↔ !depthDerivableAtNumeralsᵢ y' z p n c)”
  have hφ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : M) (v : Fin 6 → M) :
      M ⊧/(n :> v) φ ↔ (IsSentenceᵢ ℒₒᵣ (v 0) → depthᵢ ℒₒᵣ (v 0) ≤ n →
        IsSubstAtᵢ (v 1) (v 2) (v 3) (v 4) (v 5) →
          (DepthDerivableᵢ n {v 0} (numeralInstanceᵢ (v 1) (v 2) (v 5)) ↔
            DepthDerivableᵢ n {v 0} (numeralInstanceᵢ (v 3) (v 2) (v 4)))) := by
    simp [φ, models_isBoundedSentenceᵢ_iff, models_isSubstAtᵢ_iff]
  obtain ⟨m, hm⟩ := exists_forall_of_isNonstandardElement.{0} (T := 𝗜𝚺₁) (φ := φ)
    fun M _ _ _ n v hn ↦ (hφ M n v).mpr fun hc hcn ↦
      numeralInstanceᵢ_iff_of_isNonstandardElement hn hc hcn
  exact ⟨m, fun M _ _ n c y z y' p q hn ↦ (hφ M n ![c, y, z, y', p, q]).mp <| hm M n _ hn⟩

/-- There is a standard number such that an atomic formula, at the terms `u` and `g`, implies that
it is derivable from `c` by derivations of depth at most `n`, for all `n` from this number on that
bound the depth of `c`. -/
theorem exists_forall_qqDepthDerivableAtᵢ_of_rel :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n c s u g k R v : V}
      {τ : 𝚺ᴬ₁.Semisentence 1}, ↑m ≤ n → IsSentenceᵢ ℒₒᵣ c → depthᵢ ℒₒᵣ c ≤ n →
      (∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V)) →
      IsFormulaSetᵢ ℒₒᵣ s → IsSemitermVec ℒₒᵣ (len u) 0 u → IsSemitermVec ℒₒᵣ (len g) 0 g →
      IsSemiformulaᵢ ℒₒᵣ (len u) (^rel k R v) →
      (∀ x ∈ freeVariablesᵢ ℒₒᵣ (^rel k R v), x < len g) →
      FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (^rel k R v))) →
        FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u g (^rel k R v)) := by
  obtain ⟨m, hm⟩ := exists_forall_numeralInstanceᵢ_of_isTrueAtomᵢ
  use m
  intro V _ _ n c s u g k R v τ hmn hc hcn H hs hu hg
  apply qqAtNumeralsᵢ_of_rel H hs hierarchy_depthDerivableFromᵢ (χ := (isBoundedSentenceᵢ m).val)
    (by simp) (models_isBoundedSentenceᵢ_iff.mpr ⟨hmn, hc, hcn⟩) hu hg
  intro M _ _ c y z p hχ h
  have hχ := models_isBoundedSentenceᵢ_iff.mp hχ
  exact models_depthDerivableFromᵢ_iff.mpr <| hm M _ _ _ _ _ hχ.1 hχ.2.1 hχ.2.2 h

/-- There is a standard number such that substituting the terms `w` into `p` agrees, up to
derivability over `𝗛𝗔`, with substituting the terms `w` into the coded formula, for all `n` from
this number on that bound the depth of `c`. -/
theorem exists_forall_qqDepthDerivableAtᵢ_substᵢ_iff :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n c s u g k p w : V}
      {τ : 𝚺ᴬ₁.Semisentence 1}, ↑m ≤ n → IsSentenceᵢ ℒₒᵣ c → depthᵢ ℒₒᵣ c ≤ n →
      (∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V)) →
      IsFormulaSetᵢ ℒₒᵣ s → IsSemitermVec ℒₒᵣ (len u) 0 u → IsSemitermVec ℒₒᵣ (len g) 0 g →
      IsSemiformulaᵢ ℒₒᵣ k p → IsSemitermVec ℒₒᵣ k (len u) w →
      (∀ i < k, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g) →
        (FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u g (substᵢ ℒₒᵣ w p)) ↔
          FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c
            (termSubstVec ℒₒᵣ k u (termFvSubstVec ℒₒᵣ k g w)) g p)) := by
  obtain ⟨m, hm⟩ := exists_forall_numeralInstanceᵢ_iff
  use m
  intro V _ _ n c s u g k p w τ hmn hc hcn H hs hu hg
  apply qqAtNumeralsᵢ_substᵢ_iff H hs hierarchy_depthDerivableFromᵢ
    (χ := (isBoundedSentenceᵢ m).val) (by simp)
    (models_isBoundedSentenceᵢ_iff.mpr ⟨hmn, hc, hcn⟩) hu hg
  intro M _ _ c y z y' p q hχ h
  have hχ := models_isBoundedSentenceᵢ_iff.mp hχ
  rw [models_depthDerivableFromᵢ_iff, models_depthDerivableFromᵢ_iff]
  exact hm M _ _ _ _ _ _ _ hχ.1 hχ.2.1 hχ.2.2 h

/-- `exists_forall_qqDepthDerivableAtᵢ_substᵢ_iff` for the substitution of one term, when the free
variables of the coded formula are the first `l` variables. -/
lemma exists_forall_qqDepthDerivableAtᵢ_substs1ᵢ_iff :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n c s l p t : V}
      {τ : 𝚺ᴬ₁.Semisentence 1}, ↑m ≤ n → IsSentenceᵢ ℒₒᵣ c → depthᵢ ℒₒᵣ c ≤ n →
      (∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V)) →
      IsFormulaSetᵢ ℒₒᵣ s → IsTerm ℒₒᵣ t → (∀ x ∈ termFreeVariables ℒₒᵣ t, x < l) →
      IsSemiformulaᵢ ℒₒᵣ 1 p →
        (FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c 0 (fvarVec l) (substs1ᵢ ℒₒᵣ t p)) ↔
          FefermanDerivableᵢ τ.val s
            (substs1ᵢ ℒₒᵣ t (qqDepthDerivableAtᵢ n c ?[^#0] (fvarVec l) p))) := by
  obtain ⟨m, hm⟩ := exists_forall_numeralInstanceᵢ_iff
  use m
  intro V _ _ n c s l p t τ hmn hc hcn H hs
  apply qqAtNumeralsᵢ_substs1ᵢ_iff H hs hierarchy_depthDerivableFromᵢ
    (χ := (isBoundedSentenceᵢ m).val) (by simp)
    (models_isBoundedSentenceᵢ_iff.mpr ⟨hmn, hc, hcn⟩)
  intro M _ _ c y z y' p q hχ h
  have hχ := models_isBoundedSentenceᵢ_iff.mp hχ
  rw [models_depthDerivableFromᵢ_iff, models_depthDerivableFromᵢ_iff]
  exact hm M _ _ _ _ _ _ _ hχ.1 hχ.2.1 hχ.2.2 h

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {c g k l n p s t u : V}
  {τ : 𝚺ᴬ₁.Semisentence 1}
  (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
  (hs : IsFormulaSetᵢ ℒₒᵣ s) (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
  (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)

include H hs hu hg

/-- Derivability of bounded depth with parameters is closed under derivability of bounded depth. -/
theorem qqDepthDerivableAtᵢ_of_derivable (hc : IsSentenceᵢ ℒₒᵣ c) (hcn : depthᵢ ℒₒᵣ c ≤ n)
    (h : DepthDerivableᵢ n t p)
    (ht : ∀ q ∈ t, FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u g q)) :
    FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u g p) := by
  apply qqAtNumeralsᵢ_of_derivable H hs hierarchy_depthDerivableFromᵢ
    (χ := (isBoundedSentenceᵢ 0).val) (by simp)
    (models_isBoundedSentenceᵢ_iff.mpr ⟨by simp, hc, hcn⟩) hu hg
    (δ := “t p n c. !depthDerivableᵢ n t p”) (by simp) _ (by simpa using h) ht
  intro M _ _ c y z t p hχ h ht
  have hχ := (models_isBoundedSentenceᵢ_iff.mp hχ).2
  have h : DepthDerivableᵢ (c 0) t p := by simpa using h
  simp only [models_depthDerivableFromᵢ_iff] at ht ⊢
  exact (DepthDerivableᵢ.isDerivabilityᵢ (c 0)).numeralInstanceᵢ_of_derivable
    (by simpa using hχ.1.isFormulaᵢ) (by simpa using hχ.2) h.depthᵢ_antecedent_le
    h.depthᵢ_succedent_le h ht

/-- Renaming the free variables of `p`, or substituting numerals for them, agrees, up to
derivability over `𝗛𝗔`, with doing so in the coded formula. -/
theorem qqDepthDerivableAtᵢ_fvSubstᵢ_iff {f : V} (hp : IsSemiformulaᵢ ℒₒᵣ k p)
    (hf : IsSemitermVec ℒₒᵣ (len f) 0 f) (hfp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len f)
    (hfv : ∀ x < len f, (∃ i < len g, f.[x] = ^&i) ∨ ∃ a, f.[x] = numeral a) :
    FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u g (fvSubstᵢ ℒₒᵣ f p)) ↔
      FefermanDerivableᵢ τ.val s
        (qqDepthDerivableAtᵢ n c u (termFvSubstVec ℒₒᵣ (len f) g f) p) :=
  qqAtNumeralsᵢ_fvSubstᵢ_iff H hs hierarchy_depthDerivableFromᵢ hu hg hp hf hfp hfv

/-- The coded formula for a shifted formula. -/
theorem qqDepthDerivableAtᵢ_shiftᵢ_iff {x : V} (hx : IsTerm ℒₒᵣ x)
    (hp : IsSemiformulaᵢ ℒₒᵣ k p) :
    FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u (x ∷ g) (shiftᵢ ℒₒᵣ p)) ↔
      FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u g p) :=
  qqAtNumeralsᵢ_shiftᵢ_iff H hs hierarchy_depthDerivableFromᵢ hu hg hx hp

/-- The coded formula depends, up to derivability over `𝗛𝗔`, only on the terms for the variables
that occur. -/
theorem qqDepthDerivableAtᵢ_congr {u' g' : V} (hu₁ : IsSemitermVec ℒₒᵣ (len u') 0 u')
    (hg₁ : IsSemitermVec ℒₒᵣ (len g') 0 g') (hp : IsSemiformulaᵢ ℒₒᵣ k p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < l)
    (hk : k ≤ len u) (hk' : k ≤ len u') (hl : l ≤ len g) (hl' : l ≤ len g')
    (hku : ∀ i < k, FefermanDerivableᵢ τ.val s (u.[i] ^= u'.[i]))
    (hlg : ∀ x < l, FefermanDerivableᵢ τ.val s (g.[x] ^= g'.[x]))
    (h : FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u g p)) :
    FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u' g' p) :=
  qqAtNumeralsᵢ_congr H hs hierarchy_depthDerivableFromᵢ hu hg hu₁ hg₁ hp hf hk hk' hl hl' hku hlg h

/-- For a sentence the coded formula is the formula for derivability of bounded depth at its
code. -/
theorem qqDepthDerivableAtᵢ_iff_of_isSentenceᵢ (hp : IsSentenceᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u g p) ↔
      FefermanDerivableAtᵢ τ.val s depthDerivableFromᵢ.valⁱ
        ![numeral p, numeral n, numeral c] := by
  apply (qqAtNumeralsᵢ_iff_of_isSentenceᵢ H hs hierarchy_depthDerivableFromᵢ hu hg hp).trans
  rw [show (numeral p :> fun i ↦ numeral (![n, c] i)) = ![numeral p, numeral n, numeral c] by
    simp [Matrix.fun_eq_vec_two]]

/-- For the codes of a standard sentence `σ` and a standard formula `φ` the coded formula is the
code of `depthDerivabilityAt σ φ` with the numeral of `n` for the bound. -/
theorem qqDepthDerivableAtᵢ_quote_iff {k : ℕ} (σ : Sentenceᵢ ℒₒᵣ) (φ : Semisentenceᵢ ℒₒᵣ k)
    (hk : len u = k) :
    FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n ⌜σ⌝ u g ⌜φ⌝) ↔
      FefermanDerivableᵢ τ.val s
        (substᵢ ℒₒᵣ (concat u (numeral n)) ⌜depthDerivabilityAt σ φ⌝) := by
  let f : Fin (k + 1) → Fin k ⊕ Fin 2 := Sum.inl <: .inr 0
  have e : matrixToVec (Sum.elim (fun i : Fin k ↦ u.[((i : ℕ) : V)])
      (fun i ↦ numeral (![n, ⌜σ⌝] i)) ∘ f) = concat u (numeral n) := by
    apply nth_ext' ((k + 1 : ℕ) : V) (by simp) (by simp [hk])
    intro i hi
    obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
    rw [matrixToVec_nth]
    cases i using Fin.lastCases with
    | last => simp [f, concat_nth_len' u (numeral n) hk]
    | cast i => simp [f, concat_nth_lt u (numeral n) (i := ((i : ℕ) : V)) (by simp [hk])]
  rw [← e]
  apply qqAtNumeralsᵢ_quote_iff H hs hierarchy_depthDerivableFromᵢ hu hg (χ := “n c. c = ⌜σ⌝”)
    (by simp) (by simp) φ hk (hierarchy_depthDerivableAtᵢ (σ := σ) (φ := φ)) f
  intro M _ _ c v hχ
  have hχ : c 1 = ⌜σ⌝ := by simpa using hχ
  simp [models_depthDerivableFromᵢ_iff, DepthDerivableAtᵢ, ProvableAtᵢ, f, hχ]

omit hu hg

/-- `qqDepthDerivableAtᵢ_shiftᵢ_iff` when the free variables of the coded formula are the first `l`
variables. -/
lemma qqDepthDerivableAtᵢ_fvarVec_shiftᵢ_iff (hp : IsFormulaᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c 0 (fvarVec (l + 1)) (shiftᵢ ℒₒᵣ p)) ↔
      FefermanDerivableᵢ τ.val s (shiftᵢ ℒₒᵣ (qqDepthDerivableAtᵢ n c 0 (fvarVec l) p)) :=
  qqAtNumeralsᵢ_fvarVec_shiftᵢ_iff H hs hierarchy_depthDerivableFromᵢ hp

/-- The coded formula does not depend on free variables beyond those of `p`. -/
lemma qqDepthDerivableAtᵢ_fvarVec_iff {l' : V} (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
    (hp : IsSemiformulaᵢ ℒₒᵣ (len u) p) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < l) (hl : l ≤ l') :
    FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u (fvarVec l) p) ↔
      FefermanDerivableᵢ τ.val s (qqDepthDerivableAtᵢ n c u (fvarVec l') p) :=
  qqAtNumeralsᵢ_fvarVec_iff H hs hierarchy_depthDerivableFromᵢ hu hp hf hl

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
