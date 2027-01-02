module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

/-!
# Kleene application in arithmetic

Application of partial recursive functions as a `𝚺ᴬ₁` formula, defined from the truth predicate for
`𝚺ᴬ₀` formulas: `𝗜𝚺₁` proves that it is functional, that it enumerates the `𝚺ᴬ₁`-definable partial
functions, the s-m-n theorem, and the recursion theorem.

- [TvD88]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (numeral numeralGraph)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {e x y u u' w : V}

/-! ## Application -/

/-- `w = ⟪u, c⟫`, where `c` witnesses that the `𝚺ᴬ₀` formula coded by `e` gives `x` the value
`u`. -/
def KleeneComputation (e x w : V) : Prop :=
  IsSemiformula ℒₒᵣ 3 e ∧ BoundedSatisfied ?[π₂ w, x, π₁ w] e

noncomputable def kleeneComputation : 𝚫ᴬ₁.Semisentence 3 := .mkDelta
  (.mkSigma “e x w. !(isSemiformula ℒₒᵣ).sigma 3 e ∧ ∃ u, !pi₁Def u w ∧ ∃ c, !pi₂Def c w ∧
    ∃ a₁, !adjoinDef a₁ u 0 ∧ ∃ a₂, !adjoinDef a₂ x a₁ ∧ ∃ a₃, !adjoinDef a₃ c a₂ ∧
      !boundedSatisfied.sigma a₃ e”)
  (.mkPi “e x w. !(isSemiformula ℒₒᵣ).pi 3 e ∧ ∀ u, !pi₁Def u w → ∀ c, !pi₂Def c w →
    ∀ a₁, !adjoinDef a₁ u 0 → ∀ a₂, !adjoinDef a₂ x a₁ → ∀ a₃, !adjoinDef a₃ c a₂ →
      !boundedSatisfied.pi a₃ e”)

instance KleeneComputation.defined :
    𝚫ᴬ₁-Relation₃ (KleeneComputation : V → V → V → Prop) via kleeneComputation := .mk <| by
  constructor
  · intro v
    simp [kleeneComputation, (IsSemiformula.defined (V := V) (L := ℒₒᵣ)).proper.iff',
      BoundedSatisfied.defined.proper.iff']
  · intro v
    simp [kleeneComputation, KleeneComputation]

instance KleeneComputation.definable :
    𝚫ᴬ₁-Relation₃ (KleeneComputation : V → V → V → Prop) := defined.to_definable

/-- `{e}(x) ≃ u`: the function with index `e` is defined at `x` and has the value `u` there. -/
def KleeneApp (e x u : V) : Prop :=
  ∃ w, u = π₁ w ∧ KleeneComputation e x w ∧ ∀ w' < w, ¬KleeneComputation e x w'

noncomputable def kleeneApp : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “e x u. ∃ w, !pi₁Def u w ∧ !kleeneComputation.sigma e x w ∧
    ∀ w' < w, ¬!kleeneComputation.pi e x w'”

instance KleeneApp.defined : 𝚺ᴬ₁-Relation₃ (KleeneApp : V → V → V → Prop) via kleeneApp :=
  .mk fun v ↦ by
    simp [kleeneApp, KleeneApp, KleeneComputation.defined.proper.iff']

instance KleeneApp.definable : 𝚺ᴬ₁-Relation₃ (KleeneApp : V → V → V → Prop) :=
  defined.to_definable

/-- Application is functional. -/
@[grind →]
theorem KleeneApp.functional (h : KleeneApp e x u) (h' : KleeneApp e x u') : u = u' := by
  obtain ⟨w, rfl, hw, hmin⟩ := h
  obtain ⟨w', rfl, hw', hmin'⟩ := h'
  rcases lt_trichotomy w w' with h | rfl | h
  · exact absurd hw (hmin' w h)
  · rfl
  · exact absurd hw' (hmin w' h)

lemma exists_kleeneApp_iff : (∃ u, KleeneApp e x u) ↔ ∃ w, KleeneComputation e x w := by
  constructor
  · rintro ⟨_, w, _, hw, _⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, hw, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1
      (P := KleeneComputation e x) (by definability) hw
    exact ⟨π₁ w, w, rfl, hw, hmin⟩

/-! ## Enumeration of the partial functions -/

/-- An index of the partial function with the graph `θ(x, u)`; it selects one value where `θ`
gives several. -/
noncomputable def kleeneIndex (θ : 𝚺ᴬ₁.Semisentence 2) : ℕ :=
  ⌜(ISigma1.exists_matrix_provable θ.sigma_prop).choose.val⌝

variable {θ : 𝚺ᴬ₁.Semisentence 2}

private lemma exists_kleeneComputation_kleeneIndex_iff :
    (∃ c, KleeneComputation (kleeneIndex θ : V) x ⟪u, c⟫) ↔ V ⊧/![x, u] θ.val := by
  have h := models_of_provable (M := V) inferInstance
    (ISigma1.exists_matrix_provable θ.sigma_prop).choose_spec
  set δ := (ISigma1.exists_matrix_provable θ.sigma_prop).choose with hδ
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq, Semiformula.eval_ex] at h
  have h₂ (c : V) : BoundedSatisfied ?[c, x, u] (⌜δ.val⌝ : V) ↔ V ⊧/![c, x, u] δ.val := by
    simpa using boundedSatisfied_quote_iff (V := V) δ.bounded ![c, x, u]
  have h₃ : (kleeneIndex θ : V) = ⌜δ.val⌝ := by simp [kleeneIndex, hδ]
  have h₄ : IsSemiformula ℒₒᵣ 3 (⌜δ.val⌝ : V) := by
    simpa using Sentence.quote_isSemiformula (V := V) δ.val
  simp [KleeneComputation, h ![x, u], h₂, h₃, h₄]

@[grind →]
theorem KleeneApp.of_kleeneIndex (h : KleeneApp (kleeneIndex θ : V) x u) : V ⊧/![x, u] θ.val := by
  obtain ⟨w, rfl, hw, _⟩ := h
  apply exists_kleeneComputation_kleeneIndex_iff.mp
  use π₂ w
  simpa using hw

/-- Application enumerates the `𝚺ᴬ₁`-definable partial functions. -/
@[simp]
theorem exists_kleeneApp_kleeneIndex_iff :
    (∃ u, KleeneApp (kleeneIndex θ : V) x u) ↔ ∃ u, V ⊧/![x, u] θ.val := by
  rw [exists_kleeneApp_iff]
  constructor
  · rintro ⟨w, hw⟩
    use π₁ w
    apply exists_kleeneComputation_kleeneIndex_iff.mp
    use π₂ w
    simpa using hw
  · rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := exists_kleeneComputation_kleeneIndex_iff.mpr hu
    exact ⟨_, hc⟩

lemma kleeneApp_kleeneIndex_iff (h : ∀ u u', V ⊧/![x, u] θ.val → V ⊧/![x, u'] θ.val → u = u') :
    KleeneApp (kleeneIndex θ : V) x u ↔ V ⊧/![x, u] θ.val := by
  constructor
  · exact KleeneApp.of_kleeneIndex
  · intro hu
    obtain ⟨u', hu'⟩ := exists_kleeneApp_kleeneIndex_iff.mpr ⟨u, hu⟩
    rwa [h u u' hu hu'.of_kleeneIndex]

/-! ## The s-m-n theorem -/

/-- The term `(y + x + 1)² + 1` in the variables `y, c, x, u`, which is greater than `⟪y, x⟫`. -/
def kleeneSmnBound : ClosedSemiterm ℒₒᵣ 4 := ‘y c x u. (y + x + 1) * (y + x + 1) + 1’

def kleeneSmnPair : ArithmeticSemisentence 5 := “v y c x u. !pairDef v y x”

/-- If `e` is the code of `δ(c, x, u)`, this is the code of
`∃ v < kleeneSmnBound, v = ⟪y, x⟫ ∧ δ(c, v, u)` in the variables `y, c, x, u`. -/
noncomputable def kleeneSmnMatrix (e : V) : V :=
  qqBex (termBShift ℒₒᵣ ⌜kleeneSmnBound⌝) (⌜kleeneSmnPair⌝ ^⋏ subst ℒₒᵣ ?[^#2, ^#0, ^#4] e)

open Classical in
/-- An index of the partial function `x ↦ {e}(⟪y, x⟫)`. -/
noncomputable def kleeneSmn (e y : V) : V :=
  if IsSemiformula ℒₒᵣ 3 e then
    subst ℒₒᵣ (numeral y ∷ ?[^#0, ^#1, ^#2]) (kleeneSmnMatrix e)
  else 0

noncomputable def kleeneSmnDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z e y. (!(isSemiformula ℒₒᵣ).sigma 3 e ∧
      ∃ n, !numeralGraph n y ∧ ∃ s, !adjoinDef s n ↑(?[^#0, ^#1, ^#2] : ℕ) ∧
      ∃ q, !(substsGraph ℒₒᵣ) q ↑(?[^#2, ^#0, ^#4] : ℕ) e ∧
      ∃ r, !qqAndDef r ↑(⌜kleeneSmnPair⌝ : ℕ) q ∧
      ∃ p, !qqBexDef p ↑(termBShift ℒₒᵣ ⌜kleeneSmnBound⌝ : ℕ) r ∧ !(substsGraph ℒₒᵣ) z s p) ∨
    (¬!(isSemiformula ℒₒᵣ).pi 3 e ∧ z = 0)”

private lemma coe_qqBvar (n : ℕ) : ((^#n : ℕ) : V) = ^#(n : V) := by
  simp [qqBvar, nat_cast_pair]

instance kleeneSmn.defined : 𝚺ᴬ₁-Function₂ (kleeneSmn : V → V → V) via kleeneSmnDef :=
  .mk fun v ↦ by
    have h₁ : ((termBShift ℒₒᵣ ⌜kleeneSmnBound⌝ : ℕ) : V) = termBShift ℒₒᵣ ⌜kleeneSmnBound⌝ := by
      rw [← Semiterm.empty_quote_bShift, ← Semiterm.empty_quote_bShift, Semiterm.empty_quote_def,
        Semiterm.empty_quote_def, Semiterm.coe_quote_eq_quote]
    by_cases h : IsSemiformula ℒₒᵣ 3 (v 1) <;>
      simp [kleeneSmnDef, kleeneSmn, kleeneSmnMatrix, h, h₁, adjoin_absolute, coe_qqBvar,
        (IsSemiformula.defined (V := V) (L := ℒₒᵣ)).proper.iff']

instance kleeneSmn.definable : 𝚺ᴬ₁-Function₂ (kleeneSmn : V → V → V) :=
  defined.to_definable

section

private lemma isSemitermVec_matrix : IsSemitermVec ℒₒᵣ 3 5 (?[^#2, ^#0, ^#4] : V) := by
  norm_num

private lemma isSemitermVec_smn : IsSemitermVec ℒₒᵣ 4 3 (numeral y ∷ ?[^#0, ^#1, ^#2] : V) := by
  rw [← three_add_one_eq_four]
  exact .adjoin (by norm_num) (Arithmetic.numeral_semiterm 3 y)

private lemma termValVec_cons₃ {a t₁ t₂ t₃ : V} (h₁ : IsUTerm ℒₒᵣ t₁) (h₂ : IsUTerm ℒₒᵣ t₂)
    (h₃ : IsUTerm ℒₒᵣ t₃) :
    termValVec a 3 (?[t₁, t₂, t₃] : V) = ?[termVal a t₁, termVal a t₂, termVal a t₃] := by
  have h : (3 : V) = 1 + 1 + 1 := by norm_num
  rw [h, termValVec_cons h₁ (by simp [h₂, h₃, one_add_one_eq_two]),
    termValVec_cons h₂ (by simp [h₃]), termValVec_cons₁ h₃]

private lemma isSemiterm_kleeneSmnBound : IsSemiterm ℒₒᵣ 4 (⌜kleeneSmnBound⌝ : V) := by
  simpa [Semiterm.empty_quote_eq] using
    (⌜kleeneSmnBound⌝ : Bootstrapping.Semiterm V ℒₒᵣ 4).isSemiterm

private lemma bounded_kleeneSmnPair : ℬ[<, ℒₒᵣ].Closure kleeneSmnPair := by
  apply (Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)).mp
  simp [kleeneSmnPair]

variable (he : IsSemiformula ℒₒᵣ 3 e)

include he

private lemma isSemiformula_kleeneSmnMatrix : IsSemiformula ℒₒᵣ 4 (kleeneSmnMatrix e) := by
  have h₁ : IsSemiformula ℒₒᵣ 5 (⌜kleeneSmnPair⌝ : V) := by
    simpa using Sentence.quote_isSemiformula (V := V) kleeneSmnPair
  have h₂ := he.subst isSemitermVec_matrix
  have h : (5 : V) = 4 + 1 := by norm_num
  rw [h] at h₁ h₂
  simp [kleeneSmnMatrix, qqBex, Arithmetic.qqLT, h₁, h₂, isSemiterm_kleeneSmnBound.termBShift]

private lemma isBounded_kleeneSmnMatrix_iff : IsBounded (kleeneSmnMatrix e) ↔ IsBounded e := by
  constructor
  · intro h
    exact .of_subst isSemitermVec_matrix he (IsBounded.and_iff.mp h.of_qqBex).2
  · intro h
    apply IsBounded.bex isSemiterm_kleeneSmnBound.isUTerm
    exact IsBounded.and_iff.mpr
      ⟨(isBounded_quote_iff _).mpr bounded_kleeneSmnPair, h.subst isSemitermVec_matrix he⟩

private lemma boundedSatisfied_kleeneSmnMatrix_iff {c : V} (hb : IsBounded e) :
    BoundedSatisfied (y ∷ ?[c, x, u]) (kleeneSmnMatrix e) ↔ BoundedSatisfied ?[c, ⟪y, x⟫, u] e := by
  have h₁ (v : V) : BoundedSatisfied (v ∷ y ∷ ?[c, x, u]) (⌜kleeneSmnPair⌝ : V) ↔ v = ⟪y, x⟫ := by
    simpa [kleeneSmnPair] using boundedSatisfied_quote_iff bounded_kleeneSmnPair ![v, y, c, x, u]
  have h₂ (v : V) : BoundedSatisfied (v ∷ y ∷ ?[c, x, u]) (subst ℒₒᵣ ?[^#2, ^#0, ^#4] e) ↔
      BoundedSatisfied ?[c, v, u] e := by
    have h : (v ∷ y ∷ ?[c, x, u] : V).[4] = u := by
      rw [← three_add_one_eq_four, nth_adjoin_succ, ← two_add_one_eq_three, nth_adjoin_succ,
        nth_adjoin_two, nth_adjoin_one, nth_adjoin_zero]
    rw [BoundedSatisfied.subst isSemitermVec_matrix he hb]
    simp [termValVec_cons₃, h]
  have h₃ : termVal (y ∷ ?[c, x, u]) ⌜kleeneSmnBound⌝ = (y + x + 1) ^ 2 + 1 := by
    simpa [kleeneSmnBound, sq] using termVal_quote kleeneSmnBound ![y, c, x, u]
  rw [kleeneSmnMatrix, BoundedSatisfied.bex_iff isSemiterm_kleeneSmnBound.isUTerm]
  simp [h₁, h₂, h₃, lt_succ_iff_le, pair_polybound]

end

private lemma kleeneComputation_kleeneSmn_iff :
    KleeneComputation (kleeneSmn e y) x w ↔ KleeneComputation e ⟪y, x⟫ w := by
  by_cases he : IsSemiformula ℒₒᵣ 3 e
  swap
  · simp [KleeneComputation, kleeneSmn, he]
  have hm := isSemiformula_kleeneSmnMatrix he
  have e₁ : kleeneSmn e y = subst ℒₒᵣ (numeral y ∷ ?[^#0, ^#1, ^#2]) (kleeneSmnMatrix e) := by
    simp [kleeneSmn, he]
  have e₂ : termValVec ?[π₂ w, x, π₁ w] 4 (numeral y ∷ ?[^#0, ^#1, ^#2] : V) =
      y ∷ ?[π₂ w, x, π₁ w] := by
    rw [← three_add_one_eq_four, termValVec_cons (by simp)
      (IsSemitermVec.isUTerm (n := 3) (by norm_num)), termValVec_cons₃] <;> simp
  rw [KleeneComputation, KleeneComputation, and_iff_right he, e₁,
    and_iff_right (hm.subst isSemitermVec_smn)]
  by_cases hb : IsBounded e
  · rw [BoundedSatisfied.subst isSemitermVec_smn hm ((isBounded_kleeneSmnMatrix_iff he).mpr hb), e₂,
      boundedSatisfied_kleeneSmnMatrix_iff he hb]
  · apply iff_of_false
    · intro h
      exact hb <| (isBounded_kleeneSmnMatrix_iff he).mp <| .of_subst isSemitermVec_smn hm h.dom.1
    · intro h
      exact hb h.dom.1

/-- The s-m-n theorem.

- [TvD88] -/
@[simp, grind =]
theorem kleeneApp_kleeneSmn_iff : KleeneApp (kleeneSmn e y) x u ↔ KleeneApp e ⟪y, x⟫ u := by
  simp [KleeneApp, kleeneComputation_kleeneSmn_iff]

/-! ## The recursion theorem -/

/-- The graph of the partial function `⟪v, x⟫ ↦ u` with `θ(kleeneSmn v v, x, u)`. -/
noncomputable def kleeneDiagonal (θ : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p u. ∃ v <⁺ p, ∃ x <⁺ p, !pairDef p v x ∧ ∃ n, !kleeneSmnDef n v v ∧ !θ n x u”

/-- An index `n` of the partial function with the graph `θ(n, x, u)`. -/
noncomputable def kleeneRecursionIndex (θ : 𝚺ᴬ₁.Semisentence 3) : ℕ :=
  kleeneSmn (kleeneIndex (kleeneDiagonal θ)) (kleeneIndex (kleeneDiagonal θ))

section

variable {θ : 𝚺ᴬ₁.Semisentence 3}

private lemma models_kleeneDiagonal_iff :
    V ⊧/![⟪y, x⟫, u] (kleeneDiagonal θ).val ↔ V ⊧/![kleeneSmn y y, x, u] θ.val := by
  simp [kleeneDiagonal]

private lemma coe_kleeneRecursionIndex :
    (kleeneRecursionIndex θ : V) =
      kleeneSmn (kleeneIndex (kleeneDiagonal θ) : V) (kleeneIndex (kleeneDiagonal θ) : V) := by
  simpa [kleeneRecursionIndex] using DefinedFunction.shigmaOne_absolute_func V kleeneSmn.defined
    kleeneSmn.defined ![kleeneIndex (kleeneDiagonal θ), kleeneIndex (kleeneDiagonal θ)]

@[grind →]
theorem KleeneApp.of_kleeneRecursionIndex (h : KleeneApp (kleeneRecursionIndex θ : V) x u) :
    V ⊧/![(kleeneRecursionIndex θ : V), x, u] θ.val := by
  rw [coe_kleeneRecursionIndex] at h ⊢
  exact models_kleeneDiagonal_iff.mp (kleeneApp_kleeneSmn_iff.mp h).of_kleeneIndex

/-- The recursion theorem.

- [TvD88] -/
@[simp]
theorem exists_kleeneApp_kleeneRecursionIndex_iff :
    (∃ u, KleeneApp (kleeneRecursionIndex θ : V) x u) ↔
      ∃ u, V ⊧/![(kleeneRecursionIndex θ : V), x, u] θ.val := by
  simp [coe_kleeneRecursionIndex, kleeneApp_kleeneSmn_iff, exists_kleeneApp_kleeneIndex_iff,
    models_kleeneDiagonal_iff]

lemma kleeneApp_kleeneRecursionIndex_iff
    (h : ∀ u u', V ⊧/![(kleeneRecursionIndex θ : V), x, u] θ.val →
      V ⊧/![(kleeneRecursionIndex θ : V), x, u'] θ.val → u = u') :
    KleeneApp (kleeneRecursionIndex θ : V) x u ↔
      V ⊧/![(kleeneRecursionIndex θ : V), x, u] θ.val := by
  constructor
  · exact KleeneApp.of_kleeneRecursionIndex
  · intro hu
    obtain ⟨u', hu'⟩ := exists_kleeneApp_kleeneRecursionIndex_iff.mpr ⟨u, hu⟩
    rwa [h u u' hu hu'.of_kleeneRecursionIndex]

end

end FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Provability in `𝗜𝚺₁` -/

namespace FFL.FirstOrder.Arithmetic.ISigma1

open Bootstrapping

theorem provable_kleeneApp_functional :
    𝗜𝚺₁ ⊢ “∀ e x u u', !kleeneApp.val e x u → !kleeneApp.val e x u' → u = u'” :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using fun e x u u' : V ↦ KleeneApp.functional

section

variable (θ : 𝚺ᴬ₁.Semisentence 2)

theorem provable_kleeneApp_kleeneIndex_imp :
    𝗜𝚺₁ ⊢ “∀ x u, !kleeneApp.val ↑(kleeneIndex θ) x u → !θ.val x u” :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using fun x u : V ↦ KleeneApp.of_kleeneIndex

theorem provable_exists_kleeneApp_kleeneIndex_iff :
    𝗜𝚺₁ ⊢ “∀ x, (∃ u, !kleeneApp.val ↑(kleeneIndex θ) x u) ↔ ∃ u, !θ.val x u” :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simp [models_iff]

end

theorem provable_exists_kleeneSmn : 𝗜𝚺₁ ⊢ “∀ e y, ∃ z, !kleeneSmnDef.val z e y” :=
  complete _ _ fun (V : Type) _ _ ↦ by simp [models_iff]

theorem provable_kleeneApp_kleeneSmn_iff :
    𝗜𝚺₁ ⊢ “∀ e y x u z p, !kleeneSmnDef.val z e y → !pairDef.val p y x →
      (!kleeneApp.val z x u ↔ !kleeneApp.val e p u)” :=
  complete _ _ fun (V : Type) _ _ ↦ by simp [models_iff, kleeneApp_kleeneSmn_iff]

section

variable (θ : 𝚺ᴬ₁.Semisentence 3)

theorem provable_kleeneApp_kleeneRecursionIndex_imp :
    𝗜𝚺₁ ⊢ “∀ x u, !kleeneApp.val ↑(kleeneRecursionIndex θ) x u →
      !θ.val ↑(kleeneRecursionIndex θ) x u” :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using fun x u : V ↦ KleeneApp.of_kleeneRecursionIndex

theorem provable_exists_kleeneApp_kleeneRecursionIndex_iff :
    𝗜𝚺₁ ⊢ “∀ x, (∃ u, !kleeneApp.val ↑(kleeneRecursionIndex θ) x u) ↔
      ∃ u, !θ.val ↑(kleeneRecursionIndex θ) x u” :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simp [models_iff]

end

end FFL.FirstOrder.Arithmetic.ISigma1
