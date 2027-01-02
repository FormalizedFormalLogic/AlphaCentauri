module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Depth
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration
public import Foundation.FirstOrder.LJ.GoedelGentzen

/-!
# The Gödel–Gentzen translation on codes

The function `doubleNegationᵢ` maps the code of a classical formula inside a model of `𝗜𝚺₁` to the
code of its Gödel–Gentzen translation. It commutes with shift, substitution, `free` and universal
closure.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace DoubleNegationᵢ

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y param k R v. ∃ r, !qqRelDef r k R v ∧ ∃ f, !qqFalsumDef f ∧
    ∃ n, !qqImpDef n r f ∧ !qqImpDef y n f”
  nrel := .mkSigma “y param k R v. ∃ r, !qqRelDef r k R v ∧ ∃ f, !qqFalsumDef f ∧ !qqImpDef y r f”
  verum := .mkSigma “y param. ∃ f, !qqFalsumDef f ∧ !qqImpDef y f f”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. ∃ f, !qqFalsumDef f ∧ ∃ n₁, !qqImpDef n₁ y₁ f ∧
    ∃ n₂, !qqImpDef n₂ y₂ f ∧ ∃ c, !qqAndDef c n₁ n₂ ∧ !qqImpDef y c f”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ ∃ f, !qqFalsumDef f ∧
    ∃ n, !qqImpDef n y₁ f ∧ ∃ a, !qqAllDef a n ∧ !qqImpDef y a f”

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel {_} := fun k R v ↦ ((^rel k R v) ^🡒 ^⊥) ^🡒 ^⊥
  nrel {_} := fun k R v ↦ (^rel k R v) ^🡒 ^⊥
  verum {_} := ^⊥ ^🡒 ^⊥
  falsum {_} := ^⊥
  and {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or {_} := fun _ _ y₁ y₂ ↦ ((y₁ ^🡒 ^⊥) ^⋏ (y₂ ^🡒 ^⊥)) ^🡒 ^⊥
  all {_} := fun _ ys ↦ ^∀ ys.[0]
  exs {_} := fun _ ys ↦ (^∀ (ys.[0] ^🡒 ^⊥)) ^🡒 ^⊥
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end DoubleNegationᵢ

open DoubleNegationᵢ

variable (L)

/-- The Gödel–Gentzen translation on codes, from classical to intuitionistic formulas. -/
noncomputable def doubleNegationᵢ (p : V) : V := DoubleNegationᵢ.construction.result L 0 p

noncomputable def doubleNegationᵢGraph : 𝚺ᴬ₁.Semisentence 2 :=
  DoubleNegationᵢ.blueprint.result L |>.rew (Rew.subst ![#0, ‘0’, #1])

variable {L}

instance doubleNegationᵢ.defined :
    𝚺ᴬ₁-Function₁[V] doubleNegationᵢ L via doubleNegationᵢGraph L := .mk fun v ↦ by
  simpa [doubleNegationᵢGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    using! DoubleNegationᵢ.construction.result_defined.defined ![v 0, 0, v 1]

instance doubleNegationᵢ.definable : 𝚺ᴬ₁-Function₁[V] doubleNegationᵢ L :=
  doubleNegationᵢ.defined.to_definable

instance doubleNegationᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] doubleNegationᵢ L :=
  doubleNegationᵢ.definable.of_sigmaOne

@[simp, grind =]
lemma doubleNegationᵢ_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    doubleNegationᵢ L (^rel k R v) = ((^rel k R v) ^🡒 ^⊥) ^🡒 ^⊥ := by
  simp [doubleNegationᵢ, hR, hv, DoubleNegationᵢ.construction]

@[simp, grind =]
lemma doubleNegationᵢ_nrel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    doubleNegationᵢ L (^nrel k R v) = (^rel k R v) ^🡒 ^⊥ := by
  simp [doubleNegationᵢ, hR, hv, DoubleNegationᵢ.construction]

@[simp, grind =]
lemma doubleNegationᵢ_verum : doubleNegationᵢ L (^⊤ : V) = ^⊥ ^🡒 ^⊥ := by
  simp [doubleNegationᵢ, DoubleNegationᵢ.construction]

@[simp, grind =]
lemma doubleNegationᵢ_falsum : doubleNegationᵢ L (^⊥ : V) = ^⊥ := by
  simp [doubleNegationᵢ, DoubleNegationᵢ.construction]

@[simp, grind =]
lemma doubleNegationᵢ_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    doubleNegationᵢ L (p ^⋏ q) = doubleNegationᵢ L p ^⋏ doubleNegationᵢ L q := by
  simp [doubleNegationᵢ, hp, hq, DoubleNegationᵢ.construction]

@[simp, grind =]
lemma doubleNegationᵢ_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    doubleNegationᵢ L (p ^⋎ q) =
      ((doubleNegationᵢ L p ^🡒 ^⊥) ^⋏ (doubleNegationᵢ L q ^🡒 ^⊥)) ^🡒 ^⊥ := by
  simp [doubleNegationᵢ, hp, hq, DoubleNegationᵢ.construction]

@[simp, grind =]
lemma doubleNegationᵢ_all {p : V} (hp : IsUFormula L p) :
    doubleNegationᵢ L (^∀ p) = ^∀ (doubleNegationᵢ L p) := by
  simp [doubleNegationᵢ, hp, DoubleNegationᵢ.construction]

@[simp, grind =]
lemma doubleNegationᵢ_exs {p : V} (hp : IsUFormula L p) :
    doubleNegationᵢ L (^∃ p) = (^∀ (doubleNegationᵢ L p ^🡒 ^⊥)) ^🡒 ^⊥ := by
  simp [doubleNegationᵢ, hp, DoubleNegationᵢ.construction]

@[simp, grind .]
lemma IsUFormula.doubleNegationᵢ {p : V} (h : IsUFormula L p) :
    IsUFormulaᵢ L (Bootstrapping.doubleNegationᵢ L p) := by
  induction h using IsUFormula.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all

@[simp, grind =]
lemma bvᵢ_doubleNegationᵢ {p : V} (h : IsUFormula L p) :
    bvᵢ L (doubleNegationᵢ L p) = bv L p := by
  induction h using IsUFormula.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all

@[simp, grind .]
lemma IsSemiformula.doubleNegationᵢ {n p : V} (h : IsSemiformula L n p) :
    IsSemiformulaᵢ L n (Bootstrapping.doubleNegationᵢ L p) :=
  ⟨h.isUFormula.doubleNegationᵢ, by simpa [h.isUFormula] using h.bv_le⟩

@[grind .]
lemma depthᵢ_doubleNegationᵢ_le (p : V) :
    depthᵢ L (doubleNegationᵢ L p) ≤ 3 * formulaComplexity L p + 2 := by
  by_cases h : IsUFormula L p
  swap
  · have e : doubleNegationᵢ L p = 0 := DoubleNegationᵢ.construction.result_prop_not _ h
    simp [e, depthᵢ_eq_zero_of_not_isUFormulaᵢ]
  have h₁ {a b : V} (h : a ≤ b) : 3 * a + 2 ≤ 3 * b + 2 := by gcongr
  have h₂ {a b c d : V} (h : a ≤ 3 * b + 2) (h' : c ≤ 3 * d + 2) : max a c ≤ 3 * max b d + 2 :=
    max_le (h.trans <| h₁ <| le_max_left b d) (h'.trans <| h₁ <| le_max_right b d)
  have e (a : V) : 3 * (a + 1) + 2 = 3 * a + 2 + 1 + 1 + 1 := by
    rw [mul_add, mul_one, ← two_add_one_eq_three, ← one_add_one_eq_two]
    abel
  induction h using IsUFormula.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv => simp [hR, hv, one_add_one_eq_two]
  | nrel k R v hR hv => simp [hR, hv]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq =>
    rw [doubleNegationᵢ_and hp hq, depthᵢ_and hp.doubleNegationᵢ hq.doubleNegationᵢ,
      formulaComplexity_and hp hq, e]
    exact (h₂ ihp ihq).trans <| by simp [add_assoc]
  | or p q hp hq ihp ihq =>
    have e' : depthᵢ L (doubleNegationᵢ L (p ^⋎ q)) =
        max (depthᵢ L (doubleNegationᵢ L p)) (depthᵢ L (doubleNegationᵢ L q)) + 1 + 1 := by
      simp [hp, hq, max_add_add_right]
    rw [e', formulaComplexity_or hp hq, e]
    exact (add_le_add_left (add_le_add_left (h₂ ihp ihq) 1) 1).trans <| by simp
  | all p hp ih =>
    rw [doubleNegationᵢ_all hp, depthᵢ_all hp.doubleNegationᵢ, formulaComplexity_all hp, e]
    exact (add_le_add_left ih 1).trans <| by simp [add_assoc]
  | exs p hp ih =>
    have e' : depthᵢ L (doubleNegationᵢ L (^∃ p)) = depthᵢ L (doubleNegationᵢ L p) + 1 + 1 + 1 := by
      simp [hp]
    rw [e', formulaComplexity_ex hp, e]
    gcongr

@[grind =]
lemma shiftᵢ_doubleNegationᵢ {p : V} (h : IsUFormula L p) :
    shiftᵢ L (doubleNegationᵢ L p) = doubleNegationᵢ L (shift L p) := by
  induction h using IsUFormula.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all

lemma substᵢ_doubleNegationᵢ {n m w p : V} (hp : IsSemiformula L n p) :
    IsSemitermVec L n m w →
    substᵢ L w (doubleNegationᵢ L p) = doubleNegationᵢ L (subst L w p) := by
  induction hp using IsSemiformula.pi1_structural_induction generalizing m w with
  | definable => definability
  | rel n k R v hR hv =>
    intro hw
    have hv' := hw.termSubstVec hv
    simp [hR, hv.isUTerm, hv'.isUTerm]
  | nrel n k R v hR hv =>
    intro hw
    have hv' := hw.termSubstVec hv
    simp [hR, hv.isUTerm, hv'.isUTerm]
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    intro hw
    simp [hp.isUFormula, hq.isUFormula, (hp.subst hw).isUFormula, (hq.subst hw).isUFormula,
      ihp hw, ihq hw]
  | or n p q hp hq ihp ihq =>
    intro hw
    simp [hp.isUFormula, hq.isUFormula, (hp.subst hw).isUFormula, (hq.subst hw).isUFormula,
      ihp hw, ihq hw]
  | all n p hp ih =>
    intro hw
    simp [hp.isUFormula, (hp.subst hw.qVec).isUFormula, ih hw.qVec]
  | exs n p hp ih =>
    intro hw
    simp [hp.isUFormula, (hp.subst hw.qVec).isUFormula, ih hw.qVec]

lemma substs1ᵢ_doubleNegationᵢ {n t p : V} (ht : IsSemiterm L n t) (hp : IsSemiformula L 1 p) :
    substs1ᵢ L t (doubleNegationᵢ L p) = doubleNegationᵢ L (substs1 L t p) :=
  substᵢ_doubleNegationᵢ hp (m := n) (by simp [ht])

@[grind =]
lemma freeᵢ_doubleNegationᵢ {p : V} (hp : IsSemiformula L 1 p) :
    freeᵢ L (doubleNegationᵢ L p) = doubleNegationᵢ L (free L p) := by
  rw [freeᵢ, shiftᵢ_doubleNegationᵢ hp.isUFormula,
    substs1ᵢ_doubleNegationᵢ (n := 0) (by simp) hp.shift, free]

@[grind =]
lemma doubleNegationᵢ_qqAlls {p : V} (hp : IsUFormula L p) (k : V) :
    doubleNegationᵢ L (qqAlls p k) = qqAlls (doubleNegationᵢ L p) k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [hp, ih]

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable] {n : ℕ}

@[grind =]
lemma Semiformula.quote_doubleNegation (φ : Semiproposition L n) :
    (⌜φᴺ⌝ : V) = doubleNegationᵢ L ⌜φ⌝ := by
  induction φ using Semiformula.rec' <;> simp [Semiformula.quote_def, Semiformulaᵢ.quote_rel,
    Semiformulaᵢ.neg_def, *]

@[grind =]
lemma Sentence.quote_doubleNegation (σ : Semisentence L n) :
    (⌜σᴺ⌝ : V) = doubleNegationᵢ L ⌜σ⌝ := by
  rw [Sentenceᵢ.quote_def, Semiformula.emb_doubleNegation, Semiformula.quote_doubleNegation,
    Sentence.quote_def]

end FFL.FirstOrder
