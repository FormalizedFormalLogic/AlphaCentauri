module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Coding

/-!
# The depth of intuitionistic formulas

The nesting of implications and quantifiers in an intuitionistic formula, and the corresponding
function on codes inside a model of `𝗜𝚺₁`.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

namespace Semiformulaᵢ

variable {L : Language} {ξ : Type*} {n : ℕ}

/-- The nesting of implications and quantifiers. Conjunctions and disjunctions are not counted, in
contrast to `Semiformulaᵢ.complexity`. -/
def depth {n : ℕ} : Semiformulaᵢ L ξ n → ℕ
  | falsum => 0
  | rel _ _ => 0
  | and φ ψ | or φ ψ => max φ.depth ψ.depth
  | imp φ ψ => max φ.depth ψ.depth + 1
  | all φ | exs φ => φ.depth + 1

@[simp, grind =]
lemma depth_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : (rel r v).depth = 0 := rfl

@[simp, grind =]
lemma depth_falsum : (⊥ : Semiformulaᵢ L ξ n).depth = 0 := rfl

@[simp, grind =]
lemma depth_and (φ ψ : Semiformulaᵢ L ξ n) : (φ ⋏ ψ).depth = max φ.depth ψ.depth := rfl

@[simp, grind =]
lemma depth_or (φ ψ : Semiformulaᵢ L ξ n) : (φ ⋎ ψ).depth = max φ.depth ψ.depth := rfl

@[simp, grind =]
lemma depth_imp (φ ψ : Semiformulaᵢ L ξ n) : (φ 🡒 ψ).depth = max φ.depth ψ.depth + 1 := rfl

@[simp, grind =]
lemma depth_all (φ : Semiformulaᵢ L ξ (n + 1)) : (∀¹ φ).depth = φ.depth + 1 := rfl

@[simp, grind =]
lemma depth_exs (φ : Semiformulaᵢ L ξ (n + 1)) : (∃¹ φ).depth = φ.depth + 1 := rfl

@[simp, grind =]
lemma depth_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformulaᵢ L ξ₁ n₁) :
    (ω ▹ φ).depth = φ.depth := by
  induction φ using rec' generalizing n₂ <;> simp_all [rew_rel]

end Semiformulaᵢ

namespace Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace Depthᵢ

def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y param k R v. y = 0”
  falsum := .mkSigma “y param. y = 0”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !max.dfn y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !max.dfn y y₁ y₂”
  imp := .mkSigma “y param p₁ p₂ y₁ y₂. ∃ m, !max.dfn m y₁ y₂ ∧ y = m + 1”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ y = y₁ + 1”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ y = y₁ + 1”

noncomputable def construction : UformulaRec1ᵢ.Construction V blueprint where
  rel _ := fun _ _ _ ↦ 0
  falsum _ := 0
  and _ := fun _ _ y₁ y₂ ↦ max y₁ y₂
  or _ := fun _ _ y₁ y₂ ↦ max y₁ y₂
  imp _ := fun _ _ y₁ y₂ ↦ max y₁ y₂ + 1
  all _ := fun _ ys ↦ ys.[0] + 1
  exs _ := fun _ ys ↦ ys.[0] + 1
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Depthᵢ

open Depthᵢ

variable (L) in
/-- The depth of the formula with code `p`, and `0` if `p` is not the code of a formula. -/
noncomputable def depthᵢ (p : V) : V := construction.result L 0 p

variable (L) in
noncomputable def depthᵢGraph : 𝚺ᴬ₁.Semisentence 2 :=
  blueprint.result L |>.rew (Rew.subst ![#0, ‘0’, #1])

instance depthᵢ.defined : 𝚺ᴬ₁-Function₁[V] depthᵢ L via depthᵢGraph L := .mk fun v ↦ by
  simpa [depthᵢGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    using! construction.result_defined.defined ![v 0, 0, v 1]

instance depthᵢ.definable : 𝚺ᴬ₁-Function₁[V] depthᵢ L := depthᵢ.defined.to_definable

instance depthᵢ.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Function₁[V] depthᵢ L :=
  depthᵢ.definable.of_sigmaOne

variable {p q : V}

@[simp, grind =]
lemma depthᵢ_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    depthᵢ L (^rel k R v) = 0 := by simp [depthᵢ, hR, hv, construction]

@[simp, grind =]
lemma depthᵢ_falsum : depthᵢ L (^⊥ : V) = 0 := by simp [depthᵢ, construction]

@[simp, grind =]
lemma depthᵢ_and (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    depthᵢ L (p ^⋏ q) = max (depthᵢ L p) (depthᵢ L q) := by
  simp [depthᵢ, hp, hq, construction]

@[simp, grind =]
lemma depthᵢ_or (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    depthᵢ L (p ^⋎ q) = max (depthᵢ L p) (depthᵢ L q) := by
  simp [depthᵢ, hp, hq, construction]

@[simp, grind =]
lemma depthᵢ_imp (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    depthᵢ L (p ^🡒 q) = max (depthᵢ L p) (depthᵢ L q) + 1 := by
  simp [depthᵢ, hp, hq, construction]

@[simp, grind =]
lemma depthᵢ_all (hp : IsUFormulaᵢ L p) : depthᵢ L (^∀ p) = depthᵢ L p + 1 := by
  simp [depthᵢ, hp, construction]

@[simp, grind =]
lemma depthᵢ_exs (hp : IsUFormulaᵢ L p) : depthᵢ L (^∃ p) = depthᵢ L p + 1 := by
  simp [depthᵢ, hp, construction]

@[grind =]
lemma depthᵢ_eq_zero_of_not_isUFormulaᵢ (h : ¬IsUFormulaᵢ L p) : depthᵢ L p = 0 :=
  construction.result_prop_not _ h

@[simp, grind .]
lemma depthᵢ_le_self (p : V) : depthᵢ L p ≤ p := by
  by_cases hp : IsUFormulaᵢ L p
  · induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
    | definable => definability
    | rel k R v hR hv => simp [hR, hv]
    | falsum => simp
    | and p q hp hq ihp ihq =>
      rw [depthᵢ_and hp hq]
      exact max_le (ihp.trans (by simp [le_of_lt])) (ihq.trans (by simp [le_of_lt]))
    | or p q hp hq ihp ihq =>
      rw [depthᵢ_or hp hq]
      exact max_le (ihp.trans (by simp [le_of_lt])) (ihq.trans (by simp [le_of_lt]))
    | imp p q hp hq ihp ihq =>
      rw [depthᵢ_imp hp hq]
      apply lt_iff_succ_le.mp
      exact max_lt (ihp.trans_lt (by simp)) (ihq.trans_lt (by simp))
    | all p hp ih =>
      rw [depthᵢ_all hp]
      exact lt_iff_succ_le.mp <| ih.trans_lt (by simp)
    | exs p hp ih =>
      rw [depthᵢ_exs hp]
      exact lt_iff_succ_le.mp <| ih.trans_lt (by simp)
  · simp [depthᵢ_eq_zero_of_not_isUFormulaᵢ hp]

@[simp, grind =]
lemma depthᵢ_shiftᵢ (p : V) : depthᵢ L (shiftᵢ L p) = depthᵢ L p := by
  by_cases hp : IsUFormulaᵢ L p
  · induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
    | definable => definability
    | _ => simp_all
  · rw [shiftᵢ_not_uformula hp]
    simp [depthᵢ_eq_zero_of_not_isUFormulaᵢ, hp]

@[simp, grind =]
lemma depthᵢ_shiftIterᵢ (p m : V) : depthᵢ L (shiftIterᵢ L p m) = depthᵢ L p := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih => simp [shiftIterᵢ_succ, ih]

lemma depthᵢ_substᵢ {n m w : V} (hp : IsSemiformulaᵢ L n p) (hw : IsSemitermVec L n m w) :
    depthᵢ L (substᵢ L w p) = depthᵢ L p := by
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing m w with
  | definable => definability
  | rel n k R v hR hv => simp [hR, hv.isUTerm, (hw.termSubstVec hv).isUTerm]
  | falsum => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.subst hw).isUFormulaᵢ, (hq.subst hw).isUFormulaᵢ,
      ihp hw, ihq hw]
  | all n p hp ih | exs n p hp ih =>
    simp [hp.isUFormulaᵢ, (hp.subst hw.qVec).isUFormulaᵢ, ih hw.qVec]

@[grind =>]
lemma depthᵢ_substs1ᵢ {n t : V} (ht : IsSemiterm L n t) (hp : IsSemiformulaᵢ L 1 p) :
    depthᵢ L (substs1ᵢ L t p) = depthᵢ L p :=
  depthᵢ_substᵢ hp (m := n) (by simp [ht])

@[grind =]
lemma depthᵢ_freeᵢ (hp : IsSemiformulaᵢ L 1 p) : depthᵢ L (freeᵢ L p) = depthᵢ L p := by
  rw [freeᵢ, depthᵢ_substs1ᵢ (n := 0) (by simp) hp.shift, depthᵢ_shiftᵢ]

@[simp, grind =]
lemma _root_.FFL.FirstOrder.Semiformulaᵢ.depthᵢ_quote {n : ℕ} (φ : Semipropositionᵢ L n) :
    depthᵢ L (⌜φ⌝ : V) = φ.depth := by
  induction φ using Semiformulaᵢ.rec' <;> simp_all [Semiformulaᵢ.quote_rel]

@[simp, grind =]
lemma _root_.FFL.FirstOrder.Sentenceᵢ.depthᵢ_quote {n : ℕ} (σ : Semisentenceᵢ L n) :
    depthᵢ L (⌜σ⌝ : V) = σ.depth := by simp [Sentenceᵢ.quote_def, Rewriting.emb]

end Arithmetic.Bootstrapping

end FFL.FirstOrder
