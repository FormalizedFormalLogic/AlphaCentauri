module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-!
# Operations on codes of intuitionistic formulas

The shift `shiftᵢ`, the substitution `substᵢ`, the substitution of a single term `substs1ᵢ`, and
`freeᵢ` on codes of intuitionistic formulas inside a model of `𝗜𝚺₁`. The operations on codes of
terms are those of classical formulas.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Shift function -/

section shift

namespace Shiftᵢ

variable (L)

noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y param k R v. ∃ v', !(termShiftVecGraph L) v' k v ∧ !qqRelDef y k R v'”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  imp := .mkSigma “y param p₁ p₂ y₁ y₂. !qqImpDef y y₁ y₂”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”

noncomputable def construction : UformulaRec1ᵢ.Construction V (blueprint L) where
  rel {_} := fun k R v ↦ ^rel k R (termShiftVec L k v)
  falsum {_} := ^⊥
  and {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  imp {_} := fun _ _ y₁ y₂ ↦ y₁ ^🡒 y₂
  all {_} := fun _ ys ↦ ^∀ ys.[0]
  exs {_} := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Shiftᵢ

open Shiftᵢ

variable (L)

noncomputable def shiftᵢ (p : V) : V := (Shiftᵢ.construction L).result L 0 p

noncomputable def shiftᵢGraph : 𝚺ᴬ₁.Semisentence 2 :=
  Shiftᵢ.blueprint L |>.result L |>.rew (Rew.subst ![#0, ‘0’, #1])

variable {L}

section

instance shiftᵢ.defined : 𝚺ᴬ₁-Function₁[V] shiftᵢ L via shiftᵢGraph L := .mk fun v ↦ by
  simpa [shiftᵢGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! (Shiftᵢ.construction L).result_defined.defined ![v 0, 0, v 1]

instance shiftᵢ.definable : 𝚺ᴬ₁-Function₁[V] shiftᵢ L := shiftᵢ.defined.to_definable

instance shiftᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] shiftᵢ L :=
  shiftᵢ.definable.of_sigmaOne

end

@[simp, grind =]
lemma shiftᵢ_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    shiftᵢ L (^rel k R v) = ^rel k R (termShiftVec L k v) := by
  simp [shiftᵢ, hR, hv, Shiftᵢ.construction]

@[simp, grind =]
lemma shiftᵢ_falsum : shiftᵢ L (^⊥ : V) = ^⊥ := by simp [shiftᵢ, Shiftᵢ.construction]

@[simp, grind =]
lemma shiftᵢ_and {p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    shiftᵢ L (p ^⋏ q) = shiftᵢ L p ^⋏ shiftᵢ L q := by simp [shiftᵢ, hp, hq, Shiftᵢ.construction]

@[simp, grind =]
lemma shiftᵢ_or {p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    shiftᵢ L (p ^⋎ q) = shiftᵢ L p ^⋎ shiftᵢ L q := by simp [shiftᵢ, hp, hq, Shiftᵢ.construction]

@[simp, grind =]
lemma shiftᵢ_imp {p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    shiftᵢ L (p ^🡒 q) = shiftᵢ L p ^🡒 shiftᵢ L q := by simp [shiftᵢ, hp, hq, Shiftᵢ.construction]

@[simp, grind =]
lemma shiftᵢ_all {p : V} (hp : IsUFormulaᵢ L p) :
    shiftᵢ L (^∀ p) = ^∀ (shiftᵢ L p) := by simp [shiftᵢ, hp, Shiftᵢ.construction]

@[simp, grind =]
lemma shiftᵢ_exs {p : V} (hp : IsUFormulaᵢ L p) :
    shiftᵢ L (^∃ p) = ^∃ (shiftᵢ L p) := by simp [shiftᵢ, hp, Shiftᵢ.construction]

lemma shiftᵢ_not_uformula {x : V} (h : ¬IsUFormulaᵢ L x) :
    shiftᵢ L x = 0 := (Shiftᵢ.construction L).result_prop_not _ h

lemma IsUFormulaᵢ.shift {p : V} : IsUFormulaᵢ L p → IsUFormulaᵢ L (shiftᵢ L p) := by
  intro h
  induction h using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all

lemma IsUFormulaᵢ.bv_shift {p : V} : IsUFormulaᵢ L p → bvᵢ L (shiftᵢ L p) = bvᵢ L p := by
  intro h
  induction h using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all [IsUFormulaᵢ.shift]

lemma IsSemiformulaᵢ.shift {n p : V} :
    IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n (shiftᵢ L p) := by
  intro h
  induction h using IsSemiformulaᵢ.sigma1_structural_induction with
  | definable => definability
  | rel n k r v hr hv => simp [hr, hv.isUTerm]
  | falsum => simp
  | and n p q hp hq ihp ihq => simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | or n p q hp hq ihp ihq => simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | imp n p q hp hq ihp ihq => simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | all n p hp ihp => simp [hp.isUFormulaᵢ, ihp]
  | exs n p hp ihp => simp [hp.isUFormulaᵢ, ihp]

@[simp, grind =]
lemma IsUFormulaᵢ.shift_iff {p : V} :
    IsUFormulaᵢ L (shiftᵢ L p) ↔ IsUFormulaᵢ L p := by
  constructor
  · intro h; by_contra hp
    simp [shiftᵢ_not_uformula hp] at h
  · exact IsUFormulaᵢ.shift

@[simp, grind =]
lemma IsSemiformulaᵢ.shift_iff {n p : V} :
    IsSemiformulaᵢ L n (shiftᵢ L p) ↔ IsSemiformulaᵢ L n p :=
  ⟨fun h ↦ by
    have : IsUFormulaᵢ L p := by by_contra hp; simp [shiftᵢ_not_uformula hp] at h
    exact ⟨this, by simpa [this.bv_shift] using h.bv_le⟩,
    IsSemiformulaᵢ.shift⟩

end shift

/-! ### Substitution function -/

section subst

namespace Substsᵢ

variable (L)

noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y param k R v. ∃ v', !(termSubstVecGraph L) v' k param v ∧ !qqRelDef y k R v'”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  imp := .mkSigma “y param p₁ p₂ y₁ y₂. !qqImpDef y y₁ y₂”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”
  allChanges := .mkSigma “param' param i. !(qVecGraph L) param' param”
  exsChanges := .mkSigma “param' param i. !(qVecGraph L) param' param”

noncomputable def construction : UformulaRec1ᵢ.Construction V (blueprint L) where
  rel (param) := fun k R v ↦ ^rel k R (termSubstVec L k param v)
  falsum _ := ^⊥
  and _ := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _ := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  imp _ := fun _ _ y₁ y₂ ↦ y₁ ^🡒 y₂
  all _ := fun _ ys ↦ ^∀ ys.[0]
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  allChanges (param) _ := qVec L param
  exsChanges (param) _ := qVec L param
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]
  -- Letting `simp` apply `Semiformula.eval_substs` here overflows memory.
  allChanges_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    rw [Semiformula.eval_substs]
    simp [qVec.defined.df]
  exChanges_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    rw [Semiformula.eval_substs]
    simp [qVec.defined.df]

end Substsᵢ

open Substsᵢ

variable (L)

noncomputable def substᵢ (w p : V) : V := (Substsᵢ.construction L).result L w p

noncomputable def substᵢGraph : 𝚺ᴬ₁.Semisentence 3 := (Substsᵢ.blueprint L).result L

variable {L}

section

instance substᵢ.defined : 𝚺ᴬ₁-Function₂[V] substᵢ L via substᵢGraph L :=
  (Substsᵢ.construction L).result_defined

instance substᵢ.definable : 𝚺ᴬ₁-Function₂[V] substᵢ L := substᵢ.defined.to_definable

instance substᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₂[V] substᵢ L :=
  substᵢ.definable.of_sigmaOne

attribute [irreducible] substᵢGraph

end

@[simp, grind =]
lemma substᵢ_rel {w k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    substᵢ L w (^rel k R v) = ^rel k R (termSubstVec L k w v) := by
  simp [substᵢ, hR, hv, Substsᵢ.construction]

@[simp, grind =]
lemma substᵢ_falsum (w : V) : substᵢ L w ^⊥ = ^⊥ := by simp [substᵢ, Substsᵢ.construction]

@[simp, grind =]
lemma substᵢ_and {w p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    substᵢ L w (p ^⋏ q) = substᵢ L w p ^⋏ substᵢ L w q := by
  simp [substᵢ, hp, hq, Substsᵢ.construction]

@[simp, grind =]
lemma substᵢ_or {w p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    substᵢ L w (p ^⋎ q) = substᵢ L w p ^⋎ substᵢ L w q := by
  simp [substᵢ, hp, hq, Substsᵢ.construction]

@[simp, grind =]
lemma substᵢ_imp {w p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    substᵢ L w (p ^🡒 q) = substᵢ L w p ^🡒 substᵢ L w q := by
  simp [substᵢ, hp, hq, Substsᵢ.construction]

@[simp, grind =]
lemma substᵢ_all {w p : V} (hp : IsUFormulaᵢ L p) :
    substᵢ L w (^∀ p) = ^∀ (substᵢ L (qVec L w) p) := by
  simp [substᵢ, hp, Substsᵢ.construction]

@[simp, grind =]
lemma substᵢ_exs {w p : V} (hp : IsUFormulaᵢ L p) :
    substᵢ L w (^∃ p) = ^∃ (substᵢ L (qVec L w) p) := by
  simp [substᵢ, hp, Substsᵢ.construction]

lemma isUFormulaᵢ_subst_ISigma1.sigma1_succ_induction {P : V → V → V → Prop}
    (hP : 𝚺ᴬ₁-Relation₃ P)
    (hRel : ∀ w k R v, L.IsRel k R → IsUTermVec L k v →
        P w (^rel k R v) (^rel k R (termSubstVec L k w v)))
    (hfalsum : ∀ w, P w ^⊥ ^⊥)
    (hand : ∀ w p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q →
      P w p (substᵢ L w p) → P w q (substᵢ L w q) → P w (p ^⋏ q) (substᵢ L w p ^⋏ substᵢ L w q))
    (hor : ∀ w p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q →
      P w p (substᵢ L w p) → P w q (substᵢ L w q) → P w (p ^⋎ q) (substᵢ L w p ^⋎ substᵢ L w q))
    (himp : ∀ w p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q →
      P w p (substᵢ L w p) → P w q (substᵢ L w q) → P w (p ^🡒 q) (substᵢ L w p ^🡒 substᵢ L w q))
    (hall : ∀ w p, IsUFormulaᵢ L p → P (qVec L w) p (substᵢ L (qVec L w) p) →
        P w (^∀ p) (^∀ (substᵢ L (qVec L w) p)))
    (hexs : ∀ w p, IsUFormulaᵢ L p → P (qVec L w) p (substᵢ L (qVec L w) p) →
        P w (^∃ p) (^∃ (substᵢ L (qVec L w) p))) :
    ∀ {w p}, IsUFormulaᵢ L p → P w p (substᵢ L w p) := by
  suffices ∀ param p, IsUFormulaᵢ L p → P param p ((Substsᵢ.construction L).result L param p) by
    intro w p hp; simpa using! this w p hp
  apply (Substsᵢ.construction L).uformula_result_induction (P := fun param p y ↦ P param p y)
  · definability
  · intro param k R v hkR hv; simpa using! hRel param k R v hkR hv
  · intro param; simpa using! hfalsum param
  · intro param p q hp hq ihp ihq
    simpa [substᵢ] using!
      hand param p q hp hq (by simpa [substᵢ] using ihp) (by simpa [substᵢ] using ihq)
  · intro param p q hp hq ihp ihq
    simpa [substᵢ] using!
      hor param p q hp hq (by simpa [substᵢ] using ihp) (by simpa [substᵢ] using ihq)
  · intro param p q hp hq ihp ihq
    simpa [substᵢ] using!
      himp param p q hp hq (by simpa [substᵢ] using ihp) (by simpa [substᵢ] using ihq)
  · intro param p hp ihp
    simpa [hp, Substsᵢ.construction] using!
      hall param p hp (by simpa [Substsᵢ.construction] using! ihp)
  · intro param p hp ihp
    simpa [hp, Substsᵢ.construction] using!
      hexs param p hp (by simpa [Substsᵢ.construction] using! ihp)

lemma semiformulaᵢ_subst_induction {P : V → V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₄ P)
    (hRel : ∀ n w k R v, L.IsRel k R → IsSemitermVec L k n v →
        P n w (^rel k R v) (^rel k R (termSubstVec L k w v)))
    (hfalsum : ∀ n w, P n w ^⊥ ^⊥)
    (hand : ∀ n w p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q →
      P n w p (substᵢ L w p) → P n w q (substᵢ L w q) →
      P n w (p ^⋏ q) (substᵢ L w p ^⋏ substᵢ L w q))
    (hor : ∀ n w p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q →
      P n w p (substᵢ L w p) → P n w q (substᵢ L w q) →
      P n w (p ^⋎ q) (substᵢ L w p ^⋎ substᵢ L w q))
    (himp : ∀ n w p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q →
      P n w p (substᵢ L w p) → P n w q (substᵢ L w q) →
      P n w (p ^🡒 q) (substᵢ L w p ^🡒 substᵢ L w q))
    (hall : ∀ n w p, IsSemiformulaᵢ L (n + 1) p →
      P (n + 1) (qVec L w) p (substᵢ L (qVec L w) p) →
      P n w (^∀ p) (^∀ (substᵢ L (qVec L w) p)))
    (hexs : ∀ n w p, IsSemiformulaᵢ L (n + 1) p →
      P (n + 1) (qVec L w) p (substᵢ L (qVec L w) p) →
      P n w (^∃ p) (^∃ (substᵢ L (qVec L w) p))) :
    ∀ {n p w}, IsSemiformulaᵢ L n p → P n w p (substᵢ L w p) := by
  suffices ∀ param n p, IsSemiformulaᵢ L n p →
      P n param p ((Substsᵢ.construction L).result L param p) by
    intro n p w hp; simpa using! this w n p hp
  apply (Substsᵢ.construction L).semiformula_result_induction (P := fun param n p y ↦ P n param p y)
  · definability
  · intro n param k R v hkR hv; simpa using! hRel n param k R v hkR hv
  · intro n param; simpa using! hfalsum n param
  · intro n param p q hp hq ihp ihq
    simpa [substᵢ] using!
      hand n param p q hp hq (by simpa [substᵢ] using ihp) (by simpa [substᵢ] using ihq)
  · intro n param p q hp hq ihp ihq
    simpa [substᵢ] using!
      hor n param p q hp hq (by simpa [substᵢ] using ihp) (by simpa [substᵢ] using ihq)
  · intro n param p q hp hq ihp ihq
    simpa [substᵢ] using!
      himp n param p q hp hq (by simpa [substᵢ] using ihp) (by simpa [substᵢ] using ihq)
  · intro n param p hp ihp
    simpa [hp.isUFormulaᵢ, Substsᵢ.construction] using!
      hall n param p hp (by simpa [Substsᵢ.construction] using! ihp)
  · intro n param p hp ihp
    simpa [hp.isUFormulaᵢ, Substsᵢ.construction] using!
      hexs n param p hp (by simpa [Substsᵢ.construction] using! ihp)

@[simp, grind →]
lemma IsSemiformulaᵢ.subst {n p m w : V} :
    IsSemiformulaᵢ L n p → IsSemitermVec L n m w → IsSemiformulaᵢ L m (substᵢ L w p) := by
  let fw : V → V → V → V → V := fun _ w _ _ ↦ Max.max w (qVec L w)
  have hfw : 𝚺ᴬ₁-Function₄ fw := by definability
  let fn : V → V → V → V → V := fun _ _ n _ ↦ n + 1
  have hfn : 𝚺ᴬ₁-Function₄ fn := by definability
  let fm : V → V → V → V → V := fun _ _ _ m ↦ m + 1
  have hfm : 𝚺ᴬ₁-Function₄ fm := by definability
  apply bounded_all_sigma1_order_induction₃ hfw hfn hfm ?_ ?_ p w n m
  · definability
  intro p w n m ih hp hw
  rcases IsSemiformulaᵢ.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
      ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · simp [hR, hv.isUTerm, hw.termSubstVec hv]
  · simp
  · have ih₁ : IsSemiformulaᵢ L m (substᵢ L w p₁) :=
      ih p₁ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₁ hw
    have ih₂ : IsSemiformulaᵢ L m (substᵢ L w p₂) :=
      ih p₂ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₂ hw
    simp [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, ih₁, ih₂]
  · have ih₁ : IsSemiformulaᵢ L m (substᵢ L w p₁) :=
      ih p₁ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₁ hw
    have ih₂ : IsSemiformulaᵢ L m (substᵢ L w p₂) :=
      ih p₂ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₂ hw
    simp [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, ih₁, ih₂]
  · have ih₁ : IsSemiformulaᵢ L m (substᵢ L w p₁) :=
      ih p₁ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₁ hw
    have ih₂ : IsSemiformulaᵢ L m (substᵢ L w p₂) :=
      ih p₂ (by simp) w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) h₂ hw
    simp [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, ih₁, ih₂]
  · simpa [h₁.isUFormulaᵢ] using ih p₁ (by simp) (qVec L w) (by simp [fw]) (n + 1) (by simp [fn])
      (m + 1) (by simp [fm]) h₁ hw.qVec
  · simpa [h₁.isUFormulaᵢ] using ih p₁ (by simp) (qVec L w) (by simp [fw]) (n + 1) (by simp [fn])
      (m + 1) (by simp [fm]) h₁ hw.qVec

lemma substᵢ_not_uformula {w x : V} (h : ¬IsUFormulaᵢ L x) :
    substᵢ L w x = 0 := (Substsᵢ.construction L).result_prop_not _ h

lemma shiftᵢ_substᵢ {n m w p : V} (hp : IsSemiformulaᵢ L n p) :
    IsSemitermVec L n m w →
    shiftᵢ L (substᵢ L w p) = substᵢ L (termShiftVec L n w) (shiftᵢ L p) := by
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing m w with
  | definable => definability
  | rel n k R v hR hv =>
    intro hw
    rw [substᵢ_rel hR hv.isUTerm,
      shiftᵢ_rel hR (hw.termSubstVec hv).isUTerm,
      shiftᵢ_rel hR hv.isUTerm,
      substᵢ_rel hR hv.termShiftVec.isUTerm]
    simp only [qqRel_inj, true_and]
    apply nth_ext' k
      (by rw [len_termShiftVec (hw.termSubstVec hv).isUTerm])
      (by rw [len_termSubstVec hv.termShiftVec.isUTerm])
    intro i hi
    rw [nth_termShiftVec (hw.termSubstVec hv).isUTerm hi,
      nth_termSubstVec hv.isUTerm hi,
      nth_termSubstVec hv.termShiftVec.isUTerm hi,
      nth_termShiftVec hv.isUTerm hi,
      termShift_termSubsts (hv.nth hi) hw]
  | and n p q hp hq ihp ihq =>
    intro hw
    rw [substᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ,
      shiftᵢ_and (hp.subst hw).isUFormulaᵢ (hq.subst hw).isUFormulaᵢ,
      shiftᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ,
      substᵢ_and hp.shift.isUFormulaᵢ hq.shift.isUFormulaᵢ,
      ihp hw, ihq hw]
  | or n p q hp hq ihp ihq =>
    intro hw
    rw [substᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ,
      shiftᵢ_or (hp.subst hw).isUFormulaᵢ (hq.subst hw).isUFormulaᵢ,
      shiftᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ,
      substᵢ_or hp.shift.isUFormulaᵢ hq.shift.isUFormulaᵢ,
      ihp hw, ihq hw]
  | imp n p q hp hq ihp ihq =>
    intro hw
    rw [substᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ,
      shiftᵢ_imp (hp.subst hw).isUFormulaᵢ (hq.subst hw).isUFormulaᵢ,
      shiftᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ,
      substᵢ_imp hp.shift.isUFormulaᵢ hq.shift.isUFormulaᵢ,
      ihp hw, ihq hw]
  | all n p hp ih =>
    intro hw
    rw [substᵢ_all hp.isUFormulaᵢ,
      shiftᵢ_all (hp.subst hw.qVec).isUFormulaᵢ,
      shiftᵢ_all hp.isUFormulaᵢ,
      substᵢ_all hp.shift.isUFormulaᵢ,
      ih hw.qVec,
      termShift_qVec hw]
  | exs n p hp ih =>
    intro hw
    rw [substᵢ_exs hp.isUFormulaᵢ,
      shiftᵢ_exs (hp.subst hw.qVec).isUFormulaᵢ,
      shiftᵢ_exs hp.isUFormulaᵢ,
      substᵢ_exs hp.shift.isUFormulaᵢ,
      ih hw.qVec,
      termShift_qVec hw]
  | _ => simp_all

lemma substᵢ_substᵢ {l n m v w p : V} (hp : IsSemiformulaᵢ L l p) :
    IsSemitermVec L n m w → IsSemitermVec L l n v →
    substᵢ L w (substᵢ L v p) = substᵢ L (termSubstVec L l w v) p := by
  revert m w n v
  induction hp using IsSemiformulaᵢ.pi1_structural_induction with
  | definable => definability
  | rel l k R ts hR hts =>
    intro m w n v _ hv
    rw [substᵢ_rel hR hts.isUTerm,
      substᵢ_rel hR (hv.termSubstVec hts).isUTerm,
      substᵢ_rel hR hts.isUTerm]
    simp only [qqRel_inj, true_and]
    apply nth_ext' k (by rw [len_termSubstVec (hv.termSubstVec hts).isUTerm])
        (by rw [len_termSubstVec hts.isUTerm])
    intro i hi
    rw [nth_termSubstVec (hv.termSubstVec hts).isUTerm hi,
      nth_termSubstVec hts.isUTerm hi,
      nth_termSubstVec hts.isUTerm hi,
      termSubst_termSubst hv (hts.nth hi)]
  | and l p q hp hq ihp ihq =>
    intro m w n v hw hv
    rw [substᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ,
      substᵢ_and (hp.subst hv).isUFormulaᵢ (hq.subst hv).isUFormulaᵢ,
      substᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ,
      ihp hw hv, ihq hw hv]
  | or l p q hp hq ihp ihq =>
    intro m w n v hw hv
    rw [substᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ,
      substᵢ_or (hp.subst hv).isUFormulaᵢ (hq.subst hv).isUFormulaᵢ,
      substᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ,
      ihp hw hv, ihq hw hv]
  | imp l p q hp hq ihp ihq =>
    intro m w n v hw hv
    rw [substᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ,
      substᵢ_imp (hp.subst hv).isUFormulaᵢ (hq.subst hv).isUFormulaᵢ,
      substᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ,
      ihp hw hv, ihq hw hv]
  | all l p hp ih =>
    intro m w n v hw hv
    rw [substᵢ_all hp.isUFormulaᵢ,
      substᵢ_all (hp.subst hv.qVec).isUFormulaᵢ,
      substᵢ_all hp.isUFormulaᵢ,
      ih hw.qVec hv.qVec,
      termSubstVec_qVec_qVec hv hw]
  | exs l p hp ih =>
    intro m w n v hw hv
    rw [substᵢ_exs hp.isUFormulaᵢ,
      substᵢ_exs (hp.subst hv.qVec).isUFormulaᵢ,
      substᵢ_exs hp.isUFormulaᵢ,
      ih hw.qVec hv.qVec,
      termSubstVec_qVec_qVec hv hw]
  | _ => simp_all

lemma substᵢ_eq_self {n w p : V} (hp : IsSemiformulaᵢ L n p) (hw : IsSemitermVec L n n w)
    (H : ∀ i < n, w.[i] = ^#i) :
    substᵢ L w p = p := by
  have qVec_eq : ∀ n w : V, IsSemitermVec L n n w → (∀ i < n, w.[i] = ^#i) →
      ∀ i < n + 1, (qVec L w).[i] = ^#i := by
    intro n w hw H i hi
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp [qVec]
    · have hi : i < n := by simpa using hi
      simp only [qVec, nth_adjoin_succ]
      rw [nth_termBShiftVec (by simpa [hw.lh] using hw.isUTerm) (by simp [hw.lh, hi])]
      simp [H i hi]
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing w with
  | definable => definability
  | rel n k R v hR hv =>
    simp only [substᵢ_rel, qqRel_inj, true_and, hR, hv.isUTerm]
    apply nth_ext' k (by simp [*, hv.isUTerm]) (by simp [hv.lh])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, termSubst_eq_self (hv.nth hi) H]
  | and n p q hp hq ihp ihq =>
    simp [*, hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw H, ihq hw H]
  | or n p q hp hq ihp ihq =>
    simp [*, hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw H, ihq hw H]
  | imp n p q hp hq ihp ihq =>
    simp [*, hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw H, ihq hw H]
  | all n p hp ih =>
    simp [*, hp.isUFormulaᵢ, ih hw.qVec (qVec_eq n w hw H)]
  | exs n p hp ih =>
    simp [*, hp.isUFormulaᵢ, ih hw.qVec (qVec_eq n w hw H)]
  | _ => simp_all

/-- Substitution into a formula with `n` bound variables depends only on the first `n` entries. -/
lemma substᵢ_congr {n l l' m m' w w' p : V} (hp : IsSemiformulaᵢ L n p)
    (hw : IsSemitermVec L l m w) (hw' : IsSemitermVec L l' m' w') (hl : n ≤ l) (hl' : n ≤ l')
    (H : ∀ i < n, w.[i] = w'.[i]) :
    substᵢ L w p = substᵢ L w' p := by
  have term_congr : ∀ n w w' t : V, IsSemiterm L n t → (∀ i < n, w.[i] = w'.[i]) →
      termSubst L w t = termSubst L w' t := by
    intro n w w' t ht H
    induction ht using IsSemiterm.induction 𝚺 with
    | definable => definability
    | func k f v hf hv ih =>
      rw [termSubst_func hf hv.isUTerm, termSubst_func hf hv.isUTerm]
      simp only [qqFunc_inj, true_and]
      apply nth_ext' k (by rw [len_termSubstVec hv.isUTerm]) (by rw [len_termSubstVec hv.isUTerm])
      intro i hi
      rw [nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.isUTerm hi, ih i hi]
    | bvar z hz => simp [H z hz]
    | fvar => simp
  have qVec_congr : ∀ n l l' m m' w w' : V, IsSemitermVec L l m w → IsSemitermVec L l' m' w' →
      n ≤ l → n ≤ l' → (∀ i < n, w.[i] = w'.[i]) →
      ∀ i < n + 1, (qVec L w).[i] = (qVec L w').[i] := by
    intro n l l' m m' w w' hw hw' hl hl' H i hi
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp [qVec]
    · have hi : i < n := by simpa using hi
      simp only [qVec, nth_adjoin_succ]
      rw [nth_termBShiftVec (by simpa [hw.lh] using hw.isUTerm)
          (by simpa [hw.lh] using lt_of_lt_of_le hi hl),
        nth_termBShiftVec (by simpa [hw'.lh] using hw'.isUTerm)
          (by simpa [hw'.lh] using lt_of_lt_of_le hi hl'), H i hi]
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing l l' m m' w w' with
  | definable => definability
  | rel n k R v hR hv =>
    simp only [substᵢ_rel, qqRel_inj, true_and, hR, hv.isUTerm]
    apply nth_ext' k (by simp [*, hv.isUTerm]) (by simp [hv.isUTerm])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.isUTerm hi,
      term_congr n w w' _ (hv.nth hi) H]
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw hw' hl hl' H, ihq hw hw' hl hl' H]
  | or n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw hw' hl hl' H, ihq hw hw' hl hl' H]
  | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw hw' hl hl' H, ihq hw hw' hl hl' H]
  | all n p hp ih =>
    simp [hp.isUFormulaᵢ, ih hw.qVec hw'.qVec (by simpa using hl) (by simpa using hl')
      (qVec_congr n _ _ _ _ w w' hw hw' hl hl' H)]
  | exs n p hp ih =>
    simp [hp.isUFormulaᵢ, ih hw.qVec hw'.qVec (by simpa using hl) (by simpa using hl')
      (qVec_congr n _ _ _ _ w w' hw hw' hl hl' H)]

lemma substᵢ_eq_self₁ {p : V} (hp : IsSemiformulaᵢ L 1 p) :
    substᵢ L (^#0 ∷ 0) p = p := substᵢ_eq_self hp (by simp) (by simp)

end subst

/-! ### Substitution of a single term -/

section substs1

variable (L)

noncomputable def substs1ᵢ (t u : V) : V := substᵢ L ?[t] u

noncomputable def substs1ᵢGraph : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “ z t p. ∃ v, !adjoinDef v t 0 ∧ !(substᵢGraph L) z v p”

variable {L}

section

instance substs1ᵢ.defined : 𝚺ᴬ₁-Function₂[V] substs1ᵢ L via substs1ᵢGraph L :=
  .mk fun v ↦ by simp [substs1ᵢGraph]; rfl

instance substs1ᵢ.definable : 𝚺ᴬ₁-Function₂[V] substs1ᵢ L := substs1ᵢ.defined.to_definable

instance substs1ᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₂[V] substs1ᵢ L :=
  substs1ᵢ.definable.of_sigmaOne

end

lemma IsSemiformulaᵢ.substs1 {n t p : V} (ht : IsSemiterm L n t) (hp : IsSemiformulaᵢ L 1 p) :
    IsSemiformulaᵢ L n (substs1ᵢ L t p) :=
  IsSemiformulaᵢ.subst hp (by simp [ht])

end substs1

/-! ### Free function -/

section free

variable (L)

noncomputable def freeᵢ (p : V) : V := substs1ᵢ L ^&0 (shiftᵢ L p)

noncomputable def freeᵢGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “q p. ∃ fz, !qqFvarDef fz 0 ∧ ∃ sp, !(shiftᵢGraph L) sp p ∧ !(substs1ᵢGraph L) q fz sp”

variable {L}

section

instance freeᵢ.defined : 𝚺ᴬ₁-Function₁[V] freeᵢ L via freeᵢGraph L :=
  .mk fun v ↦ by simp [freeᵢGraph, freeᵢ]

instance freeᵢ.definable : 𝚺ᴬ₁-Function₁[V] freeᵢ L := freeᵢ.defined.to_definable

instance freeᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] freeᵢ L := freeᵢ.definable.of_sigmaOne

end

@[simp, grind .]
lemma IsSemiformulaᵢ.free {p : V} (hp : IsSemiformulaᵢ L 1 p) : IsFormulaᵢ L (freeᵢ L p) :=
  IsSemiformulaᵢ.substs1 (by simp) hp.shift

@[simp, grind =]
lemma freeᵢ_falsum : freeᵢ L (^⊥ : V) = ^⊥ := by simp [freeᵢ, substs1ᵢ]

@[simp, grind =]
lemma freeᵢ_and {p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    freeᵢ L (p ^⋏ q) = freeᵢ L p ^⋏ freeᵢ L q := by
  simp [freeᵢ, substs1ᵢ, hp, hq, hp.shift, hq.shift]

@[simp, grind =]
lemma freeᵢ_imp {p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    freeᵢ L (p ^🡒 q) = freeᵢ L p ^🡒 freeᵢ L q := by
  simp [freeᵢ, substs1ᵢ, hp, hq, hp.shift, hq.shift]

end free

end FFL.FirstOrder.Arithmetic.Bootstrapping
