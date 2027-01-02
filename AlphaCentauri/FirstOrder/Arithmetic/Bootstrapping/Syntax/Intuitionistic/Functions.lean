module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-!
# Operations on codes of intuitionistic formulas

The shift `shiftᵢ` and its iteration `shiftIterᵢ`, the substitution `substᵢ`, the substitution of a
single term `substs1ᵢ`, and `freeᵢ` on codes of intuitionistic formulas inside a model of `𝗜𝚺₁`. The
operations on codes of terms are those of classical formulas.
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
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing l l' m m' w w' with
  | definable => definability
  | rel n k R v hR hv =>
    simp only [substᵢ_rel, qqRel_inj, true_and, hR, hv.isUTerm]
    apply nth_ext' k (by simp [*, hv.isUTerm]) (by simp [hv.isUTerm])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.isUTerm hi,
      termSubst_congr (hv.nth hi) H]
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw hw' hl hl' H, ihq hw hw' hl hl' H]
  | or n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw hw' hl hl' H, ihq hw hw' hl hl' H]
  | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hw hw' hl hl' H, ihq hw hw' hl hl' H]
  | all n p hp ih =>
    simp [hp.isUFormulaᵢ, ih hw.qVec hw'.qVec (by simpa using hl) (by simpa using hl')
      (qVec_congr hw.isUTerm hw'.isUTerm hl hl' H)]
  | exs n p hp ih =>
    simp [hp.isUFormulaᵢ, ih hw.qVec hw'.qVec (by simpa using hl) (by simpa using hl')
      (qVec_congr hw.isUTerm hw'.isUTerm hl hl' H)]

lemma substᵢ_eq_self₀ {n m w p : V} (hp : IsSemiformulaᵢ L 0 p) (hw : IsSemitermVec L n m w) :
    substᵢ L w p = p := by
  have h : substᵢ L w p = substᵢ L 0 p :=
    substᵢ_congr hp hw (.empty (L := L) 0) zero_le zero_le (by simp)
  rw [h, substᵢ_eq_self hp (by simp) (by simp)]

lemma substᵢ_eq_self₁ {p : V} (hp : IsSemiformulaᵢ L 1 p) :
    substᵢ L (^#0 ∷ 0) p = p := substᵢ_eq_self hp (by simp) (by simp)

lemma exists_eq_imp_of_substᵢ_eq {w p q₁ q₂ : V} (hp : IsUFormulaᵢ L p)
    (h : substᵢ L w p = q₁ ^🡒 q₂) :
    ∃ p₁ p₂, p = p₁ ^🡒 p₂ ∧ substᵢ L w p₁ = q₁ ∧ substᵢ L w p₂ = q₂ := by
  rcases hp.case with (⟨_, _, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;>
  simp_all <;>
  simp_all [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs]

lemma exists_eq_all_of_substᵢ_eq {w p q : V} (hp : IsUFormulaᵢ L p)
    (h : substᵢ L w p = ^∀ q) : ∃ p₁, p = ^∀ p₁ ∧ substᵢ L (qVec L w) p₁ = q := by
  rcases hp.case with (⟨_, _, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;>
  simp_all <;>
  simp_all [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs]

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

lemma substs1ᵢ_substᵢ_qVec {n t w p : V} (hp : IsSemiformulaᵢ L (n + 1) p)
    (hw : IsSemitermVec L n 0 w) (ht : IsTerm L t) :
    substs1ᵢ L t (substᵢ L (qVec L w) p) = substᵢ L (t ∷ w) p := by
  rw [substs1ᵢ, substᵢ_substᵢ (m := 0) hp (by simp [ht]) hw.qVec]
  congr 1
  rw [qVec, hw.lh, termSubstVec_cons (by simp) hw.termBShiftVec.isUTerm]
  congr 1
  · simp
  · apply nth_ext' n (len_termSubstVec hw.termBShiftVec.isUTerm) hw.lh
    intro i hi
    rw [nth_termSubstVec hw.termBShiftVec.isUTerm hi, nth_termBShiftVec hw.isUTerm hi,
      substs_cons_bShift (hw.nth hi)]
    exact termSubst_eq_self (hw.nth hi) (by simp)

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

/-- Instantiating the outermost bound variable with `t` after a substitution under a quantifier. -/
lemma termSubstVec_cons_qVec {k n t u w : V} (hw : IsSemitermVec L k n w) :
    termSubstVec L (k + 1) (t ∷ u) (qVec L w) = t ∷ termSubstVec L k u w := by
  have hq : IsSemitermVec L (k + 1) (n + 1) (qVec L w) := hw.qVec
  apply nth_ext' (k + 1) (by rw [len_termSubstVec hq.isUTerm]) (by simp [hw.isUTerm])
  intro i hi
  rw [nth_termSubstVec hq.isUTerm hi]
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp [qVec]
  · have hi : i < k := by simpa using hi
    simp only [qVec, nth_adjoin_succ]
    rw [nth_termBShiftVec (by simpa [hw.lh] using hw.isUTerm) (by simp [hw.lh, hi]),
      substs_cons_bShift (hw.nth hi), nth_termSubstVec hw.isUTerm hi]

/-- Instantiating the outermost bound variable with a closed term `t` after a substitution of
closed terms. -/
lemma termSubstVec_singleton_qVec {k u : V} (hu : IsSemitermVec L k 0 u) (t : V) :
    termSubstVec L (k + 1) ?[t] (qVec L u) = t ∷ u := by
  rw [termSubstVec_cons_qVec hu]
  congr 1
  apply nth_ext' k (by simp [hu.isUTerm]) hu.lh
  intro i hi
  rw [nth_termSubstVec hu.isUTerm hi, substs_nil (hu.nth hi)]

/-- Instantiating the outermost bound variable after a substitution of closed terms. -/
lemma substs1ᵢ_substᵢ_qVec {m n t w p : V} (hp : IsSemiformulaᵢ L (n + 1) p)
    (hw : IsSemitermVec L n 0 w) (ht : IsSemiterm L m t) :
    substs1ᵢ L t (substᵢ L (qVec L w) p) = substᵢ L (t ∷ w) p := by
  have h : IsSemitermVec L 1 m (?[t] : V) := by simp [ht]
  rw [substs1ᵢ, substᵢ_substᵢ hp h (by simpa using hw.qVec), termSubstVec_singleton_qVec hw]

/-- `free` after a substitution of closed terms under a quantifier. -/
lemma freeᵢ_substᵢ_qVec {n w p : V} (hp : IsSemiformulaᵢ L (n + 1) p)
    (hw : IsSemitermVec L n 0 w) :
    freeᵢ L (substᵢ L (qVec L w) p) =
      substᵢ L (^&0 ∷ termShiftVec L n w) (shiftᵢ L p) := by
  rw [freeᵢ, shiftᵢ_substᵢ hp hw.qVec, termShift_qVec hw,
    substs1ᵢ_substᵢ_qVec (m := 0) hp.shift hw.termShiftVec (by simp)]

end free

/-! ### Iterated shift -/

section shiftIter

namespace ShiftIterᵢ

variable (L)

noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y x. y = x”
  succ := .mkSigma “y ih n x. !(shiftᵢGraph L) y ih”

noncomputable def construction : PR.Construction V (blueprint L) where
  zero := fun x ↦ x 0
  succ := fun _ _ ih ↦ shiftᵢ L ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  -- Letting `simp` apply `Semiformula.eval_substs` here overflows memory.
  succ_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    rw [Semiformula.eval_substs]
    simp [shiftᵢ.defined.df]

end ShiftIterᵢ

variable (L) in
/-- The `m`-fold shift of the code `p` of a formula. -/
noncomputable def shiftIterᵢ (p m : V) : V := (ShiftIterᵢ.construction L).result ![p] m

variable (L) in
noncomputable def shiftIterᵢGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (ShiftIterᵢ.blueprint L).resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance shiftIterᵢ.defined : 𝚺ᴬ₁-Function₂[V] shiftIterᵢ L via shiftIterᵢGraph L := .mk fun v ↦ by
  simp [(ShiftIterᵢ.construction L).result_defined_iff, shiftIterᵢGraph]
  rfl

instance shiftIterᵢ.definable : 𝚺ᴬ₁-Function₂[V] shiftIterᵢ L := shiftIterᵢ.defined.to_definable

variable {n p q : V}

@[simp, grind =]
lemma shiftIterᵢ_zero (p : V) : shiftIterᵢ L p 0 = p := by
  simp [shiftIterᵢ, ShiftIterᵢ.construction]

@[grind =]
lemma shiftIterᵢ_succ (p m : V) : shiftIterᵢ L p (m + 1) = shiftᵢ L (shiftIterᵢ L p m) := by
  simp [shiftIterᵢ, ShiftIterᵢ.construction]

@[grind .]
lemma IsSemiformulaᵢ.shiftIter (hp : IsSemiformulaᵢ L n p) (m : V) :
    IsSemiformulaᵢ L n (shiftIterᵢ L p m) := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa
  | succ m ih => simpa [shiftIterᵢ_succ] using ih.shift

@[simp, grind .]
lemma IsUFormulaᵢ.shiftIter (hp : IsUFormulaᵢ L p) (m : V) : IsUFormulaᵢ L (shiftIterᵢ L p m) :=
  (hp.isSemiformulaᵢ.shiftIter m).isUFormulaᵢ

lemma shiftIterᵢ_rel {k R v : V} (hR : L.IsRel k R) (hv : IsSemitermVec L k n v) (m : V) :
    ∃ v', IsSemitermVec L k n v' ∧ shiftIterᵢ L (^rel k R v) m = ^rel k R v' := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => exact ⟨v, hv, by simp⟩
  | succ m ih =>
    obtain ⟨v', hv', e⟩ := ih
    exact ⟨_, hv'.termShiftVec, by rw [shiftIterᵢ_succ, e, shiftᵢ_rel hR hv'.isUTerm]⟩

@[simp, grind =]
lemma shiftIterᵢ_falsum (m : V) : shiftIterᵢ L ^⊥ m = ^⊥ := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih => simp [shiftIterᵢ_succ, ih]

@[simp, grind =]
lemma shiftIterᵢ_and (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) (m : V) :
    shiftIterᵢ L (p ^⋏ q) m = shiftIterᵢ L p m ^⋏ shiftIterᵢ L q m := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih => simp [shiftIterᵢ_succ, ih, hp, hq]

@[simp, grind =]
lemma shiftIterᵢ_or (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) (m : V) :
    shiftIterᵢ L (p ^⋎ q) m = shiftIterᵢ L p m ^⋎ shiftIterᵢ L q m := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih => simp [shiftIterᵢ_succ, ih, hp, hq]

@[simp, grind =]
lemma shiftIterᵢ_imp (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) (m : V) :
    shiftIterᵢ L (p ^🡒 q) m = shiftIterᵢ L p m ^🡒 shiftIterᵢ L q m := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih => simp [shiftIterᵢ_succ, ih, hp, hq]

@[simp, grind =]
lemma shiftIterᵢ_all (hp : IsUFormulaᵢ L p) (m : V) :
    shiftIterᵢ L (^∀ p) m = ^∀ (shiftIterᵢ L p m) := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih => simp [shiftIterᵢ_succ, ih, hp]

@[simp, grind =]
lemma shiftIterᵢ_exs (hp : IsUFormulaᵢ L p) (m : V) :
    shiftIterᵢ L (^∃ p) m = ^∃ (shiftIterᵢ L p m) := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih => simp [shiftIterᵢ_succ, ih, hp]

end shiftIter

/-! ### Induction through free variables -/

/-- Induction on a coded formula in which the body of a quantifier is replaced by its instance with
a fresh free variable, for a statement with a parameter that changes under the quantifiers. -/
@[elab_as_elim]
lemma IsFormulaᵢ.sigma1_free_induction₂ {f : V → V} (hf : 𝚺ᴬ₁-Function₁ f)
    {motive : V → (p : V) → IsFormulaᵢ L p → Prop}
    (definable : 𝚺ᴬ₁-Relation fun a p ↦ ∀ h : IsFormulaᵢ L p, motive a p h)
    (rel : ∀ a k R v (hR : L.IsRel k R) (hv : IsSemitermVec L k 0 v),
      motive a (^rel k R v) (by simp [hR, hv]))
    (falsum : ∀ a, motive a ^⊥ (by simp))
    (and : ∀ a p q (hp : IsFormulaᵢ L p) (hq : IsFormulaᵢ L q),
      motive a p hp → motive a q hq → motive a (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ a p q (hp : IsFormulaᵢ L p) (hq : IsFormulaᵢ L q),
      motive a p hp → motive a q hq → motive a (p ^⋎ q) (by simp [hp, hq]))
    (imp : ∀ a p q (hp : IsFormulaᵢ L p) (hq : IsFormulaᵢ L q),
      motive a p hp → motive a q hq → motive a (p ^🡒 q) (by simp [hp, hq]))
    (all : ∀ a p (hp : IsSemiformulaᵢ L 1 p),
      motive (f a) (freeᵢ L p) hp.free → motive a (^∀ p) (by simp [hp]))
    (exs : ∀ a p (hp : IsSemiformulaᵢ L 1 p),
      motive (f a) (freeᵢ L p) hp.free → motive a (^∃ p) (by simp [hp]))
    (a : V) {p : V} (hp : IsFormulaᵢ L p) : motive a p hp := by
  let P : V → V → Prop := fun a p ↦ ∀ h, motive a p h
  have hP : 𝚺ᴬ₁-Relation P := definable
  -- Going under a quantifier shifts the free variables, so the statement is about all the
  -- substitution instances of the shifts of `p`. The number of shifts is paired with the parameter.
  have key : ∀ p w n z : V, IsSemiformulaᵢ L n p → IsSemitermVec L n 0 w →
      P (π₂ z) (substᵢ L w (shiftIterᵢ L p (π₁ z))) := by
    intro p w n z
    let fw : V → V → V → V → V := fun _ w n _ ↦ Max.max w (^&0 ∷ termShiftVec L n w)
    have hfw : 𝚺ᴬ₁-Function₄ fw := by definability
    let fn : V → V → V → V → V := fun _ _ n _ ↦ n + 1
    have hfn : 𝚺ᴬ₁-Function₄ fn := by definability
    let fz : V → V → V → V → V := fun _ _ _ z ↦ Max.max z ⟪π₁ z + 1, f (π₂ z)⟫
    have hfz : 𝚺ᴬ₁-Function₄ fz := by definability
    apply bounded_all_sigma1_order_induction₃ hfw hfn hfz _ _ p w n z
    · open Bounding.HierarchySymbol in
      exact .imp (by definability) <| .imp (by definability) <|
        hP.comp (by definability) (by definability)
    intro p w n z ih hp hw
    have hs {q : V} (hq : IsSemiformulaᵢ L n q) :
        IsFormulaᵢ L (substᵢ L w (shiftIterᵢ L q (π₁ z))) :=
      (hq.shiftIter _).subst hw
    have ih' {q : V} (hlt : q < p) (hq : IsSemiformulaᵢ L n q) :
        P (π₂ z) (substᵢ L w (shiftIterᵢ L q (π₁ z))) :=
      ih q hlt w (by simp [fw]) n (by simp [fn]) z (by simp [fz]) hq hw
    have instances {q : V} (hlt : q < p) (hq : IsSemiformulaᵢ L (n + 1) q) :
        IsSemiformulaᵢ L 1 (substᵢ L (qVec L w) (shiftIterᵢ L q (π₁ z))) ∧
          P (f (π₂ z)) (freeᵢ L (substᵢ L (qVec L w) (shiftIterᵢ L q (π₁ z)))) := by
      have h := ih q hlt (^&0 ∷ termShiftVec L n w) (by simp [fw]) (n + 1) (by simp [fn])
        ⟪π₁ z + 1, f (π₂ z)⟫ (by simp [fz]) hq (hw.termShiftVec.adjoin (by simp))
      rw [pi₁_pair, pi₂_pair, shiftIterᵢ_succ, ← freeᵢ_substᵢ_qVec (hq.shiftIter _) hw] at h
      exact ⟨by simpa using (hq.shiftIter _).subst hw.qVec, h⟩
    rcases IsSemiformulaᵢ.case_iff.mp hp with
      (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
        ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
    · obtain ⟨v', hv', e⟩ := shiftIterᵢ_rel hR hv (π₁ z)
      rw [e, substᵢ_rel hR hv'.isUTerm]
      exact fun _ ↦ rel _ _ _ _ hR (hw.termSubstVec hv')
    · simpa [P] using falsum _
    · rw [shiftIterᵢ_and h₁.isUFormulaᵢ h₂.isUFormulaᵢ,
        substᵢ_and (h₁.isUFormulaᵢ.shiftIter _) (h₂.isUFormulaᵢ.shiftIter _)]
      exact fun _ ↦ and _ _ _ (hs h₁) (hs h₂) (ih' (by simp) h₁ _) (ih' (by simp) h₂ _)
    · rw [shiftIterᵢ_or h₁.isUFormulaᵢ h₂.isUFormulaᵢ,
        substᵢ_or (h₁.isUFormulaᵢ.shiftIter _) (h₂.isUFormulaᵢ.shiftIter _)]
      exact fun _ ↦ or _ _ _ (hs h₁) (hs h₂) (ih' (by simp) h₁ _) (ih' (by simp) h₂ _)
    · rw [shiftIterᵢ_imp h₁.isUFormulaᵢ h₂.isUFormulaᵢ,
        substᵢ_imp (h₁.isUFormulaᵢ.shiftIter _) (h₂.isUFormulaᵢ.shiftIter _)]
      exact fun _ ↦ imp _ _ _ (hs h₁) (hs h₂) (ih' (by simp) h₁ _) (ih' (by simp) h₂ _)
    · obtain ⟨hr, h⟩ := instances (by simp) h₁
      rw [shiftIterᵢ_all h₁.isUFormulaᵢ, substᵢ_all (h₁.isUFormulaᵢ.shiftIter _)]
      exact fun _ ↦ all _ _ hr (h _)
    · obtain ⟨hr, h⟩ := instances (by simp) h₁
      rw [shiftIterᵢ_exs h₁.isUFormulaᵢ, substᵢ_exs (h₁.isUFormulaᵢ.shiftIter _)]
      exact fun _ ↦ exs _ _ hr (h _)
  have h := key p 0 0 ⟪0, a⟫ hp (by simp)
  rw [pi₁_pair, pi₂_pair, shiftIterᵢ_zero, substᵢ_eq_self₀ hp (.empty (L := L) 0)] at h
  exact h hp

/-- Induction on a coded formula in which the body of a quantifier is replaced by its instance with
a fresh free variable. -/
@[elab_as_elim]
lemma IsFormulaᵢ.sigma1_free_induction {motive : (p : V) → IsFormulaᵢ L p → Prop}
    (definable : 𝚺ᴬ₁-Predicate fun p ↦ ∀ h : IsFormulaᵢ L p, motive p h)
    (rel : ∀ k R v (hR : L.IsRel k R) (hv : IsSemitermVec L k 0 v),
      motive (^rel k R v) (by simp [hR, hv]))
    (falsum : motive ^⊥ (by simp))
    (and : ∀ p q (hp : IsFormulaᵢ L p) (hq : IsFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsFormulaᵢ L p) (hq : IsFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (imp : ∀ p q (hp : IsFormulaᵢ L p) (hq : IsFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^🡒 q) (by simp [hp, hq]))
    (all : ∀ p (hp : IsSemiformulaᵢ L 1 p),
      motive (freeᵢ L p) hp.free → motive (^∀ p) (by simp [hp]))
    (exs : ∀ p (hp : IsSemiformulaᵢ L 1 p),
      motive (freeᵢ L p) hp.free → motive (^∃ p) (by simp [hp]))
    {p : V} (hp : IsFormulaᵢ L p) : motive p hp :=
  sigma1_free_induction₂ (f := id) (by definability) (motive := fun _ ↦ motive)
    (definable.comp (.var _)) (fun _ ↦ rel) (fun _ ↦ falsum) (fun _ ↦ and) (fun _ ↦ or)
    (fun _ ↦ imp) (fun _ ↦ all) (fun _ ↦ exs) 0 hp

end FFL.FirstOrder.Arithmetic.Bootstrapping
