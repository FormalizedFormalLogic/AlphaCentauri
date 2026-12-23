module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Basic

/-!
# Arithmetization of intuitionistic formulas

Codes of intuitionistic formulas inside a model of `𝗜𝚺₁`: the predicate `IsUFormulaᵢ`, recursion on
codes `UformulaRec1ᵢ`, the bound of the bound variables `bvᵢ`, and `IsSemiformulaᵢ`. Codes are built
from the constructors for classical formulas and `qqImp`.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FFL.FirstOrder.Bounding (HierarchySymbol)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

noncomputable def qqImp (p q : V) : V := ⟪8, p, q⟫ + 1

scoped infixr:60 " ^🡒 " => qqImp

section

def _root_.FFL.FirstOrder.Arithmetic.qqImpDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma “r p q. ∃ r' < r, !pair₃Def r' 8 p q ∧ r = r' + 1”

instance qqImp_defined : 𝚺ᴬ₀-Function₂ (qqImp : V → V → V) via qqImpDef :=
  .mk fun v ↦ by simp_all [qqImpDef, numeral_eq_natCast, qqImp]

instance (ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (qqImp : V → V → V) :=
  .of_zero qqImp_defined.to_definable

end

@[simp, grind =]
lemma qqImp_inj (p₁ q₁ p₂ q₂ : V) :
    p₁ ^🡒 q₁ = p₂ ^🡒 q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by simp [qqImp]

@[simp, grind .]
lemma lt_imp_left (p q : V) : p < p ^🡒 q :=
  le_iff_lt_succ.mp <| le_trans (le_pair_left _ _) <| le_pair_right _ _

@[simp, grind .]
lemma lt_imp_right (p q : V) : q < p ^🡒 q :=
  le_iff_lt_succ.mp <| le_trans (le_pair_right _ _) <| le_pair_right _ _

namespace FormalizedFormulaᵢ

variable (L)

def Phi (C : Set V) (p : V) : Prop :=
  (∃ k R v, L.IsRel k R ∧ IsUTermVec L k v ∧ p = ^rel k R v) ∨
  (p = ^⊥) ∨
  (∃ p₁ p₂, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋏ p₂) ∨
  (∃ p₁ p₂, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋎ p₂) ∨
  (∃ p₁ p₂, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^🡒 p₂) ∨
  (∃ p₁, p₁ ∈ C ∧ p = ^∀ p₁) ∨
  (∃ p₁, p₁ ∈ C ∧ p = ^∃ p₁)

private lemma phi_iff (C p : V) :
    Phi L {x | x ∈ C} p ↔
    (∃ k < p, ∃ r < p, ∃ v < p, L.IsRel k r ∧ IsUTermVec L k v ∧ p = ^rel k r v) ∨
    (p = ^⊥) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋏ p₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋎ p₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^🡒 p₂) ∨
    (∃ p₁ < p, p₁ ∈ C ∧ p = ^∀ p₁) ∨
    (∃ p₁ < p, p₁ ∈ C ∧ p = ^∃ p₁) where
  mp := by
    rintro (⟨k, r, v, hkr, hv, rfl⟩ | rfl | ⟨q, r, hp, hq, rfl⟩ | ⟨q, r, hp, hq, rfl⟩ |
      ⟨q, r, hp, hq, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩)
    · disj 1; refine ⟨k, ?_, r, ?_, v, ?_, hkr, hv, rfl⟩ <;> simp;
    · disj 2; rfl;
    · disj 3; refine ⟨q, ?_, r, ?_, hp, hq, rfl⟩ <;> simp;
    · disj 4; refine ⟨q, ?_, r, ?_, hp, hq, rfl⟩ <;> simp;
    · disj 5; refine ⟨q, ?_, r, ?_, hp, hq, rfl⟩ <;> simp;
    · disj 6; refine ⟨q, ?_, h, rfl⟩; simp;
    · disj 7; refine ⟨q, ?_, h, rfl⟩; simp;
  mpr := by
    unfold Phi;
    rintro (⟨k, _, r, _, v, _, hkr, hv, rfl⟩ | rfl | ⟨q, _, r, _, hq, hr, rfl⟩ |
      ⟨q, _, r, _, hq, hr, rfl⟩ | ⟨q, _, r, _, hq, hr, rfl⟩ | ⟨q, _, hq, rfl⟩ | ⟨q, _, hq, rfl⟩)
    · disj 1; exact ⟨k, r, v, hkr, hv, rfl⟩;
    · disj 2; rfl;
    · disj 3; exact ⟨q, r, hq, hr, rfl⟩;
    · disj 4; exact ⟨q, r, hq, hr, rfl⟩;
    · disj 5; exact ⟨q, r, hq, hr, rfl⟩;
    · disj 6; exact ⟨q, hq, rfl⟩;
    · disj 7; exact ⟨q, hq, rfl⟩;

def formulaAux : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “p C.
    !qqFalsumDef p ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ !qqAndDef p p₁ p₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ !qqOrDef p p₁ p₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ !qqImpDef p p₁ p₂) ∨
    (∃ p₁ < p, p₁ ∈ C ∧ !qqAllDef p p₁) ∨
    (∃ p₁ < p, p₁ ∈ C ∧ !qqExsDef p p₁)”

noncomputable def blueprint : Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma
    “p C.
      (∃ k < p, ∃ r < p, ∃ v < p, !L.isRel k r ∧ !(isUTermVec L).sigma k v ∧ !qqRelDef p k r v) ∨
      !formulaAux p C”)
  (.mkPi
    “p C.
      (∃ k < p, ∃ r < p, ∃ v < p, !L.isRel k r ∧ !(isUTermVec L).pi k v ∧ !qqRelDef p k r v) ∨
      !formulaAux p C”)⟩

def construction : Fixpoint.Construction V (blueprint L) where
  Φ := fun _ ↦ Phi L
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint]
    · intro v
      symm
      simpa [blueprint, formulaAux] using phi_iff L _ _
  monotone := by
    unfold Phi;
    rintro C C' hC _ x (h | h | ⟨q, r, hqC, hrC, rfl⟩ | ⟨q, r, hqC, hrC, rfl⟩ |
      ⟨q, r, hqC, hrC, rfl⟩ | ⟨q, hqC, rfl⟩ | ⟨q, hqC, rfl⟩)
    · disj 1; exact h;
    · disj 2; exact h;
    · disj 3; exact ⟨q, r, hC hqC, hC hrC, rfl⟩;
    · disj 4; exact ⟨q, r, hC hqC, hC hrC, rfl⟩;
    · disj 5; exact ⟨q, r, hC hqC, hC hrC, rfl⟩;
    · disj 6; exact ⟨q, hC hqC, rfl⟩;
    · disj 7; exact ⟨q, hC hqC, rfl⟩;

instance : (construction L).StrongFinite V where
  strong_finite := by
    unfold construction Phi;
    rintro C _ x (h | h | ⟨q, r, hqC, hrC, rfl⟩ | ⟨q, r, hqC, hrC, rfl⟩ |
      ⟨q, r, hqC, hrC, rfl⟩ | ⟨q, hqC, rfl⟩ | ⟨q, hqC, rfl⟩)
    · disj 1; exact h;
    · disj 2; exact h;
    · disj 3; exact ⟨q, r, by simp [hqC], by simp [hrC], rfl⟩;
    · disj 4; exact ⟨q, r, by simp [hqC], by simp [hrC], rfl⟩;
    · disj 5; exact ⟨q, r, by simp [hqC], by simp [hrC], rfl⟩;
    · disj 6; exact ⟨q, by simp [hqC], rfl⟩;
    · disj 7; exact ⟨q, by simp [hqC], rfl⟩;

end FormalizedFormulaᵢ

variable (L)

def IsUFormulaᵢ : V → Prop := (FormalizedFormulaᵢ.construction L).Fixpoint ![]

noncomputable def isUFormulaᵢ : 𝚫ᴬ₁.Semisentence 1 := (FormalizedFormulaᵢ.blueprint L).fixpointDefΔ₁

variable {L}

namespace IsUFormulaᵢ

open FormalizedFormulaᵢ

section

instance defined : 𝚫ᴬ₁-Predicate IsUFormulaᵢ (V := V) L via isUFormulaᵢ L :=
  (construction L).fixpoint_definedΔ₁

instance definable : 𝚫ᴬ₁-Predicate IsUFormulaᵢ (V := V) L := IsUFormulaᵢ.defined.to_definable

instance definable' (Γ m) : Γᴬ_[m + 1]-Predicate IsUFormulaᵢ (V := V) L :=
  IsUFormulaᵢ.definable.of_deltaOne

end

lemma case_iff {p : V} :
    IsUFormulaᵢ L p ↔
    (∃ k R v, L.IsRel k R ∧ IsUTermVec L k v ∧ p = ^rel k R v) ∨
    (p = ^⊥) ∨
    (∃ p₁ p₂, IsUFormulaᵢ L p₁ ∧ IsUFormulaᵢ L p₂ ∧ p = p₁ ^⋏ p₂) ∨
    (∃ p₁ p₂, IsUFormulaᵢ L p₁ ∧ IsUFormulaᵢ L p₂ ∧ p = p₁ ^⋎ p₂) ∨
    (∃ p₁ p₂, IsUFormulaᵢ L p₁ ∧ IsUFormulaᵢ L p₂ ∧ p = p₁ ^🡒 p₂) ∨
    (∃ p₁, IsUFormulaᵢ L p₁ ∧ p = ^∀ p₁) ∨
    (∃ p₁, IsUFormulaᵢ L p₁ ∧ p = ^∃ p₁) :=
  (construction L).case

alias ⟨case, mk⟩ := case_iff

-- The non-terminal `simp` closes the goals of all the other constructors.
set_option linter.flexible false in
@[simp, grind =]
lemma rel {k r v : V} :
    IsUFormulaᵢ L (^rel k r v) ↔ L.IsRel k r ∧ IsUTermVec L k v :=
  ⟨by intro h
      rcases h.case with (⟨k, r, v, hkr, hv, h⟩ | h | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hkr, hv⟩,
   by rintro ⟨hkr, hv⟩
      exact mk <| by disj 1; exact ⟨k, r, v, hkr, hv, rfl⟩⟩

@[simp, grind .]
lemma falsum : IsUFormulaᵢ L (^⊥ : V) :=
  mk <| by disj 2; rfl

-- The non-terminal `simp` closes the goals of all the other constructors.
set_option linter.flexible false in
@[simp, grind =]
lemma and {p q : V} :
    IsUFormulaᵢ L (p ^⋏ q) ↔ IsUFormulaᵢ L p ∧ IsUFormulaᵢ L q :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | h | ⟨_, _, hp, hq, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hp, hq⟩,
   by rintro ⟨hp, hq⟩
      exact mk <| by disj 3; exact ⟨p, q, hp, hq, rfl⟩⟩

-- The non-terminal `simp` closes the goals of all the other constructors.
set_option linter.flexible false in
@[simp, grind =]
lemma or {p q : V} :
    IsUFormulaᵢ L (p ^⋎ q) ↔ IsUFormulaᵢ L p ∧ IsUFormulaᵢ L q :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | h | ⟨_, _, _, _, h⟩ |
        ⟨_, _, hp, hq, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hp, hq⟩,
   by rintro ⟨hp, hq⟩
      exact mk <| by disj 4; exact ⟨p, q, hp, hq, rfl⟩⟩

-- The non-terminal `simp` closes the goals of all the other constructors.
set_option linter.flexible false in
@[simp, grind =]
lemma imp {p q : V} :
    IsUFormulaᵢ L (p ^🡒 q) ↔ IsUFormulaᵢ L p ∧ IsUFormulaᵢ L q :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | h | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, hp, hq, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hp, hq⟩,
   by rintro ⟨hp, hq⟩
      exact mk <| by disj 5; exact ⟨p, q, hp, hq, rfl⟩⟩

-- The non-terminal `simp` closes the goals of all the other constructors.
set_option linter.flexible false in
@[simp, grind =]
lemma all {p : V} :
    IsUFormulaᵢ L (^∀ p) ↔ IsUFormulaᵢ L p :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | h | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, hp, h⟩ | ⟨_, _, h⟩) <;>
          simp [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hp,
   by rintro hp
      exact mk <| by disj 6; exact ⟨p, hp, rfl⟩⟩

-- The non-terminal `simp` closes the goals of all the other constructors.
set_option linter.flexible false in
@[simp, grind =]
lemma exs {p : V} :
    IsUFormulaᵢ L (^∃ p) ↔ IsUFormulaᵢ L p :=
  ⟨by intro h
      rcases h.case with (⟨_, _, _, _, _, h⟩ | h | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, hp, h⟩) <;>
          simp [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hp,
   by rintro hp
      exact mk <| by disj 7; exact ⟨p, hp, rfl⟩⟩

@[simp, grind .]
lemma not_verum : ¬IsUFormulaᵢ L (^⊤ : V) := by
  intro h
  rcases h.case with (⟨_, _, _, _, _, h⟩ | h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
    simp [qqVerum, qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs] at h

@[simp, grind .]
lemma not_nrel {k r v : V} : ¬IsUFormulaᵢ L (^nrel k r v) := by
  intro h
  rcases h.case with (⟨_, _, _, _, _, h⟩ | h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
    simp [qqNRel, qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs] at h

@[grind →]
lemma pos {p : V} (h : IsUFormulaᵢ L p) : 0 < p := by
  rcases h.case with (⟨_, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) <;>
    simp [qqRel, qqFalsum, qqAnd, qqOr, qqImp, qqAll, qqExs]

@[simp, grind .]
lemma not_zero : ¬IsUFormulaᵢ L (0 : V) := by intro h; simpa using h.pos

lemma induction1 (Γ : Polarity) {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^rel k r v))
    (hfalsum : P ^⊥)
    (hand : ∀ p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q → P p → P q → P (p ^⋎ q))
    (himp : ∀ p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q → P p → P q → P (p ^🡒 q))
    (hall : ∀ p, IsUFormulaᵢ L p → P p → P (^∀ p))
    (hexs : ∀ p, IsUFormulaᵢ L p → P p → P (^∃ p)) :
    ∀ p, IsUFormulaᵢ L p → P p :=
  (construction L).induction (v := ![]) hP (by
    rintro C hC x (⟨k, r, v, hkr, hv, rfl⟩ | ⟨n, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ |
      ⟨p, q, hp, hq, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hrel k r v hkr hv
    · exact hfalsum
    · exact hand p q (hC p hp).1 (hC q hq).1 (hC p hp).2 (hC q hq).2
    · exact hor p q (hC p hp).1 (hC q hq).1 (hC p hp).2 (hC q hq).2
    · exact himp p q (hC p hp).1 (hC q hq).1 (hC p hp).2 (hC q hq).2
    · exact hall p (hC p hp).1 (hC p hp).2
    · exact hexs p (hC p hp).1 (hC p hp).2)

@[elab_as_elim]
lemma ISigma1.sigma1_succ_induction {motive : (p : V) → IsUFormulaᵢ L p → Prop}
    (definable : 𝚺ᴬ₁-Predicate fun p ↦ ∀ h : IsUFormulaᵢ L p, motive p h)
    (rel : ∀ k r v (hr : L.IsRel k r) (hv : IsUTermVec L k v),
      motive (^rel k r v) (by simp [hr, hv]))
    (falsum : motive ^⊥ (by simp))
    (and : ∀ p q (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (imp : ∀ p q (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^🡒 q) (by simp [hp, hq]))
    (all : ∀ p (hp : IsUFormulaᵢ L p), motive p hp → motive (^∀ p) (by simp [hp]))
    (exs : ∀ p (hp : IsUFormulaᵢ L p), motive p hp → motive (^∃ p) (by simp [hp]))
    {p : V} (hp : IsUFormulaᵢ L p) : motive p hp :=
  induction1 𝚺 (P := fun p ↦ ∀ h, motive p h) definable
    (fun k r v hr hv _ ↦ rel k r v hr hv) (fun _ ↦ falsum)
    (fun p q hp hq ihp ihq _ ↦ and p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ or p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ imp p q hp hq (ihp hp) (ihq hq))
    (fun p hp ih _ ↦ all p hp (ih hp)) (fun p hp ih _ ↦ exs p hp (ih hp)) p hp hp

@[elab_as_elim]
lemma ISigma1.pi1_succ_induction {motive : (p : V) → IsUFormulaᵢ L p → Prop}
    (definable : 𝚷ᴬ₁-Predicate fun p ↦ ∀ h : IsUFormulaᵢ L p, motive p h)
    (rel : ∀ k r v (hr : L.IsRel k r) (hv : IsUTermVec L k v),
      motive (^rel k r v) (by simp [hr, hv]))
    (falsum : motive ^⊥ (by simp))
    (and : ∀ p q (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (imp : ∀ p q (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q),
      motive p hp → motive q hq → motive (p ^🡒 q) (by simp [hp, hq]))
    (all : ∀ p (hp : IsUFormulaᵢ L p), motive p hp → motive (^∀ p) (by simp [hp]))
    (exs : ∀ p (hp : IsUFormulaᵢ L p), motive p hp → motive (^∃ p) (by simp [hp]))
    {p : V} (hp : IsUFormulaᵢ L p) : motive p hp :=
  induction1 𝚷 (P := fun p ↦ ∀ h, motive p h) definable
    (fun k r v hr hv _ ↦ rel k r v hr hv) (fun _ ↦ falsum)
    (fun p q hp hq ihp ihq _ ↦ and p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ or p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ imp p q hp hq (ihp hp) (ihq hq))
    (fun p hp ih _ ↦ all p hp (ih hp)) (fun p hp ih _ ↦ exs p hp (ih hp)) p hp hp

end IsUFormulaᵢ

namespace UformulaRec1ᵢ

structure Blueprint where
  rel : 𝚺ᴬ₁.Semisentence 5
  falsum : 𝚺ᴬ₁.Semisentence 2
  and : 𝚺ᴬ₁.Semisentence 6
  or : 𝚺ᴬ₁.Semisentence 6
  imp : 𝚺ᴬ₁.Semisentence 6
  all : 𝚺ᴬ₁.Semisentence 4
  exs : 𝚺ᴬ₁.Semisentence 4
  allChanges : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “param' param i. param' = param”
  exsChanges : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “param' param i. param' = param”
  allSize : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “n param p. n = 1”
  exsSize : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “n param p. n = 1”

namespace Blueprint

variable (L) (β : Blueprint)

noncomputable def blueprint (β : Blueprint) : Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma “pr C.
    ∃ param <⁺ pr, ∃ p <⁺ pr, ∃ y <⁺ pr, !pair₃Def pr param p y ∧ !(isUFormulaᵢ L).sigma p ∧
    ((∃ k < p, ∃ R < p, ∃ v < p, !qqRelDef p k R v ∧ !β.rel y param k R v) ∨
    (!qqFalsumDef p ∧ !β.falsum y param) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqAndDef p p₁ p₂ ∧ !β.and y param p₁ p₂ y₁ y₂)
        ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqOrDef p p₁ p₂ ∧ !β.or y param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqImpDef p p₁ p₂ ∧
        !β.imp y param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ n, !β.allSize n param p₁ ∧ ∃ rv, !repeatVecDef rv C n ∧ ∃ ys <⁺ rv,
      (!lenDef n ys ∧ ∀ i < n, ∃ yi, !nthDef yi ys i ∧
        ∃ param', !β.allChanges param' param i ∧ :⟪param', p₁, yi⟫:∈ C) ∧
      !qqAllDef p p₁ ∧ !β.all y param p₁ ys) ∨
    (∃ p₁ < p, ∃ n, !β.exsSize n param p₁ ∧ ∃ rv, !repeatVecDef rv C n ∧ ∃ ys <⁺ rv,
      (!lenDef n ys ∧ ∀ i < n, ∃ yi, !nthDef yi ys i ∧
        ∃ param', !β.exsChanges param' param i ∧ :⟪param', p₁, yi⟫:∈ C) ∧
      !qqExsDef p p₁ ∧ !β.exs y param p₁ ys))
  ”)
  (.mkPi “pr C.
    ∃ param <⁺ pr, ∃ p <⁺ pr, ∃ y <⁺ pr, !pair₃Def pr param p y ∧ !(isUFormulaᵢ L).pi p ∧
    ((∃ k < p, ∃ R < p, ∃ v < p, !qqRelDef p k R v ∧ !β.rel.graphDelta.pi.val y param k R v) ∨
    (!qqFalsumDef p ∧ !β.falsum.graphDelta.pi.val y param) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqAndDef p p₁ p₂ ∧ !β.and.graphDelta.pi.val y
        param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqOrDef p p₁ p₂ ∧ !β.or.graphDelta.pi.val y
        param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqImpDef p p₁ p₂ ∧ !β.imp.graphDelta.pi.val y
        param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∀ n, !β.allSize n param p₁ → ∀ rv, !repeatVecDef rv C n → ∃ ys <⁺ rv,
      ((∀ l, !lenDef l ys → n = l) ∧ ∀ i < n, ∀ yi, !nthDef yi ys i →
        ∀ param', !β.allChanges param' param i → :⟪param', p₁, yi⟫:∈ C) ∧
      !qqAllDef p p₁ ∧ !β.all.graphDelta.pi.val y param p₁ ys) ∨
    (∃ p₁ < p, ∀ n, !β.exsSize n param p₁ → ∀ rv, !repeatVecDef rv C n → ∃ ys <⁺ rv,
      ((∀ l, !lenDef l ys → n = l) ∧ ∀ i < n, ∀ yi, !nthDef yi ys i →
        ∀ param', !β.exsChanges param' param i → :⟪param', p₁, yi⟫:∈ C) ∧
      !qqExsDef p p₁ ∧ !β.exs.graphDelta.pi.val y param p₁ ys))
  ”)⟩

/-- Note: `noncomputable` attribute to prohibit compilation of a large term. This is necessary for
  Zoo and integration with Verso. -/
noncomputable def graph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “param p y. ∃ pr, !pair₃Def pr param p y ∧ !(β.blueprint L).fixpointDef pr”

/-- Note: `noncomputable` attribute to prohibit compilation of a large term. This is necessary for
  Zoo and integration with Verso. -/
noncomputable def result : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y param p. (!(isUFormulaᵢ L).pi p → !(β.graph L) param p y) ∧
    (¬!(isUFormulaᵢ L).sigma p → y = 0)”

end Blueprint

variable (V)

structure Construction (φ : Blueprint) where
  rel (param k R v : V) : V
  falsum (param : V) : V
  and (param p₁ p₂ y₁ y₂ : V) : V
  or (param p₁ p₂ y₁ y₂ : V) : V
  imp (param p₁ p₂ y₁ y₂ : V) : V
  all (param p₁ ys : V) : V
  exs (param p₁ ys : V) : V
  allChanges (param i : V) : V := param
  exsChanges (param i : V) : V := param
  allSize (param p₁ : V) : V := 1
  exsSize (param p₁ : V) : V := 1
  rel_defined : 𝚺ᴬ₁-Function₄ rel via φ.rel
  falsum_defined : 𝚺ᴬ₁-Function₁ falsum via φ.falsum
  and_defined : 𝚺ᴬ₁-Function₅ and via φ.and
  or_defined : 𝚺ᴬ₁-Function₅ or via φ.or
  imp_defined : 𝚺ᴬ₁-Function₅ imp via φ.imp
  all_defined : 𝚺ᴬ₁-Function₃ all via φ.all
  exs_defined : 𝚺ᴬ₁-Function₃ exs via φ.exs
  allChanges_defined : 𝚺ᴬ₁-Function₂ allChanges via φ.allChanges := by
    exact FFL.FirstOrder.Arithmetic.Bootstrapping.UformulaRec1.param_defined
  exChanges_defined  : 𝚺ᴬ₁-Function₂ exsChanges via φ.exsChanges := by
    exact FFL.FirstOrder.Arithmetic.Bootstrapping.UformulaRec1.param_defined
  allSize_defined : 𝚺ᴬ₁-Function₂ allSize via φ.allSize := by
    exact FFL.FirstOrder.Arithmetic.Bootstrapping.UformulaRec1.one_defined
  exsSize_defined : 𝚺ᴬ₁-Function₂ exsSize via φ.exsSize := by
    exact FFL.FirstOrder.Arithmetic.Bootstrapping.UformulaRec1.one_defined
  allChanges_monotone {param i j : V} : i ≤ j → allChanges param i ≤ allChanges param j := by
    intros; exact le_rfl
  exsChanges_monotone {param i j : V} : i ≤ j → exsChanges param i ≤ exsChanges param j := by
    intros; exact le_rfl

variable {V}

namespace Construction

variable (L) {β : Blueprint} (c : Construction V β)

def Phi (C : Set V) (pr : V) : Prop :=
  ∃ param p y, pr = ⟪param, p, y⟫ ∧
  IsUFormulaᵢ L p ∧ (
  (∃ k r v, p = ^rel k r v ∧ y = c.rel param k r v) ∨
  (p = ^⊥ ∧ y = c.falsum param) ∨
  (∃ p₁ p₂ y₁ y₂, ⟪param, p₁, y₁⟫ ∈ C ∧ ⟪param, p₂, y₂⟫ ∈ C ∧ p = p₁ ^⋏ p₂ ∧ y = c.and param p₁ p₂
    y₁ y₂) ∨
  (∃ p₁ p₂ y₁ y₂, ⟪param, p₁, y₁⟫ ∈ C ∧ ⟪param, p₂, y₂⟫ ∈ C ∧ p = p₁ ^⋎ p₂ ∧ y = c.or  param p₁ p₂
    y₁ y₂) ∨
  (∃ p₁ p₂ y₁ y₂, ⟪param, p₁, y₁⟫ ∈ C ∧ ⟪param, p₂, y₂⟫ ∈ C ∧ p = p₁ ^🡒 p₂ ∧ y = c.imp param p₁ p₂
    y₁ y₂) ∨
  (∃ p₁ ys, (len ys = c.allSize param p₁ ∧
      ∀ i < c.allSize param p₁, ⟪c.allChanges param i, p₁, ys.[i]⟫ ∈ C) ∧
    p = ^∀ p₁ ∧ y = c.all param p₁ ys) ∨
  (∃ p₁ ys, (len ys = c.exsSize param p₁ ∧
      ∀ i < c.exsSize param p₁, ⟪c.exsChanges param i, p₁, ys.[i]⟫ ∈ C) ∧
    p = ^∃ p₁ ∧ y = c.exs  param p₁ ys) )

private lemma phi_iff (C pr : V) :
    c.Phi L {x | x ∈ C} pr ↔
    ∃ param ≤ pr, ∃ p ≤ pr, ∃ y ≤ pr, pr = ⟪param, p, y⟫ ∧ IsUFormulaᵢ L p ∧
    ((∃ k < p, ∃ R < p, ∃ v < p, p = ^rel k R v ∧ y = c.rel param k R v) ∨
    (p = ^⊥ ∧ y = c.falsum param) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      ⟪param, p₁, y₁⟫ ∈ C ∧ ⟪param, p₂, y₂⟫ ∈ C ∧ p = p₁ ^⋏ p₂ ∧ y = c.and param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      ⟪param, p₁, y₁⟫ ∈ C ∧ ⟪param, p₂, y₂⟫ ∈ C ∧ p = p₁ ^⋎ p₂ ∧ y = c.or param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      ⟪param, p₁, y₁⟫ ∈ C ∧ ⟪param, p₂, y₂⟫ ∈ C ∧ p = p₁ ^🡒 p₂ ∧ y = c.imp param p₁ p₂ y₁ y₂) ∨
    (∃ p₁ < p, ∃ ys ≤ repeatVec C (c.allSize param p₁), (c.allSize param p₁ = len ys ∧
        ∀ i < c.allSize param p₁, ⟪c.allChanges param i, p₁, ys.[i]⟫ ∈ C) ∧
      p = ^∀ p₁ ∧ y = c.all param p₁ ys) ∨
    (∃ p₁ < p, ∃ ys ≤ repeatVec C (c.exsSize param p₁), (c.exsSize param p₁ = len ys ∧
        ∀ i < c.exsSize param p₁, ⟪c.exsChanges param i, p₁, ys.[i]⟫ ∈ C) ∧
      p = ^∃ p₁ ∧ y = c.exs param p₁ ys)) := by
  have hrv {g : V → V} {p₁ ys n : V} (hl : len ys = n) (hys : ∀ i < n, ⟪g i, p₁, ys.[i]⟫ ∈ C) :
      ys ≤ repeatVec C n := by
    subst hl
    exact len_repeatVec_of_nth_le fun i hi ↦ le_of_lt <|
      lt_of_le_of_lt ((le_pair_right _ _).trans (le_pair_right _ _)) (lt_of_mem (hys i hi))
  constructor
  · rintro ⟨param, p, y, rfl, hp, H⟩
    refine ⟨param, by simp,
      p, le_trans (le_pair_left p y) (le_pair_right _ _),
      y, le_trans (le_pair_right p y) (le_pair_right _ _), rfl, hp, ?_⟩
    rcases H with (⟨k, r, v, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ | ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩ | ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩)
    · disj 1; exact ⟨k, by simp, r, by simp, v, by simp, rfl, rfl⟩;
    · disj 2; exact ⟨rfl, rfl⟩;
    · disj 3; exact ⟨p₁, by simp, p₂, by simp,
        y₁, lt_of_le_of_lt (by simp) (lt_of_mem_rng h₁), y₂, lt_of_le_of_lt (by simp)
          (lt_of_mem_rng h₂),
        h₁, h₂, rfl, rfl⟩;
    · disj 4; exact ⟨p₁, by simp, p₂, by simp,
        y₁, lt_of_le_of_lt (by simp) (lt_of_mem_rng h₁), y₂, lt_of_le_of_lt (by simp)
          (lt_of_mem_rng h₂),
        h₁, h₂, rfl, rfl⟩;
    · disj 5; exact ⟨p₁, by simp, p₂, by simp,
        y₁, lt_of_le_of_lt (by simp) (lt_of_mem_rng h₁), y₂, lt_of_le_of_lt (by simp)
          (lt_of_mem_rng h₂),
        h₁, h₂, rfl, rfl⟩;
    · disj 6; exact ⟨p₁, by simp, ys, hrv hl hys, ⟨hl.symm, hys⟩, rfl, rfl⟩;
    · disj 7; exact ⟨p₁, by simp, ys, hrv hl hys, ⟨hl.symm, hys⟩, rfl, rfl⟩;
  · rintro ⟨param, _, p, _, y, _, rfl, hp, H⟩
    refine ⟨param, p, y, rfl, hp, ?_⟩
    rcases H with (⟨k, _, r, _, v, _, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨p₁, _, p₂, _, y₁, _, y₂, _, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, _, p₂, _, y₁, _, y₂, _, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, _, p₂, _, y₁, _, y₂, _, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, _, ys, _, ⟨hl, hys⟩, rfl, rfl⟩ | ⟨p₁, _, ys, _, ⟨hl, hys⟩, rfl, rfl⟩)
    · disj 1; exact ⟨k, r, v, rfl, rfl⟩;
    · disj 2; exact ⟨rfl, rfl⟩;
    · disj 3; exact ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩;
    · disj 4; exact ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩;
    · disj 5; exact ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩;
    · disj 6; exact ⟨p₁, ys, ⟨hl.symm, hys⟩, rfl, rfl⟩;
    · disj 7; exact ⟨p₁, ys, ⟨hl.symm, hys⟩, rfl, rfl⟩;

def construction : Fixpoint.Construction V (β.blueprint L) where
  Φ := fun _ ↦ c.Phi L
  defined := .mk <| by
    constructor
    · intro v
      simp [Blueprint.blueprint,
        c.rel_defined.iff, c.rel_defined.graph_delta.proper.iff',
        c.falsum_defined.iff, c.falsum_defined.graph_delta.proper.iff',
        c.and_defined.iff, c.and_defined.graph_delta.proper.iff',
        c.or_defined.iff, c.or_defined.graph_delta.proper.iff',
        c.imp_defined.iff, c.imp_defined.graph_delta.proper.iff',
        c.all_defined.iff, c.all_defined.graph_delta.proper.iff',
        c.exs_defined.iff, c.exs_defined.graph_delta.proper.iff',
        c.allSize_defined.iff, c.exsSize_defined.iff,
        c.allChanges_defined.iff,
        c.exChanges_defined.iff]
    · intro v
      symm
      simpa [Blueprint.blueprint,
        c.rel_defined.iff,
        c.falsum_defined.iff,
        c.and_defined.iff,
        c.or_defined.iff,
        c.imp_defined.iff,
        c.all_defined.iff,
        c.exs_defined.iff,
        c.allSize_defined.iff,
        c.exsSize_defined.iff,
        c.allChanges_defined.iff,
        c.exChanges_defined.iff] using c.phi_iff L _ _
  monotone := by
    unfold Phi
    rintro C C' hC _ _ ⟨param, p, y, rfl, hp, H⟩
    refine ⟨param, p, y, rfl, hp, ?_⟩
    rcases H with (h | h | ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩ | ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩ | ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩)
    · disj 1; exact h;
    · disj 2; exact h;
    · disj 3; exact ⟨p₁, p₂, r₁, r₂, hC h₁, hC h₂, rfl, rfl⟩;
    · disj 4; exact ⟨p₁, p₂, r₁, r₂, hC h₁, hC h₂, rfl, rfl⟩;
    · disj 5; exact ⟨p₁, p₂, r₁, r₂, hC h₁, hC h₂, rfl, rfl⟩;
    · disj 6; exact ⟨p₁, ys, ⟨hl, fun i hi ↦ hC (hys i hi)⟩, rfl, rfl⟩;
    · disj 7; exact ⟨p₁, ys, ⟨hl, fun i hi ↦ hC (hys i hi)⟩, rfl, rfl⟩;

instance : (c.construction L).Finite where
  finite {C _ pr h} := by
    have hlt {a b p₁ ys i : V} (h : a ≤ b) : ⟪a, p₁, ys.[i]⟫ < ⟪b, p₁, ys⟫ + 1 :=
      lt_succ_iff_le.mpr <| pair_le_pair h <| pair_le_pair le_rfl (by simp)
    rcases h with ⟨param, p, y, rfl, hp, (h | h |
      ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ | ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, p₂, y₁, y₂, h₁, h₂, rfl, rfl⟩ |
      ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩ | ⟨p₁, ys, ⟨hl, hys⟩, rfl, rfl⟩)⟩
    · exact ⟨0, param, _, _, rfl, hp, by disj 1; exact h⟩
    · exact ⟨0, param, _, _, rfl, hp, by disj 2; exact h⟩
    · exact ⟨Max.max ⟪param, p₁, y₁⟫ ⟪param, p₂, y₂⟫ + 1, param, _, _, rfl, hp, by
        disj 3;
        exact ⟨p₁, p₂, y₁, y₂, by simp [h₁, lt_succ_iff_le], by simp [h₂, lt_succ_iff_le], rfl,
          rfl⟩⟩
    · exact ⟨Max.max ⟪param, p₁, y₁⟫ ⟪param, p₂, y₂⟫ + 1, param, _, _, rfl, hp, by
        disj 4;
        exact ⟨p₁, p₂, y₁, y₂, by simp [h₁, lt_succ_iff_le], by simp [h₂, lt_succ_iff_le], rfl,
          rfl⟩⟩
    · exact ⟨Max.max ⟪param, p₁, y₁⟫ ⟪param, p₂, y₂⟫ + 1, param, _, _, rfl, hp, by
        disj 5;
        exact ⟨p₁, p₂, y₁, y₂, by simp [h₁, lt_succ_iff_le], by simp [h₂, lt_succ_iff_le], rfl,
          rfl⟩⟩
    · exact ⟨⟪c.allChanges param (c.allSize param p₁), p₁, ys⟫ + 1, param, _, _, rfl, hp, by
        disj 6;
        exact ⟨p₁, ys, ⟨hl, fun i hi ↦ ⟨hys i hi, hlt (c.allChanges_monotone hi.le)⟩⟩, rfl, rfl⟩⟩
    · exact ⟨⟪c.exsChanges param (c.exsSize param p₁), p₁, ys⟫ + 1, param, _, _, rfl, hp, by
        disj 7;
        exact ⟨p₁, ys, ⟨hl, fun i hi ↦ ⟨hys i hi, hlt (c.exsChanges_monotone hi.le)⟩⟩, rfl, rfl⟩⟩

def Graph (param : V) (x y : V) : Prop := (c.construction L).Fixpoint ![] ⟪param, x, y⟫

variable {param : V}

variable {L c}

lemma Graph.case_iff {p y : V} :
    c.Graph L param p y ↔
    IsUFormulaᵢ L p ∧ (
    (∃ k R v, p = ^rel k R v ∧ y = c.rel param k R v) ∨
    (p = ^⊥ ∧ y = c.falsum param) ∨
    (∃ p₁ p₂ y₁ y₂, c.Graph L param p₁ y₁ ∧ c.Graph L param p₂ y₂ ∧ p = p₁ ^⋏ p₂ ∧ y = c.and param
      p₁ p₂ y₁ y₂) ∨
    (∃ p₁ p₂ y₁ y₂, c.Graph L param p₁ y₁ ∧ c.Graph L param p₂ y₂ ∧ p = p₁ ^⋎ p₂ ∧ y = c.or param
      p₁ p₂ y₁ y₂) ∨
    (∃ p₁ p₂ y₁ y₂, c.Graph L param p₁ y₁ ∧ c.Graph L param p₂ y₂ ∧ p = p₁ ^🡒 p₂ ∧ y = c.imp param
      p₁ p₂ y₁ y₂) ∨
    (∃ p₁ ys, (len ys = c.allSize param p₁ ∧
        ∀ i < c.allSize param p₁, c.Graph L (c.allChanges param i) p₁ ys.[i]) ∧
      p = ^∀ p₁ ∧ y = c.all param p₁ ys) ∨
    (∃ p₁ ys, (len ys = c.exsSize param p₁ ∧
        ∀ i < c.exsSize param p₁, c.Graph L (c.exsChanges param i) p₁ ys.[i]) ∧
      p = ^∃ p₁ ∧ y = c.exs param p₁ ys) ) :=
  Iff.trans (c.construction L).case (by
    constructor
    · rintro ⟨param, p', y', e, H⟩;
      rcases show _ = param ∧ p = p' ∧ y = y' by simpa using e with ⟨rfl, rfl, rfl⟩
      refine H
    · intro H; exact ⟨_, _, _, rfl, H⟩)

variable (c β)

lemma graph_defined : 𝚺ᴬ₁-Relation₃ c.Graph L via β.graph L := .mk fun v ↦ by
  simp [Blueprint.graph, (c.construction L).fixpoint_defined.iff, Matrix.empty_eq]; rfl

@[simp]
lemma eval_graphDef (v : Fin 3 → V) :
    (β.graph L).val.Evalb v ↔ c.Graph L (v 0) (v 1) (v 2) := (graph_defined β c).iff

instance graph_definable : 𝚺ᴬ_[0 + 1]-Relation₃ c.Graph L := c.graph_defined.to_definable

variable {β}

lemma graph_dom_uformula {p r} :
    c.Graph L param p r → IsUFormulaᵢ L p := fun h ↦ Graph.case_iff.mp h |>.1

@[grind =]
lemma graph_rel_iff {k r v y} (hkr : L.IsRel k r) (hv : IsUTermVec L k v) :
    c.Graph L param (^rel k r v) y ↔ y = c.rel param k r v := by
  constructor
  · intro h
    rcases Graph.case_iff.mp h with ⟨_, (⟨k, r, v, H, rfl⟩ | ⟨H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
    · rcases (by simpa [qqRel] using H) with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · simp [qqRel, qqFalsum] at H
    · simp [qqRel, qqAnd] at H
    · simp [qqRel, qqOr] at H
    · simp [qqRel, qqImp] at H
    · simp [qqRel, qqAll] at H
    · simp [qqRel, qqExs] at H
  · rintro rfl; exact (Graph.case_iff).mpr ⟨by simp [hkr, hv], by disj 1; exact ⟨k, r, v, rfl, rfl⟩⟩

@[grind =]
lemma graph_falsum_iff {y} :
    c.Graph L param ^⊥ y ↔ y = c.falsum param := by
  constructor
  · intro h
    rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨H, rfl⟩ | ⟨_, _, _, _, _, _, H, _⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
    · simp [qqFalsum, qqRel] at H
    · rcases (by simpa [qqFalsum] using H); rfl
    · simp [qqFalsum, qqAnd] at H
    · simp [qqFalsum, qqOr] at H
    · simp [qqFalsum, qqImp] at H
    · simp [qqFalsum, qqAll] at H
    · simp [qqFalsum, qqExs] at H
  · rintro rfl; exact (Graph.case_iff).mpr ⟨by simp, by disj 2; exact ⟨rfl, rfl⟩⟩

lemma graph_rel {k r v} (hkr : L.IsRel k r) (hv : IsUTermVec L k v) :
    c.Graph L param (^rel k r v) (c.rel param k r v) :=
  (Graph.case_iff).mpr ⟨by simp [hkr, hv], by disj 1; exact ⟨k, r, v, rfl, rfl⟩⟩

lemma graph_falsum :
    c.Graph L param ^⊥ (c.falsum param) :=
  (Graph.case_iff).mpr ⟨by simp, by disj 2; exact ⟨rfl, rfl⟩⟩

lemma graph_and {p₁ p₂ r₁ r₂ : V} (hp₁ : IsUFormulaᵢ L p₁) (hp₂ : IsUFormulaᵢ L p₂)
    (h₁ : c.Graph L param p₁ r₁) (h₂ : c.Graph L param p₂ r₂) :
    c.Graph L param (p₁ ^⋏ p₂) (c.and param p₁ p₂ r₁ r₂) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁, hp₂], by disj 3; exact ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩⟩

lemma graph_and_inv {p₁ p₂ r : V} :
    c.Graph L param (p₁ ^⋏ p₂) r → ∃ r₁ r₂, c.Graph L param p₁ r₁ ∧ c.Graph L param p₂ r₂ ∧ r =
      c.and param p₁ p₂ r₁ r₂ := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨_, _, _, _, _, _, H, rfl⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
  · simp [qqAnd, qqRel] at H
  · simp [qqAnd, qqFalsum] at H
  · rcases (by simpa [qqAnd] using H) with ⟨rfl, rfl, rfl⟩
    exact ⟨_, _, by assumption, by assumption, rfl⟩
  · simp [qqAnd, qqOr] at H
  · simp [qqAnd, qqImp] at H
  · simp [qqAnd, qqAll] at H
  · simp [qqAnd, qqExs] at H

lemma graph_or {p₁ p₂ r₁ r₂ : V} (hp₁ : IsUFormulaᵢ L p₁) (hp₂ : IsUFormulaᵢ L p₂)
    (h₁ : c.Graph L param p₁ r₁) (h₂ : c.Graph L param p₂ r₂) :
    c.Graph L param (p₁ ^⋎ p₂) (c.or param p₁ p₂ r₁ r₂) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁, hp₂], by disj 4; exact ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩⟩

lemma graph_or_inv {p₁ p₂ r : V} :
    c.Graph L param (p₁ ^⋎ p₂) r → ∃ r₁ r₂, c.Graph L param p₁ r₁ ∧ c.Graph L param p₂ r₂ ∧ r =
      c.or param p₁ p₂ r₁ r₂ := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ |
      ⟨_, _, _, _, _, _, H, rfl⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
  · simp [qqOr, qqRel] at H
  · simp [qqOr, qqFalsum] at H
  · simp [qqOr, qqAnd] at H
  · rcases (by simpa [qqOr] using H) with ⟨rfl, rfl, rfl⟩
    exact ⟨_, _, by assumption, by assumption, rfl⟩
  · simp [qqOr, qqImp] at H
  · simp [qqOr, qqAll] at H
  · simp [qqOr, qqExs] at H

lemma graph_imp {p₁ p₂ r₁ r₂ : V} (hp₁ : IsUFormulaᵢ L p₁) (hp₂ : IsUFormulaᵢ L p₂)
    (h₁ : c.Graph L param p₁ r₁) (h₂ : c.Graph L param p₂ r₂) :
    c.Graph L param (p₁ ^🡒 p₂) (c.imp param p₁ p₂ r₁ r₂) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁, hp₂], by disj 5; exact ⟨p₁, p₂, r₁, r₂, h₁, h₂, rfl, rfl⟩⟩

lemma graph_imp_inv {p₁ p₂ r : V} :
    c.Graph L param (p₁ ^🡒 p₂) r → ∃ r₁ r₂, c.Graph L param p₁ r₁ ∧ c.Graph L param p₂ r₂ ∧ r =
      c.imp param p₁ p₂ r₁ r₂ := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, rfl⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, _⟩)⟩
  · simp [qqImp, qqRel] at H
  · simp [qqImp, qqFalsum] at H
  · simp [qqImp, qqAnd] at H
  · simp [qqImp, qqOr] at H
  · rcases (by simpa [qqImp] using H) with ⟨rfl, rfl, rfl⟩
    exact ⟨_, _, by assumption, by assumption, rfl⟩
  · simp [qqImp, qqAll] at H
  · simp [qqImp, qqExs] at H

lemma graph_all {p₁ ys : V} (hp₁ : IsUFormulaᵢ L p₁) (hl : len ys = c.allSize param p₁)
    (h₁ : ∀ i < c.allSize param p₁, c.Graph L (c.allChanges param i) p₁ ys.[i]) :
    c.Graph L param (^∀ p₁) (c.all param p₁ ys) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁], by disj 6; exact ⟨p₁, ys, ⟨hl, h₁⟩, rfl, rfl⟩⟩

lemma graph_all_inv {p₁ r : V} :
    c.Graph L param (^∀ p₁) r → ∃ ys, (len ys = c.allSize param p₁ ∧
      ∀ i < c.allSize param p₁, c.Graph L (c.allChanges param i) p₁ ys.[i]) ∧ r = c.all param p₁ ys
      := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, rfl⟩ | ⟨_, _, _, H, _⟩)⟩
  · simp [qqAll, qqRel] at H
  · simp [qqAll, qqFalsum] at H
  · simp [qqAll, qqAnd] at H
  · simp [qqAll, qqOr] at H
  · simp [qqAll, qqImp] at H
  · rcases (by simpa [qqAll] using H) with ⟨rfl, rfl⟩
    exact ⟨_, by assumption, rfl⟩
  · simp [qqAll, qqExs] at H

lemma graph_ex {p₁ ys : V} (hp₁ : IsUFormulaᵢ L p₁) (hl : len ys = c.exsSize param p₁)
    (h₁ : ∀ i < c.exsSize param p₁, c.Graph L (c.exsChanges param i) p₁ ys.[i]) :
    c.Graph L param (^∃ p₁) (c.exs param p₁ ys) :=
  (Graph.case_iff).mpr ⟨by simp [hp₁], by disj 7; exact ⟨p₁, ys, ⟨hl, h₁⟩, rfl, rfl⟩⟩

lemma graph_ex_inv {p₁ r : V} :
    c.Graph L param (^∃ p₁) r → ∃ ys, (len ys = c.exsSize param p₁ ∧
      ∀ i < c.exsSize param p₁, c.Graph L (c.exsChanges param i) p₁ ys.[i]) ∧ r = c.exs param p₁ ys
      := by
  intro h
  rcases Graph.case_iff.mp h with ⟨_, (⟨_, _, _, H, _⟩ | ⟨H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ |
      ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, _, _, _, H, _⟩ | ⟨_, _, _, H, _⟩ | ⟨_, _, _, H, rfl⟩)⟩
  · simp [qqExs, qqRel] at H
  · simp [qqExs, qqFalsum] at H
  · simp [qqExs, qqAnd] at H
  · simp [qqExs, qqOr] at H
  · simp [qqExs, qqImp] at H
  · simp [qqExs, qqAll] at H
  · rcases (by simpa [qqExs] using H) with ⟨rfl, rfl⟩
    exact ⟨_, by assumption, rfl⟩

variable (param)

lemma graph_exists {p : V} : IsUFormulaᵢ L p → ∃ y, c.Graph L param p y := by
  have : 𝚺ᴬ₁-Function₂ c.allChanges := c.allChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsChanges := c.exChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.allSize := c.allSize_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsSize := c.exsSize_defined.to_definable
  let f : V → V → V := fun p param ↦ Max.max param (Max.max
    (c.allChanges param (c.allSize param (π₂ (p - 1))))
    (c.exsChanges param (c.exsSize param (π₂ (p - 1)))))
  have hf : 𝚺ᴬ₁-Function₂ f := by definability
  apply bounded_all_sigma1_order_induction hf ?_ ?_ p param
  · definability
  intro p param ih hp
  rcases hp.case with
    (⟨k, r, v, hkr, hv, rfl⟩ | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ |
    ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  · exact ⟨c.rel param k r v, c.graph_rel hkr hv⟩
  · exact ⟨c.falsum param, c.graph_falsum⟩
  · rcases ih p₁ (by simp) param (by simp [f]) hp₁ with ⟨y₁, h₁⟩
    rcases ih p₂ (by simp) param (by simp [f]) hp₂ with ⟨y₂, h₂⟩
    exact ⟨c.and param p₁ p₂ y₁ y₂, c.graph_and hp₁ hp₂ h₁ h₂⟩
  · rcases ih p₁ (by simp) param (by simp [f]) hp₁ with ⟨y₁, h₁⟩
    rcases ih p₂ (by simp) param (by simp [f]) hp₂ with ⟨y₂, h₂⟩
    exact ⟨c.or param p₁ p₂ y₁ y₂, c.graph_or hp₁ hp₂ h₁ h₂⟩
  · rcases ih p₁ (by simp) param (by simp [f]) hp₁ with ⟨y₁, h₁⟩
    rcases ih p₂ (by simp) param (by simp [f]) hp₂ with ⟨y₂, h₂⟩
    exact ⟨c.imp param p₁ p₂ y₁ y₂, c.graph_imp hp₁ hp₂ h₁ h₂⟩
  · obtain ⟨ys, hl, hys⟩ : ∃ ys, len ys = c.allSize param p₁ ∧
        ∀ i < c.allSize param p₁, c.Graph L (c.allChanges param i) p₁ ys.[i] :=
      sigmaOne_skolem_vec (by definability) fun i hi ↦
        ih p₁ (by simp) _ (by simp [f, qqAll, c.allChanges_monotone hi.le]) hp₁
    exact ⟨c.all param p₁ ys, c.graph_all hp₁ hl hys⟩
  · obtain ⟨ys, hl, hys⟩ : ∃ ys, len ys = c.exsSize param p₁ ∧
        ∀ i < c.exsSize param p₁, c.Graph L (c.exsChanges param i) p₁ ys.[i] :=
      sigmaOne_skolem_vec (by definability) fun i hi ↦
        ih p₁ (by simp) _ (by simp [f, qqExs, c.exsChanges_monotone hi.le]) hp₁
    exact ⟨c.exs param p₁ ys, c.graph_ex hp₁ hl hys⟩

lemma graph_unique {p : V} (hp : IsUFormulaᵢ L p) :
    ∀ {param r r'}, c.Graph L param p r → c.Graph L param p r' → r = r' := by
  induction hp using IsUFormulaᵢ.ISigma1.pi1_succ_induction with
  | definable => definability
  | rel k R v hkR hv => simp [c.graph_rel_iff hkR hv]
  | falsum => simp [c.graph_falsum_iff]
  | and p₁ p₂ _ _ ih₁ ih₂ =>
    intro param r r' hr hr'
    rcases c.graph_and_inv hr with ⟨r₁, r₂, h₁, h₂, rfl⟩
    rcases c.graph_and_inv hr' with ⟨r₁', r₂', h₁', h₂', rfl⟩
    rcases ih₁ h₁ h₁'; rcases ih₂ h₂ h₂'; rfl
  | or p₁ p₂ _ _ ih₁ ih₂ =>
    intro param r r' hr hr'
    rcases c.graph_or_inv hr with ⟨r₁, r₂, h₁, h₂, rfl⟩
    rcases c.graph_or_inv hr' with ⟨r₁', r₂', h₁', h₂', rfl⟩
    rcases ih₁ h₁ h₁'; rcases ih₂ h₂ h₂'; rfl
  | imp p₁ p₂ _ _ ih₁ ih₂ =>
    intro param r r' hr hr'
    rcases c.graph_imp_inv hr with ⟨r₁, r₂, h₁, h₂, rfl⟩
    rcases c.graph_imp_inv hr' with ⟨r₁', r₂', h₁', h₂', rfl⟩
    rcases ih₁ h₁ h₁'; rcases ih₂ h₂ h₂'; rfl
  | all p _ ih =>
    intro param r r' hr hr'
    rcases c.graph_all_inv hr with ⟨ys, ⟨hl, hys⟩, rfl⟩
    rcases c.graph_all_inv hr' with ⟨ys', ⟨hl', hys'⟩, rfl⟩
    rw [nth_ext (hl.trans hl'.symm) fun i hi ↦ ih (hys i (hl ▸ hi)) (hys' i (hl ▸ hi))]
  | exs p _ ih =>
    intro param r r' hr hr'
    rcases c.graph_ex_inv hr with ⟨ys, ⟨hl, hys⟩, rfl⟩
    rcases c.graph_ex_inv hr' with ⟨ys', ⟨hl', hys'⟩, rfl⟩
    rw [nth_ext (hl.trans hl'.symm) fun i hi ↦ ih (hys i (hl ▸ hi)) (hys' i (hl ▸ hi))]

lemma exists_unique {p : V} (hp : IsUFormulaᵢ L p) : ∃! r, c.Graph L param p r := by
  rcases c.graph_exists param hp with ⟨r, hr⟩
  exact ExistsUnique.intro r hr (fun r' hr' ↦ c.graph_unique hp hr' hr)

variable (L)

lemma exists_unique_all (p : V) : ∃! r, (IsUFormulaᵢ L p → c.Graph L param p r) ∧
    (¬IsUFormulaᵢ L p → r = 0) := by
  by_cases hp : IsUFormulaᵢ L p <;> simp [hp, exists_unique]

noncomputable def result (p : V) : V := Classical.choose! (c.exists_unique_all L param p)

variable {L}

lemma result_prop {p : V} (hp : IsUFormulaᵢ L p) : c.Graph L param p (c.result L param p) :=
  Classical.choose!_spec (c.exists_unique_all L param p) |>.1 hp

lemma result_prop_not {p : V} (hp : ¬IsUFormulaᵢ L p) : c.result L param p = 0 :=
  Classical.choose!_spec (c.exists_unique_all L param p) |>.2 hp

variable {param}

lemma result_eq_of_graph {p r} (h : c.Graph L param p r) : c.result L param p = r := Eq.symm <|
  Classical.choose_uniq (c.exists_unique_all L param p) (by simp [c.graph_dom_uformula h, h])

@[simp, grind =]
lemma result_rel {k R v} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    c.result L param (^rel k R v) = c.rel param k R v :=
  c.result_eq_of_graph (c.graph_rel hR hv)

@[simp, grind =]
lemma result_falsum : c.result L param ^⊥ = c.falsum param := c.result_eq_of_graph
  c.graph_falsum

@[simp, grind =]
lemma result_and {p q}
    (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    c.result L param (p ^⋏ q) = c.and param p q (c.result L param p) (c.result L param q) :=
  c.result_eq_of_graph (c.graph_and hp hq (c.result_prop param hp) (c.result_prop param hq))

@[simp, grind =]
lemma result_or {p q}
    (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    c.result L param (p ^⋎ q) = c.or param p q (c.result L param p) (c.result L param q) :=
  c.result_eq_of_graph (c.graph_or hp hq (c.result_prop param hp) (c.result_prop param hq))

@[simp, grind =]
lemma result_imp {p q}
    (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    c.result L param (p ^🡒 q) = c.imp param p q (c.result L param p) (c.result L param q) :=
  c.result_eq_of_graph (c.graph_imp hp hq (c.result_prop param hp) (c.result_prop param hq))

@[simp, grind =]
lemma result_all {p} (hp : IsUFormulaᵢ L p) (hs : c.allSize param p = 1) :
    c.result L param (^∀ p) = c.all param p ?[c.result L (c.allChanges param 0) p] :=
  c.result_eq_of_graph (c.graph_all hp (by simp [hs]) fun i hi ↦ by
    rcases lt_one_iff_eq_zero.mp (hs ▸ hi); simpa using c.result_prop _ hp)

@[simp, grind =]
lemma result_exs {p} (hp : IsUFormulaᵢ L p) (hs : c.exsSize param p = 1) :
    c.result L param (^∃ p) = c.exs param p ?[c.result L (c.exsChanges param 0) p] :=
  c.result_eq_of_graph (c.graph_ex hp (by simp [hs]) fun i hi ↦ by
    rcases lt_one_iff_eq_zero.mp (hs ▸ hi); simpa using c.result_prop _ hp)

section

lemma result_defined : 𝚺ᴬ₁-Function₂ c.result L via β.result L := .mk fun v ↦ by
  simp [Blueprint.result, result, c.eval_graphDef]

instance result_definable : 𝚺ᴬ_[0 + 1]-Function₂ c.result L := c.result_defined.to_definable

end

lemma uformula_result_induction {P : V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₃ P)
    (hRel : ∀ param k R v, L.IsRel k R → IsUTermVec L k v → P param (^rel k R v) (c.rel param k R
      v))
    (hfalsum : ∀ param, P param ^⊥ (c.falsum param))
    (hand : ∀ param p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q →
      P param p (c.result L param p) → P param q (c.result L param q) → P param (p ^⋏ q) (c.and
        param p q (c.result L param p) (c.result L param q)))
    (hor : ∀ param p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q →
      P param p (c.result L param p) → P param q (c.result L param q) → P param (p ^⋎ q) (c.or
        param p q (c.result L param p) (c.result L param q)))
    (himp : ∀ param p q, IsUFormulaᵢ L p → IsUFormulaᵢ L q →
      P param p (c.result L param p) → P param q (c.result L param q) → P param (p ^🡒 q) (c.imp
        param p q (c.result L param p) (c.result L param q)))
    (hall : ∀ param p, IsUFormulaᵢ L p →
      (∀ i < c.allSize param p,
        P (c.allChanges param i) p (c.result L (c.allChanges param i) p)) →
      P param (^∀ p) (c.result L param (^∀ p)))
    (hexs : ∀ param p, IsUFormulaᵢ L p →
      (∀ i < c.exsSize param p,
        P (c.exsChanges param i) p (c.result L (c.exsChanges param i) p)) →
      P param (^∃ p) (c.result L param (^∃ p))) :
    ∀ {param p : V}, IsUFormulaᵢ L p → P param p (c.result L param p) := by
  have : 𝚺ᴬ₁-Function₂ c.result L := c.result_definable
  have : 𝚺ᴬ₁-Function₂ c.allChanges := c.allChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsChanges := c.exChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.allSize := c.allSize_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsSize := c.exsSize_defined.to_definable
  let f : V → V → V := fun p param ↦ Max.max param (Max.max
    (c.allChanges param (c.allSize param (π₂ (p - 1))))
    (c.exsChanges param (c.exsSize param (π₂ (p - 1)))))
  have hf : 𝚺ᴬ₁-Function₂ f := by definability
  intro param p
  apply bounded_all_sigma1_order_induction hf ?_ ?_ p param
  · apply Bounding.HierarchySymbol.Definable.imp
      (Bounding.HierarchySymbol.Definable.comp₁ (Bounding.HierarchySymbol.DefinableFunction.var _))
      (Bounding.HierarchySymbol.Definable.comp₃
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction₂.comp
          (Bounding.HierarchySymbol.DefinableFunction.var _)
            (Bounding.HierarchySymbol.DefinableFunction.var _)))
  intro p param ih hp
  rcases hp.case with
    (⟨k, r, v, hkr, hv, rfl⟩ | rfl | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ |
      ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  · simpa [hkr, hv] using hRel param k r v hkr hv
  · simpa using hfalsum param
  · simpa [c.result_and hp₁ hp₂] using
      hand param p₁ p₂ hp₁ hp₂ (ih p₁ (by simp) param (by simp [f]) hp₁)
        (ih p₂ (by simp) param (by simp [f]) hp₂)
  · simpa [c.result_or hp₁ hp₂] using
      hor param p₁ p₂ hp₁ hp₂ (ih p₁ (by simp) param (by simp [f]) hp₁)
        (ih p₂ (by simp) param (by simp [f]) hp₂)
  · simpa [c.result_imp hp₁ hp₂] using
      himp param p₁ p₂ hp₁ hp₂ (ih p₁ (by simp) param (by simp [f]) hp₁)
        (ih p₂ (by simp) param (by simp [f]) hp₂)
  · exact hall param p₁ hp₁ fun i hi ↦
      ih p₁ (by simp) _ (by simp [f, qqAll, c.allChanges_monotone hi.le]) hp₁
  · exact hexs param p₁ hp₁ fun i hi ↦
      ih p₁ (by simp) _ (by simp [f, qqExs, c.exsChanges_monotone hi.le]) hp₁

end Construction

end UformulaRec1ᵢ

variable {Γ : Polarity} {m : ℕ}

section bvᵢ

namespace BVᵢ

variable (L)

noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y param k R v. ∃ M, !(termBVVecGraph L) M k v ∧ !listMaxDef y M”
  falsum := .mkSigma “y param. y = 0”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !max.dfn y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !max.dfn y y₁ y₂”
  imp := .mkSigma “y param p₁ p₂ y₁ y₂. !max.dfn y y₁ y₂”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !subDef y y₁ 1”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !subDef y y₁ 1”

noncomputable def construction : UformulaRec1ᵢ.Construction V (blueprint L) where
  rel {_} := fun k _ v ↦ listMax (termBVVec L k v)
  falsum {_} := 0
  and {_} := fun _ _ y₁ y₂ ↦ Max.max y₁ y₂
  or {_} := fun _ _ y₁ y₂ ↦ Max.max y₁ y₂
  imp {_} := fun _ _ y₁ y₂ ↦ Max.max y₁ y₂
  all {_} := fun _ ys ↦ ys.[0] - 1
  exs {_} := fun _ ys ↦ ys.[0] - 1
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end BVᵢ

open BVᵢ

variable (L)

noncomputable def bvᵢ (p : V) : V := (BVᵢ.construction L).result L 0 p

noncomputable def bvᵢGraph : 𝚺ᴬ₁.Semisentence 2 := ((BVᵢ.blueprint L).result L).rew (Rew.subst ![#0,
  ‘0’, #1])

variable {L}

section

instance bvᵢ.defined : 𝚺ᴬ₁-Function₁ bvᵢ (V := V) L via bvᵢGraph L := .mk fun v ↦ by
  simpa [bvᵢGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using! (BVᵢ.construction
    L).result_defined.defined ![v 0, 0, v 1]

instance bvᵢ.definable : 𝚺ᴬ₁-Function₁ bvᵢ (V := V) L := bvᵢ.defined.to_definable

instance bvᵢ.definable' : Γᴬ_[m + 1]-Function₁ bvᵢ (V := V) L := bvᵢ.definable.of_sigmaOne

end

@[simp, grind =]
lemma bvᵢ_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    bvᵢ L (^rel k R v) = listMax (termBVVec L k v) := by simp [bvᵢ, hR, hv, BVᵢ.construction]

@[simp, grind =]
lemma bvᵢ_falsum : bvᵢ L (^⊥ : V) = 0 := by simp [bvᵢ, BVᵢ.construction]

@[simp, grind =]
lemma bvᵢ_and {p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    bvᵢ L (p ^⋏ q) = Max.max (bvᵢ L p) (bvᵢ L q) := by simp [bvᵢ, hp, hq, BVᵢ.construction]

@[simp, grind =]
lemma bvᵢ_or {p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    bvᵢ L (p ^⋎ q) = Max.max (bvᵢ L p) (bvᵢ L q) := by simp [bvᵢ, hp, hq, construction]

@[simp, grind =]
lemma bvᵢ_imp {p q : V} (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    bvᵢ L (p ^🡒 q) = Max.max (bvᵢ L p) (bvᵢ L q) := by simp [bvᵢ, hp, hq, construction]

@[simp, grind =]
lemma bvᵢ_all {p : V} (hp : IsUFormulaᵢ L p) : bvᵢ L (^∀ p) = bvᵢ L p - 1 := by simp [bvᵢ, hp,
  construction]

@[simp, grind =]
lemma bvᵢ_ex {p : V} (hp : IsUFormulaᵢ L p) : bvᵢ L (^∃ p) = bvᵢ L p - 1 := by simp [bvᵢ, hp,
  construction]

lemma bvᵢ_eq_of_not_isUFormulaᵢ {p : V} (h : ¬IsUFormulaᵢ L p) : bvᵢ L p = 0 := (construction
  L).result_prop_not _ h

end bvᵢ

section isSemiformula

variable (L)

structure IsSemiformulaᵢ (n p : V) : Prop where
  isUFormulaᵢ : IsUFormulaᵢ L p
  bv_le : bvᵢ L p ≤ n

abbrev IsFormulaᵢ (p : V) : Prop := IsSemiformulaᵢ L 0 p

noncomputable def isSemiformulaᵢ : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “n p. !(isUFormulaᵢ L).sigma p ∧ ∃ b, !(bvᵢGraph L) b p ∧ b ≤ n”)
  (.mkPi “n p. !(isUFormulaᵢ L).pi p ∧ ∀ b, !(bvᵢGraph L) b p → b ≤ n”)

variable {L}

lemma isSemiformulaᵢ_iff {n p : V} :
    IsSemiformulaᵢ L n p ↔ IsUFormulaᵢ L p ∧ bvᵢ L p ≤ n :=
  ⟨fun h ↦ ⟨h.isUFormulaᵢ, h.bv_le⟩, by rintro ⟨hp, h⟩; exact ⟨hp, h⟩⟩

section

instance IsSemiformulaᵢ.defined : 𝚫ᴬ₁-Relation IsSemiformulaᵢ (V := V) L via isSemiformulaᵢ L :=
  .mk <| by
  constructor
  · intro v; simp [isSemiformulaᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma, bvᵢ.defined.iff]
  · intro v; simp [isSemiformulaᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma, bvᵢ.defined.iff,
    isSemiformulaᵢ_iff]

instance IsSemiformulaᵢ.definable : 𝚫ᴬ₁-Relation IsSemiformulaᵢ (V := V) L :=
  IsSemiformulaᵢ.defined.to_definable

instance IsSemiformulaᵢ.definable' : Γᴬ_[m + 1]-Relation IsSemiformulaᵢ (V := V) L :=
  IsSemiformulaᵢ.definable.of_deltaOne

end

@[simp, grind .]
lemma IsUFormulaᵢ.isSemiformulaᵢ {p : V} (h : IsUFormulaᵢ L p) : IsSemiformulaᵢ L (bvᵢ L p) p
  where
  isUFormulaᵢ := h
  bv_le := by rfl

@[simp, grind =]
lemma IsSemiformulaᵢ.rel {n k r v : V} :
    IsSemiformulaᵢ L n (^rel k r v) ↔ L.IsRel k r ∧ IsSemitermVec L k n v := by
  constructor
  · intro h
    have hrv : L.IsRel k r ∧ IsUTermVec L k v := by simpa using h.isUFormulaᵢ
    exact ⟨hrv.1, hrv.2, fun {i} hi ↦ by
      have : listMax (termBVVec L k v) ≤ n := by simpa [hrv] using h.bv_le
      exact le_trans (le_trans (by simp_all) (nth_le_listMax (i := i) (by simp_all))) this⟩
  · rintro ⟨hr, hv⟩
    exact ⟨by simp [hr, hv.isUTerm], by
      rw [bvᵢ_rel hr hv.isUTerm]
      apply listMaxss_le
      intro i hi
      have := hv.bv (i := i) (by simpa [hv.isUTerm] using hi)
      rwa [nth_termBVVec hv.isUTerm (by simpa [hv.isUTerm] using hi)]⟩

@[simp, grind .]
lemma IsSemiformulaᵢ.falsum {n : V} : IsSemiformulaᵢ L n ^⊥ := ⟨by simp, by simp⟩

@[simp, grind =]
lemma IsSemiformulaᵢ.and {n p q : V} :
    IsSemiformulaᵢ L n (p ^⋏ q) ↔ IsSemiformulaᵢ L n p ∧ IsSemiformulaᵢ L n q := by
  constructor
  · intro h
    have hpq : IsUFormulaᵢ L p ∧ IsUFormulaᵢ L q := by simpa using h.isUFormulaᵢ
    have hbv : bvᵢ L p ≤ n ∧ bvᵢ L q ≤ n := by simpa [hpq] using h.bv_le
    exact ⟨⟨hpq.1, hbv.1⟩, ⟨hpq.2, hbv.2⟩⟩
  · rintro ⟨hp, hq⟩
    exact ⟨by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ],
      by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, hp.bv_le, hq.bv_le]⟩

@[simp, grind =]
lemma IsSemiformulaᵢ.or {n p q : V} :
    IsSemiformulaᵢ L n (p ^⋎ q) ↔ IsSemiformulaᵢ L n p ∧ IsSemiformulaᵢ L n q := by
  constructor
  · intro h
    have hpq : IsUFormulaᵢ L p ∧ IsUFormulaᵢ L q := by simpa using h.isUFormulaᵢ
    have hbv : bvᵢ L p ≤ n ∧ bvᵢ L q ≤ n := by simpa [hpq] using h.bv_le
    exact ⟨⟨hpq.1, hbv.1⟩, ⟨hpq.2, hbv.2⟩⟩
  · rintro ⟨hp, hq⟩
    exact ⟨by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ],
      by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, hp.bv_le, hq.bv_le]⟩

@[simp, grind =]
lemma IsSemiformulaᵢ.imp {n p q : V} :
    IsSemiformulaᵢ L n (p ^🡒 q) ↔ IsSemiformulaᵢ L n p ∧ IsSemiformulaᵢ L n q := by
  constructor
  · intro h
    have hpq : IsUFormulaᵢ L p ∧ IsUFormulaᵢ L q := by simpa using h.isUFormulaᵢ
    have hbv : bvᵢ L p ≤ n ∧ bvᵢ L q ≤ n := by simpa [hpq] using h.bv_le
    exact ⟨⟨hpq.1, hbv.1⟩, ⟨hpq.2, hbv.2⟩⟩
  · rintro ⟨hp, hq⟩
    exact ⟨by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ],
      by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, hp.bv_le, hq.bv_le]⟩

@[simp, grind =]
lemma IsSemiformulaᵢ.all {n p : V} :
    IsSemiformulaᵢ L n (^∀ p) ↔ IsSemiformulaᵢ L (n + 1) p := by
  constructor
  · intro h
    exact ⟨by simpa using h.isUFormulaᵢ, by
      simpa [show IsUFormulaᵢ L p by simpa using h.isUFormulaᵢ] using h.bv_le⟩
  · intro h
    exact ⟨by simp [h.isUFormulaᵢ], by simp [h.isUFormulaᵢ, h.bv_le]⟩

@[simp, grind =]
lemma IsSemiformulaᵢ.exs {n p : V} :
    IsSemiformulaᵢ L n (^∃ p) ↔ IsSemiformulaᵢ L (n + 1) p := by
  constructor
  · intro h
    exact ⟨by simpa using h.isUFormulaᵢ, by
      simpa [show IsUFormulaᵢ L p by simpa using h.isUFormulaᵢ] using h.bv_le⟩
  · intro h
    exact ⟨by simp [h.isUFormulaᵢ], by simp [h.isUFormulaᵢ, h.bv_le]⟩

lemma IsSemiformulaᵢ.case_iff {n p : V} :
    IsSemiformulaᵢ L n p ↔
    (∃ k R v, L.IsRel k R ∧ IsSemitermVec L k n v ∧ p = ^rel k R v) ∨
    (p = ^⊥) ∨
    (∃ p₁ p₂, IsSemiformulaᵢ L n p₁ ∧ IsSemiformulaᵢ L n p₂ ∧ p = p₁ ^⋏ p₂) ∨
    (∃ p₁ p₂, IsSemiformulaᵢ L n p₁ ∧ IsSemiformulaᵢ L n p₂ ∧ p = p₁ ^⋎ p₂) ∨
    (∃ p₁ p₂, IsSemiformulaᵢ L n p₁ ∧ IsSemiformulaᵢ L n p₂ ∧ p = p₁ ^🡒 p₂) ∨
    (∃ p₁, IsSemiformulaᵢ L (n + 1) p₁ ∧ p = ^∀ p₁) ∨
    (∃ p₁, IsSemiformulaᵢ L (n + 1) p₁ ∧ p = ^∃ p₁) := by
  constructor
  · intro h
    rcases h.isUFormulaᵢ.case with
      (⟨k, r, v, _, _, rfl⟩ | rfl | ⟨p₁, p₂, _, _, rfl⟩ | ⟨p₁, p₂, _, _, rfl⟩ |
        ⟨p₁, p₂, _, _, rfl⟩ | ⟨p₁, _, rfl⟩ | ⟨p₁, _, rfl⟩)
    · have : L.IsRel k r ∧ IsSemitermVec L k n v := by simpa using h
      disj 1; exact ⟨k, r, v, by simp [this]⟩;
    · disj 2; rfl;
    · have : IsSemiformulaᵢ L n p₁ ∧ IsSemiformulaᵢ L n p₂ := by simpa using h
      disj 3; exact ⟨p₁, p₂, by simp [this]⟩;
    · have : IsSemiformulaᵢ L n p₁ ∧ IsSemiformulaᵢ L n p₂ := by simpa using h
      disj 4; exact ⟨p₁, p₂, by simp [this]⟩;
    · have : IsSemiformulaᵢ L n p₁ ∧ IsSemiformulaᵢ L n p₂ := by simpa using h
      disj 5; exact ⟨p₁, p₂, by simp [this]⟩;
    · have : IsSemiformulaᵢ L (n + 1) p₁ := by simpa using h
      disj 6; exact ⟨p₁, by simp [this]⟩;
    · have : IsSemiformulaᵢ L (n + 1) p₁ := by simpa using h
      disj 7; exact ⟨p₁, by simp [this]⟩;
  · rintro (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
      ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩) <;> simp [*]

lemma IsSemiformulaᵢ.case {P : V → V → Prop} {n p} (hp : IsSemiformulaᵢ L n p)
    (hrel : ∀ n k r v, L.IsRel k r → IsSemitermVec L k n v → P n (^rel k r v))
    (hfalsum : ∀ n, P n ^⊥)
    (hand : ∀ n p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q → P n (p ^⋏ q))
    (hor : ∀ n p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q → P n (p ^⋎ q))
    (himp : ∀ n p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q → P n (p ^🡒 q))
    (hall : ∀ n p, IsSemiformulaᵢ L (n + 1) p → P n (^∀ p))
    (hexs : ∀ n p, IsSemiformulaᵢ L (n + 1) p → P n (^∃ p)) : P n p := by
  rcases IsSemiformulaᵢ.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
      ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · exact hrel _ _ _ _ hR hv
  · exact hfalsum n
  · exact hand _ _ _ h₁ h₂
  · exact hor _ _ _ h₁ h₂
  · exact himp _ _ _ h₁ h₂
  · exact hall _ _ h₁
  · exact hexs _ _ h₁

@[elab_as_elim]
lemma IsSemiformulaᵢ.sigma1_structural_induction
    {motive : (n p : V) → IsSemiformulaᵢ L n p → Prop}
    (definable : 𝚺ᴬ₁-Relation fun n p ↦ ∀ h : IsSemiformulaᵢ L n p, motive n p h)
    (rel : ∀ n k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k n v),
      motive n (^rel k r v) (by simp [hr, hv]))
    (falsum : ∀ n, motive n ^⊥ (by simp))
    (and : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^⋎ q) (by simp [hp, hq]))
    (imp : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^🡒 q) (by simp [hp, hq]))
    (all : ∀ n p (hp : IsSemiformulaᵢ L (n + 1) p),
      motive (n + 1) p hp → motive n (^∀ p) (by simp [hp]))
    (exs : ∀ n p (hp : IsSemiformulaᵢ L (n + 1) p),
      motive (n + 1) p hp → motive n (^∃ p) (by simp [hp]))
    {n p : V} (hp : IsSemiformulaᵢ L n p) : motive n p hp := by
  have : 𝚺ᴬ₁-Function₂ (fun _ (n : V) ↦ n + 1) := by definability
  refine bounded_all_sigma1_order_induction this
    (P := fun p n ↦ IsSemiformulaᵢ L n p → ∀ h : IsSemiformulaᵢ L n p, motive n p h) ?_ ?_ p n hp hp
  · exact Bounding.HierarchySymbol.Definable.imp (by definability)
      (definable.comp₂ (.var _) (.var _))
  intro p n ih hp _
  rcases IsSemiformulaᵢ.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
      ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · exact rel _ _ _ _ hR hv
  · exact falsum _
  · exact and _ _ _ h₁ h₂ (ih p₁ (by simp) n (by simp) h₁ h₁) (ih p₂ (by simp) n (by simp) h₂ h₂)
  · exact or _ _ _ h₁ h₂ (ih p₁ (by simp) n (by simp) h₁ h₁) (ih p₂ (by simp) n (by simp) h₂ h₂)
  · exact imp _ _ _ h₁ h₂ (ih p₁ (by simp) n (by simp) h₁ h₁) (ih p₂ (by simp) n (by simp) h₂ h₂)
  · exact all _ _ h₁ (ih p₁ (by simp) (n + 1) (by simp) h₁ h₁)
  · exact exs _ _ h₁ (ih p₁ (by simp) (n + 1) (by simp) h₁ h₁)

@[elab_as_elim]
lemma IsSemiformulaᵢ.pi1_structural_induction
    {motive : (n p : V) → IsSemiformulaᵢ L n p → Prop}
    (definable : 𝚷ᴬ₁-Relation fun n p ↦ ∀ h : IsSemiformulaᵢ L n p, motive n p h)
    (rel : ∀ n k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k n v),
      motive n (^rel k r v) (by simp [hr, hv]))
    (falsum : ∀ n, motive n ^⊥ (by simp))
    (and : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^⋎ q) (by simp [hp, hq]))
    (imp : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^🡒 q) (by simp [hp, hq]))
    (all : ∀ n p (hp : IsSemiformulaᵢ L (n + 1) p),
      motive (n + 1) p hp → motive n (^∀ p) (by simp [hp]))
    (exs : ∀ n p (hp : IsSemiformulaᵢ L (n + 1) p),
      motive (n + 1) p hp → motive n (^∃ p) (by simp [hp]))
    {n p : V} (hp : IsSemiformulaᵢ L n p) : motive n p hp := by
  have hu := hp.isUFormulaᵢ
  induction hu using IsUFormulaᵢ.ISigma1.pi1_succ_induction generalizing n with
  | definable => definability
  | rel k R v hR _ =>
    exact rel _ _ _ _ hR (by simpa [hR] using hp)
  | falsum => exact falsum n
  | and p q _ _ ihp ihq =>
    have : IsSemiformulaᵢ L n p ∧ IsSemiformulaᵢ L n q := by simpa using hp
    exact and _ _ _ this.1 this.2 (ihp this.1) (ihq this.2)
  | or p q _ _ ihp ihq =>
    have : IsSemiformulaᵢ L n p ∧ IsSemiformulaᵢ L n q := by simpa using hp
    exact or _ _ _ this.1 this.2 (ihp this.1) (ihq this.2)
  | imp p q _ _ ihp ihq =>
    have : IsSemiformulaᵢ L n p ∧ IsSemiformulaᵢ L n q := by simpa using hp
    exact imp _ _ _ this.1 this.2 (ihp this.1) (ihq this.2)
  | all p _ ihp =>
    have : IsSemiformulaᵢ L (n + 1) p := by simpa using hp
    exact all _ _ this (ihp this)
  | exs p _ ihp =>
    have : IsSemiformulaᵢ L (n + 1) p := by simpa using hp
    exact exs _ _ this (ihp this)

@[elab_as_elim]
lemma IsSemiformulaᵢ.induction1 (Γ) {motive : (n p : V) → IsSemiformulaᵢ L n p → Prop}
    (definable : Γᴬ_[1]-Relation fun n p ↦ ∀ h : IsSemiformulaᵢ L n p, motive n p h)
    (rel : ∀ n k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k n v),
      motive n (^rel k r v) (by simp [hr, hv]))
    (falsum : ∀ n, motive n ^⊥ (by simp))
    (and : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^⋎ q) (by simp [hp, hq]))
    (imp : ∀ n p q (hp : IsSemiformulaᵢ L n p) (hq : IsSemiformulaᵢ L n q),
      motive n p hp → motive n q hq → motive n (p ^🡒 q) (by simp [hp, hq]))
    (all : ∀ n p (hp : IsSemiformulaᵢ L (n + 1) p),
      motive (n + 1) p hp → motive n (^∀ p) (by simp [hp]))
    (exs : ∀ n p (hp : IsSemiformulaᵢ L (n + 1) p),
      motive (n + 1) p hp → motive n (^∃ p) (by simp [hp]))
    {n p : V} (hp : IsSemiformulaᵢ L n p) : motive n p hp :=
  match Γ with
  | 𝚺 => IsSemiformulaᵢ.sigma1_structural_induction definable rel falsum and or imp all exs hp
  | 𝚷 => IsSemiformulaᵢ.pi1_structural_induction definable rel falsum and or imp all exs hp
  | 𝚫 => IsSemiformulaᵢ.sigma1_structural_induction definable.of_delta rel falsum and or imp
    all exs hp

@[grind →]
lemma IsSemiformulaᵢ.pos {n p : V} (h : IsSemiformulaᵢ L n p) : 0 < p := h.isUFormulaᵢ.pos

@[simp, grind .]
lemma IsSemiformulaᵢ.not_zero (m : V) : ¬IsSemiformulaᵢ L m (0 : V) := by intro h; simpa
  using h.pos

end isSemiformula

namespace UformulaRec1ᵢ.Construction

variable {β : Blueprint} {c : Construction V β} {param : V}

lemma semiformula_result_induction {P : V → V → V → V → Prop} (hP : 𝚺ᴬ₁-Relation₄ P)
    (hRel : ∀ n param k R v, L.IsRel k R → IsSemitermVec L k n v → P param n (^rel k R v) (c.rel
      param k R v))
    (hfalsum : ∀ n param, P param n ^⊥ (c.falsum param))
    (hand : ∀ n param p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q →
      P param n p (c.result L param p) → P param n q (c.result L param q) → P param n (p ^⋏ q)
        (c.and param p q (c.result L param p) (c.result L param q)))
    (hor : ∀ n param p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q →
      P param n p (c.result L param p) → P param n q (c.result L param q) → P param n (p ^⋎ q)
        (c.or param p q (c.result L param p) (c.result L param q)))
    (himp : ∀ n param p q, IsSemiformulaᵢ L n p → IsSemiformulaᵢ L n q →
      P param n p (c.result L param p) → P param n q (c.result L param q) → P param n (p ^🡒 q)
        (c.imp param p q (c.result L param p) (c.result L param q)))
    (hall : ∀ n param p, IsSemiformulaᵢ L (n + 1) p →
      (∀ i < c.allSize param p,
        P (c.allChanges param i) (n + 1) p (c.result L (c.allChanges param i) p)) →
      P param n (^∀ p) (c.result L param (^∀ p)))
    (hexs : ∀ n param p, IsSemiformulaᵢ L (n + 1) p →
      (∀ i < c.exsSize param p,
        P (c.exsChanges param i) (n + 1) p (c.result L (c.exsChanges param i) p)) →
      P param n (^∃ p) (c.result L param (^∃ p))) :
    ∀ {param n p : V}, IsSemiformulaᵢ L n p → P param n p (c.result L param p) := by
  have : 𝚺ᴬ₁-Function₂ c.result L := c.result_definable
  have : 𝚺ᴬ₁-Function₂ c.allChanges := c.allChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsChanges := c.exChanges_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.allSize := c.allSize_defined.to_definable
  have : 𝚺ᴬ₁-Function₂ c.exsSize := c.exsSize_defined.to_definable
  let f : V → V → V → V := fun p param _ ↦ Max.max param (Max.max
    (c.allChanges param (c.allSize param (π₂ (p - 1))))
    (c.exsChanges param (c.exsSize param (π₂ (p - 1)))))
  have hf : 𝚺ᴬ₁-Function₃ f := by definability
  let g : V → V → V → V := fun _ _ n ↦ n + 1
  have hg : 𝚺ᴬ₁-Function₃ g := by definability
  intro param n p
  apply bounded_all_sigma1_order_induction₂ hf hg ?_ ?_ p param n
  · apply Bounding.HierarchySymbol.Definable.imp
    · exact Bounding.HierarchySymbol.Definable.comp₂
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _)
    · apply (Bounding.HierarchySymbol.Definable.comp₄
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.var _))
      apply Bounding.HierarchySymbol.DefinableFunction₂.comp
        (Bounding.HierarchySymbol.DefinableFunction.var _)
          (Bounding.HierarchySymbol.DefinableFunction.var _)
  intro p param n ih hp
  rcases IsSemiformulaᵢ.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
      ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · simpa [hR, hv.isUTerm] using hRel n param k R v hR hv
  · simpa using hfalsum n param
  · simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using
      hand n param p₁ p₂ h₁ h₂
        (ih p₁ (by simp) param (by simp [f]) n (by simp [g]) h₁)
        (ih p₂ (by simp) param (by simp [f]) n (by simp [g]) h₂)
  · simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using
      hor n param p₁ p₂ h₁ h₂
        (ih p₁ (by simp) param (by simp [f]) n (by simp [g]) h₁)
        (ih p₂ (by simp) param (by simp [f]) n (by simp [g]) h₂)
  · simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using
      himp n param p₁ p₂ h₁ h₂
        (ih p₁ (by simp) param (by simp [f]) n (by simp [g]) h₁)
        (ih p₂ (by simp) param (by simp [f]) n (by simp [g]) h₂)
  · simpa [h₁.isUFormulaᵢ] using
      hall n param p₁ h₁ fun i hi ↦ ih p₁ (by simp) _
        (by simp [f, qqAll, c.allChanges_monotone hi.le]) (n + 1) (by simp [g]) h₁
  · simpa [h₁.isUFormulaᵢ] using
      hexs n param p₁ h₁ fun i hi ↦ ih p₁ (by simp) _
        (by simp [f, qqExs, c.exsChanges_monotone hi.le]) (n + 1) (by simp [g]) h₁

end UformulaRec1ᵢ.Construction

end FFL.FirstOrder.Arithmetic.Bootstrapping
