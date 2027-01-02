module

public import Foundation.Logic.LogicSymbol
public import Mathlib.Data.Finset.Basic

/-!
# Formulas of interpretability logic

Modal formulas extended by the binary interpretability connective `▷`.
-/

@[expose] public section

namespace FFL.InterpretabilityLogic

inductive Formula (α : Type*) where
  | atom   : α → Formula α
  | falsum : Formula α
  | imp    : Formula α → Formula α → Formula α
  | box    : Formula α → Formula α
  | rhd    : Formula α → Formula α → Formula α
  deriving DecidableEq

abbrev FormulaSet (α : Type*) := Set (Formula α)

namespace Formula

variable {α : Type*} {A B : Formula α}

scoped[FFL.InterpretabilityLogic] prefix:max "#" => Formula.atom

abbrev neg (A : Formula α) : Formula α := imp A falsum

abbrev verum : Formula α := imp falsum falsum

abbrev or (A B : Formula α) : Formula α := imp (neg A) B

abbrev and (A B : Formula α) : Formula α := neg (imp A (neg B))

abbrev dia (A : Formula α) : Formula α := neg (box (neg A))

instance : LogicalConnective (Formula α) where
  tilde := neg
  arrow := imp
  wedge := and
  vee := or

instance : LogicalNeutral (Formula α) where
  top := verum
  bot := falsum

instance : Box (Formula α) := ⟨box⟩

instance : Dia (Formula α) := ⟨dia⟩

instance : Rhd (Formula α) := ⟨rhd⟩

instance : ŁukasiewiczAbbrev (Formula α) where
  neg := rfl
  top := rfl
  or := rfl
  and := rfl

@[simp, grind =]
lemma imp_inj {A₁ A₂ B₁ B₂ : Formula α} : A₁ 🡒 A₂ = B₁ 🡒 B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ :=
  Iff.of_eq <| imp.injEq _ _ _ _

@[simp, grind =]
lemma box_inj : □A = □B ↔ A = B := Iff.of_eq <| box.injEq _ _

@[simp, grind =]
lemma rhd_inj {A₁ A₂ B₁ B₂ : Formula α} : A₁ ▷ A₂ = B₁ ▷ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ :=
  Iff.of_eq <| rhd.injEq _ _ _ _

@[elab_as_elim, induction_eliminator]
def rec' {C : Formula α → Sort*}
    (atom : ∀ a, C (#a))
    (falsum : C ⊥)
    (imp : ∀ A B, C A → C B → C (A 🡒 B))
    (box : ∀ A, C A → C (□A))
    (rhd : ∀ A B, C A → C B → C (A ▷ B)) :
    (A : Formula α) → C A
  | #a => atom a
  | .falsum => falsum
  | .imp A B => imp A B (rec' atom falsum imp box rhd A) (rec' atom falsum imp box rhd B)
  | .box A => box A (rec' atom falsum imp box rhd A)
  | .rhd A B => rhd A B (rec' atom falsum imp box rhd A) (rec' atom falsum imp box rhd B)

@[elab_as_elim, cases_eliminator]
def cases' {C : Formula α → Sort*}
    (atom : ∀ a, C (#a))
    (falsum : C ⊥)
    (imp : ∀ A B, C (A 🡒 B))
    (box : ∀ A, C (□A))
    (rhd : ∀ A B, C (A ▷ B)) :
    (A : Formula α) → C A
  | #a => atom a
  | .falsum => falsum
  | .imp A B => imp A B
  | .box A => box A
  | .rhd A B => rhd A B

/-- The modal depth: the maximal number of nested occurrences of `□` and `▷`.

- [HPV23, §3]
-/
def depth : Formula α → ℕ
  | .atom _ => 0
  | .falsum => 0
  | .imp A B => max A.depth B.depth
  | .box A => A.depth + 1
  | .rhd A B => max A.depth B.depth + 1

@[simp, grind =]
lemma depth_atom {a : α} : (#a).depth = 0 := rfl
@[simp, grind =]
lemma depth_bot : (⊥ : Formula α).depth = 0 := rfl
@[simp, grind =]
lemma depth_top : (⊤ : Formula α).depth = 0 := rfl
@[simp, grind =]
lemma depth_imp : (A 🡒 B).depth = max A.depth B.depth := rfl
@[simp, grind =]
lemma depth_neg : (∼A).depth = A.depth := by simp [Formula.depth]
@[simp, grind =]
lemma depth_and : (A ⋏ B).depth = max A.depth B.depth := by simp [Formula.depth]
@[simp, grind =]
lemma depth_or : (A ⋎ B).depth = max A.depth B.depth := by simp [Formula.depth]
@[simp, grind =]
lemma depth_box : (□A).depth = A.depth + 1 := rfl
@[simp, grind =]
lemma depth_dia : (◇A).depth = A.depth + 1 := by simp [Formula.depth]
@[simp, grind =]
lemma depth_rhd : (A ▷ B).depth = max A.depth B.depth + 1 := rfl

/-- Every atom occurs only in the scope of `□` or `▷`. -/
def Modalized : Formula α → Prop
  | #_    => False
  | ⊥     => True
  | A 🡒 B => A.Modalized ∧ B.Modalized
  | □_    => True
  | _ ▷ _ => True

namespace Modalized

lemma falsum : (⊥ : Formula α).Modalized := trivial

lemma box : (□A).Modalized := trivial

lemma rhd : (A ▷ B).Modalized := trivial

lemma imp (hA : A.Modalized) (hB : B.Modalized) : (A 🡒 B).Modalized := ⟨hA, hB⟩

lemma neg (hA : A.Modalized) : (∼A).Modalized := ⟨hA, trivial⟩

lemma and (hA : A.Modalized) (hB : B.Modalized) : (A ⋏ B).Modalized := .neg <| .imp hA <| .neg hB

lemma conj₂ : {Γ : List (Formula α)} → (∀ A ∈ Γ, A.Modalized) → (⋀Γ).Modalized
  | [], _ => .neg .falsum
  | [A], h => h A <| by simp
  | A :: B :: Γ, h => .and (h A <| by simp) <| conj₂ (Γ := B :: Γ) fun C hC ↦ h C <| by simp [hC]

end Modalized

end Formula

/-! ### Subformulas -/

section

variable {α : Type*} [DecidableEq α]

namespace Formula

def subformulas : Formula α → Finset (Formula α)
  | #a    => {#a}
  | ⊥     => {⊥}
  | A 🡒 B => insert (A 🡒 B) (A.subformulas ∪ B.subformulas)
  | □A    => insert (□A) A.subformulas
  | A ▷ B => insert (A ▷ B) (A.subformulas ∪ B.subformulas)

variable {A B : Formula α}

@[simp, grind .]
lemma mem_subformulas_self : A ∈ A.subformulas := by
  cases A <;> simp [subformulas]

@[simp, grind .]
lemma mem_subformulas_imp_left : A ∈ (A 🡒 B).subformulas := by simp [subformulas]

@[simp, grind .]
lemma mem_subformulas_imp_right : B ∈ (A 🡒 B).subformulas := by simp [subformulas]

@[simp, grind .]
lemma mem_subformulas_box : A ∈ (□A).subformulas := by simp [subformulas]

@[simp, grind .]
lemma mem_subformulas_rhd_left : A ∈ (A ▷ B).subformulas := by simp [subformulas]

@[simp, grind .]
lemma mem_subformulas_rhd_right : B ∈ (A ▷ B).subformulas := by simp [subformulas]

lemma subformulas_subset_of_mem (h : B ∈ A.subformulas) : B.subformulas ⊆ A.subformulas := by
  induction A with
  | atom a => simp_all [subformulas];
  | falsum => simp_all [subformulas];
  | imp A₁ A₂ ih₁ ih₂ =>
    rcases Finset.mem_insert.mp h with rfl | h;
    · rfl;
    rcases Finset.mem_union.mp h with h | h;
    · exact (ih₁ h).trans <| fun x hx ↦ by simp [subformulas, hx];
    · exact (ih₂ h).trans <| fun x hx ↦ by simp [subformulas, hx];
  | box A ih =>
    rcases Finset.mem_insert.mp h with rfl | h;
    · rfl;
    · exact (ih h).trans <| fun x hx ↦ by simp [subformulas, hx];
  | rhd A₁ A₂ ih₁ ih₂ =>
    rcases Finset.mem_insert.mp h with rfl | h;
    · rfl;
    rcases Finset.mem_union.mp h with h | h;
    · exact (ih₁ h).trans <| fun x hx ↦ by simp [subformulas, hx];
    · exact (ih₂ h).trans <| fun x hx ↦ by simp [subformulas, hx];

end Formula

end

end FFL.InterpretabilityLogic

end
