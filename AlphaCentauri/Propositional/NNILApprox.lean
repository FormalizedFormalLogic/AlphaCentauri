module

public import AlphaCentauri.Propositional.Formula.Atoms
public import AlphaCentauri.Propositional.SigmaRelation
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The NNIL algorithm

A computable function `nnilApprox` from propositional formulas to `NNIL` formulas, such that
`nnilApprox A` implies `A` in `𝐈𝐧𝐭` and `A ▶ nnilApprox A`.

The recursion is on `nnilMeasure`, the lexicographic product of `impIndex` and `connectiveCount`.

- [Vis02]
- [AM18]
-/

@[expose] public section

namespace FFL.Propositional

open FFL.Entailment
open Kripke Kripke.Model Kripke.Model.World

namespace Formula

variable {α : Type*} {A B B' C C' C₁ C₂ B₁ B₂ D E F G H M : Formula α} {a : α}
  {l : List (Formula α)}

/-! ### Conjunctive leaves and splitting -/

/-- The formulas obtained from `A` by decomposing its outermost conjunctions. -/
def conjuncts : Formula α → List (Formula α)
  | A ⋏ B => A.conjuncts ++ B.conjuncts
  | A => [A]

def atom? : Formula α → Option α
  | #a => some a
  | _ => none

def imp? : Formula α → Option (Formula α × Formula α)
  | A 🡒 B => some (A, B)
  | _ => none

/-- The two formulas obtained by replacing the leftmost conjunction `D ⋏ E` of `A` which is not
inside an implication by `D` and by `E`. -/
def splitAnd? : Formula α → Option (Formula α × Formula α)
  | A ⋏ B => some (A, B)
  | A ⋎ B =>
    match A.splitAnd? with
    | some p => some (p.1 ⋎ B, p.2 ⋎ B)
    | none => B.splitAnd?.map fun p ↦ (A ⋎ p.1, A ⋎ p.2)
  | _ => none

/-- The two formulas obtained by replacing the leftmost disjunction `D ⋎ E` of `A` which is not
inside an implication by `D` and by `E`. -/
def splitOr? : Formula α → Option (Formula α × Formula α)
  | A ⋎ B => some (A, B)
  | A ⋏ B =>
    match A.splitOr? with
    | some p => some (p.1 ⋏ B, p.2 ⋏ B)
    | none => B.splitOr?.map fun p ↦ (A ⋏ p.1, A ⋏ p.2)
  | _ => none

@[simp, grind =] lemma conjuncts_atom : (#a).conjuncts = [#a] := rfl
@[simp, grind =] lemma conjuncts_bot : (⊥ : Formula α).conjuncts = [⊥] := rfl
@[simp, grind =] lemma conjuncts_and : (A ⋏ B).conjuncts = A.conjuncts ++ B.conjuncts := rfl
@[simp, grind =] lemma conjuncts_or : (A ⋎ B).conjuncts = [A ⋎ B] := rfl
@[simp, grind =] lemma conjuncts_imp : (A 🡒 B).conjuncts = [A 🡒 B] := rfl

@[simp, grind =] lemma splitAnd?_atom : (#a).splitAnd? = none := rfl
@[simp, grind =] lemma splitAnd?_bot : (⊥ : Formula α).splitAnd? = none := rfl
@[simp, grind =] lemma splitAnd?_and : (A ⋏ B).splitAnd? = some (A, B) := rfl
@[grind =]
lemma splitAnd?_or : (A ⋎ B).splitAnd? =
    match A.splitAnd? with
    | some p => some (p.1 ⋎ B, p.2 ⋎ B)
    | none => B.splitAnd?.map fun p ↦ (A ⋎ p.1, A ⋎ p.2) := rfl
@[simp, grind =] lemma splitAnd?_imp : (A 🡒 B).splitAnd? = none := rfl

@[simp, grind =] lemma splitOr?_atom : (#a).splitOr? = none := rfl
@[simp, grind =] lemma splitOr?_bot : (⊥ : Formula α).splitOr? = none := rfl
@[simp, grind =] lemma splitOr?_or : (A ⋎ B).splitOr? = some (A, B) := rfl
@[grind =]
lemma splitOr?_and : (A ⋏ B).splitOr? =
    match A.splitOr? with
    | some p => some (p.1 ⋏ B, p.2 ⋏ B)
    | none => B.splitOr?.map fun p ↦ (A ⋏ p.1, A ⋏ p.2) := rfl
@[simp, grind =] lemma splitOr?_imp : (A 🡒 B).splitOr? = none := rfl

@[simp, grind =]
lemma atom?_eq_some : A.atom? = some a ↔ A = #a := by
  cases A <;> simp [atom?]

@[simp, grind =]
lemma imp?_eq_some {p : Formula α × Formula α} : A.imp? = some p ↔ A = p.1 🡒 p.2 := by
  obtain ⟨B, C⟩ := p
  cases A <;> simp [imp?, imp_inj]

@[simp, grind .]
lemma conjuncts_ne_nil : A.conjuncts ≠ [] := by
  induction A <;> simp_all [conjuncts]

lemma of_mem_conjuncts_of_splitOr?_eq_none (h : A.splitOr? = none) (hB : B ∈ A.conjuncts) :
    (∃ a, B = #a) ∨ B = ⊥ ∨ ∃ C D, B = C 🡒 D := by
  induction A with
  | atom => simp_all
  | falsum => simp_all
  | and C D ih₁ ih₂ =>
    have : C.splitOr? = none ∧ D.splitOr? = none := by
      rw [splitOr?_and] at h
      split at h
      · simp at h
      · simp_all
    rcases List.mem_append.mp hB with hB | hB
    · exact ih₁ this.left hB
    · exact ih₂ this.right hB
  | or => simp at h
  | imp => simp_all

lemma map_filterMap_imp?_conjuncts (h₁ : A.splitOr? = none) (h₂ : ⊥ ∉ A.conjuncts)
    (h₃ : A.conjuncts.findSome? atom? = none) :
    (A.conjuncts.filterMap imp?).map (fun p ↦ p.1 🡒 p.2) = A.conjuncts := by
  have : ∀ B ∈ A.conjuncts, ∃ C D, B = C 🡒 D := by
    intro B hB
    rcases of_mem_conjuncts_of_splitOr?_eq_none h₁ hB with ⟨a, rfl⟩ | rfl | h
    · simpa [atom?] using List.findSome?_eq_none_iff.mp h₃ _ hB
    · exact absurd hB h₂
    · exact h
  generalize A.conjuncts = l at this
  induction l with
  | nil => rfl
  | cons B l ih =>
    obtain ⟨C, D, rfl⟩ := this B List.mem_cons_self
    simp only [List.filterMap_cons, imp?, List.map_cons]
    rw [ih fun E hE ↦ this E (List.mem_cons_of_mem _ hE)]

/-! ### Replacing an implication by its consequent -/

variable [DecidableEq α]

/-- `B.replaceImp G H` replaces every occurrence of `G 🡒 H` in `B` by `H`. -/
def replaceImp : (B G H : Formula α) → Formula α
  | #a, _, _ => #a
  | ⊥, _, _ => ⊥
  | A ⋏ B, G, H => A.replaceImp G H ⋏ B.replaceImp G H
  | A ⋎ B, G, H => A.replaceImp G H ⋎ B.replaceImp G H
  | A 🡒 B, G, H => if A = G ∧ B = H then H else A.replaceImp G H 🡒 B.replaceImp G H

/-- `B.bracketReplace E`, written `Q_E`, is `B.bracket E` with each outer implication
`B 🡒 (G 🡒 H)` replaced by `(G ⋏ B.replaceImp G H) 🡒 H`.

- [Vis02]
-/
def bracketReplace (B : Formula α) : Formula α → Formula α
  | #a => #a
  | ⊥ => ⊥
  | E₁ ⋏ E₂ => B.bracketReplace E₁ ⋏ B.bracketReplace E₂
  | E₁ ⋎ E₂ => B.bracketReplace E₁ ⋎ B.bracketReplace E₂
  | E₁ 🡒 E₂ => (E₁ ⋏ B.replaceImp E₁ E₂) 🡒 E₂

/-! ### The order -/

/-- The set of the implications which are subformulas of `A`. -/
def impSubformulas : Formula α → Finset (Formula α)
  | #_ => ∅
  | ⊥ => ∅
  | A ⋏ B => A.impSubformulas ∪ B.impSubformulas
  | A ⋎ B => A.impSubformulas ∪ B.impSubformulas
  | A 🡒 B => insert (A 🡒 B) (A.impSubformulas ∪ B.impSubformulas)

/-- The largest number of implications in an implication which is a subformula of `A`,
written `i(A)`. -/
def impIndex (A : Formula α) : ℕ := A.impSubformulas.sup fun B ↦ B.impSubformulas.card

/-- The number of occurrences of connectives, written `c(A)`. -/
def connectiveCount : Formula α → ℕ
  | #_ => 0
  | ⊥ => 0
  | A ⋏ B => A.connectiveCount + B.connectiveCount + 1
  | A ⋎ B => A.connectiveCount + B.connectiveCount + 1
  | A 🡒 B => A.connectiveCount + B.connectiveCount + 1

/-- The measure of the recursion of the NNIL algorithm.

- [Vis02]
-/
def nnilMeasure (A : Formula α) : ℕ ×ₗ ℕ := toLex (A.impIndex, A.connectiveCount)

@[simp, grind =] lemma replaceImp_atom : (#a).replaceImp G H = #a := rfl
@[simp, grind =] lemma replaceImp_bot : (⊥ : Formula α).replaceImp G H = ⊥ := rfl
@[simp, grind =]
lemma replaceImp_and : (A ⋏ B).replaceImp G H = A.replaceImp G H ⋏ B.replaceImp G H := rfl
@[simp, grind =]
lemma replaceImp_or : (A ⋎ B).replaceImp G H = A.replaceImp G H ⋎ B.replaceImp G H := rfl
@[grind =]
lemma replaceImp_imp : (A 🡒 B).replaceImp G H =
    if A = G ∧ B = H then H else A.replaceImp G H 🡒 B.replaceImp G H := rfl

@[simp, grind =] lemma bracketReplace_atom : B.bracketReplace #a = #a := rfl
@[simp, grind =] lemma bracketReplace_bot : B.bracketReplace ⊥ = ⊥ := rfl
@[simp, grind =]
lemma bracketReplace_and :
    B.bracketReplace (C ⋏ D) = B.bracketReplace C ⋏ B.bracketReplace D := rfl
@[simp, grind =]
lemma bracketReplace_or :
    B.bracketReplace (C ⋎ D) = B.bracketReplace C ⋎ B.bracketReplace D := rfl
@[simp, grind =]
lemma bracketReplace_imp : B.bracketReplace (C 🡒 D) = (C ⋏ B.replaceImp C D) 🡒 D := rfl

@[simp, grind =] lemma impSubformulas_atom : (#a).impSubformulas = ∅ := rfl
@[simp, grind =] lemma impSubformulas_bot : (⊥ : Formula α).impSubformulas = ∅ := rfl
@[simp, grind =]
lemma impSubformulas_and : (A ⋏ B).impSubformulas = A.impSubformulas ∪ B.impSubformulas := rfl
@[simp, grind =]
lemma impSubformulas_or : (A ⋎ B).impSubformulas = A.impSubformulas ∪ B.impSubformulas := rfl
@[simp, grind =]
lemma impSubformulas_imp :
    (A 🡒 B).impSubformulas = insert (A 🡒 B) (A.impSubformulas ∪ B.impSubformulas) := rfl

omit [DecidableEq α] in
@[simp, grind =]
lemma connectiveCount_and :
    (A ⋏ B).connectiveCount = A.connectiveCount + B.connectiveCount + 1 := rfl
omit [DecidableEq α] in
@[simp, grind =]
lemma connectiveCount_or :
    (A ⋎ B).connectiveCount = A.connectiveCount + B.connectiveCount + 1 := rfl
omit [DecidableEq α] in
@[simp, grind =]
lemma connectiveCount_imp :
    (A 🡒 B).connectiveCount = A.connectiveCount + B.connectiveCount + 1 := rfl

lemma nnilMeasure_lt_of_le_of_lt (h₁ : A.impIndex ≤ B.impIndex)
    (h₂ : A.connectiveCount < B.connectiveCount) : A.nnilMeasure < B.nnilMeasure := by
  rcases h₁.lt_or_eq with h | h
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨h, h₂⟩)

lemma nnilMeasure_lt_of_impIndex_lt (h : A.impIndex < B.impIndex) :
    A.nnilMeasure < B.nnilMeasure := Prod.Lex.toLex_lt_toLex.mpr (.inl h)

lemma impSubformulas_eq_filter :
    A.impSubformulas = A.subformulas.filter fun B ↦ B.imp?.isSome := by
  have h₁ (a : α) : (#a).imp? = none := rfl
  have h₂ : (⊥ : Formula α).imp? = none := rfl
  have h₃ (B C : Formula α) : (B ⋏ C).imp? = none := rfl
  have h₄ (B C : Formula α) : (B ⋎ C).imp? = none := rfl
  have h₅ (B C : Formula α) : (B 🡒 C).imp? = some (B, C) := rfl
  induction A <;>
    simp [subformulas, Finset.filter_union, Finset.filter_insert, Finset.filter_singleton, *]

lemma impSubformulas_subset_of_mem (h : M ∈ A.impSubformulas) :
    M.impSubformulas ⊆ A.impSubformulas := by
  simp only [impSubformulas_eq_filter] at *
  exact Finset.filter_subset_filter _ <|
    FormulaFinset.SubformulaClosed.closed M (Finset.mem_filter.mp h).left

lemma complexity_le_of_mem_impSubformulas (h : M ∈ A.impSubformulas) :
    M.complexity ≤ A.complexity := by
  induction A with
  | atom => simp at h
  | falsum => simp at h
  | and => grind
  | or => grind
  | imp => grind

lemma imp_notMem_impSubformulas_union :
    A 🡒 B ∉ A.impSubformulas ∪ B.impSubformulas := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  all_goals
    have := complexity_le_of_mem_impSubformulas h
    grind

lemma impIndex_imp :
    (A 🡒 B).impIndex = (A.impSubformulas ∪ B.impSubformulas).card + 1 := by
  rw [← Finset.card_insert_of_notMem imp_notMem_impSubformulas_union, ← impSubformulas_imp]
  apply le_antisymm
  · exact Finset.sup_le fun M hM ↦ Finset.card_le_card (impSubformulas_subset_of_mem hM)
  · exact Finset.le_sup (f := fun M : Formula α ↦ M.impSubformulas.card) (by simp)

lemma impIndex_mono (h : A.impSubformulas ⊆ B.impSubformulas) : A.impIndex ≤ B.impIndex :=
  Finset.sup_mono h

lemma impIndex_imp_mono (h₁ : B'.impSubformulas ⊆ B.impSubformulas)
    (h₂ : C'.impSubformulas ⊆ C.impSubformulas) : (B' 🡒 C').impIndex ≤ (B 🡒 C).impIndex := by
  rw [impIndex_imp, impIndex_imp]
  exact Nat.add_le_add_right (Finset.card_le_card (Finset.union_subset_union h₁ h₂)) 1

/-! ### Lists of formulas -/

lemma mem_impSubformulas_conj₂ (hl : l ≠ []) :
    M ∈ (⋀l).impSubformulas ↔ ∃ A ∈ l, M ∈ A.impSubformulas := by
  induction l using List.induction_with_singleton with
  | hnil => contradiction
  | hsingle => simp
  | hcons A l h ih => simp [List.conj₂_cons_nonempty h, ih h]

lemma mem_impSubformulas_disj₂ :
    M ∈ (⋁l).impSubformulas ↔ ∃ A ∈ l, M ∈ A.impSubformulas := by
  induction l using List.induction_with_singleton with
  | hnil =>
    change M ∈ (⊥ : Formula α).impSubformulas ↔ _
    simp
  | hsingle => simp
  | hcons A l h ih => simp [List.disj₂_cons_nonempty h, ih]

omit [DecidableEq α] in
lemma connectiveCount_conj₂ (hl : l ≠ []) :
    (⋀l).connectiveCount + 1 = (l.map connectiveCount).sum + l.length := by
  induction l using List.induction_with_singleton with
  | hnil => contradiction
  | hsingle => simp
  | hcons A l h ih =>
    rw [List.conj₂_cons_nonempty h]
    simp only [connectiveCount_and, List.map_cons, List.sum_cons, List.length_cons]
    have := ih h
    omega

omit [DecidableEq α] in
lemma connectiveCount_conjuncts :
    A.connectiveCount + 1 = (A.conjuncts.map connectiveCount).sum + A.conjuncts.length := by
  induction A with
  | and A B ihA ihB =>
    simp only [conjuncts_and, connectiveCount_and, List.map_append, List.sum_append,
      List.length_append]
    omega
  | atom => rfl
  | falsum => rfl
  | or => simp
  | imp => simp

lemma mem_impSubformulas_conjuncts :
    M ∈ A.impSubformulas ↔ ∃ B ∈ A.conjuncts, M ∈ B.impSubformulas := by
  induction A with
  | and A B ihA ihB =>
    simp only [conjuncts_and, impSubformulas_and, Finset.mem_union, List.mem_append]
    grind
  | atom => simp
  | falsum => simp
  | or => simp
  | imp => simp

omit [DecidableEq α] in
lemma atoms_subset_of_mem_conjuncts (h : B ∈ A.conjuncts) : B.atoms ⊆ A.atoms := by
  intro a ha
  induction A <;> grind

/-! ### Properties of splitting -/

lemma impSubformulas_subset_of_splitAnd? (h : A.splitAnd? = some (C₁, C₂)) :
    C₁.impSubformulas ⊆ A.impSubformulas ∧ C₂.impSubformulas ⊆ A.impSubformulas := by
  induction A generalizing C₁ C₂ with
  | atom => simp at h
  | falsum => simp at h
  | and => simp_all
  | or A B ihA ihB =>
    rw [splitAnd?_or] at h
    split at h
    · grind
    · obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
      grind
  | imp => simp at h

lemma impSubformulas_subset_of_splitOr? (h : A.splitOr? = some (B₁, B₂)) :
    B₁.impSubformulas ⊆ A.impSubformulas ∧ B₂.impSubformulas ⊆ A.impSubformulas := by
  induction A generalizing B₁ B₂ with
  | atom => simp at h
  | falsum => simp at h
  | or => simp_all
  | and A B ihA ihB =>
    rw [splitOr?_and] at h
    split at h
    · grind
    · obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
      grind
  | imp => simp at h

omit [DecidableEq α] in
lemma connectiveCount_lt_of_splitAnd? (h : A.splitAnd? = some (C₁, C₂)) :
    C₁.connectiveCount < A.connectiveCount ∧ C₂.connectiveCount < A.connectiveCount := by
  induction A generalizing C₁ C₂ with
  | atom => simp at h
  | falsum => simp at h
  | and A B =>
    simp only [splitAnd?_and, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [connectiveCount_and]
    omega
  | or A B ihA ihB =>
    rw [splitAnd?_or] at h
    split at h
    · grind
    · obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
      grind
  | imp => simp at h

omit [DecidableEq α] in
lemma connectiveCount_lt_of_splitOr? (h : A.splitOr? = some (B₁, B₂)) :
    B₁.connectiveCount < A.connectiveCount ∧ B₂.connectiveCount < A.connectiveCount := by
  induction A generalizing B₁ B₂ with
  | atom => simp at h
  | falsum => simp at h
  | or A B =>
    simp only [splitOr?_or, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [connectiveCount_or]
    omega
  | and A B ihA ihB =>
    rw [splitOr?_and] at h
    split at h
    · grind
    · obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
      grind
  | imp => simp at h

omit [DecidableEq α] in
lemma atoms_subset_of_splitAnd? (h : A.splitAnd? = some (C₁, C₂)) :
    C₁.atoms ⊆ A.atoms ∧ C₂.atoms ⊆ A.atoms := by
  induction A generalizing C₁ C₂ with
  | atom => simp at h
  | falsum => simp at h
  | and => simp_all [Multiset.subset_iff]
  | or A B ihA ihB =>
    rw [splitAnd?_or] at h
    simp only [Multiset.subset_iff] at *
    split at h
    · grind
    · obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
      grind
  | imp => simp at h

omit [DecidableEq α] in
lemma atoms_subset_of_splitOr? (h : A.splitOr? = some (B₁, B₂)) :
    B₁.atoms ⊆ A.atoms ∧ B₂.atoms ⊆ A.atoms := by
  induction A generalizing B₁ B₂ with
  | atom => simp at h
  | falsum => simp at h
  | or => simp_all [Multiset.subset_iff]
  | and A B ihA ihB =>
    rw [splitOr?_and] at h
    simp only [Multiset.subset_iff] at *
    split at h
    · grind
    · obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
      grind
  | imp => simp at h

lemma atoms_replaceImp_subset : (B.replaceImp G H).atoms ⊆ B.atoms + H.atoms := by
  intro a ha
  induction B <;> grind

lemma atoms_bracketReplace_subset : (B.bracketReplace E).atoms ⊆ B.atoms + E.atoms := by
  intro a ha
  induction E <;> grind [atoms_replaceImp_subset, Multiset.mem_of_subset]

/-! ### The decrease of the measure -/

lemma impSubformulas_replaceImp :
    (B.replaceImp G H).impSubformulas ⊆
      H.impSubformulas ∪ (B.impSubformulas.erase (G 🡒 H)).image (·.replaceImp G H) := by
  induction B with
  | atom => simp
  | falsum => simp
  | and A B ihA ihB =>
    simp only [replaceImp_and, impSubformulas_and]
    intro M hM
    rcases Finset.mem_union.mp hM with hM | hM
    · have := ihA hM
      grind
    · have := ihB hM
      grind
  | or A B ihA ihB =>
    simp only [replaceImp_or, impSubformulas_or]
    intro M hM
    rcases Finset.mem_union.mp hM with hM | hM
    · have := ihA hM
      grind
    · have := ihB hM
      grind
  | imp A B ihA ihB =>
    by_cases h : A = G ∧ B = H
    · simp [replaceImp_imp, h]
    · have hr : (A 🡒 B).replaceImp G H = A.replaceImp G H 🡒 B.replaceImp G H := ite_eq_right h
      have hne : A 🡒 B ≠ G 🡒 H := by simpa [imp_inj] using h
      rw [hr, impSubformulas_imp]
      intro M hM
      rcases Finset.mem_insert.mp hM with rfl | hM
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨A 🡒 B, Finset.mem_erase.mpr ⟨hne, by simp⟩, hr⟩
      · rcases Finset.mem_union.mp hM with hM | hM
        · have := ihA hM
          grind
        · have := ihB hM
          grind

lemma replaceImp_of_complexity_lt (h : B.complexity < (G 🡒 H).complexity) :
    B.replaceImp G H = B := by
  induction B with
  | atom => rfl
  | falsum => rfl
  | and => grind
  | or => grind
  | imp => grind

lemma card_impSubformulas_replaceImp_lt (h : G 🡒 H ∈ B.impSubformulas ∪ C.impSubformulas) :
    ((G ⋏ B.replaceImp G H) 🡒 H).impSubformulas.card < (B 🡒 C).impIndex := by
  set U := B.impSubformulas ∪ C.impSubformulas with hU
  have h₁ : G.impSubformulas ∪ H.impSubformulas ⊆ U.erase (G 🡒 H) := by
    intro M hM
    apply Finset.mem_erase.mpr
    and_intros
    · rintro rfl
      exact imp_notMem_impSubformulas_union hM
    · have : (G 🡒 H).impSubformulas ⊆ U := by
        rcases Finset.mem_union.mp h with h | h
        · exact (impSubformulas_subset_of_mem h).trans Finset.subset_union_left
        · exact (impSubformulas_subset_of_mem h).trans Finset.subset_union_right
      exact this (Finset.mem_insert_of_mem hM)
  have h₂ : G.impSubformulas ∪ H.impSubformulas ⊆ (U.erase (G 🡒 H)).image (·.replaceImp G H) := by
    intro M hM
    apply Finset.mem_image.mpr
    use M
    and_intros
    · exact h₁ hM
    apply replaceImp_of_complexity_lt
    rcases Finset.mem_union.mp hM with hM | hM
    all_goals
      have := complexity_le_of_mem_impSubformulas hM
      grind
  have h₃ : ((G ⋏ B.replaceImp G H) 🡒 H).impSubformulas ⊆
      insert ((G ⋏ B.replaceImp G H) 🡒 H) ((U.erase (G 🡒 H)).image (·.replaceImp G H)) := by
    rw [impSubformulas_imp, impSubformulas_and]
    apply Finset.insert_subset_insert
    apply Finset.union_subset
    · apply Finset.union_subset
      · exact Finset.subset_union_left.trans h₂
      · exact impSubformulas_replaceImp.trans <| Finset.union_subset
          (Finset.subset_union_right.trans h₂)
          (Finset.image_subset_image (Finset.erase_subset_erase _ Finset.subset_union_left))
    · exact Finset.subset_union_right.trans h₂
  calc ((G ⋏ B.replaceImp G H) 🡒 H).impSubformulas.card
      ≤ ((U.erase (G 🡒 H)).image (·.replaceImp G H)).card + 1 :=
        (Finset.card_le_card h₃).trans (Finset.card_insert_le _ _)
    _ ≤ (U.erase (G 🡒 H)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = U.card := Finset.card_erase_add_one h
    _ < (B 🡒 C).impIndex := by rw [impIndex_imp, ← hU]; omega

lemma card_impSubformulas_lt_of_mem_bracketReplace
    (hE : E.impSubformulas ⊆ B.impSubformulas ∪ C.impSubformulas)
    (h : M ∈ (B.bracketReplace E).impSubformulas) :
    M.impSubformulas.card < (B 🡒 C).impIndex := by
  induction E with
  | atom => simp at h
  | falsum => simp at h
  | and E₁ E₂ ih₁ ih₂ =>
    rw [impSubformulas_and, Finset.union_subset_iff] at hE
    rcases Finset.mem_union.mp h with h | h
    · exact ih₁ hE.left h
    · exact ih₂ hE.right h
  | or E₁ E₂ ih₁ ih₂ =>
    rw [impSubformulas_or, Finset.union_subset_iff] at hE
    rcases Finset.mem_union.mp h with h | h
    · exact ih₁ hE.left h
    · exact ih₂ hE.right h
  | imp E₁ E₂ =>
    exact (Finset.card_le_card (impSubformulas_subset_of_mem h)).trans_lt <|
      card_impSubformulas_replaceImp_lt <| hE (Finset.mem_insert_self _ _)

lemma nnilMeasure_and_left : A.nnilMeasure < (A ⋏ B).nnilMeasure :=
  nnilMeasure_lt_of_le_of_lt (impIndex_mono Finset.subset_union_left) (by simp; omega)

lemma nnilMeasure_and_right : B.nnilMeasure < (A ⋏ B).nnilMeasure :=
  nnilMeasure_lt_of_le_of_lt (impIndex_mono Finset.subset_union_right) (by simp; omega)

lemma nnilMeasure_or_left : A.nnilMeasure < (A ⋎ B).nnilMeasure :=
  nnilMeasure_lt_of_le_of_lt (impIndex_mono Finset.subset_union_left) (by simp; omega)

lemma nnilMeasure_or_right : B.nnilMeasure < (A ⋎ B).nnilMeasure :=
  nnilMeasure_lt_of_le_of_lt (impIndex_mono Finset.subset_union_right) (by simp; omega)

lemma nnilMeasure_antecedent : B.nnilMeasure < (B 🡒 C).nnilMeasure := by
  apply nnilMeasure_lt_of_le_of_lt
  · apply impIndex_mono
    exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  · simp; omega

lemma nnilMeasure_consequent : C.nnilMeasure < (B 🡒 C).nnilMeasure := by
  apply nnilMeasure_lt_of_le_of_lt
  · apply impIndex_mono
    exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
  · simp; omega

lemma nnilMeasure_splitAnd? (h : C.splitAnd? = some (C₁, C₂)) :
    (B 🡒 C₁).nnilMeasure < (B 🡒 C).nnilMeasure ∧
      (B 🡒 C₂).nnilMeasure < (B 🡒 C).nnilMeasure := by
  have h₁ := impSubformulas_subset_of_splitAnd? h
  have h₂ := connectiveCount_lt_of_splitAnd? h
  and_intros
  · exact nnilMeasure_lt_of_le_of_lt (impIndex_imp_mono subset_rfl h₁.left) (by simp; omega)
  · exact nnilMeasure_lt_of_le_of_lt (impIndex_imp_mono subset_rfl h₁.right) (by simp; omega)

lemma nnilMeasure_splitOr? (h : B.splitOr? = some (B₁, B₂)) :
    (B₁ 🡒 C).nnilMeasure < (B 🡒 C).nnilMeasure ∧
      (B₂ 🡒 C).nnilMeasure < (B 🡒 C).nnilMeasure := by
  have h₁ := impSubformulas_subset_of_splitOr? h
  have h₂ := connectiveCount_lt_of_splitOr? h
  and_intros
  · exact nnilMeasure_lt_of_le_of_lt (impIndex_imp_mono h₁.left subset_rfl) (by simp; omega)
  · exact nnilMeasure_lt_of_le_of_lt (impIndex_imp_mono h₁.right subset_rfl) (by simp; omega)

lemma nnilMeasure_filter_conjuncts (hD : D ∈ B.conjuncts)
    (h : B.conjuncts.filter (· ≠ D) ≠ []) :
    (⋀(B.conjuncts.filter (· ≠ D)) 🡒 C).nnilMeasure < (B 🡒 C).nnilMeasure := by
  apply nnilMeasure_lt_of_le_of_lt
  · apply impIndex_imp_mono _ subset_rfl
    intro M hM
    obtain ⟨G, hG, hM⟩ := (mem_impSubformulas_conj₂ h).mp hM
    exact mem_impSubformulas_conjuncts.mpr ⟨G, List.mem_of_mem_filter hG, hM⟩
  · have h₁ := connectiveCount_conj₂ h
    have h₂ := connectiveCount_conjuncts (A := B)
    have h₃ : ((B.conjuncts.filter (· ≠ D)).map connectiveCount).sum ≤
        (B.conjuncts.map connectiveCount).sum :=
      (List.filter_sublist.map _).sum_le_sum (by simp)
    have h₄ : (B.conjuncts.filter (· ≠ D)).length < B.conjuncts.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨D, hD, by simp⟩
    simp only [connectiveCount_imp]
    omega

lemma nnilMeasure_map_conjuncts (h : E 🡒 F ∈ B.conjuncts) :
    (⋀(B.conjuncts.map fun G ↦ if G = E 🡒 F then F else G) 🡒 C).nnilMeasure <
      (B 🡒 C).nnilMeasure := by
  have hne : (B.conjuncts.map fun G ↦ if G = E 🡒 F then F else G) ≠ [] := by simp
  apply nnilMeasure_lt_of_le_of_lt
  · apply impIndex_imp_mono _ subset_rfl
    intro M hM
    obtain ⟨K, hK, hM⟩ := (mem_impSubformulas_conj₂ hne).mp hM
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hK
    split at hM
    · exact mem_impSubformulas_conjuncts.mpr ⟨E 🡒 F, h, by simp [hM]⟩
    · exact mem_impSubformulas_conjuncts.mpr ⟨G, hG, hM⟩
  · have h₁ := connectiveCount_conj₂ hne
    have h₂ := connectiveCount_conjuncts (A := B)
    have h₃ : ((B.conjuncts.map fun G ↦ if G = E 🡒 F then F else G).map connectiveCount).sum <
        (B.conjuncts.map connectiveCount).sum := by
      rw [List.map_map]
      apply List.sum_lt_sum
      · intro G _
        dsimp
        split
        · next h => subst h; simp; omega
        · rfl
      · use E 🡒 F
        and_intros
        · exact h
        · simp; omega
    rw [List.length_map] at h₁
    simp only [connectiveCount_imp]
    omega

lemma nnilMeasure_disj₂_bracketReplace {Z : List (Formula α)}
    (hZ : ∀ E ∈ Z, E.impSubformulas ⊆ B.impSubformulas ∪ C.impSubformulas) :
    (⋁(Z.map B.bracketReplace)).nnilMeasure < (B 🡒 C).nnilMeasure := by
  apply nnilMeasure_lt_of_impIndex_lt
  apply (Finset.sup_lt_iff (by rw [impIndex_imp]; simp)).mpr
  intro M hM
  obtain ⟨K, hK, hM⟩ := mem_impSubformulas_disj₂.mp hM
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hK
  exact card_impSubformulas_lt_of_mem_bracketReplace (hZ E hE) hM

lemma nnilMeasure_disj₂_bracketReplace_conjuncts :
    (⋁(((B.conjuncts.filterMap imp?).map Prod.fst ++ [C]).map B.bracketReplace)).nnilMeasure <
      (B 🡒 C).nnilMeasure := by
  apply nnilMeasure_disj₂_bracketReplace
  intro E hE
  rcases List.mem_append.mp hE with hE | hE
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hE
    have hG : p.1 🡒 p.2 ∈ B.conjuncts := by simpa using hp
    intro M hM
    apply Finset.mem_union_left
    exact mem_impSubformulas_conjuncts.mpr ⟨_, hG, by simp [hM]⟩
  · obtain rfl := List.mem_singleton.mp hE
    exact Finset.subset_union_right

/-! ### The algorithm -/

/-- Visser's NNIL algorithm, written `A*` in the literature.

- [Vis02]
- [AM18]
-/
def nnilApprox : Formula α → Formula α
  | #a => #a
  | ⊥ => ⊥
  | A ⋏ B => nnilApprox A ⋏ nnilApprox B
  | A ⋎ B => nnilApprox A ⋎ nnilApprox B
  | B 🡒 C =>
    match _hC : C.splitAnd? with
    | some (C₁, C₂) => nnilApprox (B 🡒 C₁) ⋏ nnilApprox (B 🡒 C₂)
    | none =>
      match _hB : B.splitOr? with
      | some (B₁, B₂) => nnilApprox (B₁ 🡒 C) ⋏ nnilApprox (B₂ 🡒 C)
      | none =>
        if ⊥ ∈ B.conjuncts then ⊤
        else
          match _hp : B.conjuncts.findSome? atom? with
          | some p =>
            if _h : B.conjuncts.filter (· ≠ #p) = [] then #p 🡒 nnilApprox C
            else #p 🡒 nnilApprox (⋀(B.conjuncts.filter (· ≠ #p)) 🡒 C)
          | none =>
            ⋀((B.conjuncts.filterMap imp?).attach.map fun ⟨q, _hq⟩ ↦
                nnilApprox (⋀(B.conjuncts.map fun G ↦ if G = q.1 🡒 q.2 then q.2 else G) 🡒 C)) ⋏
              nnilApprox (⋁(((B.conjuncts.filterMap imp?).map Prod.fst ++ [C]).map
                B.bracketReplace))
  termination_by A => A.nnilMeasure
  decreasing_by
    · exact nnilMeasure_and_left
    · exact nnilMeasure_and_right
    · exact nnilMeasure_or_left
    · exact nnilMeasure_or_right
    · exact (nnilMeasure_splitAnd? _hC).left
    · exact (nnilMeasure_splitAnd? _hC).right
    · exact (nnilMeasure_splitOr? _hB).left
    · exact (nnilMeasure_splitOr? _hB).right
    · exact nnilMeasure_consequent
    · obtain ⟨_, hG, h⟩ := List.exists_of_findSome?_eq_some _hp
      obtain rfl := atom?_eq_some.mp h
      exact nnilMeasure_filter_conjuncts hG _h
    · exact nnilMeasure_map_conjuncts (by simpa using _hq)
    · exact nnilMeasure_disj₂_bracketReplace_conjuncts

@[simp, grind =] lemma nnilApprox_atom : nnilApprox #a = #a := nnilApprox.eq_def _
@[simp, grind =] lemma nnilApprox_bot : nnilApprox (⊥ : Formula α) = ⊥ := nnilApprox.eq_def _
@[simp, grind =]
lemma nnilApprox_and : nnilApprox (A ⋏ B) = nnilApprox A ⋏ nnilApprox B := nnilApprox.eq_def _
@[simp, grind =]
lemma nnilApprox_or : nnilApprox (A ⋎ B) = nnilApprox A ⋎ nnilApprox B := nnilApprox.eq_def _

/-! ### The steps of the recursion in Kripke models -/

section Kripke

variable {κ : Type*} {K : Kripke.Model κ α} {x : K.World} {p : α}

omit [DecidableEq α] in
lemma forces_iff_forces_conjuncts : x ⊩ A ↔ ∀ B ∈ A.conjuncts, x ⊩ B := by
  induction A with
  | and A B ihA ihB => simp [ihA, ihB, or_imp, forall_and]
  | atom => simp
  | falsum => simp
  | or => simp
  | imp => simp

lemma forces_iff_forces_and_filter_conjuncts (h : D ∈ A.conjuncts) :
    x ⊩ A ↔ x ⊩ D ∧ ∀ B ∈ A.conjuncts.filter (· ≠ D), x ⊩ B := by
  rw [forces_iff_forces_conjuncts]
  simp only [List.mem_filter, decide_eq_true_eq]
  grind

omit [DecidableEq α] in
lemma forces_iff_of_splitAnd? (h : A.splitAnd? = some (C₁, C₂)) :
    x ⊩ A ↔ x ⊩ C₁ ∧ x ⊩ C₂ := by
  induction A generalizing C₁ C₂ with
  | atom => simp at h
  | falsum =>
    change (⊥ : Formula α).splitAnd? = some (C₁, C₂) at h
    simp at h
  | and => simp_all
  | or A B ihA ihB =>
    rw [splitAnd?_or] at h
    split at h
    · next q hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [forces_or, ihA hq]
      tauto
    · obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [forces_or, ihB hq]
      tauto
  | imp => simp at h

omit [DecidableEq α] in
lemma forces_iff_of_splitOr? (h : A.splitOr? = some (B₁, B₂)) :
    x ⊩ A ↔ x ⊩ B₁ ∨ x ⊩ B₂ := by
  induction A generalizing B₁ B₂ with
  | atom => simp at h
  | falsum =>
    change (⊥ : Formula α).splitOr? = some (B₁, B₂) at h
    simp at h
  | or => simp_all
  | and A B ihA ihB =>
    rw [splitOr?_and] at h
    split at h
    · next q hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [forces_and, ihA hq]
      tauto
    · obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [forces_and, ihB hq]
      tauto
  | imp => simp at h

lemma forces_replaceImp_iff (h : x ⊩ G) : x ⊩ B.replaceImp G H ↔ x ⊩ B := by
  induction B generalizing x with
  | atom => simp
  | falsum => simp
  | and C D ihC ihD => simp [ihC h, ihD h]
  | or C D ihC ihD => simp [ihC h, ihD h]
  | imp C D ihC ihD =>
    rw [replaceImp_imp]
    split
    · next e =>
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨fun hD y Rxy _ ↦ hD.mono Rxy, fun hCD ↦ hCD x (K.rel_refl x) h⟩
    · apply forall_congr'
      intro y
      apply imp_congr_right
      intro Rxy
      rw [ihC (h.mono Rxy), ihD (h.mono Rxy)]

lemma forces_bracketReplace_iff_forces_bracket :
    x ⊩ B.bracketReplace E ↔ x ⊩ B.bracket E := by
  induction E generalizing x with
  | atom => rfl
  | falsum => rfl
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp G H =>
    simp only [bracketReplace_imp, bracket_imp, forces_imp, forces_and]
    constructor
    · intro h y Rxy hB z Ryz hG
      have hBz := hB.mono Ryz
      exact h z (K.rel_trans Rxy Ryz) ⟨hG, (forces_replaceImp_iff hG).mpr hBz⟩
    · intro h y Rxy hy
      exact h y Rxy ((forces_replaceImp_iff hy.left).mp hy.right) y (K.rel_refl y) hy.left

lemma forces_imp_of_forces_disj₂_bracketReplace
    (h₁ : ∀ q ∈ B.conjuncts.filterMap imp?,
      x ⊩ ⋀(B.conjuncts.map fun G ↦ if G = q.1 🡒 q.2 then q.2 else G) 🡒 C)
    (h₂ : x ⊩ ⋁(((B.conjuncts.filterMap imp?).map Prod.fst ++ [C]).map B.bracketReplace)) :
    x ⊩ B 🡒 C := by
  intro y Rxy hy
  have hB := forces_iff_forces_conjuncts.mp hy
  obtain ⟨_, hD, hQ⟩ := forces_disj₂.mp (h₂.mono Rxy)
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
  replace hQ := (forces_bracket_iff hy).mp <| forces_bracketReplace_iff_forces_bracket.mp hQ
  rcases List.mem_append.mp hE with hE | hE
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hE
    have hq' : q.1 🡒 q.2 ∈ B.conjuncts := by simpa using hq
    have hF : y ⊩ q.2 := hB _ hq' y (K.rel_refl y) hQ
    apply h₁ q hq y Rxy
    apply forces_conj₂.mpr
    intro _ hK
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hK
    split
    · exact hF
    · exact hB G hG
  · obtain rfl := List.mem_singleton.mp hE
    exact hQ

end Kripke

lemma provable_bracketReplace_iff : (𝐈𝐧𝐭 : Logic α) ⊢ B.bracketReplace E 🡘 B.bracket E := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x
  exact ⟨fun _ _ ↦ forces_bracketReplace_iff_forces_bracket.mp,
    fun _ _ ↦ forces_bracketReplace_iff_forces_bracket.mpr⟩

omit [DecidableEq α] in
lemma provable_imp_iff_of_splitAnd? (h : C.splitAnd? = some (C₁, C₂)) :
    (𝐈𝐧𝐭 : Logic α) ⊢ (B 🡒 C) 🡘 (B 🡒 C₁) ⋏ (B 🡒 C₂) := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x
  and_intros
  all_goals
    intro y _
    simp only [forces_and, forces_imp, forces_iff_of_splitAnd? h]
    grind

omit [DecidableEq α] in
lemma provable_imp_iff_of_splitOr? (h : B.splitOr? = some (B₁, B₂)) :
    (𝐈𝐧𝐭 : Logic α) ⊢ (B 🡒 C) 🡘 (B₁ 🡒 C) ⋏ (B₂ 🡒 C) := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x
  and_intros
  all_goals
    intro y _
    simp only [forces_and, forces_imp, forces_iff_of_splitOr? h]
    grind

omit [DecidableEq α] in
lemma provable_imp_of_bot_mem_conjuncts (h : ⊥ ∈ B.conjuncts) :
    (𝐈𝐧𝐭 : Logic α) ⊢ B 🡒 C := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x y _ hy
  exact (forces_iff_forces_conjuncts.mp hy _ h).elim

lemma provable_imp_iff_of_mem_conjuncts (h : D ∈ B.conjuncts) :
    (𝐈𝐧𝐭 : Logic α) ⊢ (B 🡒 C) 🡘 (D 🡒 (⋀(B.conjuncts.filter (· ≠ D)) 🡒 C)) := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x
  and_intros
  · intro y _ hBC z _ hD w Rzw hw
    exact hBC w (by grind) <|
      (forces_iff_forces_and_filter_conjuncts h).mpr ⟨by grind, forces_conj₂.mp hw⟩
  · intro y _ hDC z Ryz hz
    have := (forces_iff_forces_and_filter_conjuncts h).mp hz
    exact hDC z Ryz this.left z (K.rel_refl z) (forces_conj₂.mpr this.right)

lemma provable_imp_iff_of_mem_conjuncts_of_filter_eq_nil (h : D ∈ B.conjuncts)
    (hD : B.conjuncts.filter (· ≠ D) = []) :
    (𝐈𝐧𝐭 : Logic α) ⊢ (B 🡒 C) 🡘 (D 🡒 C) := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x
  have hB : ∀ {w : K.World}, w ⊩ B ↔ w ⊩ D := by
    intro w
    rw [forces_iff_forces_and_filter_conjuncts h, hD]
    simp
  and_intros
  all_goals
    intro y _
    simp only [forces_imp (A := B), forces_imp (A := D), hB]
    exact id

lemma provable_conj₂_map_conjuncts_imp :
    (𝐈𝐧𝐭 : Logic α) ⊢ (⋀(B.conjuncts.map fun G ↦ if G = E 🡒 F then F else G)) 🡒 B := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x y _ hy
  apply forces_iff_forces_conjuncts.mpr
  intro G hG
  have := forces_conj₂.mp hy _ (List.mem_map_of_mem hG)
  split at this
  · next h =>
    subst h
    exact fun z Ryz _ ↦ this.mono Ryz
  · exact this

omit [DecidableEq α] in
@[simp, grind .]
lemma provable_iff_conj₂_conjuncts : (𝐈𝐧𝐭 : Logic α) ⊢ A 🡘 ⋀A.conjuncts := by
  classical
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x
  and_intros
  all_goals
    intro y _
    rw [forces_conj₂, ← forces_iff_forces_conjuncts]
    exact id

lemma provable_disj₂_bracket_conjuncts_imp :
    (𝐈𝐧𝐭 : Logic α) ⊢ ⋁(l.map (bracket (⋀B.conjuncts))) 🡒 ⋁(l.map B.bracketReplace) := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x y _ h
  obtain ⟨_, hD, h⟩ := forces_disj₂.mp h
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
  apply forces_disj₂.mpr
  use B.bracketReplace E
  and_intros
  · exact List.mem_map_of_mem hE
  have hB : ∀ {w : K.World}, w ⊩ ⋀B.conjuncts ↔ w ⊩ B := by
    intro w
    rw [forces_conj₂, ← forces_iff_forces_conjuncts]
  exact forces_bracketReplace_iff_forces_bracket.mpr <| (forces_bracket_congr hB).mp h

lemma provable_conj₂_and_disj₂_bracketReplace_imp :
    (𝐈𝐧𝐭 : Logic α) ⊢
      ⋀((B.conjuncts.filterMap imp?).map fun q ↦
        ⋀(B.conjuncts.map fun G ↦ if G = q.1 🡒 q.2 then q.2 else G) 🡒 C) ⋏
      ⋁(((B.conjuncts.filterMap imp?).map Prod.fst ++ [C]).map B.bracketReplace) 🡒 B 🡒 C := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x y _ h
  exact forces_imp_of_forces_disj₂_bracketReplace
    (fun q hq ↦ forces_conj₂.mp h.left _ <| List.mem_map_of_mem hq) h.right

/-! ### Properties of the result -/

/-- The result of the NNIL algorithm is in `NNIL`.

- [Vis02]
-/
theorem isNNIL_nnilApprox (A : Formula α) : (nnilApprox A).IsNNIL := by
  fun_induction nnilApprox A <;> simp_all

/-- Every atom of the result of the NNIL algorithm occurs in the formula.

- [Vis02]
-/
theorem atoms_nnilApprox_subset (A : Formula α) : (nnilApprox A).atoms ⊆ A.atoms := by
  fun_induction nnilApprox A with
  | case1 => simp
  | case2 => simp
  | case3 | case4 => grind [atoms, Multiset.subset_iff]
  | case5 B C C₁ C₂ hC ih₁ ih₂ =>
    have := atoms_subset_of_splitAnd? hC
    simp only [atoms, Multiset.subset_iff, Multiset.mem_add] at *
    grind
  | case6 B C _ B₁ B₂ hB ih₁ ih₂ =>
    have := atoms_subset_of_splitOr? hB
    simp only [atoms, Multiset.subset_iff, Multiset.mem_add] at *
    grind
  | case7 => simp
  | case8 B C _ _ _ p hp _ ih =>
    obtain ⟨_, hG, e⟩ := List.exists_of_findSome?_eq_some hp
    obtain rfl := atom?_eq_some.mp e
    intro a h
    rcases Multiset.mem_add.mp h with h | h
    · exact Multiset.mem_add.mpr <| .inl <|
        Multiset.mem_of_subset (atoms_subset_of_mem_conjuncts hG) h
    · exact Multiset.mem_add.mpr <| .inr <| ih h
  | case9 B C _ _ _ p hp _ ih =>
    obtain ⟨_, hG, e⟩ := List.exists_of_findSome?_eq_some hp
    obtain rfl := atom?_eq_some.mp e
    intro a h
    apply Multiset.mem_add.mpr
    rcases Multiset.mem_add.mp h with h | h
    · exact .inl <| Multiset.mem_of_subset (atoms_subset_of_mem_conjuncts hG) h
    rcases Multiset.mem_add.mp (ih h) with h | h
    · obtain ⟨D, hD, h⟩ := mem_atoms_conj₂.mp h
      exact .inl <|
        Multiset.mem_of_subset (atoms_subset_of_mem_conjuncts (List.mem_of_mem_filter hD)) h
    · exact .inr h
  | case10 B C _ _ _ _ ih₁ ih₂ =>
    have hX : ∀ q ∈ B.conjuncts.filterMap imp?, q.1 🡒 q.2 ∈ B.conjuncts := by
      intro q hq
      simpa using hq
    have hB : ∀ G ∈ B.conjuncts, ∀ a ∈ G.atoms, a ∈ B.atoms :=
      fun G hG a ha ↦ Multiset.mem_of_subset (atoms_subset_of_mem_conjuncts hG) ha
    intro a h
    apply Multiset.mem_add.mpr
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨_, hD, h⟩ := mem_atoms_conj₂.mp h
      obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp hD
      rcases Multiset.mem_add.mp (Multiset.mem_of_subset (ih₁ q hq) h) with h | h
      · obtain ⟨_, hK, h⟩ := mem_atoms_conj₂.mp h
        obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hK
        split at h
        · exact .inl <| hB _ (hX q hq) a (by simp [h])
        · exact .inl <| hB G hG a h
      · exact .inr h
    · obtain ⟨_, hD, h⟩ := mem_atoms_disj₂.mp (Multiset.mem_of_subset ih₂ h)
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
      rcases Multiset.mem_add.mp (Multiset.mem_of_subset atoms_bracketReplace_subset h) with h | h
      · exact .inl h
      rcases List.mem_append.mp hE with hE | hE
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hE
        exact .inl <| hB _ (hX q hq) a (by simp [h])
      · exact .inr (List.mem_singleton.mp hE ▸ h)

lemma forces_of_forces_nnilApprox {κ : Type*} {K : Kripke.Model κ α} {x : K.World}
    (h : x ⊩ nnilApprox A) : x ⊩ A := by
  fun_induction nnilApprox A generalizing x with
  | case1 => exact h
  | case2 => exact h
  | case3 B C ihB ihC => exact ⟨ihB h.left, ihC h.right⟩
  | case4 B C ihB ihC => exact h.imp ihB ihC
  | case5 B C C₁ C₂ hC ih₁ ih₂ =>
    intro y Rxy hB
    exact (forces_iff_of_splitAnd? hC).mpr
      ⟨ih₁ h.left y Rxy hB, ih₂ h.right y Rxy hB⟩
  | case6 B C _ B₁ B₂ hB ih₁ ih₂ =>
    intro y Rxy hy
    rcases (forces_iff_of_splitOr? hB).mp hy with hy | hy
    · exact ih₁ h.left y Rxy hy
    · exact ih₂ h.right y Rxy hy
  | case7 B C _ _ hbot =>
    intro y _ hy
    exact (forces_iff_forces_conjuncts.mp hy _ hbot).elim
  | case8 B C _ _ _ p hp hf ih =>
    obtain ⟨_, hG, e⟩ := List.exists_of_findSome?_eq_some hp
    obtain rfl := atom?_eq_some.mp e
    intro y Rxy hy
    have := (forces_iff_forces_and_filter_conjuncts hG).mp hy
    exact ih (h y Rxy this.left)
  | case9 B C _ _ _ p hp _ ih =>
    obtain ⟨_, hG, e⟩ := List.exists_of_findSome?_eq_some hp
    obtain rfl := atom?_eq_some.mp e
    intro y Rxy hy
    have := (forces_iff_forces_and_filter_conjuncts hG).mp hy
    exact ih (h y Rxy this.left) y (K.rel_refl y) (forces_conj₂.mpr this.right)
  | case10 B C _ _ _ _ ih₁ ih₂ =>
    apply forces_imp_of_forces_disj₂_bracketReplace _ (ih₂ h.right)
    intro q hq
    exact ih₁ q hq <| forces_conj₂.mp h.left _ <|
      List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, rfl⟩

/-- The result of the NNIL algorithm implies the formula.

- [Vis02]
-/
theorem provable_nnilApprox_imp (A : Formula α) : (𝐈𝐧𝐭 : Logic α) ⊢ nnilApprox A 🡒 A := by
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n K _ _ x y _ h
  exact forces_of_forces_nnilApprox h

/-- The formula stands in the relation `▶` to the result of the NNIL algorithm.

- [Vis02]
-/
theorem sigmaRel_nnilApprox (A : Formula α) : A ▶ nnilApprox A := by
  fun_induction nnilApprox A with
  | case1 => exact .refl _
  | case2 => exact .refl _
  | case3 B C ihB ihC => exact SigmaRel.and_and ihB ihC
  | case4 B C ihB ihC => exact SigmaRel.or_or ihB ihC
  | case5 B C C₁ C₂ hC ih₁ ih₂ =>
    exact .trans (.ofProvable (K_left (provable_imp_iff_of_splitAnd? hC)))
      (SigmaRel.and_and ih₁ ih₂)
  | case6 B C _ B₁ B₂ hB ih₁ ih₂ =>
    exact .trans (.ofProvable (K_left (provable_imp_iff_of_splitOr? hB)))
      (SigmaRel.and_and ih₁ ih₂)
  | case7 => exact .ofProvable (C_of_conseq Entailment.verum)
  | case8 B C _ _ _ p hp hf ih =>
    obtain ⟨_, hG, e⟩ := List.exists_of_findSome?_eq_some hp
    obtain rfl := atom?_eq_some.mp e
    exact .trans (.ofProvable (K_left (provable_imp_iff_of_mem_conjuncts_of_filter_eq_nil hG hf)))
      (.atomImp p ih)
  | case9 B C _ _ _ p hp _ ih =>
    obtain ⟨_, hG, e⟩ := List.exists_of_findSome?_eq_some hp
    obtain rfl := atom?_eq_some.mp e
    exact .trans (.ofProvable (K_left (provable_imp_iff_of_mem_conjuncts hG))) (.atomImp p ih)
  | case10 B C _ hor hbot hatom ih₁ ih₂ =>
    set X := B.conjuncts.filterMap imp?
    have e : X.map (fun q ↦ q.1 🡒 q.2) = B.conjuncts :=
      map_filterMap_imp?_conjuncts hor hbot hatom
    apply SigmaRel.andIntro
    · apply SigmaRel.conj₂Intro
      intro _ hD
      obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp hD
      exact .trans (.ofProvable <| CCC_of_C_left provable_conj₂_map_conjuncts_imp) (ih₁ q hq)
    · have h := SigmaRel.disjBracket X C
      rw [e] at h
      exact .trans (.ofProvable <| CCC_of_C_left <| K_right provable_iff_conj₂_conjuncts) <|
        .trans h <| .trans (.ofProvable provable_disj₂_bracket_conjuncts_imp) ih₂

end Formula

end FFL.Propositional

end
