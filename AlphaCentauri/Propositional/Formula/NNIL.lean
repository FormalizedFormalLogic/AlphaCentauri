module

public import Foundation.Propositional.Formula.Basic

/-!
# NNIL formulas

Propositional formulas with no nesting of implications to the left.

- [AM18]
- [Vis02]
-/

@[expose] public section

namespace FFL.Propositional.Formula

variable {α β : Type*} {A B : Formula α} {a : α} {l : List (Formula α)}
  {s : Substitution α β}

/-- No implication occurs in the formula: the class `NI`. Note that `⊤` is `⊥ 🡒 ⊥`. -/
def ImpFree : Formula α → Prop
  | #_ => True
  | ⊥ => True
  | A ⋏ B => A.ImpFree ∧ B.ImpFree
  | A ⋎ B => A.ImpFree ∧ B.ImpFree
  | _ 🡒 _ => False

/-- The class `NNIL`: every antecedent of an implication is free of implications.

- [AM18]
- [Vis02]
-/
def NNIL : Formula α → Prop
  | #_ => True
  | ⊥ => True
  | A ⋏ B => A.NNIL ∧ B.NNIL
  | A ⋎ B => A.NNIL ∧ B.NNIL
  | A 🡒 B => A.ImpFree ∧ B.NNIL

/-- The depth of the nesting of implications to the left, written `ρ` in the literature. -/
def impRank : Formula α → ℕ
  | #_ => 0
  | ⊥ => 0
  | A ⋏ B => max A.impRank B.impRank
  | A ⋎ B => max A.impRank B.impRank
  | A 🡒 B => max (A.impRank + 1) B.impRank

/-- The maximal number of nested implications of a formula, including those of negations and of
`⊤`. -/
def impDepth : Formula α → ℕ
  | #_ => 0
  | ⊥ => 0
  | A ⋏ B => max A.impDepth B.impDepth
  | A ⋎ B => max A.impDepth B.impDepth
  | A 🡒 B => max A.impDepth B.impDepth + 1

@[simp, grind .] lemma impFree_atom : (#a).ImpFree := trivial
@[simp, grind .] lemma impFree_bot : (⊥ : Formula α).ImpFree := trivial
@[simp, grind =] lemma impFree_and : (A ⋏ B).ImpFree ↔ A.ImpFree ∧ B.ImpFree := Iff.rfl
@[simp, grind =] lemma impFree_or : (A ⋎ B).ImpFree ↔ A.ImpFree ∧ B.ImpFree := Iff.rfl
@[simp, grind .] lemma not_impFree_imp : ¬(A 🡒 B).ImpFree := id
@[simp, grind .] lemma not_impFree_neg : ¬(∼A).ImpFree := id
@[simp, grind .] lemma not_impFree_top : ¬(⊤ : Formula α).ImpFree := id

@[simp, grind .] lemma nnil_atom : (#a).NNIL := trivial
@[simp, grind .] lemma nnil_bot : (⊥ : Formula α).NNIL := trivial
@[simp, grind =] lemma nnil_and : (A ⋏ B).NNIL ↔ A.NNIL ∧ B.NNIL := Iff.rfl
@[simp, grind =] lemma nnil_or : (A ⋎ B).NNIL ↔ A.NNIL ∧ B.NNIL := Iff.rfl
@[simp, grind =] lemma nnil_imp : (A 🡒 B).NNIL ↔ A.ImpFree ∧ B.NNIL := Iff.rfl
@[simp, grind =] lemma nnil_neg : (∼A).NNIL ↔ A.ImpFree := and_iff_left nnil_bot
@[simp, grind .] lemma nnil_top : (⊤ : Formula α).NNIL := ⟨impFree_bot, nnil_bot⟩

@[grind →]
lemma ImpFree.nnil (h : A.ImpFree) : A.NNIL := by
  induction A with
  | atom => simp
  | falsum => simp
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.left, ih₂ h.right⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.left, ih₂ h.right⟩
  | imp => simp at h

@[simp, grind =]
lemma nnil_conj₂ : (⋀l).NNIL ↔ ∀ A ∈ l, A.NNIL := by
  induction l using List.induction_with_singleton <;> simp_all

@[simp, grind =]
lemma nnil_disj₂ : (⋁l).NNIL ↔ ∀ A ∈ l, A.NNIL := by
  induction l using List.induction_with_singleton <;> simp_all

@[simp, grind =] lemma impRank_atom : (#a).impRank = 0 := rfl
@[simp, grind =] lemma impRank_bot : (⊥ : Formula α).impRank = 0 := rfl
@[simp, grind =] lemma impRank_and : (A ⋏ B).impRank = max A.impRank B.impRank := rfl
@[simp, grind =] lemma impRank_or : (A ⋎ B).impRank = max A.impRank B.impRank := rfl
@[simp, grind =] lemma impRank_imp : (A 🡒 B).impRank = max (A.impRank + 1) B.impRank := rfl

@[simp, grind =]
lemma impRank_eq_zero_iff : A.impRank = 0 ↔ A.ImpFree := by
  induction A with
  | atom => simp
  | falsum => simp
  | and => simp [*]
  | or => simp [*]
  | imp => simp

lemma nnil_iff_impRank_le_one : A.NNIL ↔ A.impRank ≤ 1 := by
  induction A with
  | atom => simp
  | falsum => simp
  | and => simp [*]
  | or => simp [*]
  | imp => simp [*]

@[simp, grind =] lemma impDepth_atom : (#a).impDepth = 0 := rfl
@[simp, grind =] lemma impDepth_bot : (⊥ : Formula α).impDepth = 0 := rfl
@[simp, grind =] lemma impDepth_top : (⊤ : Formula α).impDepth = 1 := rfl
@[simp, grind =] lemma impDepth_and : (A ⋏ B).impDepth = max A.impDepth B.impDepth := rfl
@[simp, grind =] lemma impDepth_or : (A ⋎ B).impDepth = max A.impDepth B.impDepth := rfl
@[simp, grind =] lemma impDepth_imp : (A 🡒 B).impDepth = max A.impDepth B.impDepth + 1 := rfl
@[simp, grind =] lemma impDepth_neg : (∼A).impDepth = A.impDepth + 1 := by simp [NegAbbrev.neg]

@[simp, grind =]
lemma impDepth_conj₂_le_iff {n : ℕ} :
    (⋀l).impDepth ≤ n ↔ (l = [] → 1 ≤ n) ∧ ∀ A ∈ l, A.impDepth ≤ n := by
  induction l using List.induction_with_singleton <;> simp_all

@[simp, grind =]
lemma impDepth_disj₂_le_iff {n : ℕ} : (⋁l).impDepth ≤ n ↔ ∀ A ∈ l, A.impDepth ≤ n := by
  induction l using List.induction_with_singleton <;> simp_all

@[simp, grind =]
lemma impDepth_eq_zero_iff : A.impDepth = 0 ↔ A.ImpFree := by
  induction A <;> simp [*]

@[grind .]
lemma impRank_le_impDepth : A.impRank ≤ A.impDepth := by
  induction A <;> grind

instance : DecidablePred (ImpFree (α := α)) := fun _ ↦
  decidable_of_iff _ impRank_eq_zero_iff

instance : DecidablePred (NNIL (α := α)) := fun _ ↦
  decidable_of_iff _ nnil_iff_impRank_le_one.symm

lemma ImpFree.subst (h : A.ImpFree) (hs : ∀ a, (s a).ImpFree) : (A⟦s⟧).ImpFree := by
  induction A with
  | atom a => exact hs a
  | falsum => simp
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.left, ih₂ h.right⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.left, ih₂ h.right⟩
  | imp => simp at h

lemma NNIL.subst (h : A.NNIL) (hs : ∀ a, (s a).ImpFree) : (A⟦s⟧).NNIL := by
  induction A with
  | atom a => exact (hs a).nnil
  | falsum => simp
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.left, ih₂ h.right⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.left, ih₂ h.right⟩
  | imp _ _ _ ih => exact ⟨h.left.subst hs, ih h.right⟩

lemma NNIL.of_mem_subformulas [DecidableEq α] (h : A.NNIL) (hB : B ∈ A.subformulas) :
    B.NNIL := by
  induction A with
  | atom => simp_all [subformulas]
  | falsum => simp_all [subformulas]
  | and =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at hB
    grind
  | or =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at hB
    grind
  | imp =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at hB
    grind [ImpFree.nnil]

end FFL.Propositional.Formula

end
