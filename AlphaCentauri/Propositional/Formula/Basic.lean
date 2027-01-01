module

public import Foundation.Propositional.Formula.Basic

/-!
# Atoms occurring in propositional formulas
-/

@[expose] public section

namespace FFL.Propositional.Formula

variable {α : Type*} [DecidableEq α] {A B : Formula α} {a : α} {l : List (Formula α)}

@[simp, grind =]
lemma atom_mem_subformulas_atom {b : α} : #a ∈ (#b).subformulas ↔ a = b := by
  simp [subformulas]
@[simp, grind .]
lemma atom_notMem_subformulas_bot : #a ∉ (⊥ : Formula α).subformulas := by
  simp [subformulas]
@[simp, grind =]
lemma atom_mem_subformulas_and :
    #a ∈ (A ⋏ B).subformulas ↔ #a ∈ A.subformulas ∨ #a ∈ B.subformulas := by
  change #a ∈ insert (A ⋏ B) (A.subformulas ∪ B.subformulas) ↔ _
  rw [Finset.mem_insert, Finset.mem_union, or_iff_right]
  exact nofun
@[simp, grind =]
lemma atom_mem_subformulas_or :
    #a ∈ (A ⋎ B).subformulas ↔ #a ∈ A.subformulas ∨ #a ∈ B.subformulas := by
  change #a ∈ insert (A ⋎ B) (A.subformulas ∪ B.subformulas) ↔ _
  rw [Finset.mem_insert, Finset.mem_union, or_iff_right]
  exact nofun
@[simp, grind =]
lemma atom_mem_subformulas_imp :
    #a ∈ (A 🡒 B).subformulas ↔ #a ∈ A.subformulas ∨ #a ∈ B.subformulas := by
  change #a ∈ insert (A 🡒 B) (A.subformulas ∪ B.subformulas) ↔ _
  rw [Finset.mem_insert, Finset.mem_union, or_iff_right]
  exact nofun

lemma exists_mem_of_atom_mem_subformulas_conj₂ (h : #a ∈ (⋀l).subformulas) :
    ∃ A ∈ l, #a ∈ A.subformulas := by
  induction l using List.induction_with_singleton with
  | hnil =>
    change #a ∈ (⊥ 🡒 ⊥ : Formula α).subformulas at h
    simp at h
  | hsingle => simpa using h
  | hcons A l hl ih =>
    rw [List.conj₂_cons_nonempty hl, atom_mem_subformulas_and] at h
    rcases h with h | h
    · exact ⟨A, List.mem_cons_self, h⟩
    · obtain ⟨B, hB, h⟩ := ih h
      exact ⟨B, List.mem_cons_of_mem _ hB, h⟩

lemma exists_mem_of_atom_mem_subformulas_disj₂ (h : #a ∈ (⋁l).subformulas) :
    ∃ A ∈ l, #a ∈ A.subformulas := by
  induction l using List.induction_with_singleton with
  | hnil =>
    change #a ∈ (⊥ : Formula α).subformulas at h
    simp at h
  | hsingle => simpa using h
  | hcons A l hl ih =>
    rw [List.disj₂_cons_nonempty hl, atom_mem_subformulas_or] at h
    rcases h with h | h
    · exact ⟨A, List.mem_cons_self, h⟩
    · obtain ⟨B, hB, h⟩ := ih h
      exact ⟨B, List.mem_cons_of_mem _ hB, h⟩

end FFL.Propositional.Formula

end
