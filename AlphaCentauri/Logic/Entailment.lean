module

public import Foundation.Meta.ClProver

/-!
# Entailment
-/

@[expose] public section

namespace FFL.Entailment

variable {F : Type*} {S : Type*} [Entailment S F]

@[simp]
lemma consistent_eq_true (𝓢 : S) [h : Consistent 𝓢] : Consistent 𝓢 = True :=
  eq_true h

section

variable [Entailment (Set F) F] [Axiomatized (Set F)] {X Y Z : Set F} {φ : F}

lemma provable_of_subset (h : Y ⊆ X) : X ⊢* Y := fun hφ ↦ by_axm <| h hφ

variable [StrongCut (Set F) (Set F)]

lemma union_weakerThan_iff : X ∪ Y ⪯ Z ↔ X ⪯ Z ∧ Z ⊢* Y := by
  constructor
  · intro h
    exact ⟨(WeakerThan.ofSubset Set.subset_union_left).trans h,
      fun hφ ↦ h.pbl <| by_axm <| Set.mem_union_right _ hφ⟩
  · rintro ⟨h₁, h₂⟩
    apply WeakerThan.ofAxm!
    rintro _ (h | h)
    exacts [h₁.pbl <| by_axm h, h₂ h]

lemma provable_theory_inter_iff : theory X ∩ theory Y ⊢ φ ↔ X ⊢ φ ∧ Y ⊢ φ :=
  ⟨fun h ↦ ⟨(WeakerThan.ofAxm! And.left).pbl h, (WeakerThan.ofAxm! And.right).pbl h⟩,
    fun h ↦ by_axm h⟩

lemma weakerThan_theory_inter_iff {𝓢 : S} : 𝓢 ⪯ theory X ∩ theory Y ↔ 𝓢 ⪯ X ∧ 𝓢 ⪯ Y := by
  simp only [weakerThan_iff, provable_theory_inter_iff, imp_and, forall_and]

end

variable [LogicalConnective F] [LogicalNeutral F] {𝓢 : S}

lemma matrixConj_elim [Entailment.Minimal 𝓢] :
    ∀ {k : ℕ} (v : Fin k → F) (i : Fin k), 𝓢 ⊢ Matrix.conj v 🡒 v i
  | _ + 1, v, i => by
    cases i using Fin.cases with
    | zero => exact and₁
    | succ i => exact C_trans and₂ <| matrixConj_elim (Matrix.vecTail v) i

lemma matrixConj_intro [Entailment.Minimal 𝓢] {φ : F} :
    ∀ {k : ℕ} {v : Fin k → F}, (∀ i, 𝓢 ⊢ φ 🡒 v i) → 𝓢 ⊢ φ 🡒 Matrix.conj v
  | 0, _, _ => C_of_conseq verum
  | _ + 1, v, h => CK_of_C_of_C (h 0) <| matrixConj_intro (v := Matrix.vecTail v) fun i ↦ h i.succ

lemma matrixConj_imp_matrixConj [Entailment.Cl 𝓢] {φ : F} {k : ℕ} {v u : Fin k → F}
    (h : ∀ i, 𝓢 ⊢ φ 🡒 v i 🡒 u i) : 𝓢 ⊢ φ 🡒 Matrix.conj v 🡒 Matrix.conj u := by
  have : 𝓢 ⊢ φ ⋏ Matrix.conj v 🡒 Matrix.conj u := matrixConj_intro fun i ↦ by
    have := matrixConj_elim (𝓢 := 𝓢) v i
    cl_prover [this, h i]
  cl_prover [this]

end FFL.Entailment
