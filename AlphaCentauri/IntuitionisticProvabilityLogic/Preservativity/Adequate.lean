module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.GreatestLowerBound
public import AlphaCentauri.Propositional.Entailment.FiniteModulo

/-!
# Adequate sets of formulas

Sets of modal formulas that are in their own normal form and contain greatest lower bounds of the
conjunctions of their members. For the self-complete `NNIL` formulas in which no variable occurs
outside of boxes, every formula lies in such a set that is finite up to provable equivalence.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke

universe u v w

namespace Logic

variable {α : Type*} {T : Logic α} {Γ Y : Set (Formula α)} {A : Formula α}

/-- `Y` contains `⊥`, is in its own normal form, and contains a greatest lower bound in `Γ` of the
conjunction of any two of its members.

- [Moj22] -/
structure Adequate (T : Logic α) (Γ Y : Set (Formula α)) : Prop where
  bot_mem : ⊥ ∈ Y
  isNormalForm : ∀ A ∈ Y, A.IsNormalForm Y
  exists_isGreatestLowerBound_and :
    ∀ A ∈ Y, ∀ B ∈ Y, ∃ C ∈ Y, IsGreatestLowerBound T Γ (A ⋏ B) C

namespace Adequate

variable (hY : T.Adequate Γ Y)

include hY

lemma exists_isGreatestLowerBound [Entailment.Minimal T] (hA : A ∈ Y) :
    ∃ B ∈ Y, IsGreatestLowerBound T Γ A B := by
  obtain ⟨B, hB, h⟩ := hY.exists_isGreatestLowerBound_and A hA A hA
  exact ⟨B, hB, h.mem, C_trans h.provable_imp and₁,
    fun C hC hA ↦ h.greatest C hC <| CK_of_C_of_C hA hA⟩

lemma exists_choice [Entailment.Minimal T] : ∃ g : Formula α → Formula α,
    (∀ A ∈ Y, g A ∈ Y ∧ IsGreatestLowerBound T Γ A (g A)) ∧
      ∀ A ∈ Y, ∀ B ∈ Y, g (A ⋏ B) ∈ Y ∧ IsGreatestLowerBound T Γ (A ⋏ B) (g (A ⋏ B)) := by
  classical
  use fun A ↦ if h : ∃ B ∈ Y, IsGreatestLowerBound T Γ A B then h.choose else A
  constructor
  · intro A hA
    have h := hY.exists_isGreatestLowerBound hA
    simpa only [dite_eq_left h] using h.choose_spec
  · intro A hA B hB
    have h := hY.exists_isGreatestLowerBound_and A hA B hB
    simpa only [dite_eq_left h] using h.choose_spec

end Adequate

end Logic

namespace Formula

variable {ν π : Type*} [DecidableEq ν] [DecidableEq π] {A B C : Formula (ν ⊕ π)}

/-- The `NNIL` formulas over the parameters and boxed formulas among the subformulas of `A`.

- [Moj22] -/
def subfmlsNNIL (A : Formula (ν ⊕ π)) : Set (Formula (ν ⊕ π)) :=
  {B | B.IsNNIL ∧ ∀ a ∈ B.outer.atoms, a.isRight ∧ ∃ C ∈ A.subfmls, a ∈ C.outer.atoms}

/-- The conjunctions of subformulas of `A`, of formulas in `A.subfmlsNNIL` and of their
translations.

- [Moj22] -/
def adequateSet (A : Formula (ν ⊕ π)) : Set (Formula (ν ⊕ π)) :=
  conjClosure (↑A.subfmls ∪ (A.subfmlsNNIL ∪ gödelTranslation '' A.subfmlsNNIL))

@[simp, grind .]
lemma bot_mem_subfmlsNNIL : ⊥ ∈ A.subfmlsNNIL := by simp [subfmlsNNIL]

@[grind →]
lemma outerClosed_of_mem_subfmlsNNIL (hB : B ∈ A.subfmlsNNIL) : B.OuterClosed :=
  outerClosed_iff_forall_notMem_atoms_outer.mpr fun x hx ↦ by simpa using (hB.2 _ hx).1

lemma box_mem_subfmls_of_mem_subfmlsNNIL (hB : B ∈ A.subfmlsNNIL) (h : □C ∈ B.subfmls) :
    □C ∈ A.subfmls := by
  obtain ⟨D, hD, h⟩ := box_mem_subfmls_iff_exists_mem_atoms_outer.mp h
  obtain ⟨-, E, hE, h₁⟩ := hB.2 _ hD
  exact subfmls_trans hE <| box_mem_subfmls_iff_exists_mem_atoms_outer.mpr ⟨D, h₁, h⟩

@[grind →]
lemma atoms_subset_of_mem_subfmlsNNIL (hB : B ∈ A.subfmlsNNIL) : B.atoms ⊆ A.atoms := by
  intro a ha
  obtain ⟨b, hb, ha⟩ := mem_atoms_iff_exists_mem_atoms_outer.mp ha
  obtain ⟨-, C, hC, h⟩ := hB.2 b hb
  exact atoms_subset_of_mem_subfmls hC <| mem_atoms_iff_exists_mem_atoms_outer.mpr ⟨b, h, ha⟩

lemma outerClosedNNILApprox_mem_subfmlsNNIL
    (hB : ∀ a ∈ B.outer.atoms, a.isRight → ∃ C ∈ A.subfmls, a ∈ C.outer.atoms) :
    B.outerClosedNNILApprox ∈ A.subfmlsNNIL := by
  use isNNIL_outerClosedNNILApprox
  intro a ha
  rw [outer_outerClosedNNILApprox] at ha
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp <| Propositional.Formula.mem_of_mem_atoms_nnilApproxIn ha
  exact ⟨h₂, hB a (by simpa using h₁) h₂⟩

lemma subfmls_subset_adequateSet : ↑A.subfmls ⊆ A.adequateSet :=
  Set.subset_union_left.trans subset_conjClosure

@[simp, grind .]
lemma self_mem_adequateSet : A ∈ A.adequateSet := subfmls_subset_adequateSet <| by simp

lemma subfmlsNNIL_subset_adequateSet : A.subfmlsNNIL ⊆ A.adequateSet :=
  Set.subset_union_left.trans <| Set.subset_union_right.trans subset_conjClosure

@[grind ←]
lemma gödelTranslation_mem_adequateSet (hB : B ∈ A.subfmlsNNIL) :
    B.gödelTranslation ∈ A.adequateSet := .of_mem <| .inr <| .inr <| Set.mem_image_of_mem _ hB

/-- - [Moj22] -/
@[grind →]
theorem isNormalForm_of_mem_adequateSet (hB : B ∈ A.adequateSet) :
    B.IsNormalForm A.adequateSet := by
  have h {D : Formula (ν ⊕ π)} (hD : □D ∈ A.subfmls) : D ∈ A.adequateSet :=
    subfmls_subset_adequateSet <| subfmls_trans hD mem_subfmls_box
  induction hB with
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | of_mem hB =>
    apply isNormalForm_iff_forall_box_mem_subfmls.mpr
    intro D hD
    rcases hB with hB | hB | ⟨B, hB, rfl⟩
    · exact .inl <| h <| subfmls_trans hB hD
    · exact .inl <| h <| box_mem_subfmls_of_mem_subfmlsNNIL hB hD
    · apply (box_mem_subfmls_or_exists_gödelTranslation_eq_boxdot hB.1 hD).imp
      · exact fun hD ↦ h <| box_mem_subfmls_of_mem_subfmlsNNIL hB hD
      · rintro ⟨C, hC, h₁, h₂⟩
        exact h₂ ▸ gödelTranslation_mem_adequateSet ⟨hC, fun a ha ↦ hB.2 a <| h₁ a ha⟩

/-- - [Moj22] -/
@[grind →]
theorem atoms_subset_of_mem_adequateSet (hB : B ∈ A.adequateSet) : B.atoms ⊆ A.atoms := by
  induction hB with
  | and _ _ ih₁ ih₂ => exact Finset.union_subset ih₁ ih₂
  | of_mem hB =>
    rcases hB with hB | hB | ⟨B, hB, rfl⟩
    · exact atoms_subset_of_mem_subfmls hB
    · exact atoms_subset_of_mem_subfmlsNNIL hB
    · rw [atoms_gödelTranslation]
      exact atoms_subset_of_mem_subfmlsNNIL hB

end Formula

namespace Logic

section

variable {ν π : Type*} [DecidableEq ν] [DecidableEq π]

lemma IPC.finiteModulo_subfmlsNNIL (A : Formula (ν ⊕ π)) :
    FiniteModulo (Logic.IPC : Logic (ν ⊕ π)) A.subfmlsNNIL := by
  have h := Propositional.Logic.Int.finiteModulo_nnil <|
    A.subfmls.biUnion fun C ↦ C.outer.atoms.toFinset
  apply (h.image (𝓣 := (Logic.IPC : Logic (ν ⊕ π))) (f := ofOuter) _).subset
  · intro B hB
    exact ⟨B.outer, ⟨hB.1, fun a ha ↦ by simpa using (hB.2 a ha).2⟩, ofOuter_outer⟩
  · intro B _ C _ h
    simpa [LogicalConnective.iff] using h

variable {T : Logic (ν ⊕ π)}

/-- - [Moj22] -/
theorem finiteModulo_adequateSet [Entailment.Minimal T] (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) (A : Formula (ν ⊕ π)) :
    FiniteModulo T A.adequateSet := by
  have h := IPC.finiteModulo_subfmlsNNIL A
  apply FiniteModulo.conjClosure
  apply A.subfmls.finite_toSet.finiteModulo.union
  apply FiniteModulo.union
  · rw [← Set.image_id A.subfmlsNNIL]
    exact h.image fun _ _ _ _ h ↦ hT <| IPC.subset_normalOf _ h
  · apply h.image
    intro B _ C _ h
    exact E_intro (hT <| K_left <| iK4Cp.gödelTranslation_of_IPC <| K_left h)
      (hT <| K_left <| iK4Cp.gödelTranslation_of_IPC <| K_right h)

namespace GoodCompleteCp

variable {𝓜 : ModelClass.{w} (ν ⊕ π)} (hT : T.GoodCompleteCp 𝓜)

include hT

/-- - [Moj22] -/
theorem adequate_adequateSet (A : Formula (ν ⊕ π)) :
    T.Adequate outerClosedSelfCompleteNNIL A.adequateSet where
  bot_mem := subfmlsNNIL_subset_adequateSet bot_mem_subfmlsNNIL
  isNormalForm _ := isNormalForm_of_mem_adequateSet
  exists_isGreatestLowerBound_and := by
    have := hT.isCharacterizedBy.int
    have h {B : Formula (ν ⊕ π)} (hB : B ∈ A.adequateSet) :
        ∃ C ∈ A.adequateSet, IsGreatestLowerBound T outerClosedSelfCompleteNNIL B C := by
      induction hB with
      | and _ _ ih₁ ih₂ =>
        obtain ⟨C₁, hC₁, h₁⟩ := ih₁
        obtain ⟨C₂, hC₂, h₂⟩ := ih₂
        exact ⟨C₁ ⋏ C₂, .and hC₁ hC₂,
          h₁.and h₂ <| and_mem_outerClosedSelfCompleteNNIL h₁.mem h₂.mem⟩
      | @of_mem B hB =>
        have h₁ (h : ∀ a ∈ B.outer.atoms, a.isRight → ∃ C ∈ A.subfmls, a ∈ C.outer.atoms) :
            ∃ C ∈ A.adequateSet, IsGreatestLowerBound T outerClosedSelfCompleteNNIL B C :=
          ⟨_, gödelTranslation_mem_adequateSet <| outerClosedNNILApprox_mem_subfmlsNNIL h,
            hT.isGreatestLowerBound_outerClosedSelfCompleteNNILApprox B⟩
        rcases hB with hB | hB | ⟨B, hB, rfl⟩
        · exact h₁ fun a ha _ ↦ ⟨B, hB, ha⟩
        · exact h₁ fun a ha _ ↦ (hB.2 a ha).2
        · exact ⟨_, gödelTranslation_mem_adequateSet hB, .refl <|
            gödelTranslation_mem_outerClosedSelfCompleteNNIL.mpr
              ⟨hB.1, outerClosed_of_mem_subfmlsNNIL hB⟩⟩
    exact fun B hB C hC ↦ h <| .and hB hC

/-- Every formula `A` lies in a set that is adequate for the self-complete `NNIL` formulas in which
no variable occurs outside of boxes, is finite up to equivalence in `T`, and contains no atoms
except those of `A`.

- [Moj22] -/
theorem exists_adequate (A : Formula (ν ⊕ π)) : ∃ Y, A ∈ Y ∧
    T.Adequate outerClosedSelfCompleteNNIL Y ∧ FiniteModulo T Y ∧ ∀ B ∈ Y, B.atoms ⊆ A.atoms :=
  have := hT.isCharacterizedBy.int
  ⟨A.adequateSet, self_mem_adequateSet, hT.adequate_adequateSet A,
    finiteModulo_adequateSet hT.extensiblyComplete.iK4Cp_subset A,
    fun _ ↦ atoms_subset_of_mem_adequateSet⟩

end GoodCompleteCp

end

/-- - [Moj22] -/
theorem iGLCp.exists_adequate {ν : Type u} {π : Type v} [DecidableEq ν] [DecidableEq π]
    (A : Formula (ν ⊕ π)) : ∃ Y, A ∈ Y ∧ 𝐢𝐆𝐋𝐂𝐩.Adequate outerClosedSelfCompleteNNIL Y ∧
      FiniteModulo (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)) Y ∧ ∀ B ∈ Y, B.atoms ⊆ A.atoms :=
  iGLCp.goodCompleteCp.exists_adequate A

end Logic

end FFL.IntuitionisticProvabilityLogic

end
