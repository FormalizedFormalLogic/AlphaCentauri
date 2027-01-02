module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Axiomatization
public import AlphaCentauri.Propositional.NNILInterpolation

/-!
# Greatest lower bounds in the self-complete `NNIL` formulas without outer variables

Over a logic as in `Logic.GoodCompleteCp`, every modal formula has a greatest lower bound among the
self-complete `NNIL` formulas in which no variable occurs outside of boxes.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke

universe w

variable {ν π : Type*} [DecidableEq ν] [DecidableEq π] {A B : Formula (ν ⊕ π)}

/-! ### The greatest lower bound -/

namespace Formula

/-- The greatest `NNIL` formula below `A` in which no variable occurs outside of boxes. Its
parameters and boxed formulas outside of boxes are among those of `A`. This is not the formula `A⋆`
of [Moj22], which is the result of an algorithm. -/
noncomputable def outerClosedNNILApprox (A : Formula (ν ⊕ π)) : Formula (ν ⊕ π) :=
  ofOuter <| A.outer.nnilApproxIn <| A.outer.atoms.toFinset.filter (·.isRight)

@[simp, grind =]
lemma outer_outerClosedNNILApprox : A.outerClosedNNILApprox.outer =
    A.outer.nnilApproxIn (A.outer.atoms.toFinset.filter (·.isRight)) := outer_ofOuter _

lemma atoms_outer_outerClosedNNILApprox_subset :
    A.outerClosedNNILApprox.outer.atoms ⊆ A.outer.atoms := by
  intro a ha
  rw [outer_outerClosedNNILApprox] at ha
  simpa using (Finset.mem_filter.mp <|
    Propositional.Formula.mem_of_mem_atoms_nnilApproxIn ha).1

@[simp, grind .]
lemma isNNIL_outerClosedNNILApprox : A.outerClosedNNILApprox.IsNNIL := by
  rw [IsNNIL, outer_outerClosedNNILApprox]
  exact Propositional.Formula.isNNIL_nnilApproxIn

@[simp, grind .]
lemma outerClosed_outerClosedNNILApprox : A.outerClosedNNILApprox.OuterClosed := by
  apply outerClosed_iff_forall_notMem_atoms_outer.mpr
  intro x hx
  rw [outer_outerClosedNNILApprox] at hx
  simpa using (Finset.mem_filter.mp <|
    Propositional.Formula.mem_of_mem_atoms_nnilApproxIn hx).2

/-- The translation of `A.outerClosedNNILApprox`, which is a greatest lower bound of `A` in the
self-complete `NNIL` formulas in which no variable occurs outside of boxes. -/
noncomputable def outerClosedSelfCompleteNNILApprox (A : Formula (ν ⊕ π)) : Formula (ν ⊕ π) :=
  A.outerClosedNNILApprox.gödelTranslation

@[simp, grind .]
lemma outerClosedSelfCompleteNNILApprox_mem_outerClosedSelfCompleteNNIL :
    A.outerClosedSelfCompleteNNILApprox ∈ outerClosedSelfCompleteNNIL :=
  gödelTranslation_mem_outerClosedSelfCompleteNNIL.mpr
    ⟨isNNIL_outerClosedNNILApprox, outerClosed_outerClosedNNILApprox⟩

/-- - [Moj22] -/
theorem box_mem_subfmls_or_of_mem_subfmls_outerClosedSelfCompleteNNILApprox
    (h : □B ∈ A.outerClosedSelfCompleteNNILApprox.subfmls) :
    □B ∈ A.subfmls ∨ ⊡B ∈ outerClosedSelfCompleteNNIL := by
  apply (box_mem_subfmls_or_of_mem_subfmls_gödelTranslation isNNIL_outerClosedNNILApprox h).imp
  · intro h
    obtain ⟨C, hC, hB⟩ := box_mem_subfmls_iff_exists_mem_atoms_outer.mp h
    exact box_mem_subfmls_iff_exists_mem_atoms_outer.mpr
      ⟨C, atoms_outer_outerClosedNNILApprox_subset hC, hB⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, h₂ outerClosed_outerClosedNNILApprox, trivial⟩

/-- - [Moj22] -/
theorem atoms_outerClosedSelfCompleteNNILApprox_subset :
    A.outerClosedSelfCompleteNNILApprox.atoms ⊆ A.atoms := by
  intro a ha
  rw [outerClosedSelfCompleteNNILApprox, atoms_gödelTranslation,
    mem_atoms_iff_exists_mem_atoms_outer] at ha
  obtain ⟨b, hb, ha⟩ := ha
  exact mem_atoms_iff_exists_mem_atoms_outer.mpr
    ⟨b, atoms_outer_outerClosedNNILApprox_subset hb, ha⟩

end Formula

namespace Logic

namespace IPC

theorem isGreatestLowerBound_outerClosedNNILApprox (A : Formula (ν ⊕ π)) :
    IsGreatestLowerBound (Logic.IPC : Logic (ν ⊕ π)) {B | B.IsNNIL ∧ B.OuterClosed} A
      A.outerClosedNNILApprox where
  mem := ⟨isNNIL_outerClosedNNILApprox, outerClosed_outerClosedNNILApprox⟩
  provable_imp := by
    rw [provable_iff, outer_imp, outer_outerClosedNNILApprox]
    exact Propositional.Formula.provable_nnilApproxIn_imp
  greatest := by
    rintro B ⟨hB, hB'⟩ h
    rw [provable_iff, outer_imp, outer_outerClosedNNILApprox]
    apply (Propositional.Formula.IsNNIL.provable_imp_nnilApproxIn_iff hB _).mpr h
    rintro (x | a) hx ha
    · exact (outerClosed_iff_forall_notMem_atoms_outer.mp hB' x hx).elim
    · simpa using ha

lemma outerClosedNNILApprox_iff_nnilApprox (hA : A.OuterClosed) :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.outerClosedNNILApprox 🡘 A.nnilApprox := by
  have h := isGreatestLowerBound_outerClosedNNILApprox A
  apply K_intro _ <| h.greatest _ ⟨isNNIL_nnilApprox, hA.nnilApprox⟩ nnilApprox_imp
  rw [provable_iff, outer_imp, outer_nnilApprox]
  exact (Propositional.Formula.IsNNIL.provable_imp_nnilApprox_iff
    isNNIL_outerClosedNNILApprox).mpr h.provable_imp

/-- - [Moj22] -/
theorem outerClosedSelfCompleteNNILApprox_imp :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.outerClosedSelfCompleteNNILApprox 🡒 A :=
  C_trans (gödelTranslation_imp_self_of_isNNIL isNNIL_outerClosedNNILApprox
    outerClosed_outerClosedNNILApprox) (isGreatestLowerBound_outerClosedNNILApprox A).provable_imp

end IPC

namespace PreservativityDerivable

/-- - [Moj22] -/
theorem nnilApprox_of_outerClosed (hA : A.OuterClosed) :
    Logic.IPC.PreservativityDerivable parametersOrBoxes (visserAxioms parametersOrBoxes)
      A A.nnilApprox :=
  of_outerClosed (fun _ h ↦ IPC.substOuter h _) hA hA.nnilApprox <| nnilApprox A

omit [DecidableEq ν] [DecidableEq π] in
/-- - [Moj22] -/
theorem gödelTranslation_of_isNNIL_of_outerClosed {T : Logic (ν ⊕ π)} [Entailment.Minimal T]
    (hA : A.IsNNIL) (hA' : A.OuterClosed) :
    T.PreservativityDerivable parametersOrBoxes leAxioms A A.gödelTranslation :=
  gödelTranslation_of_forall_modalizedIn subset_rfl subset_rfl
    (fun x h ↦ (h <| outerClosed_iff_forall_modalizedIn.mp hA' x).elim) hA

end PreservativityDerivable

namespace GoodCompleteCp

variable {T : Logic (ν ⊕ π)} {𝓜 : ModelClass.{w} (ν ⊕ π)} (hT : T.GoodCompleteCp 𝓜)

include hT

omit [DecidableEq ν] [DecidableEq π] in
/-- The calculus with Visser's scheme for parameters, boxed formulas and `⊥` and the axioms from `A`
to `□A` is sound for preservativity relative to the self-complete `NNIL` formulas in which no
variable occurs outside of boxes.

- [Moj22] -/
theorem preserves_of_preservativityDerivable
    (h : T.PreservativityDerivable parametersOrBoxes (visserAxioms parametersOrBoxes ∪ leAxioms)
      A B) : Preserves T outerClosedSelfCompleteNNIL A B := by
  have := hT.isCharacterizedBy.int
  have hΓ :=
    hT.extensiblyComplete.hasSubstitutionalPrimeFactorization_outerClosedSelfCompleteNNIL
  apply h.preserves hΓ.hasPrimeFactorization
  · intro E hE C hC
    obtain ⟨hC, hC'⟩ := mem_parametersOrBoxes_iff.mp hC
    have hC := impModalized_of_mem_atomsOrBoxes hC
    use E ⋏ C, and_mem_outerClosedSelfCompleteNNIL hE <|
      gödelTranslation_eq_self_iff.mpr ⟨hC, hC'⟩ ▸
        gödelTranslation_mem_outerClosedSelfCompleteNNIL.mpr ⟨hC.isNNIL, hC'⟩
    exact E_id
  · rintro A B (h | h)
    · exact hT.isCharacterizedBy.preserves_of_mem_visserAxioms hT.isGood
        hT.hasIntuitionisticSubmodelProperty (fun _ hE ↦ hE.1.2)
        (fun _ h ↦ (mem_parametersOrBoxes_iff.mp h).1) h
    · obtain rfl : B = □A := h
      exact preserves_box hT.isCharacterizedBy.box_mono fun E hE ↦
        selfComplete_subset_selfProvable hT.extensiblyComplete.iK4Cp_subset hE.1.1

/-- - [Moj22] -/
theorem isGreatestLowerBound_outerClosedSelfCompleteNNILApprox (A : Formula (ν ⊕ π)) :
    IsGreatestLowerBound T outerClosedSelfCompleteNNIL A A.outerClosedSelfCompleteNNILApprox where
  mem := outerClosedSelfCompleteNNILApprox_mem_outerClosedSelfCompleteNNIL
  provable_imp :=
    hT.outerClosedAxiomatizable.of_provable_IPC IPC.outerClosedSelfCompleteNNILApprox_imp
  greatest := by
    have := hT.isCharacterizedBy.int
    intro E hE hA
    obtain ⟨Γ, hΓ, h⟩ := Context.provable_iff.mp <| (hT.outerClosedAxiomatizable _).mp hA
    set F := ⋀Γ ⋏ E
    have h₁ : F.OuterClosed := ⟨outerClosed_conj₂.mpr fun B hB ↦ (hΓ B hB).1, hE.2⟩
    have h₂ : T ⊢ E 🡒 F.nnilApprox.gödelTranslation := by
      apply hT.preserves_of_preservativityDerivable (A := F) _ E hE
      · exact CK_of_C_of_C (C_of_conseq <| Conj₂_intro fun B hB ↦ (hΓ B hB).2) C_id
      · apply PreservativityDerivable.cut
        · exact PreservativityDerivable.mono (fun _ ↦ hT.outerClosedAxiomatizable.of_provable_IPC)
            subset_rfl Set.subset_union_left <| .nnilApprox_of_outerClosed h₁
        · exact PreservativityDerivable.mono subset_rfl subset_rfl Set.subset_union_right <|
            .gödelTranslation_of_isNNIL_of_outerClosed isNNIL_nnilApprox h₁.nnilApprox
    have h₃ : (Logic.IPC : Logic (ν ⊕ π)) ⊢ F.nnilApprox 🡒 A.outerClosedNNILApprox := by
      apply (IPC.isGreatestLowerBound_outerClosedNNILApprox A).greatest
        _ ⟨isNNIL_nnilApprox, h₁.nnilApprox⟩
      exact C_trans IPC.nnilApprox_imp <| CK_iff_CC.mpr h
    exact C_trans h₂ <| K_left <|
      hT.extensiblyComplete.iK4Cp_subset <| iK4Cp.gödelTranslation_of_IPC h₃

lemma preservativityDerivable_outerClosedSelfCompleteNNILApprox (hA : A.OuterClosed) :
    T.PreservativityDerivable parametersOrBoxes (visserAxioms parametersOrBoxes ∪ leAxioms)
      A A.outerClosedSelfCompleteNNILApprox := by
  have := hT.isCharacterizedBy.int
  have h₁ : A.nnilApprox.gödelTranslation ∈ outerClosedSelfCompleteNNIL :=
    gödelTranslation_mem_outerClosedSelfCompleteNNIL.mpr ⟨isNNIL_nnilApprox, hA.nnilApprox⟩
  have h₂ : (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.nnilApprox.gödelTranslation 🡒 A :=
    C_trans (IPC.gödelTranslation_imp_self_of_isNNIL isNNIL_nnilApprox hA.nnilApprox)
      IPC.nnilApprox_imp
  have h₃ := (hT.isGreatestLowerBound_outerClosedSelfCompleteNNILApprox A).greatest _ h₁ <|
    hT.outerClosedAxiomatizable.of_provable_IPC h₂
  apply PreservativityDerivable.cut
  · exact PreservativityDerivable.mono (fun _ ↦ hT.outerClosedAxiomatizable.of_provable_IPC)
      subset_rfl Set.subset_union_left <| .nnilApprox_of_outerClosed hA
  · exact .cut (.mono subset_rfl subset_rfl Set.subset_union_right <|
      .gödelTranslation_of_isNNIL_of_outerClosed isNNIL_nnilApprox hA.nnilApprox) <| .imp h₃

/-- - [Moj22] -/
theorem outerClosedSelfCompleteNNILApprox_mem_of_provable {Δ : Set (Formula (ν ⊕ π))}
    (h₁ : Δ ⊆ outerClosedSelfCompleteNNIL)
    (h₂ : ∀ D ∈ outerClosedSelfCompleteNNIL, Δ *⊢[(Logic.IPC : Logic (ν ⊕ π))] D → D ∈ Δ)
    (h₃ : ∀ B, T ⊢ B → Δ *⊢[(Logic.IPC : Logic (ν ⊕ π))] B)
    (hA : Δ *⊢[(Logic.IPC : Logic (ν ⊕ π))] A) : A.outerClosedSelfCompleteNNILApprox ∈ Δ := by
  have := hT.isCharacterizedBy.int
  obtain ⟨Γ, hΓ, h⟩ := Context.provable_iff.mp hA
  have h₄ : ∀ B ∈ ⊡⊤ :: Γ, B ∈ outerClosedSelfCompleteNNIL :=
    List.forall_mem_cons.mpr
      ⟨boxdot_top_mem_outerClosedSelfCompleteNNIL, fun B hB ↦ h₁ <| hΓ B hB⟩
  have h₅ : T ⊢ ⋀(⊡⊤ :: Γ) 🡒 A :=
    hT.outerClosedAxiomatizable.of_provable_IPC <|
      C_trans (CConj₂Conj₂_of_subset <| List.subset_cons_self _ _) h
  apply h₂ _ outerClosedSelfCompleteNNILApprox_mem_outerClosedSelfCompleteNNIL
  apply h₃ _ ((hT.isGreatestLowerBound_outerClosedSelfCompleteNNILApprox A).greatest _
    (conj₂_mem_outerClosedSelfCompleteNNIL (by simp) h₄) h₅) ⨀ _
  apply Conj₂_intro
  intro B hB
  rcases List.mem_cons.mp hB with rfl | hB
  · exact h₃ _ <| K_intro verum <| hT.isCharacterizedBy.nec verum
  · exact Context.by_axm <| hΓ B hB

end GoodCompleteCp

end Logic

end FFL.IntuitionisticProvabilityLogic

end
