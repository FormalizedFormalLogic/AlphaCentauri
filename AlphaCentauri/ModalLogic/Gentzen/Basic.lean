module

public import Foundation.ProvabilityLogic.Logic
public import Foundation.ProvabilityLogic.Sequent

/-!
# Sequent calculi of normal modal logics

One cut-free sequent calculus, parametrized by the rules for `□` it has beyond that of `𝐊`.

## References

- [NvP11]
-/

@[expose] public section

namespace FFL.ModalLogic

open ProvabilityLogic Entailment

variable {α : Type*}

/-- The names of the rules for `□` that can be added to the sequent calculus of `𝐊`. -/
inductive Gentzen.Rule
  | ruleK4
  | ruleT
  deriving DecidableEq

/-- A cut-free sequent calculus for formulas with atoms in the given type, given by its rules for
`□` besides that of `𝐊`. -/
abbrev Gentzen (_ : Type*) := Finset Gentzen.Rule

namespace Gentzen

variable [DecidableEq α]

inductive Derivable (R : Gentzen α) : Sequent α → Prop
  | axm (A) : Derivable R ({A} ⟹ {A})
  | botL : Derivable R ({⊥} ⟹ ∅)
  | wkL {Γ Γ' Δ} : Derivable R (Γ ⟹ Δ) → (_ : Γ ⊆ Γ' := by grind) → Derivable R (Γ' ⟹ Δ)
  | wkR {Γ Δ Δ'} : Derivable R (Γ ⟹ Δ) → (_ : Δ ⊆ Δ' := by grind) → Derivable R (Γ ⟹ Δ')
  | impL {Γ Δ A B} :
    Derivable R (Γ ⟹ insert A Δ) → Derivable R (insert B Γ ⟹ Δ) → Derivable R (insert (A 🡒 B) Γ ⟹ Δ)
  | impR {Γ Δ A B} : Derivable R (insert A Γ ⟹ insert B Δ) → Derivable R (Γ ⟹ insert (A 🡒 B) Δ)
  | boxK {Γ A} : Derivable R (Γ ⟹ {A}) → Derivable R (Γ.box ⟹ {□A})
  | boxK4 {Γ A} : .ruleK4 ∈ R → Derivable R (Γ ∪ Γ.box ⟹ {A}) → Derivable R (Γ.box ⟹ {□A})
  | boxT {Γ Δ A} : .ruleT ∈ R → Derivable R (insert A Γ ⟹ Δ) → Derivable R (insert (□A) Γ ⟹ Δ)

-- Without `default_instance`, the search for `DecidableEq α` is stuck on a closed term, as in
-- `𝒢𝐊 ⊢ S`.
@[default_instance]
instance : Entailment (Gentzen α) (Sequent α) := ⟨Derivable⟩

variable {R R' : Gentzen α} {Γ Γ' Δ Δ' : FormulaFinset α} {A : Formula α}

namespace Derivable

lemma union (hΓ : A ∈ Γ) (hΔ : A ∈ Δ) : R ⊢ Γ ⟹ Δ := wkR (wkL (axm A) (by simpa)) (by simpa)

lemma botL_mem (h : ⊥ ∈ Γ) : R ⊢ Γ ⟹ Δ := wkR (wkL botL (by simpa)) (by simp)

lemma wk (h : R ⊢ Γ ⟹ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : R ⊢ Γ' ⟹ Δ' := wkR (wkL h hΓ) hΔ

lemma isImpClosed : Sequent.IsImpClosed (R ⊢ ·) := ⟨union, impL, impR⟩

/-- The rule for `□` on the right that is usually given for `𝐒𝟒`. -/
lemma boxS4 (hR : .ruleK4 ∈ R) (h : R ⊢ Γ.box ⟹ {A}) : R ⊢ Γ.box ⟹ {□A} :=
  boxK4 hR (wkL h Finset.subset_union_right)

end Derivable

lemma weakerThan_of_subset (hR : R ⊆ R') : R ⪯ R' := by
  apply weakerThan_iff.mpr
  intro S h
  induction (h : Derivable R S) with
  | axm A => exact .axm A
  | botL => exact .botL
  | wkL _ hΓ ih => exact .wkL ih hΓ
  | wkR _ hΔ ih => exact .wkR ih hΔ
  | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | impR _ ih => exact .impR ih
  | boxK _ ih => exact .boxK ih
  | boxK4 h _ ih => exact .boxK4 (hR h) ih
  | boxT h _ ih => exact .boxT (hR h) ih

open Logic Logic.normalOf in
/-- A normal logic that proves the axioms corresponding to the rules in `R` proves what the sequent
calculus `R` derives. -/
lemma provable_normalOf {𝔸 : Set (Formula α)} {S : Sequent α}
    (h4 : .ruleK4 ∈ R → ∀ A, normalOf 𝔸 ⊢ □A 🡒 □□A)
    (hT : .ruleT ∈ R → ∀ A, normalOf 𝔸 ⊢ □A 🡒 A) (h : R ⊢ S) :
    normalOf 𝔸 ⊢ S.ant.conj 🡒 S.suc.disj := by
  induction (h : Derivable R S) with
  | axm A => simp
  | botL => simp
  | wkL _ hΓ ih => exact C_trans (CFConjFConj_of_subset hΓ) ih
  | wkR _ hΔ ih =>
    exact C_trans ih <| left_Fdisj_intro _ fun B hB ↦ right_Fdisj_intro _ (hΔ hB)
  | impL _ _ ih₁ ih₂ => exact conj_imp_disj_impL ih₁ ih₂
  | impR _ ih => exact conj_imp_disj_impR ih
  | boxK _ ih =>
    rw [Finset.disj_singleton] at ih ⊢
    exact C_trans box_conj (box_mono ih)
  | @boxK4 Γ A hR _ ih =>
    rw [Finset.disj_singleton] at ih ⊢
    have h₁ : normalOf 𝔸 ⊢ Γ.box.conj 🡒 Γ.box.box.conj := by
      apply right_Fconj_intro
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hC
      exact C_trans (left_Fconj_intro hC) (h4 hR D)
    have h₂ : normalOf 𝔸 ⊢ □Γ.conj ⋏ □Γ.box.conj 🡒 □(Γ ∪ Γ.box).conj :=
      C_trans box_and (box_mono CKFconjFconjUnion)
    have h₃ : normalOf 𝔸 ⊢ Γ.box.conj 🡒 □Γ.conj := box_conj
    have h₄ : normalOf 𝔸 ⊢ Γ.box.box.conj 🡒 □Γ.box.conj := box_conj
    have h₅ : normalOf 𝔸 ⊢ □(Γ ∪ Γ.box).conj 🡒 □A := box_mono ih
    cl_prover [h₁, h₂, h₃, h₄, h₅]
  | @boxT Γ Δ A hR _ ih =>
    have h₁ : normalOf 𝔸 ⊢ (insert (□A) Γ).conj 🡒 □A ⋏ Γ.conj := CinsertFConjKFConj
    have h₂ : normalOf 𝔸 ⊢ A ⋏ Γ.conj 🡒 (insert A Γ).conj := CKFConjinsertFConj
    have h₃ := hT hR A
    cl_prover [ih, h₁, h₂, h₃]

end Gentzen

end FFL.ModalLogic

end
