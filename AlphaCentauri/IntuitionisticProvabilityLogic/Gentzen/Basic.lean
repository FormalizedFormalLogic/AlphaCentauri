module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Logic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Sequent

/-!
# Sequent calculi of intuitionistic provability logics

One cut-free sequent calculus, parametrized by the rules for `□` it has beyond that of `𝐢𝐊`, the
smallest normal intuitionistic modal logic.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

variable {α : Type*}

/-- The names of the rules for `□` that can be added to the sequent calculus of `𝐢𝐊`. -/
inductive Gentzen.Rule
  | ruleK4
  | ruleGL
  | ruleSL
  deriving DecidableEq

/-- A cut-free multi-succedent sequent calculus for formulas with atoms in the given type, given by
its rules for `□` besides that of `𝐢𝐊`. -/
abbrev Gentzen (_ : Type*) := Finset Gentzen.Rule

namespace Gentzen

variable [DecidableEq α]

inductive Derivable (R : Gentzen α) : Sequent α → Prop
  | axm (A) : Derivable R ({A} ⟹ {A})
  | botL : Derivable R ({⊥} ⟹ ∅)
  | wkL {Γ Γ' Δ} :
    Derivable R (Γ ⟹ Δ) → (_ : Γ ⊆ Γ' := by grind) → Derivable R (Γ' ⟹ Δ)
  | wkR {Γ Δ Δ'} :
    Derivable R (Γ ⟹ Δ) → (_ : Δ ⊆ Δ' := by grind) → Derivable R (Γ ⟹ Δ')
  | andL {Γ Δ A B} :
    Derivable R (insert A (insert B Γ) ⟹ Δ) → Derivable R (insert (A ⋏ B) Γ ⟹ Δ)
  | andR {Γ Δ A B} :
    Derivable R (Γ ⟹ insert A Δ) → Derivable R (Γ ⟹ insert B Δ) →
      Derivable R (Γ ⟹ insert (A ⋏ B) Δ)
  | orL {Γ Δ A B} :
    Derivable R (insert A Γ ⟹ Δ) → Derivable R (insert B Γ ⟹ Δ) →
      Derivable R (insert (A ⋎ B) Γ ⟹ Δ)
  | orR {Γ Δ A B} :
    Derivable R (Γ ⟹ insert A (insert B Δ)) → Derivable R (Γ ⟹ insert (A ⋎ B) Δ)
  | impL {Γ Δ A B} :
    Derivable R (Γ ⟹ insert A Δ) → Derivable R (insert B Γ ⟹ Δ) →
      Derivable R (insert (A 🡒 B) Γ ⟹ Δ)
  | impR {Γ A B} : Derivable R (insert A Γ ⟹ {B}) → Derivable R (Γ ⟹ {A 🡒 B})
  | boxK {Γ A} : Derivable R (Γ ⟹ {A}) → Derivable R (Γ.box ⟹ {□A})
  | boxK4 {Γ A} :
    .ruleK4 ∈ R → Derivable R (Γ ∪ Γ.box ⟹ {A}) → Derivable R (Γ.box ⟹ {□A})
  | boxGL {Γ A} :
    .ruleGL ∈ R → Derivable R (insert (□A) (Γ ∪ Γ.box) ⟹ {A}) → Derivable R (Γ.box ⟹ {□A})
  | boxSL {Γ A} :
    .ruleSL ∈ R → Derivable R (insert (□A) (Γ ∪ Γ.prebox) ⟹ {A}) → Derivable R (Γ ⟹ {□A})

-- Without `default_instance`, the search for `DecidableEq α` is stuck on a closed term, as in
-- `𝒢𝐢𝐆𝐋 ⊢ S`.
@[default_instance]
instance : Entailment (Gentzen α) (Sequent α) := ⟨Derivable⟩

variable {R R' : Gentzen α} {Γ Γ' Δ Δ' : FormulaFinset α}

namespace Derivable

lemma union (A) (hΓ : A ∈ Γ := by grind) (hΔ : A ∈ Δ := by grind) : R ⊢ Γ ⟹ Δ :=
  wkR (wkL (axm A) (by simpa)) (by simpa)

lemma botL_mem (h : ⊥ ∈ Γ := by grind) : R ⊢ Γ ⟹ Δ := wkR (wkL botL (by simpa)) (by simp)

lemma wk (h : R ⊢ Γ ⟹ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : R ⊢ Γ' ⟹ Δ' := wkR (wkL h hΓ) hΔ

lemma isPropClosed : Sequent.IsPropClosed (R ⊢ ·) where
  union hΓ hΔ := union _ hΓ hΔ
  wkL h hΓ := wkL h hΓ
  wkR h hΔ := wkR h hΔ
  andL := andL
  andR := andR
  orL := orL
  orR := orR
  impL := impL

end Derivable

lemma weakerThan_of_subset (hR : R ⊆ R') : R ⪯ R' := by
  apply weakerThan_iff.mpr
  intro S h
  induction (h : Derivable R S) with
  | axm A => exact .axm A
  | botL => exact .botL
  | wkL _ hΓ ih => exact .wkL ih hΓ
  | wkR _ hΔ ih => exact .wkR ih hΔ
  | andL _ ih => exact .andL ih
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact .orL ih₁ ih₂
  | orR _ ih => exact .orR ih
  | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | impR _ ih => exact .impR ih
  | boxK _ ih => exact .boxK ih
  | boxK4 h _ ih => exact .boxK4 (hR h) ih
  | boxGL h _ ih => exact .boxGL (hR h) ih
  | boxSL h _ ih => exact .boxSL (hR h) ih

open Logic Logic.normalOf in
/-- A normal logic that proves the axioms corresponding to the rules in `R` proves what the sequent
calculus `R` derives. -/
lemma provable_normalOf {𝔸 : Set (Formula α)} {S : Sequent α}
    (h4 : .ruleK4 ∈ R ∨ .ruleGL ∈ R → ∀ A, normalOf 𝔸 ⊢ □A 🡒 □□A)
    (hL : .ruleGL ∈ R ∨ .ruleSL ∈ R → ∀ A, normalOf 𝔸 ⊢ □(□A 🡒 A) 🡒 □A)
    (hCP : .ruleSL ∈ R → ∀ A, normalOf 𝔸 ⊢ A 🡒 □A) (h : R ⊢ S) :
    normalOf 𝔸 ⊢ S.ant.conj 🡒 S.suc.disj := by
  induction (h : Derivable R S) with
  | axm => simp
  | botL => simp
  | wkL _ hΓ ih => exact C_trans (CFConjFConj_of_subset hΓ) ih
  | wkR _ hΔ ih => exact C_trans ih <| CFDisjFDisj_of_subset hΔ
  | andL _ ih => exact conj_imp_disj_andL ih
  | andR _ _ ih₁ ih₂ => exact conj_imp_disj_andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact conj_imp_disj_orL ih₁ ih₂
  | orR _ ih => exact conj_imp_disj_orR ih
  | impL _ _ ih₁ ih₂ => exact conj_imp_disj_impL ih₁ ih₂
  | impR _ ih =>
    rw [Finset.disj_singleton] at ih ⊢
    exact conj_imp_disj_impR ih
  | boxK _ ih =>
    rw [Finset.disj_singleton] at ih ⊢
    exact C_trans box_conj (box_mono ih)
  | boxK4 hR _ ih =>
    rw [Finset.disj_singleton] at ih ⊢
    exact C_trans (box_conj_union <| h4 <| .inl hR) (box_mono ih)
  | @boxGL Γ A hR _ ih =>
    rw [Finset.disj_singleton] at ih ⊢
    have h₁ : normalOf 𝔸 ⊢ (Γ ∪ Γ.box).conj 🡒 □A 🡒 A :=
      C_swap <| CK_iff_CC.mp <| C_trans CKFConjinsertFConj ih
    exact C_trans (box_conj_union <| h4 <| .inr hR) <| C_trans (box_mono h₁) (hL (.inl hR) A)
  | @boxSL Γ A hR _ ih =>
    rw [Finset.disj_singleton] at ih ⊢
    have h₁ : normalOf 𝔸 ⊢ (Γ ∪ Γ.prebox).conj 🡒 □A 🡒 A :=
      C_swap <| CK_iff_CC.mp <| C_trans CKFConjinsertFConj ih
    have h₂ : normalOf 𝔸 ⊢ Γ.conj 🡒 □Γ.prebox.conj :=
      C_trans (CFConjFConj_of_subset FormulaFinset.box_prebox_subset) box_conj
    have h₃ : normalOf 𝔸 ⊢ Γ.conj 🡒 □(Γ ∪ Γ.prebox).conj :=
      C_trans (CK_of_C_of_C (hCP hR _) h₂) <| C_trans box_and <| box_mono CKFconjFconjUnion
    exact C_trans h₃ <| C_trans (box_mono h₁) (hL (.inr hR) A)

end Gentzen

end FFL.IntuitionisticProvabilityLogic

end
