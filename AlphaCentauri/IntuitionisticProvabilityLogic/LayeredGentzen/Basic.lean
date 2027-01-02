module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Logic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Sequent

/-!
# Layered sequent calculi of intuitionistic provability logics with Leivant's principle

One cut-free calculus on sequents of level `0` (free) and level `1` (gathered), parametrized by the
rules for `□` it has beyond that of `𝐢𝐊` and the gathering rule.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

variable {α : Type*}

/-- The names of the rules for `□` that can be added to the layered sequent calculus. -/
inductive LayeredGentzen.Rule
  | ruleK4
  | ruleGL
  deriving DecidableEq

/-- A cut-free multi-succedent calculus on sequents of level `0` (free) and level `1` (gathered),
for formulas with atoms in the given type, given by its rules for `□` besides that of `𝐢𝐊` and the
gathering rule. -/
abbrev LayeredGentzen (_ : Type*) := Finset LayeredGentzen.Rule

namespace LayeredGentzen

variable [DecidableEq α]

inductive Derivable (R : LayeredGentzen α) : LayeredSequent 2 α → Prop
  | axm (ℓ) (A) : Derivable R ({A} ⟹[ℓ] {A})
  | botL (ℓ) : Derivable R ({⊥} ⟹[ℓ] ∅)
  | wkL {ℓ Γ Γ' Δ} :
    Derivable R (Γ ⟹[ℓ] Δ) → (_ : Γ ⊆ Γ' := by grind) → Derivable R (Γ' ⟹[ℓ] Δ)
  | wkR {ℓ Γ Δ Δ'} :
    Derivable R (Γ ⟹[ℓ] Δ) → (_ : Δ ⊆ Δ' := by grind) → Derivable R (Γ ⟹[ℓ] Δ')
  | andL {ℓ Γ Δ A B} :
    Derivable R (insert A (insert B Γ) ⟹[ℓ] Δ) → Derivable R (insert (A ⋏ B) Γ ⟹[ℓ] Δ)
  | andR {ℓ Γ Δ A B} :
    Derivable R (Γ ⟹[ℓ] insert A Δ) → Derivable R (Γ ⟹[ℓ] insert B Δ) →
      Derivable R (Γ ⟹[ℓ] insert (A ⋏ B) Δ)
  | orL {ℓ Γ Δ A B} :
    Derivable R (insert A Γ ⟹[ℓ] Δ) → Derivable R (insert B Γ ⟹[ℓ] Δ) →
      Derivable R (insert (A ⋎ B) Γ ⟹[ℓ] Δ)
  | orR {ℓ Γ Δ A B} :
    Derivable R (Γ ⟹[ℓ] insert A (insert B Δ)) → Derivable R (Γ ⟹[ℓ] insert (A ⋎ B) Δ)
  | impL {ℓ Γ Δ A B} :
    Derivable R (Γ ⟹[ℓ] insert A Δ) → Derivable R (insert B Γ ⟹[ℓ] Δ) →
      Derivable R (insert (A 🡒 B) Γ ⟹[ℓ] Δ)
  | impR {ℓ Γ A B} : Derivable R (insert A Γ ⟹[0] {B}) → Derivable R (Γ ⟹[ℓ] {A 🡒 B})
  | boxK {ℓ Γ A} : Derivable R (Γ ⟹[1] {A}) → Derivable R (Γ.box ⟹[ℓ] {□A})
  | boxK4 {ℓ Γ A} :
    .ruleK4 ∈ R → Derivable R (Γ ∪ Γ.box ⟹[1] {A}) → Derivable R (Γ.box ⟹[ℓ] {□A})
  | boxGL {ℓ Γ A} :
    .ruleGL ∈ R → Derivable R (insert (□A) (Γ ∪ Γ.box) ⟹[1] {A}) → Derivable R (Γ.box ⟹[ℓ] {□A})
  | gather {Γ Δ B} :
    B ∈ Γ → Derivable R (insert (□B) Γ ⟹[1] Δ) → Derivable R (Γ ⟹[1] Δ)

-- Without `default_instance`, the search for `DecidableEq α` is stuck on a closed term, as in
-- `ℒ𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ S`.
@[default_instance]
instance : Entailment (LayeredGentzen α) (LayeredSequent 2 α) := ⟨Derivable⟩

variable {R R' : LayeredGentzen α} {ℓ : Fin 2} {Γ Γ' Δ Δ' : FormulaFinset α}

namespace Derivable

lemma union (A) (hΓ : A ∈ Γ := by grind) (hΔ : A ∈ Δ := by grind) : R ⊢ Γ ⟹[ℓ] Δ :=
  wkR (wkL (axm ℓ A) (by simpa)) (by simpa)

lemma botL_mem (h : ⊥ ∈ Γ := by grind) : R ⊢ Γ ⟹[ℓ] Δ := wkR (wkL (botL ℓ) (by simpa)) (by simp)

lemma wk (h : R ⊢ Γ ⟹[ℓ] Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : R ⊢ Γ' ⟹[ℓ] Δ' := wkR (wkL h hΓ) hΔ

lemma isPropClosed (ℓ : Fin 2) :
    Sequent.IsPropClosed fun S : Sequent α ↦ R ⊢ S.ant ⟹[ℓ] S.suc where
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
  | axm ℓ A => exact .axm ℓ A
  | botL ℓ => exact .botL ℓ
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
  | gather hB _ ih => exact .gather hB ih

end LayeredGentzen

end FFL.IntuitionisticProvabilityLogic

end
